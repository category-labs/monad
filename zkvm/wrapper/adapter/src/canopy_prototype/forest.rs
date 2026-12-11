//! Truncated Merkle authentication over prehashed leaves for the cap experiment.
use super::{Digest, Result};
use hypercat::{Blake3MerkleCompression, MerkleInternalCompression};

pub struct Forest {
    levels: Vec<Vec<Digest>>,
}

impl Forest {
    pub fn random(log_leaves: u32, height: u32) -> Result<Self> {
        let mut leaves = vec![[0; 32]; 1 << log_leaves];
        let mut bytes = [0_u8; 16 * 1024];
        for chunk in leaves.chunks_mut(512) {
            getrandom::fill(&mut bytes[..chunk.len() * 32])
                .map_err(|_| "fixture entropy failed")?;
            for (leaf, src) in chunk.iter_mut().zip(bytes.chunks_exact(32)) {
                leaf.copy_from_slice(src);
            }
        }
        Ok(Self::from_leaves(leaves, height))
    }

    fn from_leaves(leaves: Vec<Digest>, height: u32) -> Self {
        assert!(leaves.len().is_power_of_two() && (1 << height) < leaves.len());
        let hash = Blake3MerkleCompression::default();
        let mut levels = Vec::with_capacity(height as usize + 1);
        levels.push(leaves);
        for _ in 0..height {
            let children = levels.last().unwrap();
            let mut parents = vec![[0; 32]; children.len() / 2];
            hash.compress_layer::<64>(children, &mut parents);
            levels.push(parents);
        }
        Self { levels }
    }

    pub fn cap(&self) -> &[Digest] {
        self.levels.last().unwrap()
    }

    pub fn open(&self, indices: &[usize]) -> (Vec<Digest>, Vec<Digest>) {
        let leaves = indices.iter().map(|&i| self.levels[0][i]).collect();
        let mut live = indices.to_vec();
        let mut siblings = Vec::with_capacity(indices.len() * (self.levels.len() - 1));
        for level in &self.levels[..self.levels.len() - 1] {
            let mut next = Vec::with_capacity(live.len());
            let mut cursor = 0;
            while cursor < live.len() {
                let index = live[cursor];
                if index & 1 == 0 && live.get(cursor + 1) == Some(&(index + 1)) {
                    cursor += 2;
                } else {
                    siblings.push(level[index ^ 1]);
                    cursor += 1;
                }
                next.push(index >> 1);
            }
            live = next;
        }
        (leaves, siblings)
    }
}

pub fn reconstruct(
    log_leaves: u32,
    height: u32,
    indices: &[usize],
    leaves: &[Digest],
    siblings: &[Digest],
) -> Result<Vec<(usize, Digest)>> {
    if indices.is_empty()
        || indices.len() != leaves.len()
        || indices.windows(2).any(|w| w[0] >= w[1])
        || indices.last().copied().unwrap() >= 1 << log_leaves
        || height >= log_leaves
    {
        return Err("invalid bottom opening shape".into());
    }
    let hash = Blake3MerkleCompression::default();
    let mut live: Vec<_> = indices
        .iter()
        .copied()
        .zip(leaves.iter().copied())
        .collect();
    let mut consumed = 0;
    // Query frontiers are small. Reuse buffers across levels; batch each layer.
    let mut children = Vec::with_capacity(2 * indices.len());
    let mut parents = vec![[0; 32]; indices.len()];
    let mut next_indices = Vec::with_capacity(indices.len());
    for _ in 0..height {
        children.clear();
        next_indices.clear();
        let mut cursor = 0;
        while cursor < live.len() {
            let (i, value) = live[cursor];
            let sibling = if i & 1 == 0 && live.get(cursor + 1).map(|x| x.0) == Some(i + 1) {
                cursor += 2;
                live[cursor - 1].1
            } else {
                cursor += 1;
                let value = *siblings.get(consumed).ok_or("truncated bottom frontier")?;
                consumed += 1;
                value
            };
            if i & 1 == 0 {
                children.extend_from_slice(&[value, sibling]);
            } else {
                children.extend_from_slice(&[sibling, value]);
            }
            next_indices.push(i >> 1);
        }
        hash.compress_layer::<64>(&children, &mut parents[..next_indices.len()]);
        live.clear();
        live.extend(next_indices.iter().copied().zip(parents.iter().copied()));
    }
    if consumed != siblings.len() {
        return Err("extra bottom frontier digest".into());
    }
    Ok(live)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exhaustive_small_frontiers_and_exact_consumption() {
        let leaves = (0..8).map(|x| [x; 32]).collect::<Vec<_>>();
        for h in 1..=2 {
            let forest = Forest::from_leaves(leaves.clone(), h);
            for set in 1..256 {
                let indices = (0..8).filter(|i| set & (1 << i) != 0).collect::<Vec<_>>();
                let (values, mut siblings) = forest.open(&indices);
                let roots = reconstruct(3, h, &indices, &values, &siblings).unwrap();
                for (i, root) in roots {
                    assert_eq!(root, forest.cap()[i]);
                }
                siblings.push([0; 32]);
                assert!(reconstruct(3, h, &indices, &values, &siblings).is_err());
                siblings.pop();
                if !siblings.is_empty() {
                    siblings.pop();
                    assert!(reconstruct(3, h, &indices, &values, &siblings).is_err());
                }
            }
        }
    }
}
