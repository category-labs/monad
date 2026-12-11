//! Tunable standalone cap-opening experiment; source leaf width equals fold arity.
//! The fixture supplies prehashed leaves. It is not an integrated Zisk proof.
use hypercat::*;
use serde_json::json;
use sha2::{Digest as ShaDigest, Sha256};
use std::{collections::BTreeMap, path::Path, time::Instant};

mod forest;
mod parameters;
use parameters::*;
type Digest = [u8; 32];
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Commitment = WhirHidingGroupedCommitment<Digest>;
const LOG_LEAVES: [u32; 14] = [23, 22, 21, 20, 18, 18, 18, 16, 18, 16, 17, 16, 17, 16];
const QUERIES: [usize; 14] = [26, 13, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7];
const MAGIC: &[u8; 8] = b"HCAP0002";
const CONFIG_BYTES: usize = 11 * 4;
const OLD_SIBLINGS: [usize; 14] = [435, 229, 150, 116, 102, 99, 99, 86, 99, 86, 90, 88, 98, 89];

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct Config {
    height: u32,
    scale: u32,
    blowup: u32,
    arity: u32,
    packed: u32,
    aligned: u32,
    trees: u32,
    mask_blowup: u32,
    final_n: u32,
    target: u32,
    fresh_width: u32,
}
impl Config {
    fn check(self) -> Result<Self> {
        if !(1..=22).contains(&self.height)
            || self.scale > 8
            || self.scale + self.height > 22
            || !(2..=14).contains(&self.blowup)
            || ![4, 8, 16].contains(&self.arity)
            || self.packed > 1
            || self.aligned > 1
            || !(1..=14).contains(&self.trees)
            || !(10..=16).contains(&self.mask_blowup)
            || !(104..=120).contains(&self.target)
            || !(1..=12).contains(&self.final_n)
            || self.fresh_width != 4
        {
            return Err("unsupported profile".into());
        }
        if self.n() + self.blowup > 32
            || self.final_n + 2 * self.arity.ilog2() > self.n()
            || (self.n() - self.final_n) % self.arity.ilog2() != 0
            || (0..self.trees as usize).any(|i| self.tree_height(i) >= self.leaf_log(i))
        {
            return Err("invalid geometry".into());
        }
        Ok(self)
    }
    fn fields(self) -> [u32; 11] {
        [
            self.height,
            self.scale,
            self.blowup,
            self.arity,
            self.packed,
            self.aligned,
            self.trees,
            self.mask_blowup,
            self.final_n,
            self.target,
            self.fresh_width,
        ]
    }
    fn n(self) -> u32 {
        23 - self.scale - self.height + 3 * self.packed
    }
    fn leaf_log(self, tree: usize) -> u32 {
        LOG_LEAVES[tree] - self.scale
    }
    fn tree_height(self, tree: usize) -> u32 {
        if self.aligned == 1 {
            self.leaf_log(tree)
                .saturating_sub(23 - self.scale - self.height)
                .max(1)
        } else {
            self.height
        }
    }
    fn width(self) -> usize {
        if self.packed == 1 { 1 } else { 5 }
    }
    fn polynomials(self) -> usize {
        self.width() * self.trees as usize
    }
    fn max_points(self) -> usize {
        QUERIES[..self.trees as usize].iter().sum::<usize>() * if self.packed == 1 { 5 } else { 1 }
    }
    fn header_bytes(self) -> usize {
        8 + CONFIG_BYTES + 32 + self.trees as usize * 32
    }
}

fn limbs(d: &Digest) -> [Base; 5] {
    let a = u64::from_le_bytes(d[0..8].try_into().unwrap());
    let b = u64::from_le_bytes(d[8..16].try_into().unwrap());
    let c = u64::from_le_bytes(d[16..24].try_into().unwrap());
    let e = u64::from_le_bytes(d[24..32].try_into().unwrap());
    const MASK: u64 = (1 << 63) - 1;
    [
        a & MASK,
        ((a >> 63) | (b << 1)) & MASK,
        ((b >> 62) | (c << 2)) & MASK,
        ((c >> 61) | (e << 3)) & MASK,
        e >> 60,
    ]
    .map(Base::from)
}

fn start<const A: usize>(config: Config, p: &Parameters<A>, commitments: &[Commitment]) -> T {
    let mut t = T::new(b"monad/canopy/tuned/v2");
    t.absorb(b"parameters", p.hiding.parameter_id());
    for field in config.fields() {
        t.absorb(b"config-u32", &(field as u64));
    }
    for (i, c) in commitments.iter().enumerate() {
        t.absorb(b"tree-id", &(i as u64));
        t.absorb(b"leaf-log", &(config.leaf_log(i) as u64));
        t.absorb(b"query-count", &(QUERIES[i] as u64));
        t.absorb(b"cap-root", c);
    }
    t
}

fn queries(config: Config, t: &mut T) -> Vec<Vec<usize>> {
    (0..config.trees as usize)
        .map(|i| {
            t.absorb(b"query-tree", &(i as u64));
            let mut result = Vec::with_capacity(QUERIES[i]);
            for _ in 0..QUERIES[i] {
                let mut bytes = [0; 8];
                t.squeeze_bytes(b"leaf-query", &mut bytes);
                result.push(u64::from_le_bytes(bytes) as usize & ((1 << config.leaf_log(i)) - 1));
            }
            result.sort_unstable();
            result.dedup();
            result
        })
        .collect()
}

#[derive(Clone)]
struct Bottom {
    leaves: Vec<Digest>,
    siblings: Vec<Digest>,
}

fn claims(
    config: Config,
    indices: &[Vec<usize>],
    bottoms: &[Bottom],
    t: &mut T,
) -> Result<(Vec<Vec<Ext>>, Vec<OpeningClaim<Ext>>)> {
    let mut points = Vec::with_capacity(125);
    let mut point_indices = BTreeMap::new();
    let mut claims = Vec::with_capacity(625);
    for i in 0..config.trees as usize {
        let roots = forest::reconstruct(
            config.leaf_log(i),
            config.tree_height(i),
            &indices[i],
            &bottoms[i].leaves,
            &bottoms[i].siblings,
        )?;
        t.absorb(b"bottom-tree", &(i as u64));
        t.absorb(b"bottom-leaf-count", &(bottoms[i].leaves.len() as u64));
        for (index, leaf) in indices[i].as_slice().iter().zip(&bottoms[i].leaves) {
            t.absorb(b"leaf-index", &(*index as u64));
            t.absorb(b"leaf-digest", leaf);
        }
        t.absorb(b"bottom-sibling-count", &(bottoms[i].siblings.len() as u64));
        for sibling in &bottoms[i].siblings {
            t.absorb(b"bottom-sibling", sibling);
        }
        for (index, digest) in roots {
            for (j, limb) in limbs(&digest).into_iter().enumerate() {
                let coordinate = if config.packed == 1 {
                    index * 8 + j
                } else {
                    index
                };
                let point_index = *point_indices.entry(coordinate).or_insert_with(|| {
                    let p = points.len();
                    points.push(
                        (0..config.n())
                            .map(|k| Ext::from(((coordinate >> k) & 1) as u64))
                            .collect(),
                    );
                    p
                });
                let polynomial = if config.packed == 1 { i } else { 5 * i + j };
                claims.push(OpeningClaim::new(polynomial, point_index, Ext::from(limb)));
            }
        }
    }
    // Hypercat's canonical batch order is point first, then polynomial.
    claims.sort_unstable_by_key(|c| (c.point_index(), c.polynomial_index()));
    Ok((points, claims))
}

fn put_u32(v: &mut Vec<u8>, n: usize) {
    v.extend_from_slice(&(n as u32).to_le_bytes());
}
fn encode<const A: usize>(
    config: Config,
    p: &Parameters<A>,
    commitments: &[Commitment],
    bottoms: &[Bottom],
    opening: &Opening,
) -> Result<Vec<u8>> {
    let mut wire =
        Vec::with_capacity(config.header_bytes() + opening.compact_encoded_size()? + 40000);
    wire.extend_from_slice(MAGIC);
    for n in config.fields() {
        put_u32(&mut wire, n as usize);
    }
    wire.extend_from_slice(p.hiding.parameter_id());
    for c in commitments {
        wire.extend_from_slice(&c.root());
    }
    for b in bottoms {
        for v in [&b.leaves, &b.siblings] {
            put_u32(&mut wire, v.len());
            for d in v {
                wire.extend_from_slice(d);
            }
        }
    }
    let len = opening.compact_encoded_size()?;
    wire.extend_from_slice(&(len as u64).to_le_bytes());
    let offset = wire.len();
    wire.resize(offset + len, 0);
    opening.encode_compact(&mut wire[offset..])?;
    Ok(wire)
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let end = self.pos.checked_add(n).ok_or("length overflow")?;
        let b = self.bytes.get(self.pos..end).ok_or("truncated proof")?;
        self.pos = end;
        Ok(b)
    }
    fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into()?))
    }
    fn digests(&mut self, maximum: usize) -> Result<Vec<Digest>> {
        let n = self.u32()? as usize;
        if n > maximum {
            return Err("oversized bottom vector".into());
        }
        self.take(n * 32)?
            .chunks_exact(32)
            .map(|b| Ok(b.try_into()?))
            .collect()
    }
}

fn read_config(wire: &[u8]) -> Result<Config> {
    let mut r = Reader {
        bytes: wire,
        pos: 0,
    };
    if r.take(8)? != MAGIC {
        return Err("wrong protocol magic".into());
    }
    Config {
        height: r.u32()?,
        scale: r.u32()?,
        blowup: r.u32()?,
        arity: r.u32()?,
        packed: r.u32()?,
        aligned: r.u32()?,
        trees: r.u32()?,
        mask_blowup: r.u32()?,
        final_n: r.u32()?,
        target: r.u32()?,
        fresh_width: r.u32()?,
    }
    .check()
}

fn verify<const A: usize, const W: usize, const RW: usize>(
    config: Config,
    p: &Parameters<A>,
    wire: &[u8],
) -> Result<()> {
    let parsed = read_config(wire)?;
    if parsed != config {
        return Err("profile mismatch".into());
    }
    let mut r = Reader {
        bytes: wire,
        pos: 8 + CONFIG_BYTES,
    };
    if r.take(32)? != p.hiding.parameter_id() {
        return Err("parameter mismatch".into());
    }
    let commitments = (0..config.trees as usize)
        .map(|_| {
            Ok(Commitment::from_parts(
                r.take(32)?.try_into()?,
                config.width(),
            )?)
        })
        .collect::<Result<Vec<_>>>()?;
    let mut t = start(config, p, &commitments);
    let indices = queries(config, &mut t);
    let bottoms = (0..config.trees as usize)
        .map(|i| {
            Ok(Bottom {
                leaves: r.digests(QUERIES[i])?,
                siblings: r.digests(QUERIES[i] * config.tree_height(i) as usize)?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let (points, claims) = claims(config, &indices, &bottoms, &mut t)?;
    let len = usize::try_from(u64::from_le_bytes(r.take(8)?.try_into()?))?;
    let bytes = r.take(len)?;
    if r.pos != wire.len() {
        return Err("trailing bytes".into());
    }
    let mut opening = p.opening()?;
    opening.decode_compact_into(bytes)?;
    let mut canonical = vec![0; opening.compact_encoded_size()?];
    opening.encode_compact(&mut canonical)?;
    if canonical != bytes {
        return Err("noncanonical cap proof".into());
    }
    let points = points.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let commitments = commitments.as_slice().iter().collect::<Vec<_>>();
    if !<Scheme<A, W, RW> as Pcs<T>>::verify_grouped(
        &p.pcs()?,
        &commitments,
        &points,
        &claims,
        &opening,
        &mut t,
        &mut p.verifier::<W, RW>()?,
    )? {
        return Err("cap PCS rejected".into());
    }
    Ok(())
}

fn prove<const A: usize, const W: usize, const RW: usize>(
    config: Config,
    p: &Parameters<A>,
    out: &Path,
) -> Result<()> {
    let total_start = Instant::now();
    let mut workspace = p.prover::<W, RW>()?;
    let mut forests = Vec::with_capacity(config.trees as usize);
    let mut columns = Vec::with_capacity(config.polynomials());
    let mut states = Vec::with_capacity(config.trees as usize);
    let mut commitments = Vec::with_capacity(config.trees as usize);
    for i in 0..config.trees as usize {
        eprintln!("committing cap {}/{}", i + 1, config.trees);
        let forest = forest::Forest::random(config.leaf_log(i), config.tree_height(i))?;
        let mut five = (0..config.width())
            .map(|_| vec![Base::ZERO; 1 << config.n()])
            .collect::<Vec<_>>();
        for (index, digest) in forest.cap().iter().enumerate() {
            let encoded = limbs(digest);
            if config.packed == 1 {
                five[0][index * 8..index * 8 + 5].copy_from_slice(&encoded);
            } else {
                five[0][index] = encoded[0];
                five[1][index] = encoded[1];
                five[2][index] = encoded[2];
                five[3][index] = encoded[3];
                five[4][index] = encoded[4];
            }
        }
        let polys = five
            .iter()
            .map(|v| MultilinearEvaluations::new(v))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let (commitment, state) =
            <Scheme<A, W, RW> as Pcs<T>>::commit_group(&p.pcs()?, &polys, &mut workspace)?;
        commitments.push(commitment);
        states.push(state);
        columns.extend(five);
        forests.push(forest);
    }
    let commit_seconds = total_start.elapsed().as_secs_f64();
    let mut t = start(config, p, &commitments);
    let indices = queries(config, &mut t);
    let bottoms = forests
        .iter()
        .zip(&indices)
        .map(|(f, q)| {
            let (leaves, siblings) = f.open(q);
            Bottom { leaves, siblings }
        })
        .collect::<Vec<_>>();
    drop(forests);
    let (points, claims) = claims(config, &indices, &bottoms, &mut t)?;
    let point_count = points.len();
    let claim_count = claims.len();
    let point_views = points.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let polys = columns
        .iter()
        .map(|v| MultilinearEvaluations::new(v))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let state_refs = states.iter().collect::<Vec<_>>();
    let mut opening = p.opening()?;
    eprintln!(
        "proving one grouped opening: {point_count} points, {claim_count} claims, {} polynomials",
        config.polynomials()
    );
    let open_start = Instant::now();
    <Scheme<A, W, RW> as Pcs<T>>::open_grouped(
        &p.pcs()?,
        &polys,
        &state_refs,
        &point_views,
        &claims,
        &mut t,
        &mut opening,
        &mut workspace,
    )?;
    let open_seconds = open_start.elapsed().as_secs_f64();
    let wire = encode(config, p, &commitments, &bottoms, &opening)?;
    let start = Instant::now();
    verify::<A, W, RW>(config, p, &wire)?;
    let verify_seconds = start.elapsed().as_secs_f64();
    eprintln!("serialized proof verified; checking mutations");
    let mut rejected = Vec::new();
    for (name, offset) in [
        ("cap_root", 8 + CONFIG_BYTES + 32),
        ("leaf_digest", config.header_bytes() + 4),
        (
            "bottom_sibling",
            config.header_bytes() + 8 + bottoms[0].leaves.len() * 32,
        ),
        ("pcs_payload", wire.len() - 8),
        ("height", 8),
        ("parameter_id", 8 + CONFIG_BYTES),
    ] {
        let mut changed = wire.clone();
        changed[offset] ^= 1;
        if verify::<A, W, RW>(config, p, &changed).is_ok() {
            return Err(format!("mutation accepted: {name}").into());
        }
        rejected.push(name);
    }
    if verify::<A, W, RW>(config, p, &wire[..wire.len() - 1]).is_ok() {
        return Err("truncation accepted".into());
    }
    rejected.push("truncated");
    let mut extra = wire.clone();
    extra.push(0);
    if verify::<A, W, RW>(config, p, &extra).is_ok() {
        return Err("trailing byte accepted".into());
    }
    rejected.push("trailing_byte");
    let path_bytes = bottoms.iter().map(|b| b.siblings.len() * 32).sum::<usize>();
    let leaf_bytes = bottoms.iter().map(|b| b.leaves.len() * 32).sum::<usize>();
    let pcs_bytes = opening.compact_encoded_size()?;
    let framing_bytes =
        wire.len() - config.trees as usize * 32 - path_bytes - leaf_bytes - pcs_bytes;
    // The wrapper already sends the original leaf values and the root slots.
    // Prehashed fixture leaves and replacement root slots must not be counted twice.
    let net_cap_bytes = pcs_bytes + framing_bytes;
    let b = opening.proof_size_breakdown();
    let coefficient = p.security.report().achieved_bits();
    let combined =
        -(2.0_f64.powf(-100.43332796790054) + 2.0_f64.powf(-coefficient) + 2.0_f64.powi(-128))
            .log2();
    let report = json!({
        "format":"monad-canopy-tuned-v2","config":config, "scope":"standalone prehashed random-leaf fixture; not integrated Zisk proof",
        "verified":true, "height":config.height,"scale":config.scale,"log_blowup":config.blowup,
        "cap_dimension_log":config.n(),"trees":config.trees,"polynomials":config.polynomials(),"points":point_count,"claims":claim_count,
        "transparent_target_bits":p.transparent_target_bits,"final_log_dimension":p.final_log_dimension,
        "query_counts":&QUERIES[..config.trees as usize],"leaf_logs":(0..config.trees as usize).map(|i|config.leaf_log(i)).collect::<Vec<_>>(),"bottom_heights":(0..config.trees as usize).map(|i|config.tree_height(i)).collect::<Vec<_>>(),
        "sha256":format!("{:x}",Sha256::digest(&wire)),
        "bytes":{"standalone_packet":wire.len(),"replacement_roots":config.trees as usize*32,"fixture_leaf_hashes":leaf_bytes,
            "bottom_siblings":path_bytes,"cap_pcs_compact":pcs_bytes,"packet_framing":framing_bytes,
            "net_cap_protocol":net_cap_bytes,
            "cap_pcs_typed_fixed":b.fixed_bytes(),"cap_pcs_typed_values":b.authentication_value_bytes(),
            "cap_pcs_typed_siblings":b.authentication_sibling_bytes(),
            "wrapper_nonpath_baseline":67472,
            "projected_wrapper_total":if config.scale==0 {Some(127184-32*OLD_SIBLINGS[..config.trees as usize].iter().sum::<usize>()+path_bytes+net_cap_bytes)}else{None}},
        "security":{"agreement":"conditional full-rate", "requested_cap_bits":104,
            "cap_knowledge_coefficient_bits":coefficient,"combined_conditional_coefficient_bits":combined,
            "privacy":"existing hiding PCS for queried cap coordinates; outer Canopy composition not proved",
            "fs":"classical transcript-keyed AES conditional accounting; complete composition premises remain required"},
        "seconds":{"commit_and_fixture":commit_seconds,"open":open_seconds,"verify":verify_seconds},
        "rejected_mutations":rejected,
    });
    std::fs::create_dir_all(out)?;
    std::fs::write(out.join("proof.bin"), &wire)?;
    std::fs::write(out.join("report.json"), serde_json::to_vec_pretty(&report)?)?;
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}

fn run<const A: usize, const W: usize, const RW: usize>(
    c: Config,
    mode: &str,
    path: &Path,
) -> Result<()> {
    let p = Parameters::<A>::new(c)?;
    if mode == "verify" {
        let wire = std::fs::read(path)?;
        verify::<A, W, RW>(c, &p, &wire)?;
        println!("{}", json!({"verified":true,"bytes":wire.len()}));
        Ok(())
    } else {
        prove::<A, W, RW>(c, &p, path)
    }
}
fn dispatch(c: Config, mode: &str, path: &Path) -> Result<()> {
    macro_rules! go {
        ($a:literal,$w:literal) => {
            if c.n() <= 4 {
                run::<$a, $w, 4>(c, mode, path)
            } else if c.n() <= 8 {
                run::<$a, $w, 8>(c, mode, path)
            } else if c.n() <= 16 {
                run::<$a, $w, 16>(c, mode, path)
            } else {
                run::<$a, $w, 32>(c, mode, path)
            }
        };
    }
    match c.arity {
        4 => go!(4, 2),
        8 => go!(8, 4),
        16 => go!(16, 4),
        _ => Err("unsupported arity".into()),
    }
}
pub fn main() -> Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [mode, out] if mode == "tune" => parameters::tune(Path::new(out)),
        [mode, path] if mode == "verify" => {
            let wire = std::fs::read(path)?;
            dispatch(read_config(&wire)?, mode, Path::new(path))
        }
        [mode, config, out] if mode == "prove" => {
            let c: Config = serde_json::from_slice(&std::fs::read(config)?)?;
            dispatch(c.check()?, mode, Path::new(out))
        }
        _ => Err(
            "usage: canopy_tuned tune OUTPUT_JSON | prove CONFIG_JSON OUTPUT_DIR | verify PROOF"
                .into(),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn packed_claim_coordinates_match_message_layout() {
        for packed in [0, 1] {
            let c = Config {
                height: 7,
                scale: 8,
                blowup: 3,
                arity: 4,
                packed,
                aligned: 0,
                trees: 1,
                mask_blowup: 12,
                final_n: if packed == 1 { 3 } else { 4 },
                target: 108,
                fresh_width: 4,
            };
            c.check().unwrap();
            let indices = vec![vec![129]];
            let bottoms = vec![Bottom {
                leaves: vec![[17; 32]],
                siblings: vec![[31; 32]; 7],
            }];
            let cap = forest::reconstruct(
                c.leaf_log(0),
                c.tree_height(0),
                &indices[0],
                &bottoms[0].leaves,
                &bottoms[0].siblings,
            )
            .unwrap();
            assert_eq!(cap[0].0, 1);
            let mut t = T::new(b"test/packed-claims");
            let (points, claims) = claims(c, &indices, &bottoms, &mut t).unwrap();
            assert_eq!(points.len(), if packed == 1 { 5 } else { 1 });
            assert_eq!(claims.len(), 5);
            for (j, claim) in claims.as_slice().iter().enumerate() {
                let coordinate = if packed == 1 { 8 + j } else { 1 };
                let expected = (0..c.n())
                    .map(|k| Ext::from(((coordinate >> k) & 1) as u64))
                    .collect::<Vec<_>>();
                assert_eq!(points[claim.point_index()], expected);
                assert_eq!(claim.polynomial_index(), if packed == 1 { 0 } else { j });
            }
        }
    }
    #[test]
    fn config_is_canonical_and_aligned_caps_fit() {
        let c = Config {
            height: 12,
            scale: 0,
            blowup: 6,
            arity: 4,
            packed: 1,
            aligned: 1,
            trees: 14,
            mask_blowup: 12,
            final_n: 6,
            target: 108,
            fresh_width: 4,
        };
        c.check().unwrap();
        for i in 0..14 {
            assert!(c.leaf_log(i) - c.tree_height(i) <= c.n() - 3);
        }
        assert!(Config { packed: 2, ..c }.check().is_err());
        assert!(Config { arity: 3, ..c }.check().is_err());
        assert!(Config { trees: 15, ..c }.check().is_err());
        assert!(Config { target: 103, ..c }.check().is_err());
    }
    #[test]
    fn digest_encoding_is_injective_on_basis_bits_and_boundary() {
        for bit in 0..=256 {
            let mut d = [0_u8; 32];
            if bit == 256 {
                d.fill(255);
            } else {
                d[bit / 8] = 1 << (bit % 8);
            }
            let values = limbs(&d).map(|x| {
                let mut b = [0; 8];
                x.write_bytes(&mut b).unwrap();
                u64::from_le_bytes(b)
            });
            let words = [
                values[0] | (values[1] << 63),
                (values[1] >> 1) | (values[2] << 62),
                (values[2] >> 2) | (values[3] << 61),
                (values[3] >> 3) | (values[4] << 60),
            ];
            let mut decoded = [0; 32];
            for (chunk, word) in decoded.chunks_exact_mut(8).zip(words) {
                chunk.copy_from_slice(&word.to_le_bytes());
            }
            assert_eq!(d, decoded);
        }
    }
}
