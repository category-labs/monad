//! An executable, deliberately padded baseline for batched cap openings.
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
const MAGIC: &[u8; 8] = b"HCAP0001";
const HEADER_BYTES: usize = 8 + 12 + 32 + 14 * 32;

#[derive(Clone, Copy)]
struct Config {
    height: u32,
    scale: u32,
    blowup: u32,
}
impl Config {
    fn check(self) -> Result<Self> {
        if !(1..=6).contains(&self.height) || self.scale > 8 || !(3..=6).contains(&self.blowup) {
            return Err("unsupported height, scale, or blowup".into());
        }
        Ok(self)
    }
    fn n(self) -> u32 {
        23 - self.scale - self.height
    }
    fn leaf_log(self, tree: usize) -> u32 {
        LOG_LEAVES[tree] - self.scale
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

fn start(config: Config, p: &Parameters, commitments: &[Commitment]) -> T {
    let mut t = T::new(b"monad/canopy/standalone-padded/v1");
    t.absorb(b"parameters", p.hiding.parameter_id());
    t.absorb(b"height", &(config.height as u64));
    t.absorb(b"fixture-scale", &(config.scale as u64));
    t.absorb(b"log-blowup", &(config.blowup as u64));
    for (i, c) in commitments.iter().enumerate() {
        t.absorb(b"tree-id", &(i as u64));
        t.absorb(b"leaf-log", &(config.leaf_log(i) as u64));
        t.absorb(b"query-count", &(QUERIES[i] as u64));
        t.absorb(b"cap-root", c);
    }
    t
}

fn queries(config: Config, t: &mut T) -> Vec<Vec<usize>> {
    (0..14)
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
    for i in 0..14 {
        let roots = forest::reconstruct(
            config.leaf_log(i),
            config.height,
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
            let point_index = *point_indices.entry(index).or_insert_with(|| {
                let p = points.len();
                points.push(
                    (0..config.n())
                        .map(|j| Ext::from(((index >> j) & 1) as u64))
                        .collect(),
                );
                p
            });
            for (j, limb) in limbs(&digest).into_iter().enumerate() {
                claims.push(OpeningClaim::new(5 * i + j, point_index, Ext::from(limb)));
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
fn encode(
    config: Config,
    p: &Parameters,
    commitments: &[Commitment],
    bottoms: &[Bottom],
    opening: &Opening,
) -> Result<Vec<u8>> {
    let mut wire = Vec::with_capacity(HEADER_BYTES + opening.compact_encoded_size()? + 40000);
    wire.extend_from_slice(MAGIC);
    for n in [config.height, config.scale, config.blowup] {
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
    }
    .check()
}

fn verify<const RW: usize>(config: Config, p: &Parameters, wire: &[u8]) -> Result<()> {
    let parsed = read_config(wire)?;
    if (parsed.height, parsed.scale, parsed.blowup) != (config.height, config.scale, config.blowup)
    {
        return Err("profile mismatch".into());
    }
    let mut r = Reader {
        bytes: wire,
        pos: 20,
    };
    if r.take(32)? != p.hiding.parameter_id() {
        return Err("parameter mismatch".into());
    }
    let commitments = (0..14)
        .map(|_| Ok(Commitment::from_parts(r.take(32)?.try_into()?, 5)?))
        .collect::<Result<Vec<_>>>()?;
    let mut t = start(config, p, &commitments);
    let indices = queries(config, &mut t);
    let bottoms = (0..14)
        .map(|i| {
            Ok(Bottom {
                leaves: r.digests(QUERIES[i])?,
                siblings: r.digests(QUERIES[i] * config.height as usize)?,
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
    if !<Scheme<RW> as Pcs<T>>::verify_grouped(
        &p.pcs()?,
        &commitments,
        &points,
        &claims,
        &opening,
        &mut t,
        &mut p.verifier::<RW>()?,
    )? {
        return Err("cap PCS rejected".into());
    }
    Ok(())
}

fn prove<const RW: usize>(config: Config, p: &Parameters, out: &Path) -> Result<()> {
    let total_start = Instant::now();
    let mut workspace = p.prover::<RW>()?;
    let mut forests = Vec::with_capacity(14);
    let mut columns = Vec::with_capacity(70);
    let mut states = Vec::with_capacity(14);
    let mut commitments = Vec::with_capacity(14);
    for i in 0..14 {
        eprintln!("committing cap {}/14", i + 1);
        let forest = forest::Forest::random(config.leaf_log(i), config.height)?;
        let mut five = (0..5)
            .map(|_| vec![Base::ZERO; 1 << config.n()])
            .collect::<Vec<_>>();
        for (index, digest) in forest.cap().iter().enumerate() {
            let encoded = limbs(digest);
            five[0][index] = encoded[0];
            five[1][index] = encoded[1];
            five[2][index] = encoded[2];
            five[3][index] = encoded[3];
            five[4][index] = encoded[4];
        }
        let polys = five
            .iter()
            .map(|v| MultilinearEvaluations::new(v))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let (commitment, state) =
            <Scheme<RW> as Pcs<T>>::commit_group(&p.pcs()?, &polys, &mut workspace)?;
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
        "proving one grouped opening: {point_count} points, {claim_count} claims, 70 polynomials"
    );
    let open_start = Instant::now();
    <Scheme<RW> as Pcs<T>>::open_grouped(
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
    verify::<RW>(config, p, &wire)?;
    let verify_seconds = start.elapsed().as_secs_f64();
    eprintln!("serialized proof verified; checking mutations");
    let mut rejected = Vec::new();
    for (name, offset) in [
        ("cap_root", 52),
        ("leaf_digest", HEADER_BYTES + 4),
        (
            "bottom_sibling",
            HEADER_BYTES + 8 + bottoms[0].leaves.len() * 32,
        ),
        ("pcs_payload", wire.len() - 8),
        ("height", 8),
        ("parameter_id", 20),
    ] {
        let mut changed = wire.clone();
        changed[offset] ^= 1;
        if verify::<RW>(config, p, &changed).is_ok() {
            return Err(format!("mutation accepted: {name}").into());
        }
        rejected.push(name);
    }
    if verify::<RW>(config, p, &wire[..wire.len() - 1]).is_ok() {
        return Err("truncation accepted".into());
    }
    rejected.push("truncated");
    let mut extra = wire.clone();
    extra.push(0);
    if verify::<RW>(config, p, &extra).is_ok() {
        return Err("trailing byte accepted".into());
    }
    rejected.push("trailing_byte");
    let path_bytes = bottoms.iter().map(|b| b.siblings.len() * 32).sum::<usize>();
    let leaf_bytes = bottoms.iter().map(|b| b.leaves.len() * 32).sum::<usize>();
    let pcs_bytes = opening.compact_encoded_size()?;
    let framing_bytes = wire.len() - 14 * 32 - path_bytes - leaf_bytes - pcs_bytes;
    // The wrapper already sends the original leaf values and the root slots.
    // Prehashed fixture leaves and replacement root slots must not be counted twice.
    let net_cap_bytes = pcs_bytes + framing_bytes;
    let b = opening.proof_size_breakdown();
    let coefficient = p.security.report().achieved_bits();
    let combined =
        -(2.0_f64.powf(-100.43332796790054) + 2.0_f64.powf(-coefficient) + 2.0_f64.powi(-128))
            .log2();
    let report = json!({
        "format":"monad-canopy-padded-prototype-v1", "scope":"standalone prehashed random-leaf fixture; not integrated Zisk proof",
        "verified":true, "height":config.height,"scale":config.scale,"log_blowup":config.blowup,
        "cap_dimension_log":config.n(),"trees":14,"polynomials":70,"points":point_count,"claims":claim_count,
        "transparent_target_bits":p.transparent_target_bits,"final_log_dimension":p.final_log_dimension,
        "query_counts":QUERIES,"leaf_logs":LOG_LEAVES.map(|n|n-config.scale),
        "sha256":format!("{:x}",Sha256::digest(&wire)),
        "bytes":{"standalone_packet":wire.len(),"replacement_roots":448,"fixture_leaf_hashes":leaf_bytes,
            "bottom_siblings":path_bytes,"cap_pcs_compact":pcs_bytes,"packet_framing":framing_bytes,
            "net_cap_protocol":net_cap_bytes,
            "cap_pcs_typed_fixed":b.fixed_bytes(),"cap_pcs_typed_values":b.authentication_value_bytes(),
            "cap_pcs_typed_siblings":b.authentication_sibling_bytes(),
            "wrapper_nonpath_baseline":67472,
            "projected_wrapper_total":if config.scale==0 {Some(67472+path_bytes+net_cap_bytes)}else{None}},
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

pub fn main() -> Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if args.len() == 2 && args[0] == "verify" {
        let wire = std::fs::read(&args[1])?;
        let c = read_config(&wire)?;
        let p = Parameters::new(c.n(), c.blowup)?;
        if c.n() <= 16 {
            verify::<16>(c, &p, &wire)?;
        } else {
            verify::<32>(c, &p, &wire)?;
        }
        println!("{{\"verified\":true,\"bytes\":{}}}", wire.len());
        return Ok(());
    }
    if args.len() != 5 || args[0] != "prove" {
        return Err(
            "usage: canopy prove HEIGHT SCALE LOG_BLOWUP OUTPUT_DIR | canopy verify PROOF".into(),
        );
    }
    let c = Config {
        height: args[1].parse()?,
        scale: args[2].parse()?,
        blowup: args[3].parse()?,
    }
    .check()?;
    let p = Parameters::new(c.n(), c.blowup)?;
    eprintln!(
        "cap coefficient: {:.4} bits",
        p.security.report().achieved_bits()
    );
    if c.n() <= 16 {
        prove::<16>(c, &p, Path::new(&args[4]))
    } else {
        prove::<32>(c, &p, Path::new(&args[4]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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
