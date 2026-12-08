//! A direct, hiding opening of the 32-entry witness, replacing RoKoko's
//! commitment chain behind the front end of `pi1` / `pi2`.
//!
//! - Commitment: `t = A w + B r` over `R_{q'}`, `r` ternary (Ajtai with randomness).
//! - Opening: a Schnorr-type proof with Gaussian masks and rejection sampling
//!   (the linear core of LNP22): masks `y`, first message `A y_w + B y_r` and the
//!   two evaluations of `y_w`, short challenge `c`, response `z = y + c (w, r)`.
//!   It proves the two evaluation claims the front end leaves, for the committed `w`.
//!
//! EXPERIMENTAL, see `docs/co26-direct-opening.md` for what is and is not shown.
//! Ranks are not calibrated, and the Gaussian sampler is a rounded continuous one.

use rand::Rng;

use super::params::{HEIGHT, LEN, WIDTH};
use super::poly::{self, Poly};
use crate::common::config::{DEGREE, MOD_Q};
use crate::common::short_challenge::T_OP_NORM_BOUND;
use crate::common::matrix::VerticallyAlignedMatrix;
use crate::common::ring_arithmetic::{Representation, RingElement};
use crate::protocol::open::claim;
use crate::protocol::snark::{ChainInputs, Region, Transcript};

/// Rank of the commitment (module-SIS side). Not calibrated.
pub const KAPPA: usize = 4;
/// Length of the commitment randomness (module-LWE side). Not calibrated.
pub const M_R: usize = 14;
/// Rejection-sampling slack: `sigma = GAMMA * |c s|`.
pub const GAMMA: f64 = 13.0;

/// A set of witness entries masked with one Gaussian width.
#[derive(Clone)]
pub struct Group {
    pub name: &'static str,
    pub regions: Vec<Region>,
    /// Public bound on the Euclidean norm of the witness over these entries.
    pub bound: f64,
}

impl Group {
    fn positions(&self) -> impl Iterator<Item = usize> + '_ {
        self.regions.iter().flat_map(|r| r.range())
    }
    fn nof_coefficients(&self) -> usize {
        self.positions().count() * DEGREE
    }
    /// `sigma = GAMMA * T` with `T >= |c w|` over the group.
    pub fn sigma(&self) -> f64 {
        GAMMA * T_OP_NORM_BOUND * self.bound
    }
}

fn randomness_sigma() -> f64 {
    GAMMA * T_OP_NORM_BOUND * ((M_R * DEGREE) as f64).sqrt()
}

/// Expected repetitions of one rejection step.
fn repetition_rate() -> f64 {
    (14.0 / GAMMA + 1.0 / (2.0 * GAMMA * GAMMA)).exp()
}

pub struct Keys {
    /// `KAPPA x LEN`
    pub a: Vec<Vec<RingElement>>,
    /// `KAPPA x M_R`
    pub b: Vec<Vec<RingElement>>,
}

pub fn setup() -> Keys {
    let random_matrix = |cols: usize| -> Vec<Vec<RingElement>> {
        (0..KAPPA)
            .map(|_| (0..cols).map(|_| RingElement::random(Representation::IncompleteNTT)).collect())
            .collect()
    };
    Keys { a: random_matrix(LEN), b: random_matrix(M_R) }
}

fn zero() -> RingElement {
    RingElement::zero(Representation::IncompleteNTT)
}

fn dot(row: &[RingElement], v: &[RingElement]) -> RingElement {
    let (mut acc, mut temp) = (zero(), zero());
    for (x, y) in row.iter().zip(v) {
        temp *= (x, y);
        acc += &temp;
    }
    acc
}

/// `A w + B r`
fn commit_to(keys: &Keys, w: &[RingElement], r: &[RingElement]) -> Vec<RingElement> {
    (0..KAPPA).map(|i| &dot(&keys.a[i], w) + &dot(&keys.b[i], r)).collect()
}

fn as_matrix(data: Vec<RingElement>) -> VerticallyAlignedMatrix<RingElement> {
    VerticallyAlignedMatrix { height: HEIGHT, width: WIDTH, used_cols: WIDTH, data }
}

/// The linear maps the front end leaves: one per opening.
fn evaluations(w: &VerticallyAlignedMatrix<RingElement>, openings: &ChainInputs) -> Vec<RingElement> {
    openings
        .evaluation_points_inner
        .iter()
        .zip(&openings.evaluation_points_outer)
        .map(|(inner, outer)| claim(w, inner, outer))
        .collect()
}

/// Centred integer coefficients of a ring element.
fn centered(e: &RingElement) -> Poly {
    let mut c = e.clone();
    c.to_representation(Representation::Coefficients);
    c.v.iter().map(|&x| poly::center(x as i128, MOD_Q as i128)).collect()
}

fn gaussian(rng: &mut impl Rng, sigma: f64) -> Poly {
    (0..DEGREE)
        .map(|_| {
            let (u1, u2): (f64, f64) = (rng.random::<f64>().max(f64::MIN_POSITIVE), rng.random());
            let normal = (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos();
            (normal * sigma).round() as i128
        })
        .collect()
}

fn inner(a: &[Poly], b: &[Poly]) -> f64 {
    a.iter().zip(b).flat_map(|(x, y)| x.iter().zip(y)).map(|(x, y)| (x * y) as f64).sum()
}

/// LNP22's `Rej_1`: accept `z = y + v` with probability `exp((-2<z,v> + |v|^2) / (2 sigma^2)) / M`.
fn accept(rng: &mut impl Rng, z: &[Poly], v: &[Poly], sigma: f64) -> bool {
    let exponent = (-2.0 * inner(z, v) + inner(v, v)) / (2.0 * sigma * sigma);
    rng.random::<f64>() < exponent.exp() / repetition_rate()
}

pub struct Commitment {
    pub t: Vec<RingElement>,
}

pub struct Opening {
    /// Commitment randomness, kept by the prover.
    r: Vec<RingElement>,
}

/// Commit to the witness. The commitment is absorbed before the front end runs.
pub fn commit(keys: &Keys, witness: &VerticallyAlignedMatrix<RingElement>) -> (Commitment, Opening) {
    let mut rng = rand::rng();
    let r: Vec<RingElement> = (0..M_R)
        .map(|_| poly::to_ring(&(0..DEGREE).map(|_| rng.random_range(-1..=1)).collect()))
        .collect();
    (Commitment { t: commit_to(keys, &witness.data, &r) }, Opening { r })
}

pub struct OpeningProof {
    /// Masked witness, zero outside the groups.
    pub z_w: Vec<Poly>,
    pub z_r: Vec<Poly>,
    pub challenge: RingElement,
    /// Prover statistic, not part of the proof.
    pub attempts: usize,
}

fn challenge(
    transcript: &Transcript,
    first_message: &[RingElement],
    masked_evaluations: &[RingElement],
) -> RingElement {
    let mut t = transcript.clone();
    t.update_with_bytes(b"co26-direct-opening");
    t.update_with_ring_element_slice(first_message);
    t.update_with_ring_element_slice(masked_evaluations);
    let mut c = [zero()];
    t.sample_low_op_norm_ring_vec_into(&mut c);
    let [c] = c;
    c
}

/// Prove that the committed witness has the evaluations in `openings`.
/// `None` when the witness exceeds a group's public bound.
pub fn open(
    keys: &Keys,
    witness: &VerticallyAlignedMatrix<RingElement>,
    opening: &Opening,
    groups: &[Group],
    openings: &ChainInputs,
    transcript: &Transcript,
) -> Option<OpeningProof> {
    let mut rng = rand::rng();
    let w_int: Vec<Poly> = witness.data.iter().map(centered).collect();
    for g in groups {
        let block: Vec<Poly> = g.positions().map(|p| w_int[p].clone()).collect();
        if (poly::norm_sq(&block) as f64).sqrt() > g.bound {
            return None;
        }
    }
    let covered: Vec<bool> = {
        let mut c = vec![false; LEN];
        groups.iter().flat_map(|g| g.positions()).for_each(|p| c[p] = true);
        c
    };
    assert!(
        (0..LEN).all(|p| covered[p] || w_int[p].iter().all(|&x| x == 0)),
        "a non-zero witness entry is outside every group"
    );

    for attempt in 1.. {
        let mut y_w = vec![poly::zero(); LEN];
        for g in groups {
            for p in g.positions() {
                y_w[p] = gaussian(&mut rng, g.sigma());
            }
        }
        let y_r: Vec<Poly> = (0..M_R).map(|_| gaussian(&mut rng, randomness_sigma())).collect();

        let y_w_ring = as_matrix(poly::ring_vec(&y_w));
        let first_message = commit_to(keys, &y_w_ring.data, &poly::ring_vec(&y_r));
        let masked_evaluations = evaluations(&y_w_ring, openings);
        let c = challenge(transcript, &first_message, &masked_evaluations);

        // v = c s over the integers (no wrap-around: |c s| is far below q'/2)
        let shift = |s: &RingElement| centered(&(&c * s));
        let v_w: Vec<Poly> = witness.data.iter().map(shift).collect();
        let v_r: Vec<Poly> = opening.r.iter().map(shift).collect();
        let z_w: Vec<Poly> = y_w.iter().zip(&v_w).map(|(y, v)| poly::add(y, v)).collect();
        let z_r: Vec<Poly> = y_r.iter().zip(&v_r).map(|(y, v)| poly::add(y, v)).collect();

        let pick = |all: &[Poly], g: &Group| -> Vec<Poly> { g.positions().map(|p| all[p].clone()).collect() };
        let accepted = groups
            .iter()
            .all(|g| accept(&mut rng, &pick(&z_w, g), &pick(&v_w, g), g.sigma()))
            && accept(&mut rng, &z_r, &v_r, randomness_sigma());
        if accepted {
            return Some(OpeningProof { z_w, z_r, challenge: c, attempts: attempt });
        }
    }
    unreachable!()
}

/// Verify the opening proof against the commitment and the front end's claims.
pub fn verify(
    keys: &Keys,
    commitment: &Commitment,
    proof: &OpeningProof,
    groups: &[Group],
    openings: &ChainInputs,
    transcript: &Transcript,
) -> Result<(), String> {
    if proof.z_w.len() != LEN || proof.z_r.len() != M_R || commitment.t.len() != KAPPA {
        return Err("malformed opening proof".into());
    }
    let mut covered = vec![false; LEN];
    for g in groups {
        let block: Vec<Poly> = g.positions().map(|p| proof.z_w[p].clone()).collect();
        let limit = g.sigma() * (2.0 * g.nof_coefficients() as f64).sqrt();
        if (poly::norm_sq(&block) as f64).sqrt() > limit {
            return Err(format!("masked opening of {} is too long", g.name));
        }
        g.positions().for_each(|p| covered[p] = true);
    }
    if (0..LEN).any(|p| !covered[p] && proof.z_w[p].iter().any(|&x| x != 0)) {
        return Err("masked opening is non-zero outside the groups".into());
    }
    let limit = randomness_sigma() * (2.0 * (M_R * DEGREE) as f64).sqrt();
    if (poly::norm_sq(&proof.z_r) as f64).sqrt() > limit {
        return Err("masked randomness is too long".into());
    }

    let c = &proof.challenge;
    let z_w = as_matrix(poly::ring_vec(&proof.z_w));
    // A z_w + B z_r - c t
    let first_message: Vec<RingElement> = commit_to(keys, &z_w.data, &poly::ring_vec(&proof.z_r))
        .iter()
        .zip(&commitment.t)
        .map(|(lhs, t)| lhs - &(c * t))
        .collect();
    // <a_k, z_w> - c * claim_k
    let masked_evaluations: Vec<RingElement> = evaluations(&z_w, openings)
        .iter()
        .zip(&openings.claims)
        .map(|(lhs, claim)| lhs - &(c * claim))
        .collect();
    if &challenge(transcript, &first_message, &masked_evaluations) != c {
        return Err("opening proof does not verify".into());
    }
    Ok(())
}

/// Size of the back end, in bits.
pub struct Size {
    pub commitment: usize,
    /// Responses with a fixed number of bits per coefficient (tail cut at 12 sigma).
    pub response_fixed_width: usize,
    /// Responses at the entropy of a Gaussian, `log2(4.13 sigma)` per coefficient (as LNP22 counts).
    pub response_entropy: f64,
    pub challenge: usize,
}

pub fn size(commitment: &Commitment, groups: &[Group]) -> Size {
    let mut parts: Vec<(usize, f64)> = groups.iter().map(|g| (g.nof_coefficients(), g.sigma())).collect();
    parts.push((M_R * DEGREE, randomness_sigma()));
    Size {
        commitment: commitment.t.iter().map(|e| e.compact_size_in_bits()).sum(),
        response_fixed_width: parts
            .iter()
            .map(|&(n, sigma)| n * ((12.0 * sigma).log2().ceil() as usize + 1))
            .sum(),
        response_entropy: parts.iter().map(|&(n, sigma)| n as f64 * (4.13 * sigma).log2()).sum(),
        // 2 bits per coefficient (ternary)
        challenge: 2 * DEGREE,
    }
}
