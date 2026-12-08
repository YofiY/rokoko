//! Relation 2 of the CO26 blind signature (the proof inside the blind signature).
//!
//! Knowledge of `(t, w_{1,1,H}, w_{1,2,H}, v_2, v_3)` with
//!
//! ```text
//! b11 w11H + b12 A w12H + (q_L t G_H - B) v_2 + a_3 v_3 = u'   mod q
//! |w11H| <= B'11, |w12H| <= B'12, |v_2| <= B_2, |v_3| <= B_3, t binary of weight w
//! ```
//!
//! rewritten as 19 sumcheck claims over one 32-entry witness:
//!
//! - lifting: an extra witness `j` turns the equation mod `q` into one over the integers;
//! - squares: `4 t g_i = s_i^2 - d_i^2` with `g = G_H v_2`, `s = t + g`, `d = t - g`;
//! - norms and binariness: constant coefficients of shipped accumulators.

use rand::{rngs::StdRng, Rng, SeedableRng};

use super::params::*;
use super::poly::{self, Poly};
use crate::common::config::DEGREE;
use crate::common::matrix::VerticallyAlignedMatrix;
use crate::common::ring_arithmetic::RingElement;
use crate::protocol::config::SizeableProof;
use crate::protocol::snark::{
    prove_claims, table, verify_claims, witness, witness_in, ChainInputs, Claim, ClaimsProof,
    Region, Transcript, WitnessBuilder, WitnessShape,
};

/// Public part of the statement. All coefficients are centred representatives.
#[derive(Clone)]
pub struct Public {
    /// `b12 * A mod q`, a `d x d` matrix.
    pub a_hat: Vec<Vec<Poly>>,
    /// `B = [B_0 | B_1]`, each `d x d`.
    pub b0: Vec<Vec<Poly>>,
    pub b1: Vec<Vec<Poly>>,
    pub a3: Vec<Poly>,
    /// `u' = u + d m - w11L - A w12L mod q`.
    pub u_prime: Vec<Poly>,
}

/// The witness of CO26's relation.
#[derive(Clone)]
pub struct Secret {
    pub t: Poly,
    pub w11h: Vec<Poly>,
    pub w12h: Vec<Poly>,
    /// `v_2 = (v_{2,0}, v_{2,1})`, so that `G_H v_2 = v_{2,0} + b_H v_{2,1}`.
    pub v20: Vec<Poly>,
    pub v21: Vec<Poly>,
    pub v3: Poly,
}

/// The extra witness parts introduced by the rewrites.
#[derive(Clone)]
pub struct Extension {
    pub j: Vec<Poly>,
    pub s: Vec<Poly>,
    pub d: Vec<Poly>,
}

fn short_vec(rng: &mut StdRng, len: usize, bound: i128) -> Vec<Poly> {
    (0..len)
        .map(|_| (0..DEGREE).map(|_| rng.random_range(-bound..=bound)).collect())
        .collect()
}

fn uniform_matrix(rng: &mut StdRng, rows: usize, cols: usize, modulus: i128) -> Vec<Vec<Poly>> {
    (0..rows)
        .map(|_| {
            (0..cols)
                .map(|_| {
                    (0..DEGREE)
                        .map(|_| poly::center(rng.random_range(0..modulus), modulus))
                        .collect()
                })
                .collect()
        })
        .collect()
}

fn g_h(secret: &Secret) -> Vec<Poly> {
    (0..D)
        .map(|i| poly::add(&secret.v20[i], &poly::scale(&secret.v21[i], B_H)))
        .collect()
}

/// Row `i` of `b11 w11H + A^ w12H + q_L t g - B v_2 + a_3 v_3`, over the integers.
fn lhs_row(public: &Public, secret: &Secret, i: usize) -> Poly {
    let g = g_h(secret);
    let mut acc = poly::scale(&secret.w11h[i], B11);
    acc = poly::add(&acc, &poly::dot(&public.a_hat[i], &secret.w12h));
    acc = poly::add(&acc, &poly::scale(&poly::mul(&secret.t, &g[i]), Q_L));
    acc = poly::sub(&acc, &poly::dot(&public.b0[i], &secret.v20));
    acc = poly::sub(&acc, &poly::dot(&public.b1[i], &secret.v21));
    poly::add(&acc, &poly::mul(&public.a3[i], &secret.v3))
}

/// A random instance: random public matrices, a random short witness within
/// CO26's bounds, and `u'` computed so that the relation holds.
pub fn sample(seed: u64) -> (Public, Secret) {
    assert_eq!(DEGREE, N, "the CO26 statements need the degree-256 ring");
    let mut rng = StdRng::seed_from_u64(seed);

    let mut t = poly::zero();
    let mut placed = 0;
    while placed < W {
        let k = rng.random_range(0..DEGREE);
        if t[k] == 0 {
            t[k] = 1;
            placed += 1;
        }
    }
    let secret = Secret {
        t,
        w11h: short_vec(&mut rng, D, 80),
        w12h: short_vec(&mut rng, D, 80),
        v20: short_vec(&mut rng, D, 55),
        v21: short_vec(&mut rng, D, 55),
        v3: short_vec(&mut rng, 1, 75).remove(0),
    };

    let mut public = Public {
        a_hat: uniform_matrix(&mut rng, D, D, Q),
        b0: uniform_matrix(&mut rng, D, D, Q),
        b1: uniform_matrix(&mut rng, D, D, Q),
        a3: uniform_matrix(&mut rng, 1, D, Q).remove(0),
        u_prime: vec![],
    };
    rebind(&mut public, &secret);
    (public, secret)
}

/// Recompute `u'` so that the equation holds for `secret` (used to build instances).
pub fn rebind(public: &mut Public, secret: &Secret) {
    public.u_prime = (0..D)
        .map(|i| poly::center_mod(&lhs_row(public, secret, i), Q))
        .collect();
}

/// The lifting term `j` and the helpers `s`, `d`. `None` when the relation does
/// not hold modulo `q` (then no integer `j` exists).
pub fn extend(public: &Public, secret: &Secret) -> Option<Extension> {
    let g = g_h(secret);
    let mut j = Vec::with_capacity(D);
    for i in 0..D {
        let diff = poly::sub(&lhs_row(public, secret, i), &public.u_prime[i]);
        j.push(poly::div_exact(&diff, Q)?);
    }
    Some(Extension {
        j,
        s: g.iter().map(|gi| poly::add(&secret.t, gi)).collect(),
        d: g.iter().map(|gi| poly::sub(&secret.t, gi)).collect(),
    })
}

fn within(v: &[Poly], bound: f64) -> bool {
    (poly::norm_sq(v) as f64) <= bound * bound
}

/// CO26's relation, checked directly modulo `q` with integer arithmetic.
pub fn check_original(public: &Public, secret: &Secret) -> Result<(), String> {
    for i in 0..D {
        let diff = poly::sub(&lhs_row(public, secret, i), &public.u_prime[i]);
        if diff.iter().any(|c| c.rem_euclid(Q) != 0) {
            return Err(format!("equation row {i} fails modulo q"));
        }
    }
    let v2: Vec<Poly> = secret.v20.iter().chain(&secret.v21).cloned().collect();
    for (name, v, bound) in [
        ("w11H", &secret.w11h[..], BP11),
        ("w12H", &secret.w12h[..], BP12),
        ("v2", &v2[..], B2),
        ("v3", std::slice::from_ref(&secret.v3), B3),
    ] {
        if !within(v, bound) {
            return Err(format!("norm of {name} exceeds its bound"));
        }
    }
    if secret.t.iter().any(|&c| c != 0 && c != 1) {
        return Err("t is not binary".into());
    }
    if secret.t.iter().sum::<i128>() != W {
        return Err("t does not have weight w".into());
    }
    Ok(())
}

/// Where each witness part sits in the 32-entry vector.
#[derive(Clone, Copy)]
pub struct Layout {
    /// `v_{2,0}` then `v_{2,1}`.
    pub v2: Region,
    pub w11h: Region,
    pub w12h: Region,
    pub j: Region,
    pub s: Region,
    pub d: Region,
    pub t: Region,
    pub v3: Region,
}

pub fn layout() -> Layout {
    Layout {
        v2: Region::new(0, 8, LEN),
        w11h: Region::new(8, 4, LEN),
        w12h: Region::new(12, 4, LEN),
        j: Region::new(16, 4, LEN),
        s: Region::new(20, 4, LEN),
        d: Region::new(24, 4, LEN),
        t: Region::new(28, 1, LEN),
        v3: Region::new(29, 1, LEN),
    }
}

pub fn build_witness(secret: &Secret, ext: &Extension) -> VerticallyAlignedMatrix<RingElement> {
    let l = layout();
    let mut b = WitnessBuilder::new(HEIGHT, WIDTH);
    let v2: Vec<Poly> = secret.v20.iter().chain(&secret.v21).cloned().collect();
    let placed = [
        (b.push(&poly::ring_vec(&v2)), l.v2),
        (b.push(&poly::ring_vec(&secret.w11h)), l.w11h),
        (b.push(&poly::ring_vec(&secret.w12h)), l.w12h),
        (b.push(&poly::ring_vec(&ext.j)), l.j),
        (b.push(&poly::ring_vec(&ext.s)), l.s),
        (b.push(&poly::ring_vec(&ext.d)), l.d),
        (b.push(&[poly::to_ring(&secret.t)]), l.t),
        (b.push(&[poly::to_ring(&secret.v3)]), l.v3),
    ];
    for (got, want) in placed {
        assert_eq!(got, want, "witness builder and layout() disagree");
    }
    b.finish()
}

/// What the prover reveals besides the sumcheck: one accumulator per norm
/// claim and two for the tag. NOT hiding (see the module note).
#[derive(Clone)]
pub struct Shipped {
    /// `sum w_k conj(w_k)` over w11H, w12H, v_2, v_3, j.
    pub norms: [RingElement; 5],
    /// `t conj(t)`.
    pub tag_weight: RingElement,
    /// `t conj(t) - conj(1) t`.
    pub tag_binary: RingElement,
}

impl Shipped {
    pub fn elements(&self) -> impl Iterator<Item = &RingElement> {
        self.norms.iter().chain([&self.tag_weight, &self.tag_binary])
    }
}

fn energy(r: Region) -> crate::protocol::snark::ClaimExpr {
    witness_in(r) * witness_in(r).conjugate()
}

/// A weight table over the whole witness from `(position, value)` pairs.
fn sparse_table(entries: &[(usize, Poly)]) -> Vec<RingElement> {
    let mut t = vec![poly::zero(); LEN];
    for (pos, value) in entries {
        t[*pos] = poly::add(&t[*pos], value);
    }
    poly::ring_vec(&t)
}

fn tag_binary_expr(l: &Layout) -> crate::protocol::snark::ClaimExpr {
    let ones = sparse_table(&[(l.t.start(), poly::ones_conjugate())]);
    energy(l.t) - table(ones) * witness()
}

pub fn ship(witness_matrix: &VerticallyAlignedMatrix<RingElement>) -> Shipped {
    let l = layout();
    Shipped {
        norms: [l.w11h, l.w12h, l.v2, l.v3, l.j].map(|r| energy(r).sum(witness_matrix)),
        tag_weight: energy(l.t).sum(witness_matrix),
        tag_binary: tag_binary_expr(&l).sum(witness_matrix),
    }
}

/// The verifier's checks on the shipped accumulators (constant coefficients).
pub fn check_shipped(shipped: &Shipped) -> Result<(), String> {
    let bounds = [("w11H", BP11), ("w12H", BP12), ("v2", B2), ("v3", B3), ("j", BJ)];
    for (nu, (name, bound)) in shipped.norms.iter().zip(bounds) {
        if poly::constant_coefficient(nu) as f64 > bound * bound {
            return Err(format!("norm of {name} exceeds its bound"));
        }
    }
    if poly::constant_coefficient(&shipped.tag_weight) as i128 != W {
        return Err("t does not have squared norm w".into());
    }
    if poly::constant_coefficient(&shipped.tag_binary) != 0 {
        return Err("t is not binary".into());
    }
    Ok(())
}

/// The 19 claims. Built identically by prover and verifier from public data
/// and the shipped accumulators.
pub fn claims(public: &Public, shipped: &Shipped) -> Vec<Claim> {
    let l = layout();
    let c = poly::constant;
    let mut out = Vec::with_capacity(19);

    // E_i: 4 * (row i of the lifted equation), with 4 q_L t g_i = q_L (s_i^2 - d_i^2).
    for i in 0..D {
        let mut linear = vec![
            (l.w11h.start() + i, c(4 * B11)),
            (l.v3.start(), poly::scale(&public.a3[i], 4)),
            (l.j.start() + i, c(-4 * Q)),
        ];
        for k in 0..D {
            linear.push((l.w12h.start() + k, poly::scale(&public.a_hat[i][k], 4)));
            linear.push((l.v2.start() + k, poly::scale(&public.b0[i][k], -4)));
            linear.push((l.v2.start() + D + k, poly::scale(&public.b1[i][k], -4)));
        }
        let squares = [(l.s.start() + i, c(Q_L)), (l.d.start() + i, c(-Q_L))];
        out.push(Claim::sums_to(
            table(sparse_table(&linear)) * witness()
                + table(sparse_table(&squares)) * witness() * witness(),
            poly::to_ring(&poly::scale(&public.u_prime[i], 4)),
        ));
    }

    // S_i, D_i: s_i = t + g_i and d_i = t - g_i, with g_i = v20_i + b_H v21_i.
    for i in 0..D {
        for (helper, sign) in [(l.s, 1), (l.d, -1)] {
            let entries = [
                (helper.start() + i, c(1)),
                (l.t.start(), c(-1)),
                (l.v2.start() + i, c(-sign)),
                (l.v2.start() + D + i, c(-sign * B_H)),
            ];
            out.push(Claim::sums_to_zero(table(sparse_table(&entries)) * witness()));
        }
    }

    // N_1..N_5: one shipped accumulator per block.
    for (region, nu) in [l.w11h, l.w12h, l.v2, l.v3, l.j].into_iter().zip(&shipped.norms) {
        out.push(Claim::sums_to(energy(region), nu.clone()));
    }

    // T_1, T_2: weight and binariness of the tag.
    out.push(Claim::sums_to(energy(l.t), shipped.tag_weight.clone()));
    out.push(Claim::sums_to(tag_binary_expr(&l), shipped.tag_binary.clone()));
    out
}

pub struct Proof {
    pub shipped: Shipped,
    pub sumcheck: ClaimsProof,
}

impl Proof {
    /// Front-end part only; the commitment chain is not included.
    pub fn size_in_bits(&self) -> usize {
        let shipped: usize = self
            .shipped
            .norms
            .iter()
            .chain([&self.shipped.tag_weight, &self.shipped.tag_binary])
            .map(|e| e.compact_size_in_bits())
            .sum();
        shipped + self.sumcheck.size_in_bits()
    }
}

fn transcript() -> Transcript {
    let mut t = Transcript::new();
    t.update_with_bytes(b"co26-pi2");
    t
}

/// Front-end proof for a prepared witness. Returns the openings the chain must prove.
pub fn prove_witness(
    public: &Public,
    witness_matrix: &VerticallyAlignedMatrix<RingElement>,
) -> (Proof, ChainInputs) {
    prove_witness_in(public, witness_matrix, &mut transcript())
}

/// As `prove_witness`, on a transcript that already holds the commitment.
pub fn prove_witness_in(
    public: &Public,
    witness_matrix: &VerticallyAlignedMatrix<RingElement>,
    transcript: &mut Transcript,
) -> (Proof, ChainInputs) {
    let shipped = ship(witness_matrix);
    for e in shipped.elements() {
        transcript.update_with_ring_element(e);
    }
    let claims = claims(public, &shipped);
    let (sumcheck, openings) = prove_claims(witness_matrix, &claims, transcript);
    (Proof { shipped, sumcheck }, openings)
}

pub fn prove(public: &Public, secret: &Secret) -> Option<(Proof, ChainInputs)> {
    let ext = extend(public, secret)?;
    Some(prove_witness(public, &build_witness(secret, &ext)))
}

/// Panics if the sumcheck does not verify; `Err` if a shipped value is out of range.
pub fn verify(public: &Public, proof: &Proof) -> Result<ChainInputs, String> {
    verify_in(public, proof, &mut transcript())
}

pub fn verify_in(
    public: &Public,
    proof: &Proof,
    transcript: &mut Transcript,
) -> Result<ChainInputs, String> {
    check_shipped(&proof.shipped)?;
    for e in proof.shipped.elements() {
        transcript.update_with_ring_element(e);
    }
    let claims = claims(public, &proof.shipped);
    Ok(verify_claims(
        WitnessShape::new(HEIGHT, WIDTH),
        &claims,
        &proof.sumcheck,
        transcript,
    ))
}

/// Masking groups for the direct opening, with public norm bounds.
pub fn groups() -> Vec<super::direct::Group> {
    use super::direct::Group;
    let l = layout();
    let small = (BP11 * BP11 + BP12 * BP12 + B2 * B2 + B3 * B3 + W as f64).sqrt();
    // |g| <= |v20| + b_H |v21| <= (1 + b_H) B_2; s_i, d_i = t +- g_i
    let helpers = (2.0f64).sqrt() * ((1.0 + B_H as f64) * B2 + ((D as i128 * W) as f64).sqrt());
    vec![
        Group { name: "w11H, w12H, v2, v3, t", regions: vec![l.v2, l.w11h, l.w12h, l.t, l.v3], bound: small },
        Group { name: "s, d", regions: vec![l.s, l.d], bound: helpers },
        Group { name: "j", regions: vec![l.j], bound: BJ },
    ]
}
