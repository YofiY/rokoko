//! Relation 1 of the CO26 blind signature (the proof sent to the signer).
//!
//! Knowledge of `(r_{1,1}, r_{1,2}, r_e, m)` with
//!
//! ```text
//! r11 + A r12 + d m = c                  mod q
//! A_e^T r_e = ct_0                       mod p
//! b_e^T r_e + round(p/2) m = ct_1        mod p
//! |r11| <= 2 b11 sqrt(nd), |r12| <= 2 b12 sqrt(nd), |r_e| <= B_{r,e}, m binary
//! ```
//!
//! rewritten as 14 sumcheck claims over one 32-entry witness. There is no
//! product of two secrets here; lifting is applied once per modulus.

use rand::{rngs::StdRng, Rng, SeedableRng};

use super::params::*;
use super::poly::{self, Poly};
use crate::common::config::DEGREE;
use crate::common::matrix::VerticallyAlignedMatrix;
use crate::common::ring_arithmetic::RingElement;
use crate::protocol::config::SizeableProof;
use crate::protocol::snark::{
    prove_claims, table, verify_claims, witness, witness_in, ChainInputs, Claim, ClaimExpr,
    ClaimsProof, Region, Transcript, WitnessBuilder, WitnessShape,
};

/// Public part of the statement. All coefficients are centred representatives.
#[derive(Clone)]
pub struct Public {
    /// `d x d`, modulo `q`.
    pub a: Vec<Vec<Poly>>,
    pub d: Vec<Poly>,
    pub c: Vec<Poly>,
    /// `m_e x d_e`, modulo `p`.
    pub a_e: Vec<Vec<Poly>>,
    pub b_e: Vec<Poly>,
    pub ct0: Vec<Poly>,
    pub ct1: Poly,
}

#[derive(Clone)]
pub struct Secret {
    pub r11: Vec<Poly>,
    pub r12: Vec<Poly>,
    pub r_e: Vec<Poly>,
    pub m: Poly,
}

/// The three lifting terms.
#[derive(Clone)]
pub struct Extension {
    pub j_c: Vec<Poly>,
    pub j_0: Vec<Poly>,
    pub j_1: Poly,
}

fn uniform(rng: &mut StdRng, modulus: i128) -> Poly {
    (0..DEGREE)
        .map(|_| poly::center(rng.random_range(0..modulus), modulus))
        .collect()
}

/// `r = r_L + b r_H`: `r_L` uniform in `[-b, b-1]`, `r_H` with coefficients +-1.
fn commitment_randomness(rng: &mut StdRng, base: i128) -> Vec<Poly> {
    (0..D)
        .map(|_| {
            (0..DEGREE)
                .map(|_| {
                    let low = rng.random_range(-base..base);
                    let high = if rng.random::<bool>() { 1 } else { -1 };
                    low + base * high
                })
                .collect()
        })
        .collect()
}

fn commitment_row(public: &Public, secret: &Secret, i: usize) -> Poly {
    let mut acc = secret.r11[i].clone();
    acc = poly::add(&acc, &poly::dot(&public.a[i], &secret.r12));
    poly::add(&acc, &poly::mul(&public.d[i], &secret.m))
}

fn ct0_row(public: &Public, secret: &Secret, i: usize) -> Poly {
    let column: Vec<Poly> = (0..M_E).map(|k| public.a_e[k][i].clone()).collect();
    poly::dot(&column, &secret.r_e)
}

fn ct1_value(public: &Public, secret: &Secret) -> Poly {
    poly::add(&poly::dot(&public.b_e, &secret.r_e), &poly::scale(&secret.m, HALF_P))
}

pub fn sample(seed: u64) -> (Public, Secret) {
    assert_eq!(DEGREE, N, "the CO26 statements need the degree-256 ring");
    let mut rng = StdRng::seed_from_u64(seed);

    let secret = Secret {
        r11: commitment_randomness(&mut rng, B11),
        r12: commitment_randomness(&mut rng, B12),
        // centred binomial with eta = 1
        r_e: (0..M_E)
            .map(|_| {
                (0..DEGREE)
                    .map(|_| rng.random_range(0..=1) - rng.random_range(0..=1))
                    .collect()
            })
            .collect(),
        m: (0..DEGREE).map(|_| rng.random_range(0..=1)).collect(),
    };

    let mut public = Public {
        a: (0..D).map(|_| (0..D).map(|_| uniform(&mut rng, Q)).collect()).collect(),
        d: (0..D).map(|_| uniform(&mut rng, Q)).collect(),
        c: vec![],
        a_e: (0..M_E).map(|_| (0..D_E).map(|_| uniform(&mut rng, P)).collect()).collect(),
        b_e: (0..M_E).map(|_| uniform(&mut rng, P)).collect(),
        ct0: vec![],
        ct1: poly::zero(),
    };
    rebind(&mut public, &secret);
    (public, secret)
}

/// Recompute `c`, `ct_0`, `ct_1` so that the equations hold for `secret`.
pub fn rebind(public: &mut Public, secret: &Secret) {
    public.c = (0..D)
        .map(|i| poly::center_mod(&commitment_row(public, secret, i), Q))
        .collect();
    public.ct0 = (0..D_E)
        .map(|i| poly::center_mod(&ct0_row(public, secret, i), P))
        .collect();
    public.ct1 = poly::center_mod(&ct1_value(public, secret), P);
}

/// The lifting terms; `None` when an equation does not hold modulo `q` or `p`.
pub fn extend(public: &Public, secret: &Secret) -> Option<Extension> {
    let mut j_c = Vec::with_capacity(D);
    for i in 0..D {
        let diff = poly::sub(&commitment_row(public, secret, i), &public.c[i]);
        j_c.push(poly::div_exact(&diff, Q)?);
    }
    let mut j_0 = Vec::with_capacity(D_E);
    for i in 0..D_E {
        let diff = poly::sub(&ct0_row(public, secret, i), &public.ct0[i]);
        j_0.push(poly::div_exact(&diff, P)?);
    }
    let j_1 = poly::div_exact(&poly::sub(&ct1_value(public, secret), &public.ct1), P)?;
    Some(Extension { j_c, j_0, j_1 })
}

fn within(v: &[Poly], bound: f64) -> bool {
    (poly::norm_sq(v) as f64) <= bound * bound
}

fn randomness_bounds() -> (f64, f64) {
    let root = ((N * D) as f64).sqrt();
    (2.0 * B11 as f64 * root, 2.0 * B12 as f64 * root)
}

/// CO26's relation, checked directly modulo `q` and `p` with integer arithmetic.
pub fn check_original(public: &Public, secret: &Secret) -> Result<(), String> {
    let zero_mod = |p: &Poly, m: i128| p.iter().all(|c| c.rem_euclid(m) == 0);
    for i in 0..D {
        if !zero_mod(&poly::sub(&commitment_row(public, secret, i), &public.c[i]), Q) {
            return Err(format!("commitment row {i} fails modulo q"));
        }
    }
    for i in 0..D_E {
        if !zero_mod(&poly::sub(&ct0_row(public, secret, i), &public.ct0[i]), P) {
            return Err(format!("ct_0 row {i} fails modulo p"));
        }
    }
    if !zero_mod(&poly::sub(&ct1_value(public, secret), &public.ct1), P) {
        return Err("ct_1 fails modulo p".into());
    }
    let (b_r11, b_r12) = randomness_bounds();
    for (name, v, bound) in [
        ("r11", &secret.r11[..], b_r11),
        ("r12", &secret.r12[..], b_r12),
        ("r_e", &secret.r_e[..], BRE),
    ] {
        if !within(v, bound) {
            return Err(format!("norm of {name} exceeds its bound"));
        }
    }
    if secret.m.iter().any(|&c| c != 0 && c != 1) {
        return Err("m is not binary".into());
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub struct Layout {
    /// The 7 entries of `r_e` and one zero.
    pub r_e: Region,
    pub r11: Region,
    pub r12: Region,
    pub j_c: Region,
    /// `j_0` (3 entries) then `j_1`.
    pub j_ct: Region,
    pub m: Region,
}

pub fn layout() -> Layout {
    Layout {
        r_e: Region::new(0, 8, LEN),
        r11: Region::new(8, 4, LEN),
        r12: Region::new(12, 4, LEN),
        j_c: Region::new(16, 4, LEN),
        j_ct: Region::new(20, 4, LEN),
        m: Region::new(24, 1, LEN),
    }
}

pub fn build_witness(secret: &Secret, ext: &Extension) -> VerticallyAlignedMatrix<RingElement> {
    let l = layout();
    let mut b = WitnessBuilder::new(HEIGHT, WIDTH);
    let mut r_e = secret.r_e.clone();
    r_e.push(poly::zero());
    let mut j_ct = ext.j_0.clone();
    j_ct.push(ext.j_1.clone());
    let placed = [
        (b.push(&poly::ring_vec(&r_e)), l.r_e),
        (b.push(&poly::ring_vec(&secret.r11)), l.r11),
        (b.push(&poly::ring_vec(&secret.r12)), l.r12),
        (b.push(&poly::ring_vec(&ext.j_c)), l.j_c),
        (b.push(&poly::ring_vec(&j_ct)), l.j_ct),
        (b.push(&[poly::to_ring(&secret.m)]), l.m),
    ];
    for (got, want) in placed {
        assert_eq!(got, want, "witness builder and layout() disagree");
    }
    b.finish()
}

/// Shipped accumulators. NOT hiding (see the module note).
#[derive(Clone)]
pub struct Shipped {
    /// `sum w_k conj(w_k)` over r11, r12, r_e, j_c, (j_0, j_1).
    pub norms: [RingElement; 5],
    /// `m conj(m) - conj(1) m`.
    pub message_binary: RingElement,
}

impl Shipped {
    pub fn elements(&self) -> impl Iterator<Item = &RingElement> {
        self.norms.iter().chain([&self.message_binary])
    }
}

fn energy(r: Region) -> ClaimExpr {
    witness_in(r) * witness_in(r).conjugate()
}

fn sparse_table(entries: &[(usize, Poly)]) -> Vec<RingElement> {
    let mut t = vec![poly::zero(); LEN];
    for (pos, value) in entries {
        t[*pos] = poly::add(&t[*pos], value);
    }
    poly::ring_vec(&t)
}

fn message_binary_expr(l: &Layout) -> ClaimExpr {
    let ones = sparse_table(&[(l.m.start(), poly::ones_conjugate())]);
    energy(l.m) - table(ones) * witness()
}

fn norm_regions(l: &Layout) -> [Region; 5] {
    [l.r11, l.r12, l.r_e, l.j_c, l.j_ct]
}

pub fn ship(witness_matrix: &VerticallyAlignedMatrix<RingElement>) -> Shipped {
    let l = layout();
    Shipped {
        norms: norm_regions(&l).map(|r| energy(r).sum(witness_matrix)),
        message_binary: message_binary_expr(&l).sum(witness_matrix),
    }
}

pub fn check_shipped(shipped: &Shipped) -> Result<(), String> {
    let (b_r11, b_r12) = randomness_bounds();
    let bounds = [("r11", b_r11), ("r12", b_r12), ("r_e", BRE), ("j_c", BJC), ("j_ct", BJCT)];
    for (nu, (name, bound)) in shipped.norms.iter().zip(bounds) {
        if poly::constant_coefficient(nu) as f64 > bound * bound {
            return Err(format!("norm of {name} exceeds its bound"));
        }
    }
    if poly::constant_coefficient(&shipped.message_binary) != 0 {
        return Err("m is not binary".into());
    }
    Ok(())
}

/// The 14 claims.
pub fn claims(public: &Public, shipped: &Shipped) -> Vec<Claim> {
    let l = layout();
    let c = poly::constant;
    let mut out = Vec::with_capacity(14);

    // C_i: r11_i + sum_k A_ik r12_k + d_i m - q j_c_i = c_i.
    for i in 0..D {
        let mut entries = vec![
            (l.r11.start() + i, c(1)),
            (l.m.start(), public.d[i].clone()),
            (l.j_c.start() + i, c(-Q)),
        ];
        for k in 0..D {
            entries.push((l.r12.start() + k, public.a[i][k].clone()));
        }
        out.push(Claim::sums_to(
            table(sparse_table(&entries)) * witness(),
            poly::to_ring(&public.c[i]),
        ));
    }

    // K_i: sum_k (A_e)_ki r_e_k - p j_0_i = ct_0_i.
    for i in 0..D_E {
        let mut entries = vec![(l.j_ct.start() + i, c(-P))];
        for k in 0..M_E {
            entries.push((l.r_e.start() + k, public.a_e[k][i].clone()));
        }
        out.push(Claim::sums_to(
            table(sparse_table(&entries)) * witness(),
            poly::to_ring(&public.ct0[i]),
        ));
    }

    // K': sum_k b_e_k r_e_k + round(p/2) m - p j_1 = ct_1.
    let mut entries = vec![(l.m.start(), c(HALF_P)), (l.j_ct.start() + D_E, c(-P))];
    for k in 0..M_E {
        entries.push((l.r_e.start() + k, public.b_e[k].clone()));
    }
    out.push(Claim::sums_to(
        table(sparse_table(&entries)) * witness(),
        poly::to_ring(&public.ct1),
    ));

    // N_1..N_5 and M.
    for (region, nu) in norm_regions(&l).into_iter().zip(&shipped.norms) {
        out.push(Claim::sums_to(energy(region), nu.clone()));
    }
    out.push(Claim::sums_to(message_binary_expr(&l), shipped.message_binary.clone()));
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
            .chain([&self.shipped.message_binary])
            .map(|e| e.compact_size_in_bits())
            .sum();
        shipped + self.sumcheck.size_in_bits()
    }
}

fn transcript() -> Transcript {
    let mut t = Transcript::new();
    t.update_with_bytes(b"co26-pi1");
    t
}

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
    let (b_r11, b_r12) = randomness_bounds();
    let small = (BRE * BRE + N as f64).sqrt();
    vec![
        Group { name: "r_e, m", regions: vec![l.r_e, l.m], bound: small },
        Group { name: "r11, r12", regions: vec![l.r11, l.r12], bound: (b_r11 * b_r11 + b_r12 * b_r12).sqrt() },
        Group { name: "j_ct", regions: vec![l.j_ct], bound: BJCT },
        Group { name: "j_c", regions: vec![l.j_c], bound: BJC },
    ]
}
