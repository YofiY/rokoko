use super::params::*;
use super::poly;
use super::{pi1, pi2};
use crate::common::config::{DEGREE, MOD_Q};
use crate::common::init_common;
use crate::common::ring_arithmetic::{Representation, RingElement};

/// The statements only exist for the degree-256 ring.
fn ready() -> bool {
    if DEGREE != N {
        eprintln!("skipped: build with ROKOKO_RING=rings/n256.toml");
        return false;
    }
    init_common();
    true
}

fn inverse_mod_q_prime(x: u64) -> u64 {
    let (mut acc, mut base, mut e) = (1u128, x as u128, MOD_Q as u128 - 2);
    while e > 0 {
        if e & 1 == 1 {
            acc = acc * base % MOD_Q as u128;
        }
        base = base * base % MOD_Q as u128;
        e >>= 1;
    }
    acc as u64
}

// ---------------------------------------------------------------- pi_2

#[test]
fn pi2_honest_instance_satisfies_co26_relation() {
    if !ready() {
        return;
    }
    let (public, secret) = pi2::sample(1);
    pi2::check_original(&public, &secret).unwrap();
    let ext = pi2::extend(&public, &secret).expect("lifting term exists");
    assert!((poly::norm_sq(&ext.j) as f64) <= BJ * BJ, "j within CO26's bound");
}

#[test]
fn pi2_honest_proof_verifies() {
    if !ready() {
        return;
    }
    let (public, secret) = pi2::sample(2);
    let (proof, _) = pi2::prove(&public, &secret).unwrap();
    assert!(pi2::verify(&public, &proof).is_ok());
    println!("pi_2 front-end proof: {:.2} KB", proof.size_in_bits() as f64 / 8192.0);
}

#[test]
fn pi2_rejects_non_binary_tag_of_right_norm() {
    if !ready() {
        return;
    }
    let (mut public, mut secret) = pi2::sample(3);
    // coefficients (2, 1): squared norm 5 = w, but not binary
    secret.t = poly::zero();
    secret.t[0] = 2;
    secret.t[1] = 1;
    pi2::rebind(&mut public, &secret);
    assert!(pi2::check_original(&public, &secret).is_err());
    let (proof, _) = pi2::prove(&public, &secret).unwrap();
    assert_eq!(pi2::verify(&public, &proof).err().unwrap(), "t is not binary");
}

#[test]
fn pi2_rejects_long_v2() {
    if !ready() {
        return;
    }
    let (mut public, mut secret) = pi2::sample(4);
    secret.v20 = secret.v20.iter().map(|p| poly::scale(p, 3)).collect();
    pi2::rebind(&mut public, &secret);
    assert!(pi2::check_original(&public, &secret).is_err());
    let (proof, _) = pi2::prove(&public, &secret).unwrap();
    assert_eq!(pi2::verify(&public, &proof).err().unwrap(), "norm of v2 exceeds its bound");
}

#[test]
fn pi2_no_lifting_term_for_a_false_statement() {
    if !ready() {
        return;
    }
    let (mut public, secret) = pi2::sample(5);
    public.u_prime[0][0] += 1;
    assert!(pi2::check_original(&public, &secret).is_err());
    assert!(pi2::extend(&public, &secret).is_none());
}

/// The cheat from the lifting argument: make the lifted equation hold modulo
/// q' with a huge `j`. The sumcheck accepts; the norm bound on `j` must not.
#[test]
fn pi2_rejects_wraparound_lifting_term() {
    if !ready() {
        return;
    }
    let (public, secret) = pi2::sample(6);
    let ext = pi2::extend(&public, &secret).unwrap();
    let mut witness = pi2::build_witness(&secret, &ext);

    let mut false_public = public.clone();
    false_public.u_prime[0][0] += 1;
    assert!(pi2::check_original(&false_public, &secret).is_err());

    // -4q j' = -4q j + 4 modulo q', i.e. j' = j - q^{-1}
    let q_inverse = RingElement::constant(inverse_mod_q_prime(Q as u64), Representation::IncompleteNTT);
    let j0 = pi2::layout().j.start();
    witness.data[j0] = &witness.data[j0] - &q_inverse;

    let (proof, _) = pi2::prove_witness(&false_public, &witness);
    assert_eq!(
        pi2::verify(&false_public, &proof).err().unwrap(),
        "norm of j exceeds its bound"
    );
}

#[test]
#[should_panic]
fn pi2_rejects_wrong_helper() {
    if !ready() {
        panic!("skipped");
    }
    let (public, secret) = pi2::sample(7);
    let ext = pi2::extend(&public, &secret).unwrap();
    let mut witness = pi2::build_witness(&secret, &ext);
    let s0 = pi2::layout().s.start();
    witness.data[s0] = &witness.data[s0] + &RingElement::constant(1, Representation::IncompleteNTT);
    let (proof, _) = pi2::prove_witness(&public, &witness);
    let _ = pi2::verify(&public, &proof);
}

#[test]
#[should_panic]
fn pi2_rejects_proof_for_another_statement() {
    if !ready() {
        panic!("skipped");
    }
    let (public, secret) = pi2::sample(8);
    let (proof, _) = pi2::prove(&public, &secret).unwrap();
    let mut other = public.clone();
    other.u_prime[2][17] += 1;
    let _ = pi2::verify(&other, &proof);
}

// ---------------------------------------------------------------- pi_1

#[test]
fn pi1_honest_instance_satisfies_co26_relation() {
    if !ready() {
        return;
    }
    let (public, secret) = pi1::sample(1);
    pi1::check_original(&public, &secret).unwrap();
    let ext = pi1::extend(&public, &secret).expect("lifting terms exist");
    assert!((poly::norm_sq(&ext.j_c) as f64) <= BJC * BJC);
    let mut j_ct = ext.j_0.clone();
    j_ct.push(ext.j_1.clone());
    assert!((poly::norm_sq(&j_ct) as f64) <= BJCT * BJCT);
}

#[test]
fn pi1_honest_proof_verifies() {
    if !ready() {
        return;
    }
    let (public, secret) = pi1::sample(2);
    let (proof, _) = pi1::prove(&public, &secret).unwrap();
    assert!(pi1::verify(&public, &proof).is_ok());
    println!("pi_1 front-end proof: {:.2} KB", proof.size_in_bits() as f64 / 8192.0);
}

#[test]
fn pi1_rejects_non_binary_message() {
    if !ready() {
        return;
    }
    let (mut public, mut secret) = pi1::sample(3);
    secret.m[0] = 2;
    pi1::rebind(&mut public, &secret);
    assert!(pi1::check_original(&public, &secret).is_err());
    let (proof, _) = pi1::prove(&public, &secret).unwrap();
    assert_eq!(pi1::verify(&public, &proof).err().unwrap(), "m is not binary");
}

#[test]
fn pi1_rejects_long_encryption_randomness() {
    if !ready() {
        return;
    }
    let (mut public, mut secret) = pi1::sample(4);
    secret.r_e = secret.r_e.iter().map(|p| poly::scale(p, 2)).collect();
    pi1::rebind(&mut public, &secret);
    assert!(pi1::check_original(&public, &secret).is_err());
    let (proof, _) = pi1::prove(&public, &secret).unwrap();
    assert_eq!(pi1::verify(&public, &proof).err().unwrap(), "norm of r_e exceeds its bound");
}

#[test]
fn pi1_no_lifting_term_for_a_false_statement() {
    if !ready() {
        return;
    }
    let (mut public, secret) = pi1::sample(5);
    public.ct1[3] += 1;
    assert!(pi1::check_original(&public, &secret).is_err());
    assert!(pi1::extend(&public, &secret).is_none());
}

#[test]
#[should_panic]
fn pi1_rejects_proof_for_another_statement() {
    if !ready() {
        panic!("skipped");
    }
    let (public, secret) = pi1::sample(6);
    let (proof, _) = pi1::prove(&public, &secret).unwrap();
    let mut other = public.clone();
    other.c[1][0] += 1;
    let _ = pi1::verify(&other, &proof);
}

// ---------------------------------------------------------------- with the commitment chain

#[test]
fn pi2_with_chain_verifies() {
    if !ready() {
        return;
    }
    let keys = super::chain::setup();
    let (public, secret) = pi2::sample(11);
    let ext = pi2::extend(&public, &secret).unwrap();
    let witness = pi2::build_witness(&secret, &ext);
    let proof = super::chain::prove(&keys, &witness, |t| pi2::prove_witness_in(&public, &witness, t));
    super::chain::verify(&keys, &proof, |f, t| pi2::verify_in(&public, f, t)).unwrap();
    let kb = |bits: usize| bits as f64 / 8192.0;
    println!(
        "pi_2 with chain: commitment {:.2} KB + front end {:.2} KB + chain {:.2} KB",
        kb(proof.commitment_bits()),
        kb(proof.front.size_in_bits()),
        kb(proof.chain_bits())
    );
}

#[test]
fn pi1_with_chain_verifies() {
    if !ready() {
        return;
    }
    let keys = super::chain::setup();
    let (public, secret) = pi1::sample(11);
    let ext = pi1::extend(&public, &secret).unwrap();
    let witness = pi1::build_witness(&secret, &ext);
    let proof = super::chain::prove(&keys, &witness, |t| pi1::prove_witness_in(&public, &witness, t));
    super::chain::verify(&keys, &proof, |f, t| pi1::verify_in(&public, f, t)).unwrap();
    let kb = |bits: usize| bits as f64 / 8192.0;
    println!(
        "pi_1 with chain: commitment {:.2} KB + front end {:.2} KB + chain {:.2} KB",
        kb(proof.commitment_bits()),
        kb(proof.front.size_in_bits()),
        kb(proof.chain_bits())
    );
}

#[test]
#[should_panic]
fn pi2_with_chain_rejects_another_statement() {
    if !ready() {
        panic!("skipped");
    }
    let keys = super::chain::setup();
    let (public, secret) = pi2::sample(12);
    let ext = pi2::extend(&public, &secret).unwrap();
    let witness = pi2::build_witness(&secret, &ext);
    let proof = super::chain::prove(&keys, &witness, |t| pi2::prove_witness_in(&public, &witness, t));
    let mut other = public.clone();
    other.u_prime[0][0] += 1;
    let _ = super::chain::verify(&keys, &proof, |f, t| pi2::verify_in(&other, f, t));
}

/// The front end alone accepts any witness consistent with itself; only the
/// chain ties it to the commitment. Commit to one witness, prove with another.
#[test]
#[should_panic]
fn pi2_chain_rejects_front_end_on_uncommitted_witness() {
    if !ready() {
        panic!("skipped");
    }
    let keys = super::chain::setup();
    let (public, secret) = pi2::sample(13);
    let ext = pi2::extend(&public, &secret).unwrap();
    let witness = pi2::build_witness(&secret, &ext);
    let (_, other_secret) = pi2::sample(14);
    let mut committed_secret = secret.clone();
    committed_secret.v3 = other_secret.v3.clone();
    let committed = pi2::build_witness(&committed_secret, &ext);
    let proof = super::chain::prove(&keys, &committed, |t| pi2::prove_witness_in(&public, &witness, t));
    let _ = super::chain::verify(&keys, &proof, |f, t| pi2::verify_in(&public, f, t));
}
