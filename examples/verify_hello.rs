use rokoko::common::config::{DEGREE, MOD_Q};
use rokoko::common::init_common;
use rokoko::common::ring_arithmetic::{Representation, RingElement};
use rokoko::protocol::snark::{
    table, verify_claims, witness_in, Claim, Region, Transcript, WitnessShape,
};
use rokoko::protocol::wire::initial_from_bytes_for;

fn main() {
    init_common();

    let shape = WitnessShape::new(8, 2);
    let weights: Vec<u64> = (1..=16).collect();

    let total_bytes = std::fs::read("hello_total.bin")
        .expect("cannot read hello_total.bin - run proveHello first");
    assert_eq!(total_bytes.len(), DEGREE * 8, "hello_total.bin has the wrong size");

    let mut total = RingElement::zero(Representation::IncompleteNTT);
    for (slot, chunk) in total.v.iter_mut().zip(total_bytes.chunks_exact(8)) {
        let value = u64::from_le_bytes(chunk.try_into().unwrap());
        assert!(value < MOD_Q, "hello_total.bin holds a number that is not below q");
        *slot = value;
    }

    let proof_bytes = std::fs::read("hello_proof.bin")
        .expect("cannot read hello_proof.bin - run proveHello first");
    let proof = match initial_from_bytes_for(shape, &proof_bytes) {
        Ok(proof) => proof,
        Err(error) => {
            eprintln!("verifier: REJECTED - hello_proof.bin does not parse ({error:?})");
            std::process::exit(1);
        }
    };

    let secret_at = Region::new(0, 16, 16);

    let claims = vec![Claim::sums_to(
        table(weights).on(secret_at.vars()) * witness_in(secret_at),
        total,
    )];

    verify_claims(shape, &claims, &proof, &mut Transcript::new());
    println!("verifier: accepted - the weights dotted with the secret give the claimed total");
}
