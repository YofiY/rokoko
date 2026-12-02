//! The prover half of the hello example.
//!
//! It knows a secret vector, proves that the public weights 1..=16 dotted with
//! that secret give a certain total, and writes two files for the verifier:
//!
//!   hello_total.bin  - the claimed total (the public statement)
//!   hello_proof.bin  - the proof that the claim is true
//!
//! Run from the rokoko directory:
//!   cargo +nightly run --release --example proveHello

use rokoko::common::init_common;
use rokoko::common::ring_arithmetic::Representation;
use rokoko::common::sampling::sample_random_short_vector;
use rokoko::protocol::snark::{prove_claims, table, witness_in, Claim, Transcript, WitnessBuilder};
use rokoko::protocol::wire::initial_to_bytes;

fn main() {
    init_common();

    let secret = sample_random_short_vector(16, 1 << 7, Representation::IncompleteNTT);
    let mut layout = WitnessBuilder::new(8, 2);
    let secret_at = layout.push(&secret);
    let witness = layout.finish();

    let weights: Vec<u64> = (1..=16).collect();
    let dot = || table(weights.clone()).on(secret_at.vars()) * witness_in(secret_at);

    // The prover computes the true total directly from the witness.
    let total = dot().sum(&witness);
    let claims = vec![Claim::sums_to(dot(), total.clone())];

    let (proof, _openings) = prove_claims(&witness, &claims, &mut Transcript::new());

    assert_eq!(total.representation, Representation::IncompleteNTT);
    let total_bytes: Vec<u8> = total.v.iter().flat_map(|c| c.to_le_bytes()).collect();
    std::fs::write("hello_total.bin", &total_bytes).expect("cannot write hello_total.bin");

    let proof_bytes = initial_to_bytes(&proof);
    std::fs::write("hello_proof.bin", &proof_bytes).expect("cannot write hello_proof.bin");

    println!("prover: proved the weighted sum");
    println!("prover: wrote hello_total.bin ({} bytes)", total_bytes.len());
    println!("prover: wrote hello_proof.bin ({} bytes)", proof_bytes.len());
}
