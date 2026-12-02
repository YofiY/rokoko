use rokoko::common::init_common;
use rokoko::common::ring_arithmetic::Representation;
use rokoko::common::sampling::sample_random_short_vector;
use rokoko::protocol::snark::{
    prove_claims, table, verify_claims, witness_in, Claim, Transcript, WitnessBuilder,
};

fn main() {
    init_common();

    // The secret: 16 small ring elements, committed as an 8 x 2 witness.
    let secret = sample_random_short_vector(16, 1 << 7, Representation::IncompleteNTT);
    let mut layout = WitnessBuilder::new(8, 2);
    let secret_at = layout.push(&secret);
    let witness = layout.finish();

    // The statement: the public weights 1..=16 dotted with the secret give `total`.
    let weights: Vec<u64> = (1..=16).collect();
    let dot = || table(weights.clone()).on(secret_at.vars()) * witness_in(secret_at);
    let total = dot().sum(&witness);
    let claims = vec![Claim::sums_to(dot(), total)];

    let (proof, _openings) = prove_claims(&witness, &claims, &mut Transcript::new());
    println!("prover: proved the weighted sum");

    // Panics if the proof does not check out.
    verify_claims(&witness, &claims, &proof, &mut Transcript::new());
    println!("verifier: accepted");
}
