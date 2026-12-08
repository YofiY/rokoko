//! The front end of `pi1` / `pi2` followed by RoKoko's commitment chain.
//!
//! The witness is committed, the commitment is absorbed, the claims are proven
//! (front end), and the chain proves the two openings the front end leaves.
//!
//! EXPERIMENTAL. The chain parameters below are functional, not calibrated:
//! norm bounds are infinite and commitment ranks are not chosen for security.
//! The reported size is therefore a lower estimate for this chain shape.

use crate::common::matrix::VerticallyAlignedMatrix;
use crate::common::ring_arithmetic::RingElement;
use crate::protocol::config::{Config, SimpleConfig, SizeableProof, SumcheckConfig, SumcheckRoundProof};
use crate::protocol::config_generator::{
    AuxConfig, AuxProjection, AuxRecursionConfig, AuxSumcheckConfig,
};
use crate::protocol::crs::{VerifierCRS, CRS};
use crate::protocol::parties::{commiter::commit, prover::prover_round, verifier::verifier_round};
use crate::protocol::snark::{ChainInputs, Transcript};
use crate::protocol::sumcheck::init_sumcheck;
use crate::protocol::sumchecks::builder_verifier::init_verifier;

use super::params::{HEIGHT, WIDTH};

fn level(base_log: usize, chunks: usize) -> AuxRecursionConfig {
    AuxRecursionConfig {
        decomposition_base_log: base_log,
        decomposition_chunks: chunks,
        rank: 2,
        next: None,
    }
}

/// A two-round chain (one folding round, then the plain last round) for a
/// `HEIGHT x WIDTH` witness with two openings (the witness and its conjugate).
pub fn config() -> SumcheckConfig {
    let last = |composed: usize| {
        let width = 4.min(composed / 2);
        let height = composed / width;
        SimpleConfig {
            witness_height: height,
            witness_width: width,
            projection_ratio: (1usize << 7).min(height / 2),
            projection_height: 1 << 8,
            basic_commitment_rank: 4,
            witness_norm_bound: f64::INFINITY,
            projection_norm_bound: f64::INFINITY,
        }
    };
    let root = |composed: usize| AuxSumcheckConfig {
        exact_projection_norm: false,
        witness_height: HEIGHT,
        witness_width: WIDTH,
        projection_ratio: (1usize << 6).min(HEIGHT / 2),
        projection_height: 1 << 8,
        basic_commitment_rank: 4,
        nof_openings: 2,
        commitment_recursion: level(8, 7),
        opening_recursion: level(8, 7),
        projection_recursion: AuxProjection::Fine {
            recursion_constant_term: level(9, 2),
            recursion_batched_projection: level(8, 7),
        },
        // the folded witness has coefficients up to about 2^17 (lifting terms)
        witness_decomposition_chunks: 3,
        witness_decomposition_base_log: 7,
        next: Some(Box::new(AuxConfig::Simple(last(composed)))),
    };
    let composed = match root(1 << 10).generate_config() {
        Config::Sumcheck(c) => c.composed_witness_length,
        _ => unreachable!(),
    };
    match root(composed).generate_config() {
        Config::Sumcheck(c) => c,
        _ => unreachable!(),
    }
}

pub struct Keys {
    pub config: SumcheckConfig,
    pub prover: CRS,
    pub verifier: VerifierCRS,
}

pub fn setup() -> Keys {
    let config = config();
    Keys {
        prover: CRS::gen_prover_crs(&config),
        verifier: CRS::gen_verifier_crs(&config),
        config,
    }
}

pub struct ChainProof<F> {
    pub commitment: Vec<RingElement>,
    pub front: F,
    pub chain: SumcheckRoundProof,
}

impl<F> ChainProof<F> {
    pub fn commitment_bits(&self) -> usize {
        self.commitment.iter().map(|e| e.compact_size_in_bits()).sum()
    }
    pub fn chain_bits(&self) -> usize {
        self.chain.size_in_bits()
    }
}

/// `front` is `pi1::prove_witness_in` or `pi2::prove_witness_in` with the public input bound.
pub fn prove<F>(
    keys: &Keys,
    witness: &VerticallyAlignedMatrix<RingElement>,
    front: impl FnOnce(&mut Transcript) -> (F, ChainInputs),
) -> ChainProof<F> {
    let mut context = init_sumcheck(&keys.prover, &keys.config);
    let (commitment_with_aux, commitment) = commit(&keys.prover, &keys.config, witness);
    let mut transcript = Transcript::new();
    transcript.update_with_ring_element_slice(&commitment);
    let (front, openings) = front(&mut transcript);
    let (chain, _) = prover_round(
        &keys.prover,
        &keys.config,
        &commitment_with_aux,
        witness,
        &openings.evaluation_points_inner,
        &openings.evaluation_points_outer,
        &mut context,
        false,
        Some(transcript),
        None,
    );
    ChainProof { commitment, front, chain }
}

/// Panics when the front-end sumcheck or the chain rejects; `Err` when a shipped value is out of range.
pub fn verify<F>(
    keys: &Keys,
    proof: &ChainProof<F>,
    front: impl FnOnce(&F, &mut Transcript) -> Result<ChainInputs, String>,
) -> Result<(), String> {
    let mut context = init_verifier(&keys.verifier, &keys.config);
    let mut transcript = Transcript::new();
    transcript.update_with_ring_element_slice(&proof.commitment);
    let openings = front(&proof.front, &mut transcript)?;
    verifier_round(
        &keys.verifier,
        &keys.config,
        &proof.commitment,
        &proof.chain,
        &openings.evaluation_points_inner,
        &openings.evaluation_points_outer,
        &openings.claims,
        &mut context,
        Some(transcript),
        None,
    );
    Ok(())
}
