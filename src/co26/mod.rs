//! The two zero-knowledge relations of the CO26 blind signature
//! ("Tag-Friendly Lattice Sampler and Applications", Appendix B.3), written as
//! claims for the SNARK front end (`protocol::snark`).
//!
//! EXPERIMENTAL. Not zero-knowledge: the front end (sumcheck messages, the two
//! evaluations, the shipped norm accumulators) leaks. On this branch the
//! commitment chain is replaced by a direct hiding opening (`direct`). Instances are synthetic (random public
//! matrices, random short witnesses), not real signatures.
//!
//! Needs the degree-256 ring: `ROKOKO_RING=rings/n256.toml`.

pub mod direct;
pub mod params;
pub mod pi1;
pub mod pi2;
pub mod poly;

#[cfg(test)]
mod tests;
