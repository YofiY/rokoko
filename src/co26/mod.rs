//! The two zero-knowledge relations of the CO26 blind signature
//! ("Tag-Friendly Lattice Sampler and Applications", Appendix B.3), written as
//! claims for the SNARK front end (`protocol::snark`).
//!
//! EXPERIMENTAL. Not zero-knowledge: the shipped norm accumulators leak, and the
//! commitment chain is not run here. Instances are synthetic (random public
//! matrices, random short witnesses), not real signatures.
//!
//! Needs the degree-256 ring: `ROKOKO_RING=rings/n256.toml`.

pub mod chain;
pub mod params;
pub mod pi1;
pub mod pi2;
pub mod poly;

#[cfg(test)]
mod tests;
