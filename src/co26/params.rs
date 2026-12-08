//! CO26 blind-signature parameters (Tables C.4 to C.7).

/// Ring degree `n`.
pub const N: usize = 256;
/// Module rank `d`.
pub const D: usize = 4;
/// Signature modulus `q = q_L * b_H^{k_H}`.
pub const Q: i128 = 670_761;
pub const Q_L: i128 = 3_969;
pub const B_H: i128 = 13;
/// Decomposition bases `b_{1,1}`, `b_{1,2}`.
pub const B11: i128 = 148;
pub const B12: i128 = 50;
/// Hamming weight `w` of the tag.
pub const W: i128 = 5;

/// Norm bounds of relation 2: `B'_{1,1}`, `B'_{1,2}`, `B_2`, `B_3`, and the lifting bound `B_j`.
pub const BP11: f64 = 1709.98;
pub const BP12: f64 = 1695.13;
pub const B2: f64 = 1681.46;
pub const B3: f64 = 802.98;
pub const BJ: f64 = 2_313_277.726;

/// Encryption to the sky: modulus `p`, dimensions `d_e`, `m_e`.
pub const P: i128 = 4_993;
pub const D_E: usize = 3;
pub const M_E: usize = 7;
/// `round(p / 2)`.
pub const HALF_P: i128 = 2_497;
/// Norm bounds of relation 1: `B_{r,e}` and the lifting bounds `B_{j,c}`, `B_{j,ct}`.
pub const BRE: f64 = 34.42;
pub const BJC: f64 = 1_642_512.014;
pub const BJCT: f64 = 23_339.686;

/// Witness shape used by both statements. The statements fill 32 ring elements;
/// the rest is zero padding, because the chain needs a height of at least 32.
pub const HEIGHT: usize = 32;
pub const WIDTH: usize = 4;
pub const LEN: usize = HEIGHT * WIDTH;
