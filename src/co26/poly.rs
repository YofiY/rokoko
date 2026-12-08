//! Exact integer arithmetic in `Z[x]/(x^n + 1)`, used to build instances and
//! as a reference that does not depend on the proof system.

use crate::common::config::{DEGREE, MOD_Q};
use crate::common::ring_arithmetic::{Representation, RingElement};

pub type Poly = Vec<i128>;

pub fn zero() -> Poly {
    vec![0; DEGREE]
}

pub fn constant(c: i128) -> Poly {
    let mut p = zero();
    p[0] = c;
    p
}

pub fn add(a: &Poly, b: &Poly) -> Poly {
    a.iter().zip(b).map(|(x, y)| x + y).collect()
}

pub fn sub(a: &Poly, b: &Poly) -> Poly {
    a.iter().zip(b).map(|(x, y)| x - y).collect()
}

pub fn scale(a: &Poly, c: i128) -> Poly {
    a.iter().map(|x| x * c).collect()
}

/// Negacyclic product.
pub fn mul(a: &Poly, b: &Poly) -> Poly {
    let n = DEGREE;
    let mut out = zero();
    for (i, &x) in a.iter().enumerate() {
        if x == 0 {
            continue;
        }
        for (j, &y) in b.iter().enumerate() {
            if i + j < n {
                out[i + j] += x * y;
            } else {
                out[i + j - n] -= x * y;
            }
        }
    }
    out
}

/// `sum_k a_k * b_k`.
pub fn dot(a: &[Poly], b: &[Poly]) -> Poly {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(zero(), |acc, (x, y)| add(&acc, &mul(x, y)))
}

pub fn norm_sq(v: &[Poly]) -> i128 {
    v.iter().flat_map(|p| p.iter()).map(|c| c * c).sum()
}

/// Representative of `c mod m` in `(-m/2, m/2]`.
pub fn center(c: i128, m: i128) -> i128 {
    let r = c.rem_euclid(m);
    if 2 * r > m {
        r - m
    } else {
        r
    }
}

pub fn center_mod(a: &Poly, m: i128) -> Poly {
    a.iter().map(|&c| center(c, m)).collect()
}

/// `a / m` when every coefficient is divisible, `None` otherwise.
pub fn div_exact(a: &Poly, m: i128) -> Option<Poly> {
    if a.iter().any(|c| c % m != 0) {
        return None;
    }
    Some(a.iter().map(|c| c / m).collect())
}

/// Conjugate of the all-ones polynomial: `x^{-k} = -x^{n-k}`.
pub fn ones_conjugate() -> Poly {
    let mut p = vec![-1; DEGREE];
    p[0] = 1;
    p
}

/// The integer polynomial as an element of `R_{q'}` (the proof modulus).
pub fn to_ring(a: &Poly) -> RingElement {
    let mut e = RingElement::zero(Representation::Coefficients);
    for (dst, &c) in e.v.iter_mut().zip(a) {
        *dst = c.rem_euclid(MOD_Q as i128) as u64;
    }
    e.to_representation(Representation::IncompleteNTT);
    e
}

pub fn ring_vec(v: &[Poly]) -> Vec<RingElement> {
    v.iter().map(to_ring).collect()
}

/// Constant coefficient, as an integer in `[0, q')`.
pub fn constant_coefficient(e: &RingElement) -> u64 {
    let mut c = e.clone();
    c.to_representation(Representation::Coefficients);
    c.v[0]
}
