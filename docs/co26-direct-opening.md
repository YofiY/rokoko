# CO26 statements with a direct opening (branch `co26-direct-opening`)

EXPERIMENTAL prototype. Replaces RoKoko's commitment chain, for the two CO26
blind-signature statements only, by a hiding commitment and a masked opening.

## Protocol

Witness `w`: 32 elements of `R_{q'}`, degree 256 (`src/co26/pi1.rs`, `pi2.rs`).

1. Commit: `t = A w + B r`, `r` ternary of length 14, `A`, `B` uniform with 4 rows.
2. Absorb `t`. Run the front end (`protocol::snark`): one sumcheck over the 14 / 19
   claims. It ends with two claims `<a_0, w> = z_0`, `<a_1, w> = z_1` (the second is
   the conjugate opening, rewritten as a linear map of `w`).
3. Masked opening (the linear core of LNP22). Sample Gaussian `y_w`, `y_r`; send
   `A y_w + B y_r` and `<a_k, y_w>`; challenge `c` from the transcript (RoKoko's
   short challenge set); respond `z = y + c (w, r)`; rejection sampling (`Rej_1`,
   `gamma = 13`) per group of entries. The proof holds `z` and `c`; the verifier
   recomputes the first message from `A z_w + B z_r - c t` and `<a_k, z_w> - c z_k`.

Groups use one Gaussian width each, from the public norm bounds: for `pi_2`
(`w11H, w12H, v2, v3, t`), (`s, d`), (`j`), and the randomness.

## Measured (Apple M3, `rings/n256.toml`)

| | front end | commitment | responses (entropy-coded) | total |
|---|---|---|---|---|
| `pi_1` | 5.84 KB | 6.05 KB | 22.66 KB | 34.61 KB |
| `pi_2` | 6.04 KB | 6.05 KB | 27.77 KB | 39.92 KB |

With fixed-width coefficients (tail cut at 12 sigma): 38.23 KB and 44.40 KB.
LNP22 in CO26: 28.50 KB and 24.19 KB (entropy-coded, and zero-knowledge).

## What is and is not shown

- The response `z` is independent of `(w, r)` by rejection sampling, and `t` hides
  `w` if `B r` is pseudorandom. So the back end leaks nothing beyond `z_0`, `z_1`.
- NOT zero-knowledge as a whole: the front end still sends sumcheck polynomials,
  `z_0`, `z_1` and the norm accumulators in clear.
- Soundness is the usual relaxed one: two accepting responses give `(z - z')` with
  `A dz_w + B dz_r = dc t`. Not worked out: invertibility of `dc` in this ring
  (`q'` splits `X^256 + 1` into quadratics), and that the front end's claims
  transfer to the extracted opening with the norm slack.
- Not calibrated: ranks 4 and 14 are estimates, not estimator output. The Gaussian
  sampler is a rounded continuous one. Expected attempts are `2.95` per group
  (about 75 for `pi_2`, 220 for `pi_1`).

## Why it is larger than LNP22

- The proof modulus is fixed (`q' ~ 2^50`, a prime), so the equations modulo `q`
  and `p` need lifting terms `j` with a public bound of `2^21`: 3.8 KB of response.
- The product `t G_H v_2` needs the helpers `s, d`: 8 more entries, 6 KB.
- A 50-bit modulus makes the commitment 6 KB and forces a long randomness (6.5 KB).
- The front end adds 6 KB that LNP22 does not have.
