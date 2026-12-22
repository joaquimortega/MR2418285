# M09 HarmonicExtension — `EquivalentNorms/HarmonicExtension.lean`
Depends on: M08, M16 (Harmonics). Paper: "our harmonic polynomials M_n", and [7, Corollary 4.3] quoted in Proposition 2.2.


## Definitions
```lean
/-- The value of a polynomial at a point of `ℝ^{d+1}`. -/
def evalE (q : MvPolynomial (Fin (d + 1)) ℂ) (x : 𝔼 d) : ℂ :=
  MvPolynomial.eval (fun i ↦ ((x i : ℝ) : ℂ)) q
```

## Statements and proofs

### `evalE_coe`
```lean
theorem evalE_coe (q : MvPolynomial (Fin (d + 1)) ℂ) (u : Sph d) : evalE q u = evalSph d q u
```
 `evalSph_apply`.

### `harmonicOnNhd_evalE`
```lean
/-- A polynomial with zero Laplacian is a harmonic function. -/
theorem harmonicOnNhd_evalE {q : MvPolynomial (Fin (d + 1)) ℂ} (hq : q.laplacian = 0)
    (s : Set (𝔼 d)) : InnerProductSpace.HarmonicOnNhd (evalE q) s
```

`evalE q` is smooth (polynomial in the coordinates). The analytic Laplacian in an orthonormal basis is the sum of second partial derivatives (`InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis` or the version for `EuclideanSpace`), and `∂_i (evalE q) = evalE (pderiv i q)` (induction on `q`), so `Δ (evalE q) = evalE q.laplacian = 0`.

### `exists_harmonic_extension`
```lean
/-- **Harmonic extension**: every `Q ∈ Π_L` is the restriction of a harmonic polynomial of degree at
most `L`. -/
theorem exists_harmonic_extension {L : ℕ} {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d L) :
    ∃ q : MvPolynomial (Fin (d + 1)) ℂ, q.totalDegree ≤ L ∧ q.laplacian = 0 ∧ evalSph d q = Q
```

`polySpace_eq_iSup`: `Q` is a sum of restrictions of harmonic homogeneous polynomials of degree `l ≤ L`; the sum of these polynomials has Laplacian `0` and degree `≤ L`.

### `lintegral_evalE_smul_mono`
```lean
/-- The `L^p` means of a harmonic polynomial over spheres increase with the radius, `p ≥ 1`. -/
theorem lintegral_evalE_smul_mono {p : ℝ} (hp : 1 ≤ p) {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hq : q.laplacian = 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫⁻ u : Sph d, ‖evalE q (s • (u : 𝔼 d))‖ₑ ^ p ∂(surface d) ≤
      ∫⁻ u : Sph d, ‖evalE q (t • (u : 𝔼 d))‖ₑ ^ p ∂(surface d)
```

Let `n = d + 1`, `K = TauCeti.ballPoissonKernel n`. By scaling (`x ↦ evalE q (t • x)` is again `evalE` of a harmonic polynomial: rescale the variables) it is enough to take `t = 1`, `0 ≤ s < 1` (`s = t` is trivial; if `t = 0` then `s = 0`).
1. `TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd` (module `TauCeti.Analysis.PDE.PoissonIntegral.Ball`), for the real and the imaginary part of `h = evalE q`: `h(su) = ∫ K(su, v) h(v) dσ(v)`. Here `K ≥ 0` (`ballPoissonKernel_pos_on_sphere`), so `|h(su)| ≤ ∫ K(su,v)|h(v)| dσ(v)`.
2. `∫ K(su,v) dσ(v) = 1` (`integral_ballPoissonKernel`), so by Jensen or Hölder for the probability measure `K(su,·)σ`, `|h(su)|^p ≤ ∫ K(su,v)|h(v)|^p dσ(v)`.
3. `‖su - v‖ = ‖sv - u‖` for unit vectors, so `K(su,v) = K(sv,u)`, and by Tonelli and 2., `∫|h(su)|^p dσ(u) ≤ ∫|h(v)|^p ∫K(sv,u)dσ(u) dσ(v) = ∫|h|^p dσ`.
The paper refers to [7] for this; there it is the subharmonicity of `|h|^p`.

### `exists_lintegral_evalE_smul_le`
```lean
/-- **Growth outside the sphere**: the `L^p` mean over the sphere of radius `1 + r/L` is
controlled by the mean over the unit sphere, for harmonic polynomials of degree at most `L`. -/
theorem exists_lintegral_evalE_smul_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (r : ℝ) : ∃ C : ℝ≥0,
    ∀ L : ℕ, 1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ, q.laplacian = 0 → q.totalDegree ≤ L →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 + r / L →
        ∫⁻ u : Sph d, ‖evalE q (t • (u : 𝔼 d))‖ₑ ^ p ∂(surface d) ≤
          C * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d)
```

For `t ≤ 1` it is the previous theorem with `C = 1`. For `t > 1`:
Let `q` be harmonic of degree `≤ L`, `G(s)(u) = h(e^s u)`, `H(s) = e^{(d-1)s/2}G(s)`. `G'' + (d-1)G' = -½∑_{i,j} D_{ij}²G`: for `q` homogeneous of degree `l`, `G = e^{ls}q(u)` and `½∑ D_{ij}² q = -l(l+d-1)q` (`sum_angDeriv_angDeriv`); in general decompose `q` in homogeneous components, which are harmonic. So `H'' = ((d-1)²/4) H - ½∑ D_{ij}² H`.
Taylor: `H(s) = 2H(0) - H(-s) + ∫_0^s (s-τ)(H''(τ) + H''(-τ))dτ`.
Cut the proof into private lemmas:
(a) *Rescaling.* `q_t := ∑_{l ≤ L} t^l • homogeneousComponent l q` has degree `≤ L`, `evalE q_t x = evalE q (t • x)` and `q_t.laplacian = 0`, since `(homogeneousComponent (l+2) q).laplacian = homogeneousComponent l q.laplacian`. For this copy `MvPolynomial.homogeneousComponent_pderiv` (three lines) from `TauCeti/RingTheory/MvPolynomial/Homogeneous/PDeriv.lean` as a private helper with a provenance line: that file is not compiled in the store. Degrees `0`, `1`: `IsHomogeneous.laplacian_eq_zero_of_le_one`.
(b) `H_u'' = ((d-1)²/4)H_u - ½∑_{i,j}(D_{ij}²H)_u` for `H_u(s) = e^{(d-1)s/2}evalE q (e^s u)`.
(c) `H(s) = 2H(0) - H(-s) + ∫_0^s(s-τ)(H''(τ)+H''(-τ))dτ` for a `C²` function `ℝ → ℂ`.
(d) `∫|H''(τ)|^p dσ ≤ B₁L^{2p}∫|H(τ)|^p dσ` for all real `τ`, `B₁ = B₁(d,p)`: `exists_lintegral_angDeriv_le` twice, for `q_{e^τ}`.
(e) *One step.* `s₀ = b/L`, `X = sup_{0≤s≤s₀}∫|H(s)|^p dσ < ∞` (continuity, compactness), `N₀ = ∫|H(0)|^p dσ`. On `[-s₀,0]` the integral is `≤ N₀` by monotonicity. By (c), Hölder in `τ` and Tonelli, `X ≤ 3^p(2^p+1)N₀ + 3^p2^{p+1}b^{2p}B₁X`. Take `b ≤ 1` with `3^p2^{p+1}b^{2p}B₁ ≤ 1/2`: `X ≤ C₁N₀`, `C₁ = 2·3^p(2^p+1)`.
(f) *Iteration* `k = ⌈r/b⌉` times with (a): `log(1+r/L) ≤ r/L ≤ kb/L`. `C = C₁^k`; `C = 1` for `t ≤ 1` (`C₁ ≥ 1`).

### `exists_lintegral_shell_le`
```lean
/-- **Corollary 4.3 of Marzo**: the `L^p` norm on a shell of width `r/L` around the sphere. -/
theorem exists_lintegral_shell_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (r : ℝ) :
    ∃ C : ℝ≥0, ∀ L : ℕ, 1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ, q.laplacian = 0 →
      q.totalDegree ≤ L → ∫⁻ x in {x : 𝔼 d | |1 - ‖x‖| < r / L}, ‖evalE q x‖ₑ ^ p ≤
        C * (L : ℝ≥0∞)⁻¹ * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d)
```

Polar coordinates: `Measure.measurePreserving_homeomorphUnitSphereProd` or `integral/lintegral` version in `HaarToSphere`: `∫_{shell}|h|^p dm = ∫_{t ∈ (max(0,1-r/L), 1+r/L)} t^d ∫_S |h(tu)|^p dσ(u) dt ≤ (2r/L)(1+r)^d C∫|q|^p dσ`.

## Implementation notes

* `lintegral_evalE_smul_mono`: instead of treating real and imaginary parts, the Poisson
  representation is applied once, to `Re (c h)` with `|c| = 1` and `c h(x) = |h(x)|`.
* `H_u` and its derivatives are finite sums over the homogeneous components (`radial`), and the
  rescaled polynomials are `combine`; so (b) is an identity of polynomials.
* (c) is used on the fixed interval `[0, 1]`:
  `H(s) + H(-s) = 2 H(0) + s² ∫₀¹ (1 - θ) (H''(sθ) + H''(-sθ)) dθ`.
* (e): `b ≤ 1` and `p ≥ 1` give `b^{2p} ≤ b`, so `b` is chosen without taking roots;
  the constant is `C₁ = 2·3^p(2^p+1)`.
* `homogeneousComponent_pderiv` is copied from Tau Ceti as a private lemma.
* `exists_lintegral_shell_le` holds for every real `r` (the shell is empty if `r ≤ 0`); polar
  coordinates are `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`.
* The polynomial representing `H(τ)` on the sphere is the private `expCombine`.
* The absorption at the end of (e) is the public lemma `le_two_mul_of_le_add_inv_two_mul`, also used
  in M12. `continuous_evalE` is public, also for M12.
* Smoothness and the derivative of `evalE q` are Tau Ceti's
  `MvPolynomial.contDiff_eval_euclidean_algebraMap` and `MvPolynomial.hasFDerivAt_eval`; its
  Laplacian lemma is for real coefficients only, so `laplacian_evalE` is proved here.
