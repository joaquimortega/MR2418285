# M08 Regularization — `EquivalentNorms/Regularization.lean`
Depends on: M02, M06, M13a (Surface). Paper: the two results of Dai quoted in Proposition 2.2 and Corollary 3.3, [2, Corollary 3.4] and [2, Lemma 4.6].


## Definitions
```lean
/-- The regularized measure `μ_L(u) = μ(B(u, 1/L)) / σ(B(u, 1/L))`, a density with respect to `σ`;
in terms of chordal balls. -/
def regDensity (μ : Measure (Sph d)) (L : ℕ) (u : Sph d) : ℝ≥0∞ :=
  μ (ball u (1 / L)) / surface d (ball u (1 / L))
```

## Statements and proofs

### `exists_regDensity_le`
```lean
/-- The regularized measure varies slowly. -/
theorem exists_regDensity_le (hd : 1 ≤ d) (D : ℝ≥0) : ∃ (m : ℕ) (A : ℝ≥0),
    ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L → ∀ u v : Sph d,
      regDensity μ L u ≤ A * ENNReal.ofReal ((1 + L * dist u v) ^ m) * regDensity μ L v
```

`μ(B(u,1/L)) ≤ A₁(1+L dist)^{m₁} μ(B(v,1/L))` (`exists_measure_ball_le_pow_dist`), and `σ(B(v,1/L)) ≤ (C/c) σ(B(u,1/L))` (`exists_surface_ball_bounds`, `1/L ≤ 2`). Both surface measures are positive and finite.

### `exists_peak_mul_le`
```lean
/-- A weighted sub-mean value property, for any doubling measure: if `J ∈ Π_L` peaks at `u`, then
the maximum of `|Q J|` is controlled by an average of `|Q|^p` around `u`. -/
theorem exists_peak_mul_le (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D : ℝ≥0) (m : ℕ) :
    ∃ A : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L →
      ∀ u : Sph d, ∃ J ∈ polySpace d L, J u = 1 ∧ ‖J‖ ≤ 1 ∧ ∀ Q ∈ polySpace d L,
        ‖Q * J‖ₑ ^ p * μ (ball u (1 / L)) ≤
          A * ∫⁻ v, ‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂μ
```

Let `m₁, A₁` from `exists_measure_ball_le_pow_dist` for `D`; choose `M` with `Mp ≥ m + m₁`; `J = J_u ∈ Π_L` from `exists_peak d M`, constant `C_J`. Let `P = QJ ∈ Π_{2L}`, `S = ‖P‖ = |P(w)|`; assume `S > 0`. By the Lipschitz estimate `|P(v)| ≥ S/2` on `B(w,a)`, `a = 1/(72 L)`. There `J(v) ≠ 0`, `|Q(v)| = |P(v)|/|J(v)| ≥ (S/2)(1+L dist v u)^M/C_J`. So
`|Q(v)|^p (1+L dist)^{-m} ≥ (S/2C_J)^p (1+L dist v u)^{Mp-m} ≥ (S/2C_J)^p (1+L dist v u)^{m₁}`.
For `v ∈ B(w,a)`, `1 + L dist v u ≥ (1 + L dist w u)/2`. Integrate over `B(w,a)`: `∫ ≥ (S/2C_J)^p 2^{-m₁}(1+L dist w u)^{m₁} μ(B(w,a)) ≥ c S^p μ(B(u,1/L))`, since `μ(B(u,1/L)) ≤ A₁(1+L dist u w)^{m₁}μ(B(w,1/L)) ≤ A₁ (…) D^7 μ(B(w,a))` (`72 ≤ 2^7`). `dist u v = dist v u`.

### `exists_lintegral_regDensity_equiv`
```lean
/-- **Corollary 3.4 of Dai**: `∫ |Q|^p dμ ∼ ∫ |Q|^p μ_L dσ` for `Q ∈ Π_L`. -/
theorem exists_lintegral_regDensity_equiv (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L →
      ∀ Q ∈ polySpace d L,
        ∫⁻ u, ‖Q u‖ₑ ^ p ∂μ ≤ C * ∫⁻ u, ‖Q u‖ₑ ^ p * regDensity μ L u ∂(surface d) ∧
        ∫⁻ u, ‖Q u‖ₑ ^ p * regDensity μ L u ∂(surface d) ≤ C * ∫⁻ u, ‖Q u‖ₑ ^ p ∂μ
```

`u ↦ ‖QJ_u‖` need not be measurable: insert the pointwise bound first and integrate only the right side. Two applications of the previous theorem with `|Q(u)| ≤ ‖QJ_u‖`, and Tonelli.
(a) `≤`: for `σ` (doubling, `M13a`): `|Q(u)|^p σ(B(u,1/L)) ≤ A∫|Q(v)|^p(1+L dist u v)^{-m}dσ(v)`. Integrate in `dμ(u)/σ(B(u,1/L))`: `∫|Q|^p dμ ≤ A ∫|Q(v)|^p [∫ (1+L dist)^{-m} σ(B(u,1/L))⁻¹ dμ(u)] dσ(v)`; the bracket is `≤ C σ(B(v,1/L))⁻¹ (1+2D) μ(B(v,1/L)) = C' μ_L(v)` (size of the balls, and `lintegral_one_add_dist_div_rpow_le` with `2D ≤ 2^m`).
(b) `≥`: for `μ`: `|Q(u)|^p μ(B(u,1/L)) ≤ A∫|Q(v)|^p(1+L dist)^{-m}dμ(v)`. Divide by `σ(B(u,1/L))` and integrate in `dσ(u)`: the bracket is `∫(1+L dist)^{-m}σ(B(u,1/L))⁻¹dσ(u) ≤ C`.
Measurability in `u` of `μ(B(u,1/L))`: `measurable_measure_ball`. Tonelli: `lintegral_lintegral_swap`.

### `exists_polynomial_equiv_regDensity`
```lean
/-- **Lemma 4.6 of Dai**: the regularized measure is comparable to the `p`-th power of a nonnegative
polynomial of degree at most `L`. -/
theorem exists_polynomial_equiv_regDensity (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L →
      ∃ R ∈ polySpace d L, ∀ u, 0 ≤ (R u).re ∧ (R u).im = 0 ∧
        regDensity μ L u ≤ C * ‖R u‖ₑ ^ p ∧ ‖R u‖ₑ ^ p ≤ C * regDensity μ L u
```

`g(v) = μ_L(v)^{1/p}` is measurable, bounded, and `g(v) ≤ A(1+L dist u v)^{m₂} g(u)` for a natural `m₂` (from `exists_regDensity_le`). `M` with `2^M ≥ 2^{m₂} · 2 D_σ`, `G` from `exists_zonal_peak d M`.
`R(u) = σ(B(z₀,1/L))⁻¹ ∫ g(v) G(⟨u,v⟩) dσ(v)`. It is in `Π_L`: `G(⟨u,v⟩) = ∑_k G_k (∑_i u_i v_i)^k` is a finite sum of products `a_α(v) u^α`, `|α| ≤ L`; integrate the coefficients. (`R` is a polynomial with coefficients `∫ g a_α dσ`.)
Lower bound: on `B(u,a/L)`, `a = 1/36`, `G ≥ 1/2` and `g(v) ≥ A⁻¹2^{-m₂}g(u)`, and `σ(B(u,a/L)) ≥ c σ(B(z₀,1/L))`; the rest of the integral is `≥ 0`. Upper bound: `∫ g(v)G dσ ≤ A C_J g(u)∫(1+L dist)^{m₂-M}dσ ≤ C g(u) σ(B(u,1/L))`. Take `p`-th powers.

### `exists_lintegral_angDeriv_le`
```lean
/-- **Bernstein's inequality in `L^p(σ)`** for the angular derivatives. -/
theorem exists_lintegral_angDeriv_le (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) : ∃ C : ℝ≥0, ∀ L : ℕ,
    1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ, q.totalDegree ≤ L → ∀ i j : Fin (d + 1),
      ∫⁻ u, ‖evalSph d (angDeriv i j q) u‖ₑ ^ p ∂(surface d) ≤
        C * (L : ℝ≥0∞) ^ p * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d)
```

Pointwise at `u`, with `J_u ∈ Π_L` of `exists_peak_mul_le` for `σ`, `Q = evalSph q`, and `D = angDeriv i j` (a derivation): `D(QJ) = DQ·J + Q·DJ`, so `|DQ(u)| ≤ |D(QJ)(u)| + |Q(u)||DJ(u)| ≤ 18L‖QJ_u‖ + 9L‖QJ_u‖ = 27L‖QJ_u‖`. Insert first the pointwise bound of `‖QJ_u‖^p` (measurability). Then `∫|DQ|^p dσ ≤ (27L)^p A∫∫|Q(v)|^p(1+L dist)^{-m}σ(B(u,1/L))⁻¹dσ(v)dσ(u) ≤ C L^p∫|Q|^p dσ`, with `m` from `exists_lintegral_kernel_div_measure_ball_le`. (`J` is only given in `Π_L`; take a representing polynomial.)

## Implementation notes
* `exists_peak_mul_le`: one multiplies by `|J|` instead of dividing by it, so `J(v) ≠ 0` and the case
  `S = 0` need no separate treatment. The estimate on `B(w,a)` is the private lemma
  `rpow_norm_mul_le_of_mem_ball`.
* The uses of Tonelli's theorem are the private lemma `lintegral_div_le_of_kernel`; the two
  directions of Corollary 3.4 are `lintegral_le_lintegral_regDensity` and
  `lintegral_regDensity_le_lintegral`.
* `exists_polynomial_equiv_regDensity`: the zonal peak has exponent `m₂ + m₀`, with `m₀` from the
  kernel bound `exists_lintegral_kernel_le` for `σ`, instead of `M` with `2^M ≥ 2^{m₂}·2D_σ`. The
  two bounds are stated for any slowly varying function (`mul_le_mul_lintegral_zonal`,
  `lintegral_zonal_le_mul`), and `R` is built in `exists_mem_polySpace_enorm_eq`.
* `exists_lintegral_angDeriv_le`: the Leibniz estimate is
  `norm_evalSph_angDeriv_le_of_peak`.
