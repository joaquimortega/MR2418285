# M02 Doubling — `EquivalentNorms/Doubling.lean`
Depends on: AnalysisToolkit `measure_ball_le_pow`, `lintegral_one_add_dist_div_rpow_le`. Paper: (4), upper bound.


## Definitions
```lean
/-- `μ` is doubling with constant `D` for the balls of the metric of `X`. -/
def MDoubling (D : ℝ≥0) (μ : Measure X) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r → μ (ball x (2 * r)) ≤ D * μ (ball x r)
```

## Statements and proofs

### `MDoubling.measure_ball_le`
```lean
/-- Iterated doubling. -/
theorem MDoubling.measure_ball_le (h : MDoubling D μ) (x : X) {s t : ℝ} (k : ℕ)
    (hst : s ≤ 2 ^ k * t) : μ (ball x s) ≤ (D : ℝ≥0∞) ^ k * μ (ball x t)
```

`AnalysisToolkit.measure_ball_le_pow` with `R = max s 1`; it asks for the inequality for all `r ≤ R`, also `r ≤ 0`, where the balls are empty.

### `MDoubling.measure_ball_le_of_dist`
```lean
/-- Iterated doubling for balls with different centres. -/
theorem MDoubling.measure_ball_le_of_dist (h : MDoubling D μ) {x y : X} {s t : ℝ}
    (k : ℕ) (hst : dist x y + s ≤ 2 ^ k * t) :
    μ (ball y s) ≤ (D : ℝ≥0∞) ^ k * μ (ball x t)
```

`ball y s ⊆ ball x (dist x y + s)`, then the previous one.

### `MDoubling.mono`
```lean
/-- The doubling constant may be increased. -/
theorem MDoubling.mono (h : MDoubling D μ) {D' : ℝ≥0} (hD : D ≤ D') : MDoubling D' μ
```
 Monotonicity.

### `MDoubling.measure_ball_pos`
```lean
/-- A nonzero doubling measure charges every ball. -/
theorem MDoubling.measure_ball_pos (h : MDoubling D μ) (hμ : μ ≠ 0) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μ (ball x r)
```

If `μ(ball x r) = 0`, then `μ(ball x (2^k r)) = 0` for all `k`; the union is `univ`, so `μ = 0`.

### `MDoubling.one_le`
```lean
/-- The doubling constant of a nonzero finite measure is at least `1`. -/
theorem MDoubling.one_le [IsFiniteMeasure μ] (h : MDoubling D μ) (hμ : μ ≠ 0) :
    1 ≤ D
```

`0 < μ(ball x r) ≤ μ(ball x 2r) ≤ D μ(ball x r) < ∞`.

### `measurable_measure_ball`
```lean
/-- The measure of a ball depends on its centre in a measurable way. -/
theorem measurable_measure_ball [OpensMeasurableSpace X] [SecondCountableTopology X] [SFinite μ]
    (s : ℝ) : Measurable fun x ↦ μ (ball x s)
```

`{(x,y) | dist y x < s}` is open, so measurable for the product σ-algebra (second countable); `measurable_measure_prodMk_left`.

### `exists_measure_ball_le_pow_dist`
```lean
/-- **Comparison of balls of the same radius**: polynomial growth in the distance of the
centres. -/
theorem exists_measure_ball_le_pow_dist (D : ℝ≥0) : ∃ (m : ℕ) (A : ℝ≥0), ∀ (μ : Measure X),
    MDoubling D μ → ∀ (x y : X) (s : ℝ), 0 < s →
      μ (ball x s) ≤ A * ENNReal.ofReal ((1 + dist x y / s) ^ m) * μ (ball y s)
```

Let `m` with `D ≤ 2^m`, `t = dist x y / s`, and `k` the least natural number with `t + 1 ≤ 2^k`, so that `2^k ≤ 2(1+t)`. Then `ball x s ⊆ ball y (2^k s)` and `μ(ball x s) ≤ D^k μ(ball y s) ≤ (2^k)^m μ(ball y s) ≤ 2^m (1+t)^m μ(ball y s)`. `A = 2^m`.

### `exists_lintegral_kernel_div_measure_ball_le`
```lean
/-- **Schur's test for the polynomial kernel**, in the variable that also appears in the measure of
the ball. -/
theorem exists_lintegral_kernel_div_measure_ball_le [OpensMeasurableSpace X] (D : ℝ≥0) :
    ∃ (m : ℕ) (A : ℝ≥0), ∀ (μ : Measure X) [IsFiniteMeasure μ], MDoubling D μ →
      ∀ (v : X) (s : ℝ), 0 < s →
        ∫⁻ u, ENNReal.ofReal (((1 + dist u v / s) ^ m)⁻¹) / μ (ball u s) ∂μ ≤ A
```

Let `m₁, A₁` be the constants of the previous theorem: `μ(ball v s) ≤ A₁ (1 + t)^{m₁} μ(ball u s)`, `t = dist u v / s`. If `μ = 0` the claim is trivial; otherwise the balls have positive finite measure and `1/μ(ball u s) ≤ A₁ (1+t)^{m₁} / μ(ball v s)`. Choose `m₂` with `2D ≤ 2^{m₂}` and `m = m₁ + m₂`. The integral is at most `A₁ μ(ball v s)⁻¹ ∫ (1+t)^{-m₂} dμ(u)`, and `lintegral_one_add_dist_div_rpow_le` with `ρ = s`, `B = μ(ball v s)`, `q = D` bounds the last integral by `μ(ball v s)(1 + 2D)`. `A = A₁(1+2D)`.

### `MDoubling.lintegral_indicator_div_measure_ball_le`
```lean
/-- Schur's test for the kernel `χ_{B(u, s)}(v) / μ(B(u, s))`. -/
theorem MDoubling.lintegral_indicator_div_measure_ball_le [OpensMeasurableSpace X]
    [IsFiniteMeasure μ] (h : MDoubling D μ) (v : X) {s : ℝ} (hs : 0 < s) :
    ∫⁻ u, (ball v s).indicator 1 u / μ (ball u s) ∂μ ≤ D
```

For `u ∈ ball v s`, `ball v s ⊆ ball u 2s`, so `μ(ball v s) ≤ D μ(ball u s)` and the integrand is at most `D/μ(ball v s)` on `ball v s`. If `μ(ball v s) = 0` the integral is over a null set.

## Implementation notes

* `MDoubling.lintegral_indicator_div_measure_ball_le` no longer assumes `0 < s`. The inequality
  `μ(ball v s) ≤ D μ(ball u s)` in its proof is `MDoubling.measure_ball_le_of_dist` with `k = 1`.
* In `exists_measure_ball_le_pow_dist` the exponent `k` is `n + 1` with `2^n ≤ 1 + t < 2^(n+1)`.
* New public lemma `coe_pow_le_coe_mul_ofReal`: a bound `a^n ≤ b y` in `ℝ`, with `a b : ℝ≥0`, read
  in `ℝ≥0∞`. M19 uses it too.
