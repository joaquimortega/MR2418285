# M19 Growth — `EquivalentNorms/Growth.lean`
Depends on: M01, M02. Paper: (4).


### `exists_growth`
```lean
/-- **Inequality (4)**: for a doubling measure and `0 < r' ≤ r ≤ π`,
`(r/r')^{1/γ} ≲ μ(B(u, r)) / μ(B(u, r')) ≲ (r/r')^γ` with constants that depend only on the doubling
constant. -/
theorem exists_growth (hd : 1 ≤ d) (D : ℝ≥0) : ∃ (A : ℝ≥0) (γ : ℝ), 0 < γ ∧
    ∀ μ : Measure (Sph d), IsDoubling D μ → ∀ (u : Sph d) (r r' : ℝ),
      0 < r' → r' ≤ r → μ (cap u r) ≤ A * ENNReal.ofReal ((r / r') ^ γ) * μ (cap u r') ∧
        (r ≤ Real.pi → ENNReal.ofReal ((r / r') ^ (1 / γ)) * μ (cap u r') ≤ A * μ (cap u r))
```

`μ = 0` trivial; `D ≥ 1`. Upper: least `k` with `r ≤ 2^kr'`: `μ(cap u r) ≤ D^kμ(cap u r')`, `2^k ≤ 2r/r'`, `D^k ≤ D(r/r')^{log₂D}`. Lower, `r ≤ π`: `y` with `geoDist u y = 2r/3` (`exists_geoDist_eq_of_le_pi`). `cap y (r/3)` and `cap u (r/3)` are disjoint and contained in `cap u r`; `cap u (r/3) ⊆ cap y r ⊆ cap y (4r/3)`, so `μ(cap y (r/3)) ≥ D⁻²μ(cap u (r/3))`. So `μ(cap u r) ≥ (1+D⁻²)μ(cap u (r/3))`. Iterate the greatest `k` with `3^kr' ≤ r`: `(1+D⁻²)^k ≥ (1+D⁻²)⁻¹(r/r')^{log₃(1+D⁻²)}`. `γ` large so that `γ ≥ log₂D`, `1/γ ≤ log₃(1+D⁻²)`; `r/r' ≥ 1`.

### `growth_printed_false`
```lean
/-- The lower bound in (4), printed for all `r > r'`, fails for `r > π`, where the balls are the
whole sphere. -/
theorem growth_printed_false {μ : Measure (Sph d)} [IsFiniteMeasure μ] (h0 : μ ≠ 0) (A : ℝ≥0)
    {γ : ℝ} (hγ : 0 < γ) : ¬ ∀ (u : Sph d) (r r' : ℝ), 0 < r' → r' < r →
      ENNReal.ofReal ((r / r') ^ (1 / γ)) * μ (cap u r') ≤ A * μ (cap u r)
```

`r' = 4`, `r → ∞`: both caps are the sphere, `(r/4)^{1/γ}μ(univ) ≤ Aμ(univ)` for all `r > 4`: false, as `0 < μ(univ) < ∞`. (The sphere is not empty: `d+1 ≥ 1`.)

## Implementation notes

* The doubling constant is first replaced by `D₁ = max D 1`, so the cases `μ = 0` and `D = 0` need
  no separate argument. The constants are `A = 2 D₁` and `γ = log₂ D₁ + 1 / log₃ (1 + D₁⁻²)`.
* `exists_growth` is split into `measure_cap_le_rpow` (upper bound, any `γ ≥ log₂ D`),
  `pow_mul_measure_cap_le` (iterated reverse doubling) and `rpow_mul_measure_cap_le` (lower bound,
  any `γ` with `1 / γ ≤ log₃ (1 + D⁻²)`).
* NOTEBOOK: the lower bound of inequality (4) is false, as printed, for `r > π`; see
  `growth_printed_false`, proved with `r' = 4` and `r = 4 (A + 2)^γ` (no limit is needed).
