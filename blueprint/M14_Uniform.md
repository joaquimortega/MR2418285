# M14 Uniform — `EquivalentNorms/Uniform.lean`
Depends on: M03, M04, M13, Mathlib `Analysis.Complex.JensenFormula`. Paper: Theorem 3.1 and the remark after it.


### `log_norm_eval_le`
```lean
/-- **Inequality (14)**: for a polynomial `q` with `|q| ≤ 1` on the unit circle and `|q| ≤ m` on
the set of the `e^{iθ}`, `θ ∈ T`, `log |q(x)|` is at most `log m` times the harmonic measure of
this set. -/
theorem log_norm_eval_le (q : ℂ[X]) (h1 : ∀ θ : ℝ, ‖q.eval (Complex.exp (θ * Complex.I))‖ ≤ 1)
    {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioo 0 Real.pi) {m : ℝ}
    (hq : ∀ θ ∈ T, ‖q.eval (Complex.exp (θ * Complex.I))‖ ≤ m) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hqx : q.eval (x : ℂ) ≠ 0) : Real.log ‖q.eval (x : ℂ)‖ ≤
      (2 * Real.pi)⁻¹ * (∫ θ in T, (1 - x ^ 2) / (1 - 2 * x * Real.cos θ + x ^ 2)) *
        Real.log m
```

`P(θ) = (1-x²)/(1-2x cos θ+x²) = Re((e^{iθ}+x)/(e^{iθ}-x)) > 0`. Poisson–Jensen: `log|q(x)| ≤ (2π)⁻¹∫_0^{2π}P(θ)log|q(e^{iθ})|dθ`: `MeromorphicOn.log_norm_meromorphicTrailingCoeffAt` (`Mathlib.Analysis.Complex.JensenFormula`), with `poissonKernel 0 x` and `circleAverage`; the zeros enter with the terms `-log ‖canonicalFactor 1 a x‖ ≤ 0`; integrability `MeromorphicOn.circleIntegrable_log_norm`. `log|q(e^{iθ})| ≤ 0` everywhere, and `≤ log m` on `T` where `q(e^{iθ}) ≠ 0`, that is, except on a finite set (where Lean has `log 0 = 0`). As `P ≥ 0`: `≤ (2π)⁻¹log m∫_T P`. (If `m ≤ 0`, `T` is finite and the bound is `0`.)

### `exists_large_of_isTrig`
```lean
/-- **The one-dimensional case**: a trigonometric polynomial of degree at most `L` that has its
maximum modulus at `0` is not small on all of a subset of `(0, r/L)` of positive density. -/
theorem exists_large_of_isTrig {r η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧
    ∀ L : ℕ, 1 ≤ L → ∀ f : ℝ → ℂ, IsTrig L f → (∀ t, ‖f t‖ ≤ ‖f 0‖) →
      ∀ T ⊆ Ioo 0 (min (r / L) Real.pi), MeasurableSet T → ENNReal.ofReal (η / L) ≤ volume T →
        ∃ t ∈ T, c * ‖f 0‖ ≤ ‖f t‖
```

If `f(0) = 0`, any `t ∈ T` (nonempty). Normalize `|f(0)| = 1`. `f(t) = e^{-iLt}q(e^{it})`, `deg q ≤ 2L`, `|q| ≤ 1` on the circle, `|q(1)| = 1`.
1. `|q'| ≤ 8L` on the closed disc (`norm_eval_derivative_le`). With `x = 1 - 1/(16L)`: `|q(x)| ≥ 1/2`. (The paper takes `1-1/(4L)` with the sharp Bernstein constant.)
2. For `θ ∈ (0,r/L)`: `1-2x cos θ+x² ≤ (1-x)²+θ² ≤ (1/256+r²)/L²` and `1-x² ≥ 1-x = 1/(16L)`, so `(2π)⁻¹∫_TP ≥ (2π)⁻¹(η/L)·L/(16(1/256+r²)) = α(r,η) > 0`.
3. Suppose `|f| < c` on `T`, `c < 1`. By `log_norm_eval_le`, `-log 2 ≤ α log c`, so `c ≥ 2^{-1/α}`. So `c = ½·2^{-1/α}` works.

### `exists_iSup_le_of_denseBound`
```lean
/-- **Theorem 3.1**, quantitative. -/
theorem exists_iSup_le_of_denseBound (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0, ∀ (L : ℕ) (E : Set (Sph d)), MeasurableSet E → DenseBound (surface d) r ρ L E →
      ∀ Q ∈ polySpace d L, ⨆ u, ‖Q u‖ₑ ≤ C * ⨆ u ∈ E, ‖Q u‖ₑ
```

`L = 0`: `Q` is constant, `E` is not empty as `ρσ(univ) ≤ σ(E)`. `L ≥ 1`: `|Q(z)| = ‖Q‖`, `δ = min(r/L, π)`. `σ(E ∩ cap z δ) ≥ ρσ(cap z δ)` (if `r/L > π`, `cap z π` is everything except the antipodal point, a null set, `surface_singleton`). `exists_direction`: `T = {t ∈ (0,δ) | rot h t z ∈ E}`, measurable, `|T| ≥ cρδ ≥ cρ min(r,π)/L`. `f(t) = Q(rot h t z)` is `IsTrig L`, `|f| ≤ |f(0)|`. `exists_large_of_isTrig`: some `t ∈ T` with `c'‖Q‖ ≤ |Q(rot h t z)| ≤ sup_E|Q|`.

### `theorem3_1`
```lean
/-- **Theorem 3.1.** Relatively dense sequences are `L^∞`-Logvinenko–Sereda. -/
theorem theorem3_1 (hd : 1 ≤ d) {E : ℕ → Set (Sph d)} (hE : ∀ L, MeasurableSet (E L))
    (hdense : IsRelDense (surface d) E) :
    ∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L, ⨆ u, ‖Q u‖ₑ ≤ C * ⨆ u ∈ E L, ‖Q u‖ₑ
```
 Immediate.

### `theorem3_1_converse_false`
```lean
/-- **Remark after Theorem 3.1**: the converse is false, there are finite sets with the comparison
property. -/
theorem theorem3_1_converse_false (hd : 1 ≤ d) : ∃ E : ℕ → Set (Sph d), (∀ L, (E L).Finite) ∧
    (∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L, ⨆ u, ‖Q u‖ₑ ≤ C * ⨆ u ∈ E L, ‖Q u‖ₑ) ∧
      ¬ IsRelDense (surface d) E
```

`E_L` a finite `1/(36(L+1))`-net of the sphere (compactness). `|Q(z)| = ‖Q‖`, `v ∈ E_L` near `z`: `|Q(v)| ≥ ‖Q‖ - 18L‖Q‖/(36(L+1)) ≥ ½‖Q‖`; `C = 2`. `σ(E_L) = 0` while `σ(scaledCap) > 0`.

## Implementation notes
* `exists_large_of_isTrig`: the constant is `c = exp(-1/α)`, not `½·2^{-1/α}`; the contradiction is `-log 2 ≤ log ‖p(x)‖ ≤ -1`. The normalisation is `p = f(0)⁻¹ q`.
* Its proof is split into private lemmas: `exists_normalized_polynomial` (the polynomial `p`), `half_le_norm_eval` (step 1), `le_integral_poisson` (step 2); the main proof is step 3.
* "`ρσ(univ) ≤ σ(E)`, so `E ≠ ∅`" (case `L = 0`, and the remark after the theorem) is the private lemma `surface_ne_zero_of_denseBound_zero`.
* `‖w - a‖ ≤ ‖1 - ā w‖` in the disc (the zeros decrease `log |q|`) is Tau Ceti's `norm_sub_lt_norm_one_sub_conj_mul_of_norm_lt_one`.
