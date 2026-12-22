# M03 TrigPoly — `EquivalentNorms/TrigPoly.lean`
Depends on: Mathlib. Paper: Bernstein's inequality, quoted in Proposition 2.1, Theorem 3.1 and Corollary 3.3. The sharp constant `n` is not needed.

`IsTrig n f`: `f(t) = e^{-int} q(e^{it})`, `deg q ≤ 2n`.

## Definitions
```lean
/-- `f` is a trigonometric polynomial of degree at most `n`: `f(t) = e^{-int} q(e^{it})` for a
polynomial `q` of degree at most `2n`. -/
def IsTrig (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ q : ℂ[X], q.natDegree ≤ 2 * n ∧
    ∀ t : ℝ, f t = Complex.exp (-(n * t * Complex.I)) * q.eval (Complex.exp (t * Complex.I))
```

## Statements and proofs

### `IsTrig.const`
```lean
theorem const (n : ℕ) (c : ℂ) : IsTrig n fun _ ↦ c
```
 `q = c X^n`.

### `IsTrig.mono`
```lean
theorem mono (hf : IsTrig n f) (h : n ≤ m) : IsTrig m f
```
 `q X^{m-n}`.

### `IsTrig.add`
```lean
theorem add (hf : IsTrig n f) (hg : IsTrig n g) : IsTrig n (f + g)
```
 Sum of the `q`.

### `IsTrig.mul`
```lean
theorem mul (hf : IsTrig n f) (hg : IsTrig m g) : IsTrig (n + m) (f * g)
```
 Product of the `q`; `natDegree_mul_le`.

### `IsTrig.sum`
```lean
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} (h : ∀ i ∈ s, IsTrig n (F i)) :
    IsTrig n fun t ↦ ∑ i ∈ s, F i t
```
 Induction, or sum of chosen `q_i`.

### `IsTrig.cos`
```lean
theorem cos : IsTrig 1 fun t ↦ (Real.cos t : ℂ)
```
 `q = (X² + 1)/2`.

### `IsTrig.sin`
```lean
theorem sin : IsTrig 1 fun t ↦ (Real.sin t : ℂ)
```
 `q = (X² - 1)/(2i)`.

### `IsTrig.differentiable`
```lean
theorem differentiable (hf : IsTrig n f) : Differentiable ℝ f
```
 Composition of differentiable functions.

### `norm_eval_derivative_le`
```lean
/-- **Bernstein's inequality** for polynomials on the closed unit disc, not with the sharp
constant. -/
theorem norm_eval_derivative_le {n : ℕ} {q : Polynomial ℂ} (hq : q.natDegree ≤ 2 * n) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖q.derivative.eval z‖ ≤ 8 * n * M
```

Case `n = 0`: `q` is constant. Let `n ≥ 1`. `|q| ≤ M` on the unit circle.
1. `|q(z)| ≤ |z|^{2n} M` for `|z| ≥ 1`: the polynomial `q*(z) = z^{2n} q(1/z)` (`Polynomial.reflect (2n) q`, evaluated with `eval₂_reflect_mul_pow` or by hand) has `|q*| ≤ M` on the unit circle, so on the unit disc by the maximum principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`); then `q(z) = z^{2n} q*(1/z)`. Look first in Mathlib and Tau Ceti for a ready statement (growth of a polynomial outside the disc).
2. For `|z₀| = 1`, on the circle `|z - z₀| = 1/n` we have `|z| ≤ 1 + 1/n`, and `|q(z)| ≤ (1+1/n)^{2n} M ≤ e² M ≤ 8 M` (inside the disc by the maximum principle). Cauchy (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`): `|q'(z₀)| ≤ 8 n M`. For `|z| ≤ 1`: the maximum principle for `q'`.

### `IsTrig.norm_deriv_le`
```lean
/-- **Bernstein's inequality** for the uniform norm, with the constant `9 n` instead of the sharp
`n`. -/
theorem norm_deriv_le (hf : IsTrig n f) {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) (t : ℝ) :
    ‖deriv f t‖ ≤ 9 * n * M
```

`f'(t) = -in f(t) + e^{-int} q'(e^{it}) i e^{it}`, so `|f'(t)| ≤ nM + 8nM = 9nM`.

## Implementation notes

* SIMPLIFICATION: in `norm_eval_derivative_le` Cauchy's inequality is applied on the circle of
  radius `1 / n` around any point of the closed unit disc (which lies in `‖z‖ ≤ 1 + 1 / n`), so the
  maximum principle for `q'` is not needed.
