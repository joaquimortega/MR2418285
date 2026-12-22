# M05 Jacobi — `EquivalentNorms/Jacobi.lean`
Depends on: `TauCeti.RingTheory.Polynomial.Jacobi.{Basic,Derivative}` (`Polynomial.jacobi`, namespace `Polynomial`). Paper: (3) [Szegő, p. 198], and the facts "Q reaches its maximum in N" and `|P_L(cos θ)| ≲ L^λ` near `π`, used in Proposition 2.1.
Only the upper bound contained in (3) is used in the paper, and only that is proved.

Notation: `α = d/2`, `β = d/2 - 1` (`= λ+1, λ`), `α + β + 1 = d`, `P = P_n`, `x = cos θ`.
Differential equation (`Polynomial.one_sub_X_sq_mul_derivative_derivative_jacobi`): `(1-x²)P'' + (β - α - (α+β+2)x)P' + n(n+d)P = 0`, that is `(1-x²)P'' - (1 + (d+1)x)P' + n(n+d)P = 0`.


## Definitions
```lean
/-- The Jacobi polynomial `P_n^{(1+λ, λ)}`, `λ = (d - 2)/2`, that is, `P_n^{(d/2, d/2-1)}`. -/
def jacobiPoly (d n : ℕ) : ℝ[X] := Polynomial.jacobi ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) n
```

## Statements and proofs

### `natDegree_jacobiPoly_le`
```lean
theorem natDegree_jacobiPoly_le (d n : ℕ) : (jacobiPoly d n).natDegree ≤ n
```
 `natDegree_jacobi_le`.

### `exists_eval_one_jacobiPoly_bounds`
```lean
/-- Size at `1`: `P_n(1) ∼ n^{d/2}`. -/
theorem exists_eval_one_jacobiPoly_bounds (d : ℕ) : ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((d : ℝ) / 2) ≤ (jacobiPoly d n).eval 1 ∧
      (jacobiPoly d n).eval 1 ≤ C * (n : ℝ) ^ ((d : ℝ) / 2)
```

`eval_one_jacobi`: `P(1) = (α+1)(α+2)…(α+n)/n! = ∏_{k=1}^n (1 + α/k)`. Bounds: `a_n = P_n(1) n^{-α}` is bounded above and below by positive constants. Elementary: `x - x²/2 ≤ log(1+x) ≤ x` for `x ≥ 0`, (the lower bound from `Real.le_log_one_add_of_nonneg`: `2x/(x+2) ≤ log(1+x)`), so `log P_n(1) = α H_n + O(∑ α²/k²)`, and `log n ≤ H_n ≤ 1 + log n` (Mathlib: `log_add_one_le_harmonic`, `harmonic_le_one_add_log`). Alternative: `Real.Gamma` and Mathlib's `Real.GammaSeq` limit gives convergence of `a_n` to `1/Γ(α+1) > 0`, and a convergent positive sequence with positive limit is bounded above and below.

### `exists_abs_eval_neg_one_jacobiPoly_le`
```lean
/-- Size at `-1`: `|P_n(-1)| ≲ n^λ`. -/
theorem exists_abs_eval_neg_one_jacobiPoly_le (hd : 1 ≤ d) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(jacobiPoly d n).eval (-1)| ≤ C * (n : ℝ) ^ ((d : ℝ) / 2 - 1)
```

`eval_neg_one_jacobi`: `|P(-1)| = ∏_{k=1}^n (1 + β/k)`, `β ≥ -1/2`; each factor is positive, and `log(1+β/k) ≤ β/k`. If `β ≥ 0` use `H_n ≤ 1 + log n`; if `β < 0` (only `d = 1`) use `H_n ≥ log n`.

### `abs_eval_jacobiPoly_le_eval_one`
```lean
/-- `P_n` attains the maximum of its absolute value on `[-1, 1]` at `1`. -/
theorem abs_eval_jacobiPoly_le_eval_one (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(jacobiPoly d n).eval x| ≤ (jacobiPoly d n).eval 1
```

### `abs_eval_jacobiPoly_le_abs_eval_neg_one`
```lean
/-- On `[-1, -1/d]` the maximum of `|P_n|` is attained at `-1`. -/
theorem abs_eval_jacobiPoly_le_abs_eval_neg_one (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : -1 ≤ x)
    (hx' : x ≤ -1 / d) : |(jacobiPoly d n).eval x| ≤ |(jacobiPoly d n).eval (-1)|
```

`n = 0`: `P = 1`. Let `n ≥ 1` and `f(x) = P² + (1-x²)P'²/(n(n+d))`. By the differential equation `f' = 2P'(P + ((1-x²)P'' - xP')/(n(n+d))) = 2P'·((1+(d+1)x)P' - xP')/(n(n+d)) = 2(1 + d x)P'²/(n(n+d))`. So `f` decreases on `[-1,-1/d]` and increases on `[-1/d,1]`, and `P² ≤ f`, `f(±1) = P(±1)²`. This gives the second theorem, and `|P| ≤ max(P(1), |P(-1)|)`. Finally `|P(-1)| = ∏(1+β/k) ≤ ∏(1+α/k) = P(1)`.
Keep from this proof, as a private lemma: `√(1-x²)|P'(x)| ≤ √(n(n+d)) P(1)` for all `x ∈ [-1,1]`, and with `|P(-1)|` instead of `P(1)` for `x ≤ -1/d`. For `v(θ) = P(cos θ)` it says `|v'(θ)| ≤ (n+d) P(1)`, resp. `(n+d)|P(-1)|`.

### `exists_abs_eval_cos_jacobiPoly_le`
```lean
/-- **Szegő's estimate**, the upper bound contained in (3):
`|P_n(cos θ)| ≤ C n^{-1/2} (sin (θ/2))^{-λ-3/2} (cos (θ/2))^{-λ-1/2}` for `c/n ≤ θ ≤ π - c/n`. -/
theorem exists_abs_eval_cos_jacobiPoly_le (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ θ : ℝ, c / n ≤ θ → θ ≤ Real.pi - c / n → |(jacobiPoly d n).eval (Real.cos θ)| ≤
      C * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.sin (θ / 2) ^ (-(((d : ℝ) + 1) / 2)) *
        Real.cos (θ / 2) ^ (-(((d : ℝ) - 1) / 2))
```

Szegő, Theorem 7.32.2 and §7.31 (Sonin). Let `N = n + d/2` and `u(θ) = sin(θ/2)^{α+1/2} cos(θ/2)^{β+1/2} P(cos θ)`, `α+1/2 = (d+1)/2`, `β+1/2 = (d-1)/2`. Then `u'' + φu = 0` on `(0,π)`,
`φ(θ) = N² + (1/4-α²)/(4 sin²(θ/2)) + (1/4-β²)/(4 cos²(θ/2))`.
Derivation: let `A = α+½`, `B = β+½`, `g = sin(θ/2)^A cos(θ/2)^B`, `w = g'/g = ½(A cot(θ/2) - B tan(θ/2))`. The equation of `v` is `v'' + 2w v' + n(n+d)v = 0`, so `u = gv` has `u'' = g(v'' + 2w v' + (w' + w²)v) = -(n(n+d) - w' - w²)u`. With `w' = -¼(A/sin² + B/cos²)`, `w² = ¼(A²/sin² + B²/cos² - (A+B)²)`, `A + B = d`, `A-A² = ¼-α²`, `B-B² = ¼-β²`, this is `φ`. ( with `v = P(cos θ)`, the equation of `P` becomes `v'' + ((α+1/2)cot(θ/2) - (β+1/2)tan(θ/2)) v' + n(n+d) v = 0`.)
**Case `d = 1`** (`α = 1/2`, `β = -1/2`): `φ = N²` is constant, step 1 is not needed, and `E = u² + u'²/N²` is constant on `(0,π)`. Evaluate it at `θ₁ = 1/n ∈ (0,π)`: `|u(θ₁)| = sin(θ₁/2)|P| ≤ P(1)/(2n)`, and `u' = ½cos(θ/2)P + sin(θ/2)v'` gives `|u'(θ₁)| ≤ ½P(1) + (n+1)P(1)/(2n) ≤ (3/2)P(1)`. As `P(1) ≤ C n^{1/2}`, `E ≤ C/n`. State it as a private lemma, used again in the last theorem:
`private theorem exists_abs_eval_cos_jacobiPoly_one_mul_sin_le : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Ioo 0 Real.pi, |(jacobiPoly 1 n).eval (Real.cos θ)| * Real.sin (θ / 2) ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ)`.
**Case `d ≥ 2`**: steps 1–3.
1. Choice of `c`: `sin(θ/2) ≥ θ/π` on `[0,π]` and `cos(θ/2) = sin((π-θ)/2) ≥ (π-θ)/π`. If `θ, π-θ ≥ c/n` with `c² ≥ π²(α²+β²+1)`, then `N²/2 ≤ φ ≤ 2N²`. (If `2c/n > π` there is no `θ`; `c` depends only on `d`.)
2. `E(θ) = u² + u'²/φ`. `E' = 2uu' + 2u'u''/φ - φ'u'²/φ² = -φ'u'²/φ²`. And `φ' = ((α²-1/4)/4) cos(θ/2)/sin³(θ/2) - ((β²-1/4)/4) sin(θ/2)/cos³(θ/2)`. As `α ≥ 1/2`, the first coefficient is `≥ 0`. If `β² ≤ 1/4`, `φ' ≥ 0`. Otherwise `φ'(θ) ≥ 0 ↔ tan⁴(θ/2) ≤ (α²-1/4)/(β²-1/4)`, so there is `θ₀` with `φ' ≥ 0` before and `φ' ≤ 0` after. In all cases `E` decreases and then increases on `I = [c/n, π-c/n]`, so `u² ≤ E ≤ max(E(c/n), E(π-c/n))`.
3. `E` at the ends is `≤ C/n`. At `θ₁ = c/n`: `sin(θ₁/2) ≤ c/(2n)`, so `|u| ≤ (c/2n)^{α+1/2} P(1) ≤ C n^{-α-1/2} n^α = C n^{-1/2}`. `u' = [½(α+1/2)cot(θ/2) - ½(β+1/2)tan(θ/2)]u + sin(θ/2)^{α+1/2}cos(θ/2)^{β+1/2} v'`; the bracket is at most `C n` in absolute value on `I`, and `|v'| ≤ (n+d)P(1)`. So `|u'| ≤ C n^{1/2}`, `u'²/φ ≤ C/n`. At `θ₂ = π - c/n`: the same with `cos(θ₂/2) ≤ c/(2n)`, `|P| ≤ |P(-1)| ≤ C n^β` and `|v'| ≤ (n+d)|P(-1)|`, valid if `cos θ₂ ≤ -1/d`. If `cos θ₂ > -1/d` then `n` is bounded by a constant that depends on `d` (as `c/n` is bounded below), and the bound `|P| ≤ P(1) ≤ C` is enough for the statement for these `n`: `n^{-1/2} sin^{-…} cos^{-…} ≥ n^{-1/2}`.
So `|u| ≤ C n^{-1/2}` on `I`, which is the statement (`Real.rpow_neg`; `sin`, `cos > 0`).

### `exists_abs_eval_cos_jacobiPoly_mul_le`
```lean
/-- The three regions together: `|P_n(cos θ)| ≤ C P_n(1) / (1 + n θ)` on `[0, π]`. -/
theorem exists_abs_eval_cos_jacobiPoly_mul_le (hd : 1 ≤ d) : ∃ C : ℝ, ∀ n : ℕ, ∀ θ : ℝ, 0 ≤ θ →
    θ ≤ Real.pi → |(jacobiPoly d n).eval (Real.cos θ)| * (1 + n * θ) ≤
      C * (jacobiPoly d n).eval 1
```

`n = 0` trivial (`P = 1`, `1 + 0`). Let `n ≥ 1`, `c` from Szegő's estimate.
* `θ ≤ c/n`: `|P| ≤ P(1)` and `1 + nθ ≤ 1 + c`.
* `c/n ≤ θ ≤ π - c/n`: `sin(θ/2) ≥ θ/π`, and `cos(θ/2) ≥ (π-θ)/π`. `n^{-1/2} (θ/π)^{-(d+1)/2} cos(θ/2)^{-(d-1)/2}`: if `θ ≤ π/2`, `cos(θ/2) ≥ 1/2` and `|P| ≤ C n^{-1/2}θ^{-(d+1)/2} = C n^{d/2}(nθ)^{-(d+1)/2} ≤ C' n^{d/2}(nθ)^{-1}`, as `nθ ≥ c` and `(d+1)/2 ≥ 1`. If `θ ≥ π/2`, `sin(θ/2) ≥ 1/2` and `cos(θ/2) ≥ c/(πn)`, so `|P| ≤ C n^{-1/2} n^{(d-1)/2} = C n^{d/2-1}`, while `1 + nθ ≤ 5n`.
* `θ ≥ π - c/n`, `d ≥ 2`: if `cos θ ≤ -1/d`, `|P| ≤ |P(-1)| ≤ C n^{d/2-1}`, `1+nθ ≤ 5n`. Otherwise `n ≤ n₀(d)` and `|P|(1+nθ) ≤ P(1)(1+n₀π)`.
* `θ ≥ π - c/n`, `d = 1`: by the case `d = 1` above, `|P| ≤ C n^{-1/2}/sin(θ/2) ≤ 2C n^{d/2-1}` for `π/2 ≤ θ < π`, and at `π` by continuity; `1+nθ ≤ 5n`.
Then `n^{d/2} ≤ C P(1)`.

## Implementation notes

The code is in three files: `Jacobi/Basic.lean` (definition, sizes at `± 1`, Sonin's function and the
maximum theorems), `Jacobi/Sonin.lean` (the energy argument for `d ≥ 2`) and `Jacobi.lean` (Szegő's
estimate and the bound on `[0, π]`).

* SIMPLIFICATION: the sizes at `1` and `-1` both come from one two-sided bound for
  `(a + 1)_n / n!`, `a > -1`, obtained from Euler's limit formula for `1 / Γ`
  (`Complex.tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial` of Tau Ceti). No estimate of
  logarithms or harmonic numbers is used.
* Sonin's function is `sonin d n x = n (n + d) P² + (1 - x²) P'²`, that is, `n (n + d) f`. The bound
  for `√(1 - x²) P'` kept from its monotonicity is the public lemma `bounds_of_sonin_le`.
* Szegő's estimate, `d = 1`: the energy is constant on `ℝ` and is evaluated at `θ = 0`, not at
  `θ = 1/n`.
* Szegő's estimate, `d ≥ 2`: `g` does not appear; the energy is `g² (v² + z²/φ)` with
  `v = P(cos θ)` and `z = v' + (g'/g) v`. The point `θ₀` is not used: `φ' ≥ 0` at `θ` implies
  `φ' ≥ 0` before `θ`. The result of this step is `sq_eval_jacobiPoly_cos_le_max_endpoints`.
  The condition on `c` is `c = π (d + 1)`, and the case of bounded `n` is `n < 3 (d + 1)`.
* Bound on `[0, π]`: for `d = 1` there is no splitting into regions; the case `d = 1` of the energy
  argument, `|P(cos θ)| sin (θ/2) ≤ P(1)/(2n)`, gives the bound on all of `[0, π]`.
