# M10 ZeroSet — `EquivalentNorms/ZeroSet.lean`
Depends on: `TauCeti…Harmonic.Analytic` (`HarmonicOnNhd.analyticOnNhd`), Mathlib `Besicovitch.ae_tendsto_measure_inter_div`. Paper: end of the proof of Proposition 2.2 ("we want to show that supp τ cannot lie on a real analytic submanifold (the worst case)"). **Repair of a gap**: the zero set of `f` need not be a submanifold.


## Definitions
```lean
/-- The sphere of curvature `κ` through the origin with normal vector `N` there (a hyperplane if
`κ = 0`). -/
def quadric (N : 𝔼 d) (κ : ℝ) : Set (𝔼 d) := {y | 2 * inner ℝ y N + κ * ‖y‖ ^ 2 = 0}
```

## Statements and proofs

### `exists_ball_ne_zero_of_analyticOnNhd`
```lean
/-- **Zeros of analytic functions are porous points.** If `g` is analytic on a connected set
`Ω` of a normed space and `g ≠ 0` somewhere, then near a point `x` of `Ω`, at every
small scale `s`, there is a ball of radius `c s` at distance at most `s` from `x` where `g` has no
zeros. -/
theorem exists_ball_ne_zero_of_analyticOnNhd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℂ} {Ω : Set F} (hc : IsPreconnected Ω)
    (hg : AnalyticOnNhd ℝ g Ω) {w₀ x : F} (hw₀ : w₀ ∈ Ω) (hne : g w₀ ≠ 0) (hx : x ∈ Ω) :
    ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∃ y, dist y x ≤ s ∧
      ∀ z ∈ ball y (c * s), g z ≠ 0
```

`g` is analytic at `x`, `g(x+v) = ∑_k p_k(v,…,v)`. If `p_k(v,…,v) = 0` for all `k`, `v`, then `g = 0` near `x`, and by the identity theorem (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`) `g = 0` on `Ω`: contradiction with `g(w₀) ≠ 0`. Let `k` be the least index with some `e`, `p_k(e,…,e) ≠ 0`; by homogeneity `‖e‖ ≤ 1/2` (if `k = 0`, `e = 0`). `P(v) = p_k(v,…,v)` is continuous, homogeneous of degree `k`: `|P| ≥ a > 0` on `ball e c`, `c ≤ 1/2`. Remainder: `|g(x+v) - P(v)| ≤ B‖v‖^{k+1}` for `‖v‖` small (`HasFPowerSeriesAt.isBigO_sub_partialSum_pow` with `n = k+1`; the lower terms vanish). For `z = x + s v`, `v ∈ ball e c`: `|g(z)| ≥ a s^k - B s^{k+1} > 0` if `s < a/B`. So `y = x + s e`.

### `exists_ball_quadric_ne_zero`
```lean
/-- The same on the quadric, except at the point antipodal to `0`. -/
theorem exists_ball_quadric_ne_zero {N : 𝔼 d} (hN : ‖N‖ = 1) {κ R : ℝ} (hκ : 0 ≤ κ) {f : (𝔼 d) → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball 0 R)) (h0 : f 0 ≠ 0) {x : 𝔼 d}
    (hx : x ∈ quadric N κ) (hxR : ‖x‖ < R) (hxκ : κ * ‖x‖ ≠ 2) :
    ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∃ y ∈ quadric N κ, dist y x ≤ s ∧
      ∀ z ∈ ball y (c * s) ∩ quadric N κ, f z ≠ 0
```

Chart. `W = (ℝ∙N)ᗮ`, `G(w) = (w - (κ‖w‖²/2)N)/(1 + κ²‖w‖²/4)`: `‖G‖² = ‖w‖²/(1+κ²‖w‖²/4)`, `2⟨G,N⟩ = -κ‖w‖²/(1+κ²‖w‖²/4) = -κ‖G‖²`, so `G(w) ∈ quadric`. `G` is analytic. Conversely if `y ∈ quadric`, `κ‖y‖ ≠ 2` (then `κ‖y‖ < 2`: by Cauchy-Schwarz `κ‖y‖² = -2⟨y,N⟩ ≤ 2‖y‖`), let `Ψ(y) = (y + (κ‖y‖²/2)N)/(1 - κ²‖y‖²/4)`: `Ψ(y) ∈ W` and `G(Ψ(y)) = y`; and `Ψ(G(w)) = w`.
`Ω = {w | ‖G(w)‖ < R} = {‖w‖² < R²(1+κ²‖w‖²/4)}` is open and star-shaped about `0`, so preconnected. `g = f ∘ G` is analytic on `Ω`, `g(0) = f(0) ≠ 0`. Let `w_x = Ψ(x) ∈ Ω`. The previous theorem at `w_x`: at scale `s'` a point `w'`, `‖w'-w_x‖ ≤ s'`, `g ≠ 0` on `ball w' (c's')`.
`G` is `2`-Lipschitz… only a local Lipschitz constant `K ≥ 1` of `G` near `w_x` and of `Ψ` near `x` is needed (both are `C¹` there). With `s' = s/K`, `y = G(w')`: `dist y x ≤ s`; and if `z ∈ quadric ∩ ball y (cs)`, `c = c'/K²`, `s` small, then `Ψ(z) ∈ ball w' (c's')`, so `f(z) = g(Ψ(z)) ≠ 0`.

### `measure_zeroSet_eq_zero`
```lean
/-- **The zero set is null.** Let `m` be a locally finite measure carried by the quadric and doubling for
small balls centred at points of the quadric in the ball of radius `5/4`. If `f` is harmonic on a
neighbourhood of the closed unit ball and `f(0) ≠ 0`, then `m` does not charge the zeros of `f` in
the closed unit ball. -/
theorem measure_zeroSet_eq_zero (hd : 1 ≤ d) {N : 𝔼 d} (hN : ‖N‖ = 1) {κ R : ℝ} (hκ : 0 ≤ κ)
    (hR : 1 < R) {f : (𝔼 d) → ℂ} (hf : InnerProductSpace.HarmonicOnNhd f (ball 0 R)) (h0 : f 0 ≠ 0)
    (m : Measure (𝔼 d)) [IsLocallyFiniteMeasure m] (hm : m (quadric N κ)ᶜ = 0) {A : ℝ≥0} {s₁ : ℝ}
    (hs₁ : 0 < s₁) (hdoub : ∀ y ∈ quadric N κ, ‖y‖ ≤ 5 / 4 → ∀ s, 0 < s → s ≤ s₁ →
      m (ball y (2 * s)) ≤ A * m (closedBall y s)) :
    m {y ∈ closedBall 0 1 | f y = 0} = 0
```

Let `F = {y ∈ quadric | ‖y‖ ≤ 1, f y = 0}`; `m` of the complement of the quadric is `0`, so it is enough to see `m F = 0`. Split off the antipodal point `a` (`κ‖a‖ = 2`, then `a = -(2/κ)N` by equality in Cauchy-Schwarz).
(i) `F₁ = {y ∈ F | κ‖y‖ ≠ 2}` (`= F \ {a}`). It is measurable, which is needed to pick a point of `F₁` from `∀ᵐ x ∂m.restrict F₁` (`ae_restrict_mem`): `{y ∈ closedBall 0 1 | f y = 0}` is closed, as `f` is continuous on the closed ball, and the quadric is closed. By Besicovitch, for `m`-a.e. `x ∈ F₁`, `m(F₁ ∩ closedBall x s)/m(closedBall x s) → 1` as `s → 0⁺`; in particular `m(closedBall x s) > 0` for small `s` (otherwise the quotient is `0/0 = 0`). By the previous theorem with scale `s/2` there are `y ∈ quadric`, `dist y x ≤ s/2`, and `ball y (cs/2) ∩ F₁ = ∅`; may assume `c ≤ 1`, so `ball y (cs/2) ⊆ closedBall x s`. For small `s`, `‖y‖ ≤ 5/4`. For `t ≤ s₁`, `hdoub` gives `m(ball y (2t)) ≤ A m(closedBall y t) ≤ A m(ball y (2·(2t/3)))`, as `t < 4t/3`. Iterating, `m(closedBall x s) ≤ m(ball y (2s)) ≤ A^k m(ball y (2(2/3)^k s)) ≤ A^k m(ball y (cs/2))` if `(3/2)^k ≥ 4/c`. So the quotient is `≤ 1 - A^{-k}`: contradiction, unless no such `x` exists, that is `m F₁ = 0`.
(ii) `m {a} = 0`: the same argument with `F₁ = {a}`. The point: a unit vector `e ⟂ N` (`d ≥ 1`), `y = -(1/κ)N + (1/κ)(-cos θ N + sin θ e) ∈ quadric N κ`, `dist y a = (2/κ)sin(θ/2)`; for `κs ≤ 4` choose `sin(θ/2) = κs/4`, so `dist y a = s/2` and `a ∉ ball y (s/4)`.

## Implementation notes

Differences between the final proof and this document.

* Both Besicovitch arguments are one public lemma, `measure_eq_zero_of_porous`: a metric space with
  Besicovitch covering, a locally finite measure, doubling `m (ball y 2s) ≤ A m (closedBall y s)`
  at a set of centres `Q`, and `S` porous at each of its points with holes centred in `Q`. `S` need
  not be measurable. In (i)/(ii) one takes `Q = quadric N κ ∩ closedBall 0 (5/4)`.
* The doubling hypothesis is iterated with ratio `3/4`
  (`m (ball y r) ≤ A m (ball y (3r/4))`), not `2/3`.
* The chart inverse only needs `κ‖y‖ ≠ 2`; Cauchy-Schwarz is not used.
* The antipode (ii): no trigonometry. `y = a - G(s e)` with `G` the chart and `e ⟂ N` a unit vector
  (from `exists_isONPair`) lies in the quadric, and `s/2 ≤ dist y a ≤ s` for `s < 2/κ`. That the
  point with `κ‖y‖ = 2` is unique is `‖z + (2/κ)N‖² = 0`, computed directly.
* Measurability of the zero set is not used.
* Helper lemmas follow the steps: `exists_homogeneous_approx`, `isPreconnected_norm_chart_lt`,
  `analyticOnNhd_comp_chart`, `exists_ball_quadric_ne_zero_of_chart`, `eq_antipode`,
  `exists_mem_quadric_near_antipode`.
* `measure_zeroSet_eq_zero` asks for a locally finite measure, not a finite one.
