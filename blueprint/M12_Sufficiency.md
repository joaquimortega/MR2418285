# M12 Sufficiency — `EquivalentNorms/Sufficiency.lean`
Depends on: M08, M09, M11. Paper: Proposition 2.2 (Luecking's argument).


## Definitions
```lean
/-- The set `A` of D. H. Luecking: the points `z` where `|h|^p` is at least `ε` times its mean
over the ball of radius `s` of `ℝ^{d+1}`. -/
def lueckingSet (p : ℝ) (ε : ℝ≥0) (s : ℝ) (h : (𝔼 d) → ℂ) : Set (Sph d) :=
  {z | ε * ⨍⁻ x in ball (z : 𝔼 d) s, ‖h x‖ₑ ^ p ≤ ‖h z‖ₑ ^ p}
```

## Statements and proofs

### `exists_lintegral_compl_lueckingSet_le`
```lean
/-- **Most of the norm is concentrated on `A`.** -/
theorem exists_lintegral_compl_lueckingSet_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (r : ℝ) :
    ∃ C : ℝ≥0, ∀ L : ℕ, 1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ,
      q.laplacian = 0 → q.totalDegree ≤ L → ∀ ε : ℝ≥0,
        ∫⁻ u in (lueckingSet p ε (r / L) (evalE q))ᶜ, ‖evalSph d q u‖ₑ ^ p ∂(surface d) ≤
          C * ε * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d)
```

`s = r/L`, `h = evalE q`. Off the set, `|h(z)|^p ≤ ε m(B(z,s))⁻¹∫_{B(z,s)}|h|^p dm`. Integrate in `dσ(z)` and use Tonelli: `≤ ε m(B_s)⁻¹ ∫_{|1-‖x‖|<s} |h(x)|^p σ{z : ‖z-x‖ < s} dm(x)`. If `σ{…} ≠ 0` it is contained in a ball `B(z₀,2s)` of the sphere, so it is `≤ C s^d` (`exists_surface_ball_bounds` for `2s ≤ 2`, total mass otherwise). `m(B_s) = c s^{d+1}`. So the bound is `ε C s⁻¹ ∫_shell |h|^p dm ≤ ε C (L/r) C' L⁻¹ ∫|q|^p dσ` by `exists_lintegral_shell_le`.

### `exists_lsBound_of_dense_ball`
```lean
/-- **Proposition 2.2** for one set and one degree, in chordal balls. -/
theorem exists_lsBound_of_dense_ball (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (D : ℝ≥0) {r : ℝ}
    (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) : ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      MDoubling D μ → ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d),
        (∀ u : Sph d, ρ * μ (ball u (r / L)) ≤ μ (E ∩ ball u (r / L))) → LSBound p μ C L E
```

`μ = 0` is trivial. Let `Q ∈ Π_L`; `R ∈ Π_L` with `R^p ∼ μ_L` (`exists_polynomial_equiv_regDensity`), `M = QR ∈ Π_{2L}`, `q` its harmonic extension, of degree `≤ 2L`, `h = evalE q`.
`E` and `A` need not be measurable: `lintegral_union_le` for `A ∪ Aᶜ`; `setLIntegral_mono` with the measurable majorants `z ↦ ε⨍_{B(z,s)}|h|^p` and `z ↦ μ(B(z,s))⁻¹∫_{E∩B(z,s)}|M|^p dμ` (Tonelli, `measurable_measure_ball`); `∫⁻_{E∩B} f dμ = ∫⁻ 1_B f d(μ.restrict E)` for every `E`, and Tonelli for `σ` and `μ.restrict E`.
1. `∫|Q|^p dμ ≤ C∫|Q|^pμ_L dσ ≤ C∫|M|^p dσ` (`exists_lintegral_regDensity_equiv`).
2. The previous lemma with `L' = 2L` and `r' = 4r`: the averaging radius is `4r/(2L) = 2r/L`. Take `ε = 1/(2(C+1))`; as `∫|M|^p dσ < ∞`, `∫|M|^p dσ ≤ 2∫_A|M|^p dσ`, `A = lueckingSet p ε (2r/L) h`.
3. For `z ∈ A`, `exists_key_estimate` with `s = r/L ≤ r`: `|M(z)|^p μ(B(z,s)) ≤ C∫_{E∩B(z,s)}|M|^p dμ`.
4. Divide by `μ(B(z,s)) ∈ (0,∞)`, integrate in `dσ(z)`, Tonelli: `∫_A|M|^p dσ ≤ C∫_E|M(v)|^p [∫_{B(v,s)}dσ(z)/μ(B(z,s))] dμ(v)`. (`MDoubling.lintegral_indicator_div_measure_ball_le` is the same computation.) For `z ∈ B(v,s)`, `μ(B(v,s)) ≤ Dμ(B(z,s))`, so the bracket is `≤ Dσ(B(v,s))/μ(B(v,s)) ≤ C_r σ(B(v,1/L))/μ(B(v,1/L)) = C_r μ_L(v)⁻¹` (doubling of `μ` and size of the balls, `r` fixed). And `|M(v)|^p = |Q(v)|^pR(v)^p ≤ C|Q(v)|^pμ_L(v)`. So `∫_A|M|^p dσ ≤ C∫_E|Q|^p dμ`.

### `proposition2_2`
```lean
/-- **Proposition 2.2**, quantitative: if `μ(E ∩ B(u, r/L)) ≥ ρ μ(B(u, r/L))` for all `u`, then `∫
|Q|^p dμ ≤ C ∫_E |Q|^p dμ` for all `Q ∈ Π_L`, where `C` depends only on `d`, `p`, `r`, `ρ` and the
doubling constant. -/
theorem proposition2_2 (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (D : ℝ≥0) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0}
    (hρ : 0 < ρ) : ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], IsDoubling D μ →
      ∀ (L : ℕ) (E : Set (Sph d)), DenseBound μ r ρ L E → LSBound p μ C L E
```

`L ≥ 1`: let `D' = max D 1`; apply the previous theorem with the doubling constant `D²` (`IsDoubling.mDoubling`) and the density `ρ/D' > 0` (`DenseBound.ball` gives `ρμ(ball) ≤ Dμ(E∩ball)`); these are fixed before `μ`. `L = 0`: `Q` is constant (`exists_eq_const_of_mem_polySpace_zero`) and `ρμ(univ) ≤ μ(E)`: `C = ρ⁻¹`. Take the maximum.

## Implementation notes
* `exists_lintegral_compl_lueckingSet_le` holds for every real `r`: if `r ≤ 0` the balls are empty
  and `lueckingSet` is the whole sphere.
* The two exchanges of integrals are `TauCeti.lintegral_mul_setLIntegral_eq`, with measurability
  from `TauCeti.measurable_setLIntegral_of_measurableSet`.
* The size of the balls of `σ` is bounded for every radius by one constant
  (`exists_surface_ball_le`), and the balls of radii `r/L` and `1/L` are compared by doubling of `σ`.
* Step 2 is `exists_lintegral_le_two_mul_lueckingSet`; steps 3 and 4 are
  `setLIntegral_le_of_measure_ball_mul_le` followed by the bound for the bracket.
