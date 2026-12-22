# M21 WeightedUniform — `EquivalentNorms/WeightedUniform.lean`
Depends on: M08, M14, M20. Paper: Corollary 3.3. Order of the constants: `δ` (from `ρ`), then the constant `C₁` of Theorem 3.1 for `E*`, then `ε`.


## Definitions
```lean
/-- **The regularized set `E*_L`**: the union of the caps `B(v, ε/L)` in which `E` has density at
least `δ`. If `E` is relatively dense, so is `E*`, with constants that do not depend on `ε`. -/
def goodCaps (E : Set (Sph d)) (ε : ℝ) (δ : ℝ≥0) (L : ℕ) : Set (Sph d) :=
  ⋃ v ∈ {v : Sph d | δ * surface d (cap v (ε / L)) ≤ surface d (E ∩ cap v (ε / L))}, cap v (ε / L)
```

## Statements and proofs

### `exists_denseBound_goodCaps`
```lean
theorem exists_denseBound_goodCaps (hd : 1 ≤ d) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ δ ρ' : ℝ≥0, 0 < δ ∧ 0 < ρ' ∧ ∀ r ε : ℝ, 0 < ε → ε ≤ r → ∀ L : ℕ, 1 ≤ L →
      ∀ E : Set (Sph d), DenseBound (surface d) r ρ L E →
        DenseBound (surface d) (2 * r) ρ' L (goodCaps E ε δ L)
```

Let `D` be the doubling constant of `σ`, `B = cap u (r/L)`. Let `x_i` be a maximal subset of `(E∩B)\E*` with mutual geodesic distances `≥ ε/L` (finite by compactness). `x_i ∉ E*`, so `σ(E∩cap x_i (ε/L)) < δσ(cap x_i (ε/L))`. These caps cover `(E∩B)\E*`; the caps of radius `ε/(2L)` are disjoint and contained in `cap u (2r/L)`. So `σ((E∩B)\E*) ≤ δD∑σ(cap x_i (ε/2L)) ≤ δD²σ(B) ≤ ½ρσ(B)` for `δ = ρ/(2D²)`. So `σ(E*∩cap u (2r/L)) ≥ ½ρσ(B) ≥ ρ/(2D) σ(cap u (2r/L))`. `E*` is open. The paper covers the sphere by the caps and separates good and bad ones (its estimate needs a repair, NOTEBOOK 11).

### `exists_enorm_mul_average_le`
```lean
/-- The core of Corollary 3.3: the average of `ω` at the scale `1/L` in place of `ω`. -/
theorem exists_enorm_mul_average_le (hd : 1 ≤ d) (hw : IsWeight w) (h : IsRHInfty w) {r : ℝ}
    (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) : ∃ C : ℝ≥0, ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d),
      MeasurableSet E → DenseBound (surface d) r ρ L E → ∀ Q ∈ polySpace d L, ∀ u : Sph d,
        ‖Q u‖ₑ * regDensity (weightMeasure w) L u ≤
          C * essSup (fun v ↦ ‖Q v‖ₑ * w v) ((surface d).restrict E)
```

If `ω dσ = 0`, trivial. It is doubling (`IsRHInfty.isAInfty`). `R ∈ Π_L`, `R ∼ ω_L` (`exists_polynomial_equiv_regDensity`, `p = 1`), `M = QR ∈ Π_{2L}`.
1. `E*` is dense with constants `(2r,ρ')` at `L`, so `(4r,ρ')` at `2L` (`DenseBound.two_mul`). `exists_iSup_le_of_denseBound`: `‖M‖ ≤ C₁sup_{E*}|M|`, `C₁` independent of `ε`. Let `M ≠ 0`; choose `y ∈ E*` with `|M(y)| ≥ ‖M‖/(2C₁)` (the supremum need not be attained), `y ∈ cap v (ε/L)`, `v` good.
2. On `cap v (ε/L)`: `|M| ≥ |M(y)|-18·2L·(2ε/L)‖M‖ ≥ ‖M‖/(4C₁)` for `ε = min(r, 1, 1/(288C₁))`, `C₁ ≥ 1`.
3. There `|Q|ω_L ≥ c‖M‖`, and `ω_L ∼ ω_L(v)` (`exists_regDensity_le`), so `|Q| ≥ c‖M‖/ω_L(v)`. With `S` the essential supremum over `E`: `c‖M‖ω_L(v)⁻¹ω(E∩cap) ≤ ∫_{E∩cap}|Q|ω dσ ≤ Sσ(cap)`. `A_∞`: `ω(E∩cap) ≥ c(δ)ω(cap) ≥ c(δ,ε)ω(B(v,1/L))`; and `σ(cap) ≤ σ(B(v,1/L))` up to a constant. So `‖M‖ ≤ CS`.
4. `|Q(u)|ω_L(u) ≤ C|M(u)|`.

### `corollary3_3`
```lean
/-- **Corollary 3.3**, with essential suprema: for a relatively dense sequence and `ω ∈ RH_∞`,
`ess sup |Q| ω ≤ C ess sup_{E_L} |Q| ω` for all `Q ∈ Π_L`. -/
theorem corollary3_3 (hd : 1 ≤ d) (hw : IsWeight w) (h : IsRHInfty w) {E : ℕ → Set (Sph d)}
    (hE : ∀ L, MeasurableSet (E L)) (hdense : IsRelDense (surface d) E) :
    ∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L, essSup (fun u ↦ ‖Q u‖ₑ * w u) (surface d) ≤
      C * essSup (fun u ↦ ‖Q u‖ₑ * w u) ((surface d).restrict (E L))
```

`L ≥ 1`: `ω ≤ Cω_L` a.e.: cover the sphere by finitely many caps `cap u_i (1/L)`; on each, a.e., `ω(v) ≤ Cω(cap)/σ(cap) ≤ C'ω_L(v)` (doubling). `L = 0`: `DenseBound.one_of_zero` and `Π_0 ⊆ Π_1` : apply the core at `L = 1` with `(4, ρ)`, and for `L ≥ 1` with `(r, ρ)`; `C` is the maximum.

### `corollary3_3_sup`
```lean
/-- **Corollary 3.3**, with suprema: if inequality (13) holds at every point, then
`sup |Q| ω ≤ C sup_{E_L} |Q| ω` for all `Q ∈ Π_L`. -/
theorem corollary3_3_sup (hd : 1 ≤ d) (hw : IsWeight w)
    (h : ∃ C : ℝ≥0, ∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ v ∈ cap u δ,
      surface d (cap u δ) * w v ≤ C * weightMeasure w (cap u δ))
    {E : ℕ → Set (Sph d)} (hE : ∀ L, MeasurableSet (E L)) (hdense : IsRelDense (surface d) E) :
    ∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L,
      ⨆ u, ‖Q u‖ₑ * w u ≤ C * ⨆ u ∈ E L, ‖Q u‖ₑ * w u
```

The hypothesis implies `IsRHInfty` and `ω(u) ≤ Cω_L(u)` at every point; `ess sup_E ≤ sup_E`.

## Implementation notes
* `exists_denseBound_goodCaps`: the maximal separated set comes from Zorn's lemma and is countable (finiteness is not used); `D` is replaced by `max D 1`.
* `exists_enorm_mul_average_le`: steps 1 and 2 are `exists_goodCap_le_norm`; step 3 is split into `enorm_le_mul_of_le_norm_mul` (lower bound for `|Q|`), `regDensity_mul_surface_cap_le` (doubling, `ω_L(v)σ(cap) ≤ D^kω(cap)` with `2 < 2^kε`) and `enorm_le_of_good` (the `A_∞` condition); step 4 is `enorm_mul_le_enorm_mul`.
* "`ω_L ∼ ω_L(v)` at distance `≤ 1/L`" is the private lemma `exists_regDensity_le_of_dist_le`, used in the core estimate and in `exists_le_regDensity`.
