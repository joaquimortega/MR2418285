# M20 Weights — `EquivalentNorms/Weights.lean`
Depends on: M01, M13, M13a, M15. Paper: Definitions 1.6, 3.2 and the remarks after them.


## Definitions
```lean
/-- **Reversed form of `A_∞`**: `ω(E) ≤ B₀ (σ(E)/σ(B))^β ω(B)` for `E ⊆ B`, without quotients. -/
def IsAInftyRev (w : Sph d → ℝ≥0) : Prop :=
  ∃ B₀ : ℝ≥0, ∃ β : ℝ, 0 < β ∧ ∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ E ⊆ cap u δ, MeasurableSet E →
    surface d (cap u δ) ^ β * weightMeasure w E ≤
      B₀ * surface d E ^ β * weightMeasure w (cap u δ)
```

## Statements and proofs

### `IsAInfty.exists_isDoubling`
```lean
/-- An `A_∞` weight defines a doubling measure. -/
theorem IsAInfty.exists_isDoubling (hd : 1 ≤ d) (h : IsAInfty w) :
    ∃ D : ℝ≥0, IsDoubling D (weightMeasure w)
```
 `B = cap u 2δ`, `E = cap u δ` and `σ` doubling.

### `IsAInftyRev.exists_isDoubling`
```lean
/-- The reversed condition implies doubling. -/
theorem IsAInftyRev.exists_isDoubling (hd : 1 ≤ d) (hw : IsWeight w) (h : IsAInftyRev w) :
    ∃ D : ℝ≥0, IsDoubling D (weightMeasure w)
```

`E = cap u δ \ cap u ((1-t)δ)`, `t` from `exists_surface_cap_diff_le` with `B₀η^β ≤ 1/2`: `ω(E) ≤ ½ω(cap u δ)`, finite, so `ω(cap u δ) ≤ 2ω(cap u ((1-t)δ))`; iterate `k` times, `(1-t)^k ≤ 1/2`: `D = 2^k`.

### `isAInfty_iff_isAInftyRev`
```lean
/-- **Remark after Definition 1.6**: condition (7) is equivalent to the reversed one. -/
theorem isAInfty_iff_isAInftyRev (hd : 1 ≤ d) (hw : IsWeight w) :
    IsAInfty w ↔ IsAInftyRev w
```

Chordal balls are caps (`exists_ball_eq_cap`); both measures are `MDoubling` by the previous theorems. If `ω dσ = 0` both sides hold (`0 ≤ …`).
The constant `D` is the maximum for both measures (`MDoubling.mono`). (→) `ω(B) < ∞`, and `B₀ > 0` (if `B₀ = 0`, `ω dσ = 0`). If `E ⊆ B`, `σ(E) ≤ ½σ(B)`, then `F = B\E` has `σ(F) ≥ ½σ(B)`, `ω(F) ≥ 2^{-β}B₀⁻¹ω(B)`, `ω(E) ≤ (1-2^{-β}/B₀)ω(B)`. `exists_rpow_bound` with `(ν,ω) = (σ, ωσ)`.
(←) `ω(B) > 0`, as `ω dσ ≠ 0` is doubling. Choose `β' < 1` with `B₀(1-β')^β ≤ 1/2`. If `σ(E) > β'σ(B)`, `ω(B\E) ≤ ½ω(B)`, so `ω(E) ≥ ½ω(B) > ¼ω(B)`. So `ω(E) ≤ ¼ω(B)` implies `σ(E) ≤ β'σ(B)`. `exists_rpow_bound` with `(ν,ω) = (ωσ, σ)`: `ω(B)^γσ(E) ≤ Aω(E)^γσ(B)`; take the power `1/γ`. General `δ`: caps are balls (`exists_cap_eq_ball`).

### `IsRHInfty.isAInftyRev`
```lean
/-- A weight of the class `RH_∞` satisfies the reversed condition with exponent `1`. -/
theorem IsRHInfty.isAInftyRev (h : IsRHInfty w) : IsAInftyRev w
```
 Integrate `ω ≤ C ω(B)/σ(B)` over `E`: exponent `1`.

### `IsRHInfty.isAInfty`
```lean
/-- `RH_∞ ⊆ A_∞`. -/
theorem IsRHInfty.isAInfty (hd : 1 ≤ d) (hw : IsWeight w) (h : IsRHInfty w) : IsAInfty w
```
 The previous two.

### `IsAInfty.exists_denseBound`
```lean
/-- Relative density for `σ` implies relative density for an `A_∞` weight, for one set and one
degree. -/
theorem IsAInfty.exists_denseBound (h : IsAInfty w) (r : ℝ) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ ρ' : ℝ≥0, 0 < ρ' ∧ ∀ (L : ℕ) (E : Set (Sph d)), MeasurableSet E →
      DenseBound (surface d) r ρ L E → DenseBound (weightMeasure w) r ρ' L E
```
 `E∩B ⊆ B`: `ρ^βσ(B)^βω(B) ≤ σ(E∩B)^βω(B) ≤ B₀σ(B)^βω(E∩B)`; `0 < σ(B) < ∞`. For `L = 0` the scaled cap is the sphere, `= cap u 4`.

### `isRelDense_weightMeasure_iff`
```lean
/-- **Remark after Definition 1.6**: for a weight `ω ≠ 0` of the class `A_∞`, relative density for
`ω dσ` is the same as relative density for `σ`. -/
theorem isRelDense_weightMeasure_iff (hd : 1 ≤ d) (hw : IsWeight w) (h : IsAInfty w)
    (h0 : weightMeasure w ≠ 0) {E : ℕ → Set (Sph d)} (hE : ∀ L, MeasurableSet (E L)) :
    IsRelDense (weightMeasure w) E ↔ IsRelDense (surface d) E
```

(←) previous. (→) `IsAInftyRev`: `ρσ(B)^βω(B) ≤ B₀σ(E∩B)^βω(B)` and `0 < ω(B) < ∞` as `ω dσ ≠ 0` is doubling.

### `forall_ae_le_iff_forall_reverseHolder`
```lean
/-- **Reverse Hölder inequalities, with the constant**: (13) holds with the constant `C` if and only
if the reverse Hölder inequality holds for all `s > 1` with the same constant `C`. -/
theorem forall_ae_le_iff_forall_reverseHolder (hw : IsWeight w) (C : ℝ≥0) :
    (∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ᵐ v ∂(surface d).restrict (cap u δ),
      surface d (cap u δ) * w v ≤ C * weightMeasure w (cap u δ)) ↔
    ∀ s : ℝ, 1 < s → ∀ (u : Sph d) (δ : ℝ), 0 < δ →
      ((surface d (cap u δ))⁻¹ * ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ^ s ∂(surface d)) ^ (1 / s) ≤
        C * ((surface d (cap u δ))⁻¹ * ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ∂(surface d))
```
(→) `ω ≤ Cω(B)/σ(B)` a.e. on `B`. (←) `m = σ(B)⁻¹ω(B)`; for `λ > Cm`, `S = {ω > λ}∩B`: `λ(σ(S)/σ(B))^{1/s} ≤ Cm` for all `s > 1`; if `σ(S) > 0`, `s → ∞` gives `λ ≤ Cm`. So `σ(S) = 0`; countably many `λ`.

### `isRHInfty_iff_forall_reverseHolder`
```lean
/-- **Reverse Hölder inequalities** (after Definition 3.2): `ω ∈ RH_∞` if and only if the reverse
Hölder inequality `(σ(B)⁻¹ ∫_B ω^s)^{1/s} ≤ C σ(B)⁻¹ ∫_B ω` holds for all `s > 1` with a constant
`C` independent of `s`. -/
theorem isRHInfty_iff_forall_reverseHolder (hw : IsWeight w) :
    IsRHInfty w ↔ ∃ C : ℝ≥0, ∀ s : ℝ, 1 < s → ∀ (u : Sph d) (δ : ℝ), 0 < δ →
      ((surface d (cap u δ))⁻¹ * ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ^ s ∂(surface d)) ^ (1 / s) ≤
        C * ((surface d (cap u δ))⁻¹ * ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ∂(surface d))
```
`exists_congr` and the previous theorem.

### `IsWeight.isFiniteMeasure`
```lean
theorem IsWeight.isFiniteMeasure (hw : IsWeight w) : IsFiniteMeasure (weightMeasure w)
```

The mass of `weightMeasure w` is `∫⁻ω dσ`.

## Implementation notes
* New public lemmas, also used in M21: `mem_cap_self`, `surface_cap_ne_zero` (a cap of positive radius has positive measure) and the two cancellations of `σ(B)^β` in `A_∞` inequalities, `rpow_mul_le_mul_of_mul_le` and `le_mul_rpow_of_le_mul`.
* `isAInfty_iff_isAInftyRev`: the two directions are the private lemmas `IsAInfty.isAInftyRev` and `IsAInftyRev.isAInfty`; the implications between small sets are `weightMeasure_le_of_surface_le` and `surface_le_of_weightMeasure_le`. `B₀` is replaced by `max B₀ 1`; in (←) `β' = 1 - η`.
* `forall_ae_le_iff_forall_reverseHolder` rests on two lemmas for a general measure, `rpow_average_le_of_ae_le` and `ae_le_of_forall_rpow_average_le`. The latter takes `s = n ∈ ℕ` and Markov's inequality, and Mathlib's `ae_le_const_iff_forall_gt_measure_zero` in place of "countably many `λ`".
* `IsAInfty.exists_denseBound` allows any real `r`: for `r ≤ 0` the scaled cap is empty.
