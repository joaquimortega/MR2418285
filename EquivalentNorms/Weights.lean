/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Iteration
public import EquivalentNorms.Slicing

/-!
# The classes `A_∞` and `RH_∞` (M20)
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

variable {w : Sph d → ℝ≥0}

theorem IsWeight.isFiniteMeasure (hw : IsWeight w) : IsFiniteMeasure (weightMeasure w) := by sorry

/-- **Reversed form of `A_∞`**: `ω(E) ≤ B₀ (σ(E)/σ(B))^β ω(B)` for `E ⊆ B`, without quotients. -/
def IsAInftyRev (w : Sph d → ℝ≥0) : Prop :=
  ∃ B₀ : ℝ≥0, ∃ β : ℝ, 0 < β ∧ ∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ E ⊆ cap u δ, MeasurableSet E →
    surface d (cap u δ) ^ β * weightMeasure w E ≤
      B₀ * surface d E ^ β * weightMeasure w (cap u δ)

/-- An `A_∞` weight defines a doubling measure. -/
theorem IsAInfty.exists_isDoubling (hd : 1 ≤ d) (h : IsAInfty w) :
    ∃ D : ℝ≥0, IsDoubling D (weightMeasure w) := by sorry

/-- The reversed condition implies doubling. -/
theorem IsAInftyRev.exists_isDoubling (hd : 1 ≤ d) (hw : IsWeight w) (h : IsAInftyRev w) :
    ∃ D : ℝ≥0, IsDoubling D (weightMeasure w) := by sorry

/-- **Remark after Definition 1.6**: condition (7) is equivalent to the reversed one. -/
theorem isAInfty_iff_isAInftyRev (hd : 1 ≤ d) (hw : IsWeight w) :
    IsAInfty w ↔ IsAInftyRev w := by sorry

/-- A weight of the class `RH_∞` satisfies the reversed condition with exponent `1`. -/
theorem IsRHInfty.isAInftyRev (h : IsRHInfty w) : IsAInftyRev w := by sorry

/-- `RH_∞ ⊆ A_∞`. -/
theorem IsRHInfty.isAInfty (hd : 1 ≤ d) (hw : IsWeight w) (h : IsRHInfty w) : IsAInfty w := by
  sorry

/-- Relative density for `σ` implies relative density for an `A_∞` weight, for one set and one
degree. -/
theorem IsAInfty.exists_denseBound (h : IsAInfty w) (r : ℝ) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ ρ' : ℝ≥0, 0 < ρ' ∧ ∀ (L : ℕ) (E : Set (Sph d)), MeasurableSet E →
      DenseBound (surface d) r ρ L E → DenseBound (weightMeasure w) r ρ' L E := by sorry

/-- **Remark after Definition 1.6**: for a weight `ω ≠ 0` of the class `A_∞`, relative density for
`ω dσ` is the same as relative density for `σ`. -/
theorem isRelDense_weightMeasure_iff (hd : 1 ≤ d) (hw : IsWeight w) (h : IsAInfty w)
    (h0 : weightMeasure w ≠ 0) {E : ℕ → Set (Sph d)} (hE : ∀ L, MeasurableSet (E L)) :
    IsRelDense (weightMeasure w) E ↔ IsRelDense (surface d) E := by sorry

/-- **Reverse Hölder inequalities, with the constant**: (13) holds with the constant `C` if and only
if the reverse Hölder inequality holds for all `s > 1` with the same constant `C`. -/
theorem forall_ae_le_iff_forall_reverseHolder (hw : IsWeight w) (C : ℝ≥0) :
    (∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ᵐ v ∂(surface d).restrict (cap u δ),
      surface d (cap u δ) * w v ≤ C * weightMeasure w (cap u δ)) ↔
    ∀ s : ℝ, 1 < s → ∀ (u : Sph d) (δ : ℝ), 0 < δ →
      ((surface d (cap u δ))⁻¹ * ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ^ s ∂(surface d)) ^ (1 / s) ≤
        C * ((surface d (cap u δ))⁻¹ * ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ∂(surface d)) := by sorry

/-- **Reverse Hölder inequalities** (after Definition 3.2): `ω ∈ RH_∞` if and only if the reverse
Hölder inequality `(σ(B)⁻¹ ∫_B ω^s)^{1/s} ≤ C σ(B)⁻¹ ∫_B ω` holds for all `s > 1` with a constant
`C` independent of `s`. -/
theorem isRHInfty_iff_forall_reverseHolder (hw : IsWeight w) :
    IsRHInfty w ↔ ∃ C : ℝ≥0, ∀ s : ℝ, 1 < s → ∀ (u : Sph d) (δ : ℝ), 0 < δ →
      ((surface d (cap u δ))⁻¹ * ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ^ s ∂(surface d)) ^ (1 / s) ≤
        C * ((surface d (cap u δ))⁻¹ * ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ∂(surface d)) := by sorry

end ENS
