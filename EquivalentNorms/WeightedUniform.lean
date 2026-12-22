/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Regularization
public import EquivalentNorms.Uniform
public import EquivalentNorms.Weights

/-!
# The weighted uniform norm (M15): Corollary 3.3
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

variable {w : Sph d → ℝ≥0}

/-- **The regularized set `E*_L`**: the union of the caps `B(v, ε/L)` in which `E` has density at least
`δ`. If `E` is relatively dense, so is `E*`, with constants that do not depend on `ε`. -/
def goodCaps (E : Set (Sph d)) (ε : ℝ) (δ : ℝ≥0) (L : ℕ) : Set (Sph d) :=
  ⋃ v ∈ {v : Sph d | δ * surface d (cap v (ε / L)) ≤ surface d (E ∩ cap v (ε / L))}, cap v (ε / L)

theorem exists_denseBound_goodCaps (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ δ ρ' : ℝ≥0, 0 < δ ∧ 0 < ρ' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ r → ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d),
      MeasurableSet E → DenseBound (surface d) r ρ L E →
        DenseBound (surface d) (2 * r) ρ' L (goodCaps E ε δ L) := by sorry

/-- The core of Corollary 3.3: the average of `ω` at the scale `1/L` in place of `ω`. -/
theorem exists_enorm_mul_average_le (hd : 1 ≤ d) (hw : IsWeight w) (h : IsRHInfty w) {r : ℝ}
    (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) : ∃ C : ℝ≥0, ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d),
      MeasurableSet E → DenseBound (surface d) r ρ L E → ∀ Q ∈ polySpace d L, ∀ u : Sph d,
        ‖Q u‖ₑ * regDensity (weightMeasure w) L u ≤
          C * essSup (fun v ↦ ‖Q v‖ₑ * w v) ((surface d).restrict E) := by sorry

/-- **Corollary 3.3**, with essential suprema: for a relatively dense sequence and `ω ∈ RH_∞`,
`ess sup |Q| ω ≤ C ess sup_{E_L} |Q| ω` for all `Q ∈ Π_L`. -/
theorem corollary3_3 (hd : 1 ≤ d) (hw : IsWeight w) (h : IsRHInfty w) {E : ℕ → Set (Sph d)}
    (hE : ∀ L, MeasurableSet (E L)) (hdense : IsRelDense (surface d) E) :
    ∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L, essSup (fun u ↦ ‖Q u‖ₑ * w u) (surface d) ≤
      C * essSup (fun u ↦ ‖Q u‖ₑ * w u) ((surface d).restrict (E L)) := by sorry

/-- **Corollary 3.3**, with suprema: if inequality (13) holds at every point, then
`sup |Q| ω ≤ C sup_{E_L} |Q| ω` for all `Q ∈ Π_L`. -/
theorem corollary3_3_sup (hd : 1 ≤ d) (hw : IsWeight w)
    (h : ∃ C : ℝ≥0, ∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ v ∈ cap u δ,
      surface d (cap u δ) * w v ≤ C * weightMeasure w (cap u δ))
    {E : ℕ → Set (Sph d)} (hE : ∀ L, MeasurableSet (E L)) (hdense : IsRelDense (surface d) E) :
    ∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L,
      ⨆ u, ‖Q u‖ₑ * w u ≤ C * ⨆ u ∈ E L, ‖Q u‖ₑ * w u := by sorry

end ENS
