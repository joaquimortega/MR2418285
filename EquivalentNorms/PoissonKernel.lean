/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Surface

/-!
# Relative density and harmonic measure (M12): Lemma 1.7
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- The Poisson kernel at `x = s z`, in terms of the chordal distance. -/
theorem norm_smul_sub_sq (s : ℝ) (z u : Sph d) :
    ‖s • (z : EuclideanSpace ℝ (Fin (d + 1))) - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      (1 - s) ^ 2 + s * dist z u ^ 2 := by sorry

/-- **Lemma 1.7**, first half, for one set and one degree. -/
theorem exists_le_harmonicMeasure (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ α : ℝ, 0 < α ∧ ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d), MeasurableSet E →
      DenseBound (surface d) r ρ L E → ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        ‖x‖ = 1 - 1 / (L : ℝ) → α ≤ harmonicMeasure x E := by sorry

/-- **Lemma 1.7**, second half, for one set and one degree: `r` and `ρ` depend only on `d` and
`α`. -/
theorem exists_denseBound_of_le_harmonicMeasure (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d), MeasurableSet E →
      (∀ x : EuclideanSpace ℝ (Fin (d + 1)), ‖x‖ = 1 - 1 / (L : ℝ) → α ≤ harmonicMeasure x E) →
        DenseBound (surface d) r ρ L E := by sorry

/-- **Lemma 1.7.** A sequence of sets is relatively dense, for `L ≥ 1`, if and only if the harmonic
measures `h_x(E_L)`, `|x| = 1 - 1/L`, are bounded below. -/
theorem lemma1_7 (hd : 1 ≤ d) {E : ℕ → Set (Sph d)} (hE : ∀ L, MeasurableSet (E L)) :
    (∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ L, 1 ≤ L → DenseBound (surface d) r ρ L (E L)) ↔
      ∃ α : ℝ, 0 < α ∧ ∀ L : ℕ, 1 ≤ L → ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        ‖x‖ = 1 - 1 / (L : ℝ) → α ≤ harmonicMeasure x (E L) := by sorry

end ENS
