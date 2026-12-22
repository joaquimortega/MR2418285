/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Peak

/-!
# Logvinenko–Sereda sequences are relatively dense (M09): Proposition 2.1
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- **Proposition 2.1** for one set and one degree, in chordal balls. -/
theorem exists_dense_ball_of_lsBound (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D C : ℝ≥0) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      MDoubling D μ → ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d), MeasurableSet E → LSBound p μ C L E →
        ∀ u : Sph d, ρ * μ (ball u (r / L)) ≤ μ (E ∩ ball u (r / L)) := by sorry

/-- **Proposition 2.1**, quantitative: if `∫ |Q|^p dμ ≤ C ∫_E |Q|^p dμ` for all `Q ∈ Π_L`, then
`μ(E ∩ B(u, r/L)) ≥ ρ μ(B(u, r/L))` for all `u`, where `r` and `ρ` depend only on `d`, `p`, `C` and
the doubling constant. -/
theorem proposition2_1 (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D C : ℝ≥0) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      IsDoubling D μ → ∀ (L : ℕ) (E : Set (Sph d)), MeasurableSet E → LSBound p μ C L E →
        DenseBound μ r ρ L E := by sorry

end ENS
