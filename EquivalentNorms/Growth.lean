/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Geodesic

/-!
# Growth of doubling measures (M19): inequality (4)
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- **Inequality (4)**: for a doubling measure and `0 < r' ≤ r ≤ π`,
`(r/r')^{1/γ} ≲ μ(B(u, r)) / μ(B(u, r')) ≲ (r/r')^γ` with constants that depend only on the doubling
constant. -/
theorem exists_growth (hd : 1 ≤ d) (D : ℝ≥0) : ∃ (A : ℝ≥0) (γ : ℝ), 0 < γ ∧
    ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], IsDoubling D μ → ∀ (u : Sph d) (r r' : ℝ),
      0 < r' → r' ≤ r → μ (cap u r) ≤ A * ENNReal.ofReal ((r / r') ^ γ) * μ (cap u r') ∧
        (r ≤ Real.pi → ENNReal.ofReal ((r / r') ^ (1 / γ)) * μ (cap u r') ≤ A * μ (cap u r)) := by
  sorry

/-- The lower bound in (4), printed for all `r > r'`, fails for `r > π`, where the balls are the
whole sphere. -/
theorem growth_printed_false {μ : Measure (Sph d)} [IsFiniteMeasure μ] (h0 : μ ≠ 0) (A : ℝ≥0)
    {γ : ℝ} (hγ : 0 < γ) : ¬ ∀ (u : Sph d) (r r' : ℝ), 0 < r' → r' < r →
      ENNReal.ofReal ((r / r') ^ (1 / γ)) * μ (cap u r') ≤ A * μ (cap u r) := by sorry

end ENS
