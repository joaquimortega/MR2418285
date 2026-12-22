/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.SpherePoly

/-!
# The surface measure: size of the balls and invariance under rotations (M13a)
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- **Size of the balls**: `σ(B(u, δ))` is comparable to `δ^d`. -/
theorem exists_surface_ball_bounds (hd : 1 ≤ d) : ∃ c C : ℝ≥0, 0 < c ∧ ∀ (u : Sph d) (δ : ℝ),
    0 < δ → δ ≤ 2 → c * ENNReal.ofReal (δ ^ d) ≤ surface d (ball u δ) ∧
      surface d (ball u δ) ≤ C * ENNReal.ofReal (δ ^ d) := by sorry

theorem surface_ne_zero (d : ℕ) : surface d ≠ 0 := by sorry

theorem exists_mDoubling_surface (hd : 1 ≤ d) : ∃ D : ℝ≥0, MDoubling D (surface d) := by sorry

/-- The surface measure is doubling. -/
theorem exists_isDoubling_surface (hd : 1 ≤ d) : ∃ D : ℝ≥0, IsDoubling D (surface d) := by sorry

/-- The surface measure is invariant under rotations. -/
theorem measurePreserving_rot {a b : EuclideanSpace ℝ (Fin (d + 1))} (h : IsONPair a b) (t : ℝ) :
    MeasurePreserving (rot h t) (surface d) (surface d) := by sorry

/-- The surface measure has no atoms. -/
theorem surface_singleton (hd : 1 ≤ d) (u : Sph d) : surface d {u} = 0 := by sorry

end ENS
