/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Surface

/-!
# Slicing by great circles (M13)

Polar coordinates on the sphere around `z`: what is needed in the proof of Theorem 3.1 for `d > 1`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- **Slicing**: a set of positive density in `B(z, δ)` has positive linear density on an arc of a
great circle that starts at `z`. -/
theorem exists_direction (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ (z : Sph d) (δ : ℝ), 0 < δ →
    δ ≤ Real.pi → ∀ (E : Set (Sph d)) (η : ℝ≥0), MeasurableSet E →
      η * surface d (cap z δ) ≤ surface d (E ∩ cap z δ) → ∃ (b : 𝔼 d) (h : IsONPair (z : 𝔼 d) b),
        ENNReal.ofReal (c * η * δ) ≤ volume {t ∈ Ioo 0 δ | rot h t z ∈ E} := by sorry

/-- Thin annuli have small surface measure. -/
theorem exists_surface_cap_diff_le (hd : 1 ≤ d) {η : ℝ≥0} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ (u : Sph d) (δ : ℝ), 0 < δ →
      surface d (cap u δ \ cap u ((1 - t) * δ)) ≤ η * surface d (cap u δ) := by sorry

end ENS
