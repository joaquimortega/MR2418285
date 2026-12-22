/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Harmonics
public import EquivalentNorms.PoissonKernel
public import EquivalentNorms.Sufficiency

/-!
# The uncertainty principle (M18): Corollary 1.1
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace ENS

variable {d : ℕ}

/-- **Corollary 1.1**, for relatively dense sets. The function `P ℓ` is the projection of `f` on the
spherical harmonics of degree `ℓ`. -/
theorem exists_lintegral_le_add_tsum (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0, ∀ (L : ℕ) (E : Set (Sph d)), MeasurableSet E → DenseBound (surface d) r ρ L E →
      ∀ f : Lp ℂ 2 (surface d), ∫⁻ u, ‖f u‖ₑ ^ 2 ∂(surface d) ≤
        C * (∫⁻ u in E, ‖f u‖ₑ ^ 2 ∂(surface d) +
          ∑' l : {l : ℕ // L < l}, ‖(harmonicL2 d l).starProjection f‖ₑ ^ 2) := by sorry

/-- **Corollary 1.1** (uncertainty principle). Let `h_x(E) ≥ δ > 0` for all `x` with `|x| = 1 -
1/L`. Then `∫ |f|² dσ ≤ C (∫_E |f|² dσ + ∑_{ℓ > L} ‖P_ℓ f‖²)` for all `f ∈ L²(σ)`, where `C`
depends only on `δ` and the dimension. The projections `P_ℓ` on the spherical harmonics of degree
`ℓ` are given by their characteristic property. -/
theorem corollary1_1 (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ≥0, ∀ L : ℕ, 1 ≤ L →
    ∀ E : Set (Sph d), MeasurableSet E →
      (∀ x : EuclideanSpace ℝ (Fin (d + 1)), ‖x‖ = 1 - 1 / (L : ℝ) → δ ≤ harmonicMeasure x E) →
        ∀ (f : Lp ℂ 2 (surface d)) (P : ℕ → Lp ℂ 2 (surface d)),
          (∀ l, P l ∈ harmonicL2 d l ∧ f - P l ∈ (harmonicL2 d l)ᗮ) →
            ∫⁻ u, ‖f u‖ₑ ^ 2 ∂(surface d) ≤
              C * (∫⁻ u in E, ‖f u‖ₑ ^ 2 ∂(surface d) + ∑' l : {l : ℕ // L < l}, ‖P l‖ₑ ^ 2) := by
  sorry

end ENS
