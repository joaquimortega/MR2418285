/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.BlowUp
public import EquivalentNorms.HarmonicExtension

/-!
# Relatively dense sequences are Logvinenko–Sereda (M12): Proposition 2.2
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- The set `A` of D. H. Luecking: the points `z` where `|h|^p` is at least `ε` times its mean
over the ball of radius `s` of `ℝ^{d+1}`. -/
def lueckingSet (p : ℝ) (ε : ℝ≥0) (s : ℝ) (h : (𝔼 d) → ℂ) : Set (Sph d) :=
  {z | ε * ⨍⁻ x in ball (z : 𝔼 d) s, ‖h x‖ₑ ^ p ≤ ‖h z‖ₑ ^ p}

/-- **Most of the norm is concentrated on `A`.** -/
theorem exists_lintegral_compl_lueckingSet_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) {r : ℝ}
    (hr : 0 < r) : ∃ C : ℝ≥0, ∀ L : ℕ, 1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ,
      q.laplacian = 0 → q.totalDegree ≤ L → ∀ ε : ℝ≥0,
        ∫⁻ u in (lueckingSet p ε (r / L) (evalE q))ᶜ, ‖evalSph d q u‖ₑ ^ p ∂(surface d) ≤
          C * ε * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d) := by sorry

/-- **Proposition 2.2** for one set and one degree, in chordal balls. -/
theorem exists_lsBound_of_dense_ball (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (D : ℝ≥0) {r : ℝ}
    (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) : ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      MDoubling D μ → ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d), MeasurableSet E →
        (∀ u : Sph d, ρ * μ (ball u (r / L)) ≤ μ (E ∩ ball u (r / L))) → LSBound p μ C L E := by
  sorry

/-- **Proposition 2.2**, quantitative: if `μ(E ∩ B(u, r/L)) ≥ ρ μ(B(u, r/L))` for all `u`, then `∫
|Q|^p dμ ≤ C ∫_E |Q|^p dμ` for all `Q ∈ Π_L`, where `C` depends only on `d`, `p`, `r`, `ρ` and the
doubling constant. -/
theorem proposition2_2 (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (D : ℝ≥0) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0}
    (hρ : 0 < ρ) : ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], IsDoubling D μ →
      ∀ (L : ℕ) (E : Set (Sph d)), MeasurableSet E → DenseBound μ r ρ L E → LSBound p μ C L E := by
  sorry

end ENS
