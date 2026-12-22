/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Peak
public import EquivalentNorms.Surface

/-!
# Regularization of a doubling measure (M08)

The two results of F. Dai (J. Funct. Anal. 235 (2006)) quoted in the proof of Proposition 2.2, for
all doubling measures: Corollary 3.4 and Lemma 4.6.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- The regularized measure `μ_L(u) = μ(B(u, 1/L)) / σ(B(u, 1/L))`, a density with respect to `σ`;
in terms of chordal balls. -/
def regDensity (μ : Measure (Sph d)) (L : ℕ) (u : Sph d) : ℝ≥0∞ :=
  μ (ball u (1 / L)) / surface d (ball u (1 / L))

/-- The regularized measure varies slowly. -/
theorem exists_regDensity_le (hd : 1 ≤ d) (D : ℝ≥0) : ∃ (m : ℕ) (A : ℝ≥0),
    ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L → ∀ u v : Sph d,
      regDensity μ L u ≤ A * ENNReal.ofReal ((1 + L * dist u v) ^ m) * regDensity μ L v := by sorry

/-- A weighted sub-mean value property, for any doubling measure: if `J ∈ Π_L` peaks at `u`, then
the maximum of `|Q J|` is controlled by an average of `|Q|^p` around `u`. -/
theorem exists_peak_mul_le (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D : ℝ≥0) (m : ℕ) :
    ∃ A : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L →
      ∀ u : Sph d, ∃ J ∈ polySpace d L, J u = 1 ∧ ‖J‖ ≤ 1 ∧ ∀ Q ∈ polySpace d L,
        ‖Q * J‖ₑ ^ p * μ (ball u (1 / L)) ≤
          A * ∫⁻ v, ‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂μ := by sorry

/-- **Corollary 3.4 of Dai**: `∫ |Q|^p dμ ∼ ∫ |Q|^p μ_L dσ` for `Q ∈ Π_L`. -/
theorem exists_lintegral_regDensity_equiv (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L →
      ∀ Q ∈ polySpace d L,
        ∫⁻ u, ‖Q u‖ₑ ^ p ∂μ ≤ C * ∫⁻ u, ‖Q u‖ₑ ^ p * regDensity μ L u ∂(surface d) ∧
        ∫⁻ u, ‖Q u‖ₑ ^ p * regDensity μ L u ∂(surface d) ≤ C * ∫⁻ u, ‖Q u‖ₑ ^ p ∂μ := by sorry

/-- **Lemma 4.6 of Dai**: the regularized measure is comparable to the `p`-th power of a nonnegative
polynomial of degree at most `L`. -/
theorem exists_polynomial_equiv_regDensity (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L →
      ∃ R ∈ polySpace d L, ∀ u, 0 ≤ (R u).re ∧ (R u).im = 0 ∧
        regDensity μ L u ≤ C * ‖R u‖ₑ ^ p ∧ ‖R u‖ₑ ^ p ≤ C * regDensity μ L u := by sorry

/-- **Bernstein's inequality in `L^p(σ)`** for the angular derivatives. -/
theorem exists_lintegral_angDeriv_le (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) : ∃ C : ℝ≥0, ∀ L : ℕ,
    1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ, q.totalDegree ≤ L → ∀ i j : Fin (d + 1),
      ∫⁻ u, ‖evalSph d (angDeriv i j q) u‖ₑ ^ p ∂(surface d) ≤
        C * (L : ℝ≥0∞) ^ p * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d) := by sorry

end ENS
