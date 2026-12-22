/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Defs

/-!
# Doubling measures on a metric space (M02)

General facts on finite measures `μ` with `μ(B(x, 2r)) ≤ D μ(B(x, r))` for all balls of the metric.
The constants depend only on `D`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

/-- `μ` is doubling with constant `D` for the balls of the metric of `X`. -/
def MDoubling (D : ℝ≥0) (μ : Measure X) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r → μ (ball x (2 * r)) ≤ D * μ (ball x r)

/-- Iterated doubling. -/
theorem MDoubling.measure_ball_le (h : MDoubling D μ) (x : X) {s t : ℝ} (ht : 0 < t) (k : ℕ)
    (hst : s ≤ 2 ^ k * t) : μ (ball x s) ≤ (D : ℝ≥0∞) ^ k * μ (ball x t) := by sorry

/-- Iterated doubling for balls with different centres. -/
theorem MDoubling.measure_ball_le_of_dist (h : MDoubling D μ) {x y : X} {s t : ℝ} (ht : 0 < t)
    (k : ℕ) (hst : dist x y + s ≤ 2 ^ k * t) :
    μ (ball y s) ≤ (D : ℝ≥0∞) ^ k * μ (ball x t) := by sorry

/-- The doubling constant may be increased. -/
theorem MDoubling.mono (h : MDoubling D μ) {D' : ℝ≥0} (hD : D ≤ D') : MDoubling D' μ := by sorry

/-- A nonzero doubling measure charges every ball. -/
theorem MDoubling.measure_ball_pos (h : MDoubling D μ) (hμ : μ ≠ 0) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μ (ball x r) := by sorry

/-- The doubling constant of a nonzero finite measure is at least `1`. -/
theorem MDoubling.one_le [Nonempty X] [IsFiniteMeasure μ] (h : MDoubling D μ) (hμ : μ ≠ 0) :
    1 ≤ D := by sorry

/-- The measure of a ball depends on its centre in a measurable way. -/
theorem measurable_measure_ball [OpensMeasurableSpace X] [SecondCountableTopology X] [SFinite μ]
    (s : ℝ) : Measurable fun x ↦ μ (ball x s) := by sorry

/-- **Comparison of balls of the same radius**: polynomial growth in the distance of the
centres. -/
theorem exists_measure_ball_le_pow_dist (D : ℝ≥0) : ∃ (m : ℕ) (A : ℝ≥0), ∀ (μ : Measure X),
    MDoubling D μ → ∀ (x y : X) (s : ℝ), 0 < s →
      μ (ball x s) ≤ A * ENNReal.ofReal ((1 + dist x y / s) ^ m) * μ (ball y s) := by sorry

/-- **Schur's test for the polynomial kernel**, in the variable that also appears in the measure of
the ball. -/
theorem exists_lintegral_kernel_div_measure_ball_le [OpensMeasurableSpace X] (D : ℝ≥0) :
    ∃ (m : ℕ) (A : ℝ≥0), ∀ (μ : Measure X) [IsFiniteMeasure μ], MDoubling D μ →
      ∀ (v : X) (s : ℝ), 0 < s →
        ∫⁻ u, ENNReal.ofReal (((1 + dist u v / s) ^ m)⁻¹) / μ (ball u s) ∂μ ≤ A := by sorry

/-- Schur's test for the kernel `χ_{B(u, s)}(v) / μ(B(u, s))`. -/
theorem MDoubling.lintegral_indicator_div_measure_ball_le [OpensMeasurableSpace X]
    [IsFiniteMeasure μ] (h : MDoubling D μ) (v : X) {s : ℝ} (hs : 0 < s) :
    ∫⁻ u, (ball v s).indicator 1 u / μ (ball u s) ∂μ ≤ D := by sorry

end ENS
