/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Doubling
public import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Self-improvement of the `A_∞` condition for two doubling measures (M15)

If sets of small relative `ν`-measure do not have full relative `ω`-measure, then the relative
`ω`-measure is bounded by a power of the relative `ν`-measure (Coifman, Fefferman). The roles of the
two measures can be exchanged, so this gives the equivalence of the usual definitions of `A_∞`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- One step of the iteration: a set `U` that is open and of small `ν`-measure is contained in an
open set `U'` which is not much larger for `ν`, and larger by a fixed factor for `ω`. -/
theorem exists_isOpen_enlargement (D : ℝ≥0) {α β : ℝ≥0} (hα : 0 < α) (hβ : β < 1) :
    ∃ (a : ℕ) (q : ℝ≥0), 0 < a ∧ q < 1 ∧
      ∀ (ν ω : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ω],
      MDoubling D ν → MDoubling D ω →
      (∀ (u : X) (r : ℝ), 0 < r → ∀ E ⊆ ball u r, MeasurableSet E →
        ν E ≤ α * ν (ball u r) → ω E ≤ β * ω (ball u r)) →
      ∀ (u : X) (r R : ℝ), 0 < r → R ≤ 2 * r → ∀ U ⊆ ball u R, IsOpen U → ∀ j : ℕ,
        (2 : ℝ≥0∞) ^ (a * (j + 1)) * ν U < ν (ball u r) →
        ∃ U', IsOpen U' ∧ U ⊆ U' ∧ U' ⊆ ball u (R + 2⁻¹ ^ (j + 1) * r) ∧
          ν U' ≤ 2 ^ a * ν U ∧ ω U ≤ q * ω U' := by sorry

/-- **Self-improvement**: the relative `ω`-measure is bounded by a power of the relative
`ν`-measure. -/
theorem exists_rpow_bound (D : ℝ≥0) {α β : ℝ≥0} (hα : 0 < α) (hβ : β < 1) :
    ∃ (A : ℝ≥0) (γ : ℝ), 0 < γ ∧ ∀ (ν ω : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ω],
      MDoubling D ν → MDoubling D ω →
      (∀ (u : X) (r : ℝ), 0 < r → ∀ E ⊆ ball u r, MeasurableSet E →
        ν E ≤ α * ν (ball u r) → ω E ≤ β * ω (ball u r)) →
      ∀ (u : X) (r : ℝ), 0 < r → ∀ E ⊆ ball u r, MeasurableSet E →
        ν (ball u r) ^ γ * ω E ≤ A * ν E ^ γ * ω (ball u r) := by sorry

end ENS
