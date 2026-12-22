/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Geodesic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Zero sets of harmonic functions on spheres and planes (M10)

The sphere through `0` of centre `-N/κ` and radius `1/κ`, or the plane `N^⊥` if `κ = 0`, is the set
`2 ⟨y, N⟩ + κ |y|² = 0`. A doubling measure on it does not charge the zeros of a function that is
harmonic near it and does not vanish at `0`. The paper treats the zero set as a submanifold, which
it need not be; the proof here uses that zeros of analytic functions are porous points.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- The sphere of curvature `κ` through the origin with normal vector `N` there (a hyperplane if
`κ = 0`). -/
def quadric (N : 𝔼 d) (κ : ℝ) : Set (𝔼 d) := {y | 2 * inner ℝ y N + κ * ‖y‖ ^ 2 = 0}

/-- **Zeros of analytic functions are porous points.** If `g` is analytic on a connected open set `Ω`
of a finite-dimensional space and `g ≠ 0` somewhere, then near a point `x` of `Ω`, at every small scale
`s`, there is a ball of radius `c s` at distance at most `s` from `x` where `g` has no zeros. -/
theorem exists_ball_ne_zero_of_analyticOnNhd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {g : F → ℂ} {Ω : Set F} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hg : AnalyticOnNhd ℝ g Ω) {w₀ x : F} (hw₀ : w₀ ∈ Ω) (hne : g w₀ ≠ 0) (hx : x ∈ Ω) :
    ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∃ y, dist y x ≤ s ∧
      ∀ z ∈ ball y (c * s), g z ≠ 0 := by sorry

/-- The same on the quadric, except at the point antipodal to `0`. -/
theorem exists_ball_quadric_ne_zero {N : 𝔼 d} (hN : ‖N‖ = 1) {κ R : ℝ} (hκ : 0 ≤ κ) {f : (𝔼 d) → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball 0 R)) (h0 : f 0 ≠ 0) {x : 𝔼 d}
    (hx : x ∈ quadric N κ) (hxR : ‖x‖ < R) (hxκ : κ * ‖x‖ ≠ 2) :
    ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∃ y ∈ quadric N κ, dist y x ≤ s ∧
      ∀ z ∈ ball y (c * s) ∩ quadric N κ, f z ≠ 0 := by sorry

/-- **The zero set is null.** Let `m` be a finite measure carried by the quadric and doubling for small
balls centred at points of the quadric in the ball of radius `5/4`. If `f` is harmonic on a neighbourhood of
the closed unit ball and `f(0) ≠ 0`, then `m` does not charge the zeros of `f` in the closed unit
ball. -/
theorem measure_zeroSet_eq_zero (hd : 1 ≤ d) {N : 𝔼 d} (hN : ‖N‖ = 1) {κ R : ℝ} (hκ : 0 ≤ κ)
    (hR : 1 < R) {f : (𝔼 d) → ℂ} (hf : InnerProductSpace.HarmonicOnNhd f (ball 0 R)) (h0 : f 0 ≠ 0)
    (m : Measure (𝔼 d)) [IsFiniteMeasure m] (hm : m (quadric N κ)ᶜ = 0) {A : ℝ≥0} {s₁ : ℝ}
    (hs₁ : 0 < s₁) (hdoub : ∀ y ∈ quadric N κ, ‖y‖ ≤ 5 / 4 → ∀ s, 0 < s → s ≤ s₁ →
      m (ball y (2 * s)) ≤ A * m (closedBall y s)) :
    m {y ∈ closedBall 0 1 | f y = 0} = 0 := by sorry

end ENS
