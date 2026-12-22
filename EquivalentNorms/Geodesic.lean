/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Doubling
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Geodesic and chordal distance on the sphere (M01)

The metric of `Sph d` in Mathlib is the chordal one, `‖u - v‖ = 2 sin (d(u, v)/2)`. The proofs use
it, and this file translates caps, doubling and relative density.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

theorem geoDist_nonneg (u v : Sph d) : 0 ≤ geoDist u v := by sorry

theorem geoDist_le_pi (u v : Sph d) : geoDist u v ≤ Real.pi := by sorry

theorem geoDist_comm (u v : Sph d) : geoDist u v = geoDist v u := by sorry

theorem geoDist_self (u : Sph d) : geoDist u u = 0 := by sorry

theorem geoDist_triangle (u v w : Sph d) : geoDist u w ≤ geoDist u v + geoDist v w := by sorry

theorem continuous_geoDist (u : Sph d) : Continuous (geoDist u) := by sorry

/-- The chord of an arc. -/
theorem dist_eq_two_mul_sin (u v : Sph d) : dist u v = 2 * Real.sin (geoDist u v / 2) := by sorry

theorem inner_eq_one_sub (u v : Sph d) :
    inner ℝ (u : 𝔼 d) (v : 𝔼 d) = 1 - dist u v ^ 2 / 2 := by sorry

theorem dist_le_geoDist (u v : Sph d) : dist u v ≤ geoDist u v := by sorry

theorem geoDist_le_two_mul_dist (u v : Sph d) : geoDist u v ≤ 2 * dist u v := by sorry

theorem dist_le_two (u v : Sph d) : dist u v ≤ 2 := by sorry

theorem isOpen_cap (u : Sph d) (δ : ℝ) : IsOpen (cap u δ) := by sorry

theorem cap_subset_ball (u : Sph d) (δ : ℝ) : cap u δ ⊆ ball u δ := by sorry

theorem ball_subset_cap (u : Sph d) (δ : ℝ) : ball u δ ⊆ cap u (2 * δ) := by sorry

/-- Every ball of the chordal metric is a geodesic ball. -/
theorem exists_ball_eq_cap {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ', 0 < δ' ∧ ∀ u : Sph d, ball u δ = cap u δ' := by sorry

/-- Every geodesic ball is a ball of the chordal metric. -/
theorem exists_cap_eq_ball {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ', 0 < δ' ∧ ∀ u : Sph d, cap u δ = ball u δ' := by sorry

theorem scaledCap_zero (u : Sph d) {r : ℝ} (hr : 0 < r) : scaledCap u r 0 = univ := by sorry

theorem scaledCap_eq_cap (u : Sph d) (r : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    scaledCap u r L = cap u (r / L) := by sorry

/-- An orthonormal pair of vectors of `ℝ^{d+1}`: an oriented great circle. -/
structure IsONPair (a b : 𝔼 d) : Prop where
  norm_left : ‖a‖ = 1
  norm_right : ‖b‖ = 1
  inner_eq_zero : inner ℝ a b = 0

/-- For `d ≥ 1` there is a great circle through any two points `u`, `v` (also if `v = ± u`). -/
theorem exists_isONPair (hd : 1 ≤ d) (u v : Sph d) : ∃ b : 𝔼 d, IsONPair (u : 𝔼 d) b ∧
    (v : 𝔼 d) = Real.cos (geoDist u v) • (u : 𝔼 d) + Real.sin (geoDist u v) • b := by sorry

/-- The point at geodesic distance `s` from `v` on an arc from `v` to `u`. -/
theorem exists_geoDist_eq (hd : 1 ≤ d) (u v : Sph d) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ geoDist v u) :
    ∃ y : Sph d, geoDist v y = s ∧ geoDist y u = geoDist v u - s := by sorry

/-- There is a point at any prescribed geodesic distance `s ∈ [0, π]`. -/
theorem exists_geoDist_eq_of_le_pi (hd : 1 ≤ d) (u : Sph d) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ Real.pi) : ∃ y : Sph d, geoDist u y = s := by sorry

/-- Doubling for geodesic balls gives doubling for chordal balls. -/
theorem IsDoubling.mDoubling {D : ℝ≥0} {μ : Measure (Sph d)} (h : IsDoubling D μ) :
    MDoubling (D ^ 2) μ := by sorry

/-- Doubling for chordal balls gives doubling for geodesic balls. -/
theorem MDoubling.isDoubling {D : ℝ≥0} {μ : Measure (Sph d)} (h : MDoubling D μ) :
    IsDoubling (D ^ 2) μ := by sorry

/-- Relative density in geodesic balls gives relative density in chordal balls. -/
theorem DenseBound.ball {D ρ : ℝ≥0} {μ : Measure (Sph d)} (hD : IsDoubling D μ) {r : ℝ}
    (hr : 0 < r) {L : ℕ} (hL : 1 ≤ L) {E : Set (Sph d)} (h : DenseBound μ r ρ L E) (u : Sph d) :
    ρ * μ (ball u (r / L)) ≤ D * μ (E ∩ ball u (r / L)) := by sorry

/-- Relative density in chordal balls gives relative density in geodesic balls, with the double
radius. -/
theorem denseBound_of_ball {D ρ : ℝ≥0} {μ : Measure (Sph d)} (hD : IsDoubling D μ) {r : ℝ}
    (hr : 0 < r) {L : ℕ} (hL : 1 ≤ L) {E : Set (Sph d)}
    (h : ∀ u : Sph d, D * ρ * μ (ball u (r / L)) ≤ μ (E ∩ ball u (r / L))) :
    DenseBound μ (2 * r) ρ L E := by sorry

/-- For `L = 0` relative density is a statement on the whole sphere, and it is the same as relative
density for `L = 1` at a radius larger than `π`. -/
theorem DenseBound.one_of_zero {ρ : ℝ≥0} {μ : Measure (Sph d)} {r : ℝ} (hr : 0 < r)
    {E : Set (Sph d)} (h : DenseBound μ r ρ 0 E) : DenseBound μ 4 ρ 1 E := by sorry

/-- Doubling the degree and the radius does not change the caps. -/
theorem DenseBound.two_mul {μ : Measure (Sph d)} {r : ℝ} {ρ : ℝ≥0} {L : ℕ} {E : Set (Sph d)}
    (h : DenseBound μ r ρ L E) : DenseBound μ (2 * r) ρ (2 * L) E := by sorry

end ENS
