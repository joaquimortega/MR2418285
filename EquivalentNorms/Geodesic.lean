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

The metric of `Sph d` in Mathlib is the chordal one, `‖u - v‖`, while the paper (J. Marzo and
J. Ortega-Cerdà, *Equivalent norms for polynomials on the sphere*, §1.1) uses the geodesic distance
`d(u, v) = arccos ⟨u, v⟩`. This file relates them, `‖u - v‖ = 2 sin (d(u, v)/2)`, and translates
caps, the doubling condition (Definition 1.2) and relative density (Definition 1.4) from one
distance to the other. It also constructs great circles through two points.

The triangle inequality is that of the unoriented angle, and the comparisons of the distances
follow from `(2/π) x ≤ sin x ≤ x` on `[0, π/2]`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- The sphere is not empty. -/
theorem nonempty_sph (d : ℕ) : Nonempty (Sph d) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

/-- The orthogonal complement of the line through a point of `𝕊^d` has dimension `d`. -/
theorem finrank_orthogonal_sph (u : Sph d) : Module.finrank ℝ (ℝ ∙ (u : 𝔼 d))ᗮ = d := by
  have : Fact (Module.finrank ℝ (𝔼 d) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere u)

private theorem abs_inner_le_one (u v : Sph d) : |inner ℝ (u : 𝔼 d) (v : 𝔼 d)| ≤ 1 := by
  simpa using abs_real_inner_le_norm (u : 𝔼 d) (v : 𝔼 d)

/-- The cosine of the geodesic distance is the inner product. -/
theorem cos_geoDist (u v : Sph d) :
    Real.cos (geoDist u v) = inner ℝ (u : 𝔼 d) (v : 𝔼 d) :=
  Real.cos_arccos (abs_le.1 (abs_inner_le_one u v)).1 (abs_le.1 (abs_inner_le_one u v)).2

private theorem geoDist_eq_angle (u v : Sph d) :
    geoDist u v = InnerProductGeometry.angle (u : 𝔼 d) (v : 𝔼 d) := by
  simp [geoDist, InnerProductGeometry.angle]

private theorem dist_sq_eq (u v : Sph d) :
    dist u v ^ 2 = 2 - 2 * inner ℝ (u : 𝔼 d) (v : 𝔼 d) := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  ring

/-- The geodesic distance is nonnegative. -/
theorem geoDist_nonneg (u v : Sph d) : 0 ≤ geoDist u v :=
  Real.arccos_nonneg _

/-- The geodesic distance is at most `π`. -/
theorem geoDist_le_pi (u v : Sph d) : geoDist u v ≤ Real.pi :=
  Real.arccos_le_pi _

/-- The geodesic distance is symmetric. -/
theorem geoDist_comm (u v : Sph d) : geoDist u v = geoDist v u := by
  rw [geoDist, geoDist, real_inner_comm]

/-- The geodesic distance from a point to itself is `0`. -/
theorem geoDist_self (u : Sph d) : geoDist u u = 0 := by
  rw [geoDist, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow,
    Real.arccos_one]

/-- The triangle inequality for the geodesic distance. -/
theorem geoDist_triangle (u v w : Sph d) : geoDist u w ≤ geoDist u v + geoDist v w := by
  simp only [geoDist_eq_angle]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

/-- The geodesic distance to a point is continuous. -/
theorem continuous_geoDist (u : Sph d) : Continuous (geoDist u) := by
  unfold geoDist
  fun_prop

/-- The chord of an arc. -/
theorem dist_eq_two_mul_sin (u v : Sph d) : dist u v = 2 * Real.sin (geoDist u v / 2) := by
  have h0 := geoDist_nonneg u v
  have h1 := geoDist_le_pi u v
  have hsin : 0 ≤ Real.sin (geoDist u v / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine (sq_eq_sq₀ dist_nonneg (by linarith)).1 ?_
  have hc := Real.cos_two_mul' (geoDist u v / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), cos_geoDist] at hc
  rw [dist_sq_eq, hc]
  linear_combination (-2 : ℝ) * Real.sin_sq_add_cos_sq (geoDist u v / 2)

/-- The inner product in terms of the chordal distance: `⟨u, v⟩ = 1 - ‖u - v‖² / 2`. -/
theorem inner_eq_one_sub (u v : Sph d) :
    inner ℝ (u : 𝔼 d) (v : 𝔼 d) = 1 - dist u v ^ 2 / 2 := by
  rw [dist_sq_eq]
  ring

/-- The chord is shorter than the arc. -/
theorem dist_le_geoDist (u v : Sph d) : dist u v ≤ geoDist u v := by
  have := Real.sin_le (x := geoDist u v / 2) (by linarith [geoDist_nonneg u v])
  rw [dist_eq_two_mul_sin]
  linarith

/-- The arc is at most twice as long as the chord. -/
theorem geoDist_le_two_mul_dist (u v : Sph d) : geoDist u v ≤ 2 * dist u v := by
  have h0 := geoDist_nonneg u v
  have h := Real.mul_le_sin (x := geoDist u v / 2) (by linarith)
    (by linarith [geoDist_le_pi u v])
  have h4 : geoDist u v / 4 ≤ 2 / Real.pi * (geoDist u v / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_le_four]
  rw [dist_eq_two_mul_sin]
  linarith

/-- The chordal diameter of the sphere is at most `2`. -/
theorem dist_le_two (u v : Sph d) : dist u v ≤ 2 := by
  rw [dist_eq_two_mul_sin]
  linarith [Real.sin_le_one (geoDist u v / 2)]

/-- The centre of a geodesic ball of positive radius belongs to it. -/
theorem mem_cap_self (u : Sph d) {δ : ℝ} (hδ : 0 < δ) : u ∈ cap u δ := by
  simpa [cap, geoDist_self] using hδ

/-- The geodesic balls are open. -/
theorem isOpen_cap (u : Sph d) (δ : ℝ) : IsOpen (cap u δ) :=
  isOpen_lt (continuous_geoDist u) continuous_const

/-- The geodesic ball is contained in the chordal ball of the same radius. -/
theorem cap_subset_ball (u : Sph d) (δ : ℝ) : cap u δ ⊆ ball u δ := by
  intro v hv
  rw [mem_ball, dist_comm]
  exact (dist_le_geoDist u v).trans_lt hv

/-- The chordal ball of radius `δ` is contained in the geodesic ball of radius `2δ`. -/
theorem ball_subset_cap (u : Sph d) (δ : ℝ) : ball u δ ⊆ cap u (2 * δ) := by
  intro v hv
  rw [mem_ball, dist_comm] at hv
  exact (geoDist_le_two_mul_dist u v).trans_lt (by linarith)

/-- The chordal ball of radius `δ / 2` is contained in the geodesic ball of radius `δ`. -/
theorem ball_half_subset_cap (u : Sph d) (δ : ℝ) : ball u (δ / 2) ⊆ cap u δ := by
  simpa only [mul_div_cancel₀ δ two_ne_zero] using ball_subset_cap u (δ / 2)

/-- Every ball of the chordal metric is a geodesic ball. -/
theorem exists_ball_eq_cap {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ', 0 < δ' ∧ ∀ u : Sph d, ball u δ = cap u δ' := by
  rcases lt_or_ge 2 δ with h2 | h2
  · refine ⟨4, by norm_num, fun u ↦ ?_⟩
    ext v
    have h1 : dist v u < δ := (dist_le_two v u).trans_lt h2
    have h3 : geoDist u v < 4 := (geoDist_le_pi u v).trans_lt Real.pi_lt_four
    exact iff_of_true h1 h3
  have ha : 0 < Real.arcsin (δ / 2) := Real.arcsin_pos.2 (by linarith)
  refine ⟨2 * Real.arcsin (δ / 2), by linarith, fun u ↦ ?_⟩
  ext v
  have h0 := geoDist_nonneg u v
  have h1 := geoDist_le_pi u v
  have key : geoDist u v / 2 < Real.arcsin (δ / 2) ↔ Real.sin (geoDist u v / 2) < δ / 2 :=
    Real.lt_arcsin_iff_sin_lt ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith, by linarith⟩
  change dist v u < δ ↔ geoDist u v < 2 * Real.arcsin (δ / 2)
  rw [dist_comm, dist_eq_two_mul_sin]
  constructor
  · intro h
    linarith [key.2 (by linarith)]
  · intro h
    linarith [key.1 (by linarith)]

/-- Every geodesic ball is a ball of the chordal metric. -/
theorem exists_cap_eq_ball {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ', 0 < δ' ∧ ∀ u : Sph d, cap u δ = ball u δ' := by
  rcases lt_or_ge Real.pi δ with h2 | h2
  · refine ⟨3, by norm_num, fun u ↦ ?_⟩
    ext v
    have h1 : geoDist u v < δ := (geoDist_le_pi u v).trans_lt h2
    have h3 : dist v u < 3 := (dist_le_two v u).trans_lt (by norm_num)
    exact iff_of_true h1 h3
  have hs : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  refine ⟨2 * Real.sin (δ / 2), by linarith, fun u ↦ ?_⟩
  ext v
  have h0 := geoDist_nonneg u v
  have h1 := geoDist_le_pi u v
  have key : Real.sin (geoDist u v / 2) < Real.sin (δ / 2) ↔ geoDist u v / 2 < δ / 2 :=
    Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩
  change geoDist u v < δ ↔ dist v u < 2 * Real.sin (δ / 2)
  rw [dist_comm, dist_eq_two_mul_sin]
  constructor
  · intro h
    linarith [key.2 (by linarith)]
  · intro h
    linarith [key.1 (by linarith)]

/-- For `L = 0` the scaled ball `B(u, r/L)` is the whole sphere. -/
theorem scaledCap_zero (u : Sph d) {r : ℝ} (hr : 0 < r) : scaledCap u r 0 = univ := by
  ext v
  simp [scaledCap, hr]

/-- For `L ≥ 1` the scaled ball `B(u, r/L)` is the geodesic ball of radius `r / L`. -/
theorem scaledCap_eq_cap (u : Sph d) (r : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    scaledCap u r L = cap u (r / L) := by
  ext v
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  change (L : ℝ) * geoDist u v < r ↔ geoDist u v < r / L
  rw [lt_div_iff₀' hL0]

/-- An orthonormal pair of vectors of `ℝ^{d+1}`: an oriented great circle. -/
structure IsONPair (a b : 𝔼 d) : Prop where
  /-- The first vector is a unit vector. -/
  norm_left : ‖a‖ = 1
  /-- The second vector is a unit vector. -/
  norm_right : ‖b‖ = 1
  /-- The two vectors are orthogonal. -/
  inner_eq_zero : inner ℝ a b = 0

private theorem exists_unit_orthogonal (hd : 1 ≤ d) (u : Sph d) :
    ∃ b : 𝔼 d, IsONPair (u : 𝔼 d) b := by
  have hfin := finrank_orthogonal_sph u
  have hne : (ℝ ∙ (u : 𝔼 d))ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfin
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖w‖⁻¹ • w, norm_eq_of_mem_sphere u, norm_smul_inv_norm hw0, ?_⟩
  rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, mul_zero]

private theorem IsONPair.inner_circle {a b : 𝔼 d} (h : IsONPair a b) (s t : ℝ) :
    inner ℝ (Real.cos s • a + Real.sin s • b) (Real.cos t • a + Real.sin t • b) =
      Real.cos (s - t) := by
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm, h.inner_eq_zero]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h.norm_left, h.norm_right, h.inner_eq_zero, hba, Real.cos_sub]
  ring

private theorem IsONPair.norm_circle {a b : 𝔼 d} (h : IsONPair a b) (s : ℝ) :
    ‖Real.cos s • a + Real.sin s • b‖ = 1 := by
  have h1 := h.inner_circle s s
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h1, one_pow])

/-- For `d ≥ 1` there is a great circle through any two points `u`, `v` (also if `v = ± u`). -/
theorem exists_isONPair (hd : 1 ≤ d) (u v : Sph d) : ∃ b : 𝔼 d, IsONPair (u : 𝔼 d) b ∧
    (v : 𝔼 d) = Real.cos (geoDist u v) • (u : 𝔼 d) + Real.sin (geoDist u v) • b := by
  set θ := geoDist u v
  set w : 𝔼 d := (v : 𝔼 d) - Real.cos θ • (u : 𝔼 d) with hw
  have hc : Real.cos θ = inner ℝ (u : 𝔼 d) (v : 𝔼 d) := cos_geoDist u v
  have huw : inner ℝ (u : 𝔼 d) w = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, hc]
    ring
  have hwn : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [hw, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, real_inner_comm, ← hc]
    linear_combination -Real.sin_sq_add_cos_sq θ
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (geoDist_nonneg u v) (geoDist_le_pi u v)
  have hnw : ‖w‖ = Real.sin θ := (sq_eq_sq₀ (norm_nonneg _) hsin).1 hwn
  have hv : (v : 𝔼 d) = Real.cos θ • (u : 𝔼 d) + w := by rw [hw]; abel
  rcases eq_or_ne (Real.sin θ) 0 with h0 | h0
  · obtain ⟨b, hb⟩ := exists_unit_orthogonal hd u
    refine ⟨b, hb, ?_⟩
    have : w = 0 := norm_eq_zero.1 (hnw.trans h0)
    rw [h0, zero_smul]
    rwa [this] at hv
  · refine ⟨(Real.sin θ)⁻¹ • w, ⟨norm_eq_of_mem_sphere u, ?_, ?_⟩, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hsin, hnw, inv_mul_cancel₀ h0]
    · rw [real_inner_smul_right, huw, mul_zero]
    · rwa [smul_inv_smul₀ h0]

/-- The point at geodesic distance `s` from `v` on an arc from `v` to `u`. -/
theorem exists_geoDist_eq (hd : 1 ≤ d) (u v : Sph d) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ geoDist v u) :
    ∃ y : Sph d, geoDist v y = s ∧ geoDist y u = geoDist v u - s := by
  obtain ⟨b, hb, hu⟩ := exists_isONPair hd v u
  set θ := geoDist v u
  have hθ : θ ≤ Real.pi := geoDist_le_pi v u
  let y : Sph d := ⟨Real.cos s • (v : 𝔼 d) + Real.sin s • b,
    mem_sphere_zero_iff_norm.2 (hb.norm_circle s)⟩
  have hv : (v : 𝔼 d) = Real.cos 0 • (v : 𝔼 d) + Real.sin 0 • b := by simp
  refine ⟨y, ?_, ?_⟩
  · have h1 : inner ℝ (v : 𝔼 d) (y : 𝔼 d) = Real.cos s := by
      have h := hb.inner_circle 0 s
      rwa [← hv, zero_sub, Real.cos_neg] at h
    rw [geoDist, h1, Real.arccos_cos hs (hs'.trans hθ)]
  · have h1 : inner ℝ (y : 𝔼 d) (u : 𝔼 d) = Real.cos (θ - s) := by
      have h := hb.inner_circle s θ
      rw [← hu] at h
      rw [← Real.cos_neg, neg_sub]
      exact h
    rw [geoDist, h1, Real.arccos_cos (by linarith) (by linarith)]

/-- There is a point at any prescribed geodesic distance `s ∈ [0, π]`. -/
theorem exists_geoDist_eq_of_le_pi (hd : 1 ≤ d) (u : Sph d) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ Real.pi) : ∃ y : Sph d, geoDist u y = s := by
  obtain ⟨b, hb⟩ := exists_unit_orthogonal hd u
  let y : Sph d := ⟨Real.cos s • (u : 𝔼 d) + Real.sin s • b,
    mem_sphere_zero_iff_norm.2 (hb.norm_circle s)⟩
  refine ⟨y, ?_⟩
  have h1 : inner ℝ (u : 𝔼 d) (y : 𝔼 d) = Real.cos s := by
    have h := hb.inner_circle 0 s
    rw [zero_sub, Real.cos_neg] at h
    simpa using h
  rw [geoDist, h1, Real.arccos_cos hs hs']

/-- Doubling for geodesic balls gives doubling for chordal balls. -/
theorem IsDoubling.mDoubling {D : ℝ≥0} {μ : Measure (Sph d)} (h : IsDoubling D μ) :
    MDoubling (D ^ 2) μ := by
  intro u r hr
  have h1 := h u (2 * r) (by positivity)
  have h2 := h u r hr
  calc μ (ball u (2 * r)) ≤ μ (cap u (2 * (2 * r))) := measure_mono (ball_subset_cap u _)
    _ ≤ D * (D * μ (cap u r)) := h1.trans (by gcongr)
    _ ≤ (D ^ 2 : ℝ≥0) * μ (ball u r) := by
        rw [← mul_assoc, ENNReal.coe_pow, sq]
        gcongr
        exact cap_subset_ball u r

/-- Doubling for chordal balls gives doubling for geodesic balls. -/
theorem MDoubling.isDoubling {D : ℝ≥0} {μ : Measure (Sph d)} (h : MDoubling D μ) :
    IsDoubling (D ^ 2) μ := by
  intro u δ _
  have h1 := h.measure_ball_le u (s := 2 * δ) (t := δ / 2) 2 (by linarith)
  calc μ (cap u (2 * δ)) ≤ μ (ball u (2 * δ)) := measure_mono (cap_subset_ball u _)
    _ ≤ (D : ℝ≥0∞) ^ 2 * μ (ball u (δ / 2)) := h1
    _ ≤ (D ^ 2 : ℝ≥0) * μ (cap u δ) := by
        rw [ENNReal.coe_pow]
        gcongr
        exact ball_half_subset_cap u δ

/-- Relative density in geodesic balls gives relative density in chordal balls. -/
theorem DenseBound.ball {D ρ : ℝ≥0} {μ : Measure (Sph d)} (hD : IsDoubling D μ) {r : ℝ}
    (hr : 0 < r) {L : ℕ} (hL : 1 ≤ L) {E : Set (Sph d)} (h : DenseBound μ r ρ L E) (u : Sph d) :
    ρ * μ (ball u (r / L)) ≤ D * μ (E ∩ ball u (r / L)) := by
  have hrL : 0 < r / L := div_pos hr (by exact_mod_cast hL)
  have hcap := h u
  rw [scaledCap_eq_cap u r hL] at hcap
  have h2 : μ (Metric.ball u (r / L)) ≤ D * μ (cap u (r / L)) :=
    (measure_mono (ball_subset_cap u _)).trans (hD u _ hrL)
  calc ρ * μ (Metric.ball u (r / L)) ≤ ρ * (D * μ (cap u (r / L))) := by gcongr
    _ = D * (ρ * μ (cap u (r / L))) := by ring
    _ ≤ D * μ (E ∩ Metric.ball u (r / L)) := by
        gcongr
        exact hcap.trans (measure_mono (inter_subset_inter_right _ (cap_subset_ball u _)))

/-- Relative density in chordal balls gives relative density in geodesic balls, with the double
radius. -/
theorem denseBound_of_ball {D ρ : ℝ≥0} {μ : Measure (Sph d)} (hD : IsDoubling D μ) {r : ℝ}
    (hr : 0 < r) {L : ℕ} (hL : 1 ≤ L) {E : Set (Sph d)}
    (h : ∀ u : Sph d, D * ρ * μ (ball u (r / L)) ≤ μ (E ∩ ball u (r / L))) :
    DenseBound μ (2 * r) ρ L E := by
  intro u
  have hrL : 0 < r / L := div_pos hr (by exact_mod_cast hL)
  rw [scaledCap_eq_cap u _ hL, mul_div_assoc]
  calc ρ * μ (cap u (2 * (r / L))) ≤ ρ * (D * μ (cap u (r / L))) := by
        gcongr
        exact hD u _ hrL
    _ = D * ρ * μ (cap u (r / L)) := by ring
    _ ≤ D * ρ * μ (ball u (r / L)) := by
        gcongr
        exact cap_subset_ball u _
    _ ≤ μ (E ∩ ball u (r / L)) := h u
    _ ≤ μ (E ∩ cap u (2 * (r / L))) :=
        measure_mono (inter_subset_inter_right _ (ball_subset_cap u _))

/-- For `L = 0` relative density is a statement on the whole sphere, and it is the same as relative
density for `L = 1` at a radius larger than `π`. -/
theorem DenseBound.one_of_zero {ρ : ℝ≥0} {μ : Measure (Sph d)} {r : ℝ} (hr : 0 < r)
    {E : Set (Sph d)} (h : DenseBound μ r ρ 0 E) : DenseBound μ 4 ρ 1 E := by
  intro u
  have h4 : scaledCap u 4 1 = univ := by
    refine eq_univ_of_forall fun v ↦ ?_
    change ((1 : ℕ) : ℝ) * geoDist u v < 4
    rw [Nat.cast_one, one_mul]
    exact (geoDist_le_pi u v).trans_lt Real.pi_lt_four
  have h0 := h u
  rw [scaledCap_zero u hr] at h0
  rwa [h4]

/-- Doubling the degree and the radius does not change the caps. -/
theorem DenseBound.two_mul {μ : Measure (Sph d)} {r : ℝ} {ρ : ℝ≥0} {L : ℕ} {E : Set (Sph d)}
    (h : DenseBound μ r ρ L E) : DenseBound μ (2 * r) ρ (2 * L) E := by
  intro u
  have : scaledCap u (2 * r) (2 * L) = scaledCap u r L := by
    ext v
    change ((2 * L : ℕ) : ℝ) * geoDist u v < 2 * r ↔ (L : ℝ) * geoDist u v < r
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_lt_mul_iff_right₀ two_pos]
  rw [this]
  exact h u

end ENS
