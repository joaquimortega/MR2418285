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

## Implementation notes

* The measure of a set of the sphere is bounded by the volume of its preimage under the exponential
  map by comparing Hausdorff measures in dimension `d + 1`, which the Lipschitz map
  `(t, w) ↦ t e(w)` increases at most by a constant.
* SIMPLIFICATION: the Lipschitz constant of `w ↦ sinc ‖w‖ • ι w` is obtained from the inequalities
  for `sin`, without the derivative of `sinc`.
* In `ENS.exists_surface_cap_diff_le` the two cases `δ ≤ π` and `δ > π` are treated together with
  the radius `min δ π`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- Coordinates of `z^⊥`: a linear isometry of `ℝ^d` onto the orthogonal complement of `z`. -/
private theorem exists_frame (z : Sph d) :
    ∃ ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d), (∀ w, inner ℝ (z : 𝔼 d) (ι w) = (0 : ℝ)) ∧
      ∀ b : 𝔼 d, inner ℝ (z : 𝔼 d) b = (0 : ℝ) → ∃ w, ι w = b := by
  have hz : (z : 𝔼 d) ≠ 0 := by
    have : ‖(z : 𝔼 d)‖ = 1 := by simp
    exact norm_ne_zero_iff.1 (by simp [this])
  set K : Submodule ℝ (𝔼 d) := (ℝ ∙ (z : 𝔼 d))ᗮ
  have : Fact (Module.finrank ℝ (𝔼 d) = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hdim : Module.finrank ℝ K = d := Submodule.finrank_orthogonal_span_singleton hz
  set e := ((stdOrthonormalBasis ℝ K).reindex (finCongr hdim)).repr.symm
  refine ⟨K.subtypeₗᵢ.comp e.toLinearIsometry, fun w ↦ ?_, fun b hb ↦ ?_⟩
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (e w).property
  · have hbK : b ∈ K := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hb
    exact ⟨e.symm ⟨b, hbK⟩, by simp⟩

/-- The exponential map at `z`, read in the frame `ι`. -/
private def expVec (z : Sph d) (ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d))
    (w : EuclideanSpace ℝ (Fin d)) : 𝔼 d :=
  Real.cos ‖w‖ • (z : 𝔼 d) + Real.sinc ‖w‖ • ι w

private theorem sinc_mul_self (x : ℝ) : Real.sinc x * x = Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]

private theorem norm_expVec {z : Sph d} {ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d)}
    (hι : ∀ w, inner ℝ (z : 𝔼 d) (ι w) = (0 : ℝ)) (w : EuclideanSpace ℝ (Fin d)) :
    ‖expVec z ι w‖ = 1 := by
  have hz : ‖(z : 𝔼 d)‖ = 1 := by simp
  have hsq : ‖expVec z ι w‖ ^ 2 = 1 := by
    rw [expVec, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hι, norm_smul,
      norm_smul, hz, ι.norm_map, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, ← mul_pow (Real.sinc _), sinc_mul_self]
    linear_combination Real.cos_sq_add_sin_sq ‖w‖
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq

private theorem abs_sinc_sub_mul_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    |Real.sinc a - Real.sinc b| * b ≤ 2 * (a - b) := by
  rcases hb.eq_or_lt with rfl | hb0
  · simpa using hab
  have ha : 0 < a := hb0.trans_le hab
  have hkey : (Real.sinc a - Real.sinc b) * b =
      (Real.sin a - Real.sin b) * (b / a) + Real.sin b / a * (b - a) := by
    rw [Real.sinc_of_ne_zero ha.ne', Real.sinc_of_ne_zero hb0.ne']
    field_simp
    ring
  have h1 : |(Real.sin a - Real.sin b) * (b / a)| ≤ (a - b) * 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b / a)]
    exact mul_le_mul ((Real.abs_sin_sub_sin_le a b).trans_eq (abs_of_nonneg (by linarith)))
      ((div_le_one ha).2 hab) (by positivity) (by linarith)
  have h2 : |Real.sin b / a * (b - a)| ≤ 1 * (a - b) := by
    rw [abs_mul, abs_div, abs_of_pos ha, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ a - b)]
    exact mul_le_mul_of_nonneg_right
      ((div_le_one ha).2 (Real.abs_sin_le_abs.trans ((abs_of_nonneg hb).trans_le hab)))
      (by linarith)
  calc |Real.sinc a - Real.sinc b| * b = |(Real.sinc a - Real.sinc b) * b| := by
        rw [abs_mul, abs_of_nonneg hb]
    _ ≤ 2 * (a - b) := by
        rw [hkey]
        exact (abs_add_le _ _).trans (by linarith)

private theorem norm_expVec_sub_le {z : Sph d} {ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d)}
    (w w' : EuclideanSpace ℝ (Fin d)) : ‖expVec z ι w - expVec z ι w'‖ ≤ 4 * ‖w - w'‖ := by
  wlog h : ‖w'‖ ≤ ‖w‖ generalizing w w'
  · rw [norm_sub_rev, norm_sub_rev w]
    exact this w' w (le_of_not_ge h)
  have hz : ‖(z : 𝔼 d)‖ = 1 := by simp
  have hab : ‖w‖ - ‖w'‖ ≤ ‖w - w'‖ := norm_sub_norm_le _ _
  have hsplit : expVec z ι w - expVec z ι w' = (Real.cos ‖w‖ - Real.cos ‖w'‖) • (z : 𝔼 d) +
      (Real.sinc ‖w‖ • ι (w - w') + (Real.sinc ‖w‖ - Real.sinc ‖w'‖) • ι w') := by
    simp only [expVec, map_sub]
    module
  have h1 : ‖(Real.cos ‖w‖ - Real.cos ‖w'‖) • (z : 𝔼 d)‖ ≤ ‖w - w'‖ := by
    rw [norm_smul, hz, mul_one, Real.norm_eq_abs]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rwa [abs_of_nonneg (by linarith)]
  have h2 : ‖Real.sinc ‖w‖ • ι (w - w')‖ ≤ ‖w - w'‖ := by
    rw [norm_smul, ι.norm_map, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sinc_le_one _)
  have h3 : ‖(Real.sinc ‖w‖ - Real.sinc ‖w'‖) • ι w'‖ ≤ 2 * ‖w - w'‖ := by
    rw [norm_smul, ι.norm_map, Real.norm_eq_abs]
    exact (abs_sinc_sub_mul_le (norm_nonneg _) h).trans (by linarith)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have := (norm_add_le (Real.sinc ‖w‖ • ι (w - w'))
    ((Real.sinc ‖w‖ - Real.sinc ‖w'‖) • ι w')).trans (add_le_add h2 h3)
  linarith

/-- The exponential map at `z` with values in the sphere. -/
private def expSph (z : Sph d) (ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d))
    (hι : ∀ w, inner ℝ (z : 𝔼 d) (ι w) = (0 : ℝ)) (w : EuclideanSpace ℝ (Fin d)) : Sph d :=
  ⟨expVec z ι w, by simpa using norm_expVec hι w⟩

private theorem continuous_expSph {z : Sph d} {ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d)}
    (hι : ∀ w, inner ℝ (z : 𝔼 d) (ι w) = (0 : ℝ)) : Continuous (expSph z ι hι) := by
  refine Continuous.subtype_mk ?_ _
  unfold expVec
  exact ((Real.continuous_cos.comp continuous_norm).smul continuous_const).add
    ((Real.continuous_sinc.comp continuous_norm).smul ι.continuous)

private theorem geoDist_expSph {z : Sph d} {ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d)}
    (hι : ∀ w, inner ℝ (z : 𝔼 d) (ι w) = (0 : ℝ)) {w : EuclideanSpace ℝ (Fin d)}
    (hw : ‖w‖ ≤ Real.pi) : geoDist z (expSph z ι hι w) = ‖w‖ := by
  have hz : ‖(z : 𝔼 d)‖ = 1 := by simp
  have : inner ℝ (z : 𝔼 d) (expVec z ι w) = Real.cos ‖w‖ := by
    rw [expVec, inner_add_right, real_inner_smul_right, real_inner_smul_right, hι,
      real_inner_self_eq_norm_sq, hz]
    ring
  rw [geoDist, expSph, this, Real.arccos_cos (norm_nonneg _) hw]

/-- Lipschitz maps from `ℝ × ℝ^d` to `ℝ^{d+1}` increase the volume at most by a constant. -/
private theorem exists_volume_image_le (d : ℕ) (K : ℝ≥0) : ∃ C : ℝ≥0,
    ∀ (F : ℝ × EuclideanSpace ℝ (Fin d) → 𝔼 d) (S : Set (ℝ × EuclideanSpace ℝ (Fin d))),
      LipschitzOnWith K F S → volume (F '' S) ≤ C * volume S := by
  set n : ℕ := d + 1 with hn
  have hn1 : Module.finrank ℝ (𝔼 d) = n := finrank_euclideanSpace_fin
  have hn2 : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = n := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, hn, add_comm]
  have h1 : (μH[(n : ℝ)] : Measure (𝔼 d)).IsAddHaarMeasure := by
    rw [← hn1]
    infer_instance
  have h2 : (μH[(n : ℝ)] : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
    rw [← hn2]
    infer_instance
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  set a := Measure.addHaarScalarFactor (μH[(n : ℝ)] : Measure (𝔼 d)) volume
  set b := Measure.addHaarScalarFactor
    (μH[(n : ℝ)] : Measure (ℝ × EuclideanSpace ℝ (Fin d))) volume
  have ha : (μH[(n : ℝ)] : Measure (𝔼 d)) = a • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hb : (μH[(n : ℝ)] : Measure (ℝ × EuclideanSpace ℝ (Fin d))) = b • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have ha0 : a ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  refine ⟨a⁻¹ * K ^ n * b, fun F S hF ↦ ?_⟩
  have h := hF.hausdorffMeasure_image_le (d := (n : ℝ)) (Nat.cast_nonneg n)
  rw [ha, hb, ENNReal.rpow_natCast] at h
  simp only [_root_.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  calc volume (F '' S) = (a⁻¹ : ℝ≥0) * ((a : ℝ≥0∞) * volume (F '' S)) := by
        rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ ha0, ENNReal.coe_one, one_mul]
    _ ≤ (a⁻¹ : ℝ≥0) * ((K : ℝ≥0∞) ^ n * (b * volume S)) := by gcongr
    _ = (a⁻¹ * K ^ n * b : ℝ≥0) * volume S := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_pow]
        simp only [mul_assoc]

/-- The measure of a set of the sphere is at most a constant times the measure of its preimage
under the exponential map. -/
private theorem exists_surface_le_volume_preimage (hd : 1 ≤ d) : ∃ C : ℝ≥0,
    ∀ (z : Sph d) (ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] (𝔼 d))
      (hι : ∀ w, inner ℝ (z : 𝔼 d) (ι w) = (0 : ℝ)),
      (∀ b : 𝔼 d, inner ℝ (z : 𝔼 d) b = (0 : ℝ) → ∃ w, ι w = b) →
      ∀ (δ : ℝ) (A : Set (Sph d)), MeasurableSet A → (∀ v ∈ A, geoDist z v ≤ δ) →
        surface d A ≤ C * volume (expSph z ι hι ⁻¹' A ∩ closedBall 0 δ) := by
  obtain ⟨C, hC⟩ := exists_volume_image_le d 5
  refine ⟨(d + 1 : ℕ) * C, fun z ι hι hsurj δ A hA hAδ ↦ ?_⟩
  set G := expSph z ι hι ⁻¹' A ∩ closedBall 0 δ
  set F : ℝ × EuclideanSpace ℝ (Fin d) → 𝔼 d := fun p ↦ p.1 • expVec z ι p.2 with hF
  have hlip : LipschitzOnWith 5 F (Ioo (0 : ℝ) 1 ×ˢ G) := by
    refine LipschitzOnWith.of_dist_le_mul fun p _ q hq ↦ ?_
    have hsplit : F p - F q =
        (p.1 - q.1) • expVec z ι p.2 + q.1 • (expVec z ι p.2 - expVec z ι q.2) := by
      simp only [hF]
      module
    have h1 : |p.1 - q.1| ≤ dist p q := le_max_left (dist p.1 q.1) (dist p.2 q.2)
    have h2 : ‖p.2 - q.2‖ ≤ dist p q := by
      rw [← dist_eq_norm]
      exact le_max_right (dist p.1 q.1) (dist p.2 q.2)
    have h3 : ‖q.1 • (expVec z ι p.2 - expVec z ι q.2)‖ ≤ 4 * ‖p.2 - q.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg hq.1.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq.1.2.le).trans (norm_expVec_sub_le _ _)
    rw [dist_eq_norm, hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_expVec hι, mul_one, Real.norm_eq_abs, NNReal.coe_ofNat]
    linarith
  have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' A) ⊆ F '' (Ioo (0 : ℝ) 1 ×ˢ G) := by
    rintro _ ⟨t, ht, _, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨b, hb, hvb⟩ := exists_isONPair hd z v
    obtain ⟨β, hβ⟩ := hsurj b hb.inner_eq_zero
    have hβ1 : ‖β‖ = 1 := by rw [← ι.norm_map, hβ, hb.norm_right]
    set θ := geoDist z v
    have hθ0 : 0 ≤ θ := geoDist_nonneg _ _
    have hnorm : ‖θ • β‖ = θ := by rw [norm_smul, hβ1, mul_one, Real.norm_of_nonneg hθ0]
    have hev : expVec z ι (θ • β) = v := by
      rw [expVec, hnorm, map_smul, hβ, smul_smul, sinc_mul_self, ← hvb]
    have hev' : expSph z ι hι (θ • β) = v := Subtype.ext hev
    refine ⟨(t, θ • β), ⟨ht, ?_, ?_⟩, ?_⟩
    · rwa [mem_preimage, hev']
    · rw [mem_closedBall_zero_iff, hnorm]
      exact hAδ v hv
    · simp only [hF, hev]
  have hvol : volume (Ioo (0 : ℝ) 1 ×ˢ G) = volume G := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      one_mul]
  rw [Measure.toSphere_apply' _ hA, finrank_euclideanSpace_fin, ENNReal.coe_mul,
    ENNReal.coe_natCast, mul_assoc]
  gcongr
  exact (measure_mono hsub).trans ((hC F _ hlip).trans_eq (by rw [hvol]))

/-- Polar coordinates: a subset of the ball of radius `δ` has volume at most `δ^{d-1}` times the
integral over the directions of the linear measure of its radial slices. -/
private theorem volume_le_lintegral_slices (hd : 1 ≤ d) {δ : ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : MeasurableSet G) (hGδ : G ⊆ closedBall 0 δ) :
    volume G ≤ ENNReal.ofReal (δ ^ (d - 1)) *
      ∫⁻ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        volume {t ∈ Ioo 0 δ | t • (ω : EuclideanSpace ℝ (Fin d)) ∈ G}
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set τ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  set Φ := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) with hΦ
  set f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p ↦ G.indicator 1 ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) with hf
  have hfm : Measurable f := by
    refine (measurable_one.indicator hG).comp (Continuous.measurable ?_)
    fun_prop
  have h1 : volume G = ∫⁻ p, f p ∂τ.prod (.volumeIoiPow (d - 1)) := by
    have hmp :=
      (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_homeomorphUnitSphereProd
    rw [finrank_euclideanSpace_fin] at hmp
    rw [← hmp.lintegral_comp hfm]
    have : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        f (Φ x) = G.indicator 1 (x : EuclideanSpace ℝ (Fin d)) := by
      intro x
      have hx : ‖(x : EuclideanSpace ℝ (Fin d))‖ ≠ 0 := norm_ne_zero_iff.2 x.property
      simp [hf, hΦ, smul_inv_smul₀ hx]
    simp only [← hΦ, this]
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl
      (fun x ↦ G.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x),
      restrict_compl_singleton, lintegral_indicator_one hG]
  rw [h1, lintegral_prod _ hfm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω ↦ ?_
  set T := {t ∈ Ioo 0 δ | t • (ω : EuclideanSpace ℝ (Fin d)) ∈ G}
  have hTm : MeasurableSet T :=
    measurableSet_Ioo.inter ((continuous_id.smul continuous_const).measurable hG)
  have hle : ∀ r : Ioi (0 : ℝ), (r : ℝ) ≠ δ →
      ENNReal.ofReal ((r : ℝ) ^ (d - 1)) * f (ω, r) ≤
        ENNReal.ofReal (δ ^ (d - 1)) * T.indicator 1 (r : ℝ) := by
    intro r hrδ
    have hr0 : (0 : ℝ) < r := r.property
    by_cases hr : (r : ℝ) • (ω : EuclideanSpace ℝ (Fin d)) ∈ G
    · have hrle : (r : ℝ) ≤ δ := by
        have := mem_closedBall_zero_iff.1 (hGδ hr)
        rwa [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ω, mul_one] at this
      have hrT : (r : ℝ) ∈ T := ⟨⟨hr0, hrle.lt_of_ne hrδ⟩, hr⟩
      simp only [hf, indicator_of_mem hr, indicator_of_mem hrT, Pi.one_apply, mul_one]
      gcongr
    · simp [hf, hr]
  have hae : ∀ᵐ r : Ioi (0 : ℝ) ∂(volume.comap Subtype.val), (r : ℝ) ≠ δ := by
    rw [ae_iff]
    simp only [not_not]
    rw [comap_subtypeVal_apply measurableSet_Ioi]
    exact measure_mono_null (by rintro _ ⟨r, hr, rfl⟩; exact hr) (measure_singleton δ)
  unfold Measure.volumeIoiPow
  have hfω : Measurable fun r : Ioi (0 : ℝ) ↦ f (ω, r) := hfm.comp measurable_prodMk_left
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hfω]
  refine (lintegral_mono_ae (hae.mono hle)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_subtype_comap measurableSet_Ioi (fun r ↦ T.indicator (1 : ℝ → ℝ≥0∞) r),
    lintegral_indicator_one hTm]
  gcongr
  exact Measure.restrict_le_self

/-- A cap of radius `ρ ≤ π` has measure at least a constant times `ρ^d`. -/
private theorem exists_le_surface_cap (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ (u : Sph d) (ρ : ℝ),
    0 < ρ → ρ ≤ Real.pi → ENNReal.ofReal (c * ρ ^ d) ≤ surface d (cap u ρ) := by
  obtain ⟨c, C, hc, h⟩ := exists_surface_ball_bounds hd
  refine ⟨c / 2 ^ d, div_pos (by exact_mod_cast hc) (by positivity), fun u ρ hρ hρπ ↦ ?_⟩
  have h1 := (h u (ρ / 2) (by positivity) (by linarith [Real.pi_le_four])).1
  have h2 : ball u (ρ / 2) ⊆ cap u ρ := by
    have := ball_subset_cap u (ρ / 2)
    rwa [mul_div_cancel₀ ρ two_ne_zero] at this
  refine le_trans (le_of_eq ?_) (h1.trans (measure_mono h2))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), div_pow]
  congr 1
  ring

/-- **Slicing**: a set of positive density in `B(z, δ)` has positive linear density on an arc of a
great circle that starts at `z`. -/
theorem exists_direction (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ (z : Sph d) (δ : ℝ), 0 < δ →
    δ ≤ Real.pi → ∀ (E : Set (Sph d)) (η : ℝ≥0), MeasurableSet E →
      η * surface d (cap z δ) ≤ surface d (E ∩ cap z δ) → ∃ (b : 𝔼 d) (h : IsONPair (z : 𝔼 d) b),
        ENNReal.ofReal (c * η * δ) ≤ volume {t ∈ Ioo 0 δ | rot h t z ∈ E} := by
  obtain ⟨c₀, hc₀, hcap⟩ := exists_le_surface_cap hd
  obtain ⟨K, hK⟩ := exists_surface_le_volume_preimage hd
  set τ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  set T : ℝ≥0 := (τ univ).toNNReal
  have hTτ : (T : ℝ≥0∞) = τ univ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  set c : ℝ := c₀ / (2 * (K * T + 1)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, fun z δ hδ hδπ E η hE hdens ↦ ?_⟩
  rcases (zero_le : 0 ≤ η).eq_or_lt with hη | hη
  · obtain ⟨b, hb, -⟩ := exists_isONPair hd z z
    exact ⟨b, hb, by simp [← hη]⟩
  have : (0 : ℝ) < η := by exact_mod_cast hη
  obtain ⟨ι, hι, hsurj⟩ := exists_frame z
  set A := E ∩ cap z δ
  have hAm : MeasurableSet A := hE.inter (isOpen_cap z δ).measurableSet
  set G := expSph z ι hι ⁻¹' A ∩ closedBall 0 δ
  have hGm : MeasurableSet G :=
    ((continuous_expSph hι).measurable hAm).inter measurableSet_closedBall
  have hex : ∃ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ENNReal.ofReal (c * η * δ) ≤
        volume {t ∈ Ioo 0 δ | t • (ω : EuclideanSpace ℝ (Fin d)) ∈ G} := by
    by_contra! hcon
    have h1 : volume G ≤ ENNReal.ofReal (δ ^ (d - 1)) * (ENNReal.ofReal (c * η * δ) * T) := by
      refine (volume_le_lintegral_slices hd hGm inter_subset_right).trans ?_
      gcongr
      rw [hTτ, ← lintegral_const]
      exact lintegral_mono fun ω ↦ (hcon ω).le
    have h2 : (η : ℝ≥0∞) * ENNReal.ofReal (c₀ * δ ^ d) ≤ K * volume G := by
      refine le_trans ?_ (hK z ι hι hsurj δ A hAm fun v hv ↦ le_of_lt hv.2)
      refine le_trans ?_ hdens
      gcongr
      exact hcap z δ hδ hδπ
    have h3 := h2.trans (mul_le_mul_right h1 (K : ℝ≥0∞))
    rw [← ENNReal.ofReal_coe_nnreal (p := η), ← ENNReal.ofReal_coe_nnreal (p := K),
      ← ENNReal.ofReal_coe_nnreal (p := T), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have hpow : δ ^ (d - 1) * δ = δ ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have h4 : (K : ℝ) * (δ ^ (d - 1) * (c * η * δ * T)) = (η * δ ^ d) * (c * (K * T)) := by
      rw [← hpow]
      ring
    have h5 : c * (K * T) < c₀ := by
      rw [hc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      refine mul_lt_mul_of_pos_left ?_ hc₀
      have : (0 : ℝ) ≤ K * T := by positivity
      linarith
    have h6 := mul_lt_mul_of_pos_left h5 (show (0 : ℝ) < η * δ ^ d by positivity)
    rw [h4] at h3
    linarith
  obtain ⟨ω, hω⟩ := hex
  have hω1 : ‖(ω : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere ω
  have hON : IsONPair (z : 𝔼 d) (ι ω) :=
    ⟨by simp, by rw [ι.norm_map, hω1], hι _⟩
  refine ⟨ι ω, hON, hω.trans (measure_mono ?_)⟩
  rintro t ⟨ht, htG⟩
  refine ⟨ht, ?_⟩
  have hnorm : ‖t • (ω : EuclideanSpace ℝ (Fin d))‖ = t := by
    rw [norm_smul, hω1, mul_one, Real.norm_of_nonneg ht.1.le]
  have heq : rot hON t z = expSph z ι hι (t • (ω : EuclideanSpace ℝ (Fin d))) := by
    ext1
    rw [coe_rot_of_eq hON t rfl]
    simp only [expSph, expVec, hnorm, map_smul, smul_smul, sinc_mul_self]
  rw [heq]
  exact htG.left.left

/-- Thin annuli have small surface measure. -/
theorem exists_surface_cap_diff_le (hd : 1 ≤ d) {η : ℝ≥0} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ (u : Sph d) (δ : ℝ), 0 < δ →
      surface d (cap u δ \ cap u ((1 - t) * δ)) ≤ η * surface d (cap u δ) := by
  obtain ⟨c₀, hc₀, hcap⟩ := exists_le_surface_cap hd
  obtain ⟨K, hK⟩ := exists_surface_le_volume_preimage hd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set V : ℝ≥0 := (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toNNReal
  have hVv : (V : ℝ≥0∞) = volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.coe_toNNReal measure_ball_lt_top.ne
  have : (0 : ℝ) < η := by exact_mod_cast hη
  set M : ℝ := K * V * d
  have : 0 ≤ M := by positivity
  set t : ℝ := min (1 / 2) (η * c₀ / (M + 1))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨t, ht0, ht1, fun u δ hδ ↦ ?_⟩
  set ρ := min δ Real.pi
  have hρ0 : 0 < ρ := lt_min hδ Real.pi_pos
  have hρπ : ρ ≤ Real.pi := min_le_right _ _
  obtain ⟨ι, hι, hsurj⟩ := exists_frame u
  set S : Set (Sph d) := {v | (1 - t) * ρ ≤ geoDist u v ∧ geoDist u v ≤ ρ}
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const (continuous_geoDist u).measurable).inter
      (measurableSet_le (continuous_geoDist u).measurable measurable_const)
  have hsub : cap u δ \ cap u ((1 - t) * δ) ⊆ S := by
    rintro v ⟨hv1, hv2⟩
    refine ⟨?_, le_min (le_of_lt hv1) (geoDist_le_pi _ _)⟩
    refine le_trans ?_ (not_lt.1 hv2)
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
  have hpre : expSph u ι hι ⁻¹' S ∩ closedBall 0 ρ ⊆
      closedBall 0 ρ \ ball 0 ((1 - t) * ρ) := by
    rintro w ⟨hw1, hw2⟩
    refine ⟨hw2, fun hw3 ↦ ?_⟩
    have hwρ := mem_closedBall_zero_iff.1 hw2
    have := hw1.1
    rw [geoDist_expSph hι (hwρ.trans hρπ)] at this
    exact absurd (mem_ball_zero_iff.1 hw3) (not_lt.2 this)
  have h1t : 0 ≤ 1 - t := by linarith
  have hbern : 1 - (1 - t) ^ d ≤ d * t := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -t by linarith) d
    rw [← sub_eq_add_neg] at this
    linarith
  have hvol : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ \ ball 0 ((1 - t) * ρ)) ≤
      ENNReal.ofReal (d * t * ρ ^ d) * V := by
    have hle : (1 - t) * ρ ≤ ρ := mul_le_of_le_one_left hρ0.le (by linarith)
    rw [measure_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hle))
      measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      Measure.addHaar_closedBall volume _ hρ0.le,
      Measure.addHaar_ball volume _ (mul_nonneg h1t hρ0.le),
      finrank_euclideanSpace_fin, ← hVv, ← ENNReal.sub_mul (fun _ _ ↦ ENNReal.coe_ne_top),
      ← ENNReal.ofReal_sub _ (pow_nonneg (mul_nonneg h1t hρ0.le) _)]
    gcongr
    rw [mul_pow, ← one_sub_mul]
    gcongr
  have hfinal : (K : ℝ) * (d * t * ρ ^ d * V) ≤ η * (c₀ * ρ ^ d) := by
    have h2 : M * t ≤ η * c₀ := by
      have h3 : t * (M + 1) ≤ η * c₀ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith
    calc (K : ℝ) * (d * t * ρ ^ d * V) = M * t * ρ ^ d := by
          simp only [M]
          ring
      _ ≤ η * c₀ * ρ ^ d := by gcongr
      _ = η * (c₀ * ρ ^ d) := mul_assoc _ _ _
  calc surface d (cap u δ \ cap u ((1 - t) * δ)) ≤ surface d S := measure_mono hsub
    _ ≤ K * volume (expSph u ι hι ⁻¹' S ∩ closedBall 0 ρ) :=
        hK u ι hι hsurj ρ S hSm fun v hv ↦ hv.2
    _ ≤ K * (ENNReal.ofReal (d * t * ρ ^ d) * V) := by
        gcongr
        exact (measure_mono hpre).trans hvol
    _ ≤ η * ENNReal.ofReal (c₀ * ρ ^ d) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := η), ← ENNReal.ofReal_coe_nnreal (p := K),
          ← ENNReal.ofReal_coe_nnreal (p := V), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hfinal
    _ ≤ η * surface d (cap u δ) := by
        gcongr
        refine (hcap u ρ hρ0 hρπ).trans (measure_mono fun v hv ↦ ?_)
        exact lt_of_lt_of_le (show geoDist u v < ρ from hv) (min_le_left _ _)

end ENS
