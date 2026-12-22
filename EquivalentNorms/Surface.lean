/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.SpherePoly

/-!
# The surface measure: size of the balls and invariance under rotations (M13a)

## Implementation notes

* A linear isometry of `ℝ^{d+1}` preserves `σ`. This gives both the invariance under the rotations
  `ENS.rot` and, with a reflection, that `σ(B(u, δ))` does not depend on `u`.
* Mathlib's `Measure.toSphereBallBound` is not used: its exponent is `d + 1` instead of `d`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise

namespace ENS

variable {d : ℕ}

/-- The action of a linear isometry of `ℝ^{d+1}` on the sphere preserves the surface measure. -/
private theorem measurePreserving_sphereMap
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (f : Sph d → Sph d) (hf : ∀ x : Sph d, (f x : EuclideanSpace ℝ (Fin (d + 1))) = T x) :
    MeasurePreserving f (surface d) (surface d) := by
  have hcont : Continuous f := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ f) = fun x : Sph d ↦ T x := funext hf
    rw [this]
    exact T.continuous.comp continuous_subtypeVal
  refine ⟨hcont.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hcont.measurable hs,
    Measure.toSphere_apply' _ (hcont.measurable hs), Measure.toSphere_apply' _ hs]
  have himage : Ioo (0 : ℝ) 1 • (Subtype.val '' (f ⁻¹' s)) =
      T ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [mem_preimage, mem_smul, mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨f v, hv, rfl⟩, by rw [map_smul, hf]⟩
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hx⟩
      have hmem : T.symm y ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
        simp
      have hfy : f ⟨T.symm y, hmem⟩ = y := by
        ext1
        simp [hf]
      refine ⟨r, hr, _, ⟨⟨T.symm y, hmem⟩, ?_, rfl⟩, ?_⟩
      · rwa [hfy]
      · apply T.injective
        simpa using hx
  rw [himage]
  congr 1
  exact T.measurePreserving.measure_preimage_emb T.toMeasurableEquiv.measurableEmbedding _

/-- The measure of a ball does not depend on its centre. -/
private theorem surface_ball_eq (u v : Sph d) (δ : ℝ) :
    surface d (ball u δ) = surface d (ball v δ) := by
  set T := (ℝ ∙ ((v : EuclideanSpace ℝ (Fin (d + 1))) - u))ᗮ.reflection
  have hTv : T v = u := Submodule.reflection_sub (by simp)
  have hmem : ∀ x : Sph d, T x ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    simp
  set f : Sph d → Sph d := fun x ↦ ⟨T x, hmem x⟩
  have hf : MeasurePreserving f (surface d) (surface d) :=
    measurePreserving_sphereMap T f fun _ ↦ rfl
  have hfv : f v = u := Subtype.ext hTv
  have hpre : f ⁻¹' ball u δ = ball v δ := by
    ext x
    have : dist (f x) u = dist x v := by
      rw [← hfv, Subtype.dist_eq, Subtype.dist_eq]
      exact T.dist_map _ _
    simp [this]
  rw [← hpre, hf.measure_preimage measurableSet_ball.nullMeasurableSet]

/-- The volume of a box of `ℝ^n`. -/
private theorem volume_box {n : ℕ} (a b : Fin n → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (a i) (b i)} =
      ∏ i, ENNReal.ofReal (b i - a i) := by
  have hset : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (a i) (b i)} =
      WithLp.ofLp ⁻¹' univ.pi fun i ↦ Ioo (a i) (b i) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]

/-- The upper bound for the cone over a ball centred at the first vector of the basis. -/
private theorem volume_cone_le (e : Sph d)
    (he : (e : EuclideanSpace ℝ (Fin (d + 1))) = EuclideanSpace.single 0 1) {δ : ℝ}
    (hδ : 0 < δ) :
    volume (Ioo (0 : ℝ) 1 • (Subtype.val '' ball e δ)) ≤
      ENNReal.ofReal (2 * 2 ^ d) * ENNReal.ofReal (δ ^ d) := by
  set a : Fin (d + 1) → ℝ := Fin.cons 1 fun _ ↦ δ with ha
  have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' ball e δ) ⊆
      {x : EuclideanSpace ℝ (Fin (d + 1)) | ∀ i, x i ∈ Ioo (-a i) (a i)} := by
    rintro _ ⟨t, ht, _, ⟨v, hv, rfl⟩, rfl⟩ i
    have hv1 : ‖(v : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by simp
    have hkey : |t * (v : EuclideanSpace ℝ (Fin (d + 1))) i| < a i := by
      rw [abs_mul, abs_of_pos ht.1]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have h1 : |(v : EuclideanSpace ℝ (Fin (d + 1))) 0| ≤ 1 := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le _ _).trans_eq hv1
        calc t * |(v : EuclideanSpace ℝ (Fin (d + 1))) 0| ≤ t * 1 := by
              gcongr
              exact ht.1.le
          _ < a 0 := by simpa [ha] using ht.2
      · have h1 : |(v : EuclideanSpace ℝ (Fin (d + 1))) j.succ| < δ := by
          have h2 := PiLp.norm_apply_le
            ((v : EuclideanSpace ℝ (Fin (d + 1))) - (e : EuclideanSpace ℝ (Fin (d + 1)))) j.succ
          rw [mem_ball, Subtype.dist_eq, dist_eq_norm] at hv
          simp only [he, PiLp.sub_apply, PiLp.single_apply, Fin.succ_ne_zero, ite_false,
            sub_zero, Real.norm_eq_abs] at h2 hv
          exact h2.trans_lt hv
        calc t * |(v : EuclideanSpace ℝ (Fin (d + 1))) j.succ|
              ≤ 1 * |(v : EuclideanSpace ℝ (Fin (d + 1))) j.succ| := by
              gcongr
              exact ht.2.le
          _ < a j.succ := by simpa [ha] using h1
    exact abs_lt.1 hkey
  refine (measure_mono hsub).trans_eq ?_
  rw [volume_box, Fin.prod_univ_succ]
  simp only [ha, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, sub_neg_eq_add]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← two_mul δ, mul_pow]
  congr 1
  ring

/-- The lower bound for the cone over a ball centred at the first vector of the basis. -/
private theorem le_volume_cone (hd : 1 ≤ d) (e : Sph d)
    (he : (e : EuclideanSpace ℝ (Fin (d + 1))) = EuclideanSpace.single 0 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    ENNReal.ofReal ((1 / 4) * (1 / (8 * d)) ^ d) * ENNReal.ofReal (δ ^ d) ≤
      volume (Ioo (0 : ℝ) 1 • (Subtype.val '' ball e δ)) := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  set s : ℝ := δ / (16 * d) with hs
  have : 0 < s := by positivity
  set a : Fin (d + 1) → ℝ := Fin.cons (1 / 4) fun _ ↦ -s with ha
  set b : Fin (d + 1) → ℝ := Fin.cons (1 / 2) fun _ ↦ s with hb
  have hsub : {x : EuclideanSpace ℝ (Fin (d + 1)) | ∀ i, x i ∈ Ioo (a i) (b i)} ⊆
      Ioo (0 : ℝ) 1 • (Subtype.val '' ball e δ) := by
    intro x hx
    have hx0 : x 0 ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by simpa [ha, hb] using hx 0
    have hx0pos : 0 < x 0 := lt_trans (by norm_num) hx0.1
    set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1 with he₀
    have he₀1 : ‖e₀‖ = 1 := by simp [he₀]
    set w := x - x 0 • e₀ with hw
    have hwle : ‖w‖ ≤ δ / 16 := by
      have hsq : ‖w‖ ^ 2 ≤ (δ / 16) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
        have h0 : w 0 = 0 := by simp [hw, he₀]
        have hj : ∀ j : Fin d, w j.succ ^ 2 ≤ s ^ 2 := by
          intro j
          have h1 : x j.succ ∈ Ioo (-s) s := by simpa [ha, hb] using hx j.succ
          have h2 : w j.succ = x j.succ := by simp [hw, he₀, Fin.succ_ne_zero]
          rw [h2]
          exact sq_le_sq' h1.1.le h1.2.le
        calc w 0 ^ 2 + ∑ j : Fin d, w j.succ ^ 2 ≤ 0 + ∑ _j : Fin d, s ^ 2 := by
              rw [h0, zero_pow two_ne_zero]
              exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ hj j)
          _ = (δ / 16) ^ 2 / d := by
              rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                hs]
              field_simp
          _ ≤ (δ / 16) ^ 2 := div_le_self (by positivity) (by exact_mod_cast hd)
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hnx0 : ‖x 0 • e₀‖ = x 0 := by
      rw [norm_smul, he₀1, mul_one, Real.norm_of_nonneg hx0pos.le]
    have habs : |‖x‖ - x 0| ≤ ‖w‖ := by
      have := abs_norm_sub_norm_le x (x 0 • e₀)
      rwa [hnx0] at this
    have hxpos : 0 < ‖x‖ := by
      have := (abs_le.1 habs).1
      linarith [hx0.1]
    have hxlt : ‖x‖ < 1 := by
      have := (abs_le.1 habs).2
      linarith [hx0.2]
    set v : EuclideanSpace ℝ (Fin (d + 1)) := ‖x‖⁻¹ • x with hv
    have hv1 : ‖v‖ = 1 := by
      rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
    have hvmem : v ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by simpa using hv1
    have hclose : ‖v - e₀‖ < δ := by
      have h1 : ‖v - (x 0)⁻¹ • x‖ ≤ ‖w‖ / x 0 := by
        rw [hv, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have : |‖x‖⁻¹ - (x 0)⁻¹| * ‖x‖ = |‖x‖ - x 0| / x 0 := by
          rw [inv_sub_inv hxpos.ne' hx0pos.ne', abs_div, abs_of_pos (mul_pos hxpos hx0pos),
            abs_sub_comm]
          field_simp
        rw [this]
        gcongr
      have h2 : ‖(x 0)⁻¹ • x - e₀‖ = ‖w‖ / x 0 := by
        have : (x 0)⁻¹ • x - e₀ = (x 0)⁻¹ • w := by
          rw [hw, smul_sub, inv_smul_smul₀ hx0pos.ne']
        rw [this, norm_smul, norm_inv, Real.norm_of_nonneg hx0pos.le, inv_mul_eq_div]
      have h3 : ‖w‖ / x 0 ≤ δ / 4 := by
        rw [div_le_iff₀ hx0pos]
        nlinarith [hx0.1]
      calc ‖v - e₀‖ ≤ ‖v - (x 0)⁻¹ • x‖ + ‖(x 0)⁻¹ • x - e₀‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ < δ := by linarith
    refine ⟨‖x‖, ⟨hxpos, hxlt⟩, v, ⟨⟨v, hvmem⟩, ?_, rfl⟩, ?_⟩
    · rw [mem_ball, Subtype.dist_eq, dist_eq_norm, he]
      exact hclose
    · simp only [hv, smul_inv_smul₀ hxpos.ne']
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [volume_box, Fin.prod_univ_succ]
  simp only [ha, hb, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, sub_neg_eq_add]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : s + s = 1 / (8 * d) * δ := by
    rw [hs]
    field_simp
    ring
  rw [this, mul_pow]
  ring

/-- **Size of the balls**: `σ(B(u, δ))` is comparable to `δ^d`. -/
theorem exists_surface_ball_bounds (hd : 1 ≤ d) : ∃ c C : ℝ≥0, 0 < c ∧ ∀ (u : Sph d) (δ : ℝ),
    0 < δ → δ ≤ 2 → c * ENNReal.ofReal (δ ^ d) ≤ surface d (ball u δ) ∧
      surface d (ball u δ) ≤ C * ENNReal.ofReal (δ ^ d) := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨(d + 1 : ℕ) * Real.toNNReal ((1 / 4) * (1 / (8 * d)) ^ d),
    (d + 1 : ℕ) * Real.toNNReal (2 * 2 ^ d), ?_, fun u δ hδ hδ2 ↦ ?_⟩
  · exact mul_pos (by positivity) (Real.toNNReal_pos.2 (by positivity))
  have hemem : EuclideanSpace.single 0 1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    simp
  set e : Sph d := ⟨_, hemem⟩
  rw [surface_ball_eq u e, Measure.toSphere_apply' _ measurableSet_ball, finrank_euclideanSpace_fin,
    ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_right (le_volume_cone hd e rfl hδ hδ2) _,
    mul_le_mul_right (volume_cone_le e rfl hδ) _⟩

theorem surface_ne_zero (d : ℕ) : surface d ≠ 0 := Measure.toSphere_ne_zero _

theorem exists_mDoubling_surface (hd : 1 ≤ d) : ∃ D : ℝ≥0, MDoubling D (surface d) := by
  obtain ⟨c, C, hc, h⟩ := exists_surface_ball_bounds hd
  set M : ℝ≥0 := (surface d univ).toNNReal
  have hMu : (M : ℝ≥0∞) = surface d univ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  refine ⟨max (C * 2 ^ d / c) (M / c), fun u r hr ↦ ?_⟩
  set D : ℝ≥0 := max (C * 2 ^ d / c) (M / c)
  rcases le_or_gt r 1 with h1 | h1
  · have hDc : C * 2 ^ d ≤ D * c := (div_le_iff₀ hc).1 (le_max_left _ _)
    calc surface d (ball u (2 * r)) ≤ C * ENNReal.ofReal ((2 * r) ^ d) :=
          (h u (2 * r) (by positivity) (by linarith)).2
      _ = (C * 2 ^ d : ℝ≥0) * ENNReal.ofReal (r ^ d) := by
          rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
            mul_assoc]
      _ ≤ (D * c : ℝ≥0) * ENNReal.ofReal (r ^ d) := by gcongr
      _ = D * (c * ENNReal.ofReal (r ^ d)) := by rw [ENNReal.coe_mul, mul_assoc]
      _ ≤ D * surface d (ball u r) := by
          gcongr
          exact (h u r hr (by linarith)).1
  · have hDc : M ≤ D * c := (div_le_iff₀ hc).1 (le_max_right _ _)
    have h2 : (c : ℝ≥0∞) ≤ surface d (ball u r) := by
      refine le_trans ?_ (measure_mono (ball_subset_ball h1.le))
      simpa using (h u 1 one_pos one_le_two).1
    calc surface d (ball u (2 * r)) ≤ M := by
          rw [hMu]
          exact measure_mono (subset_univ _)
      _ ≤ (D * c : ℝ≥0) := by exact_mod_cast hDc
      _ = D * c := ENNReal.coe_mul _ _
      _ ≤ D * surface d (ball u r) := by gcongr

/-- The surface measure is doubling. -/
theorem exists_isDoubling_surface (hd : 1 ≤ d) : ∃ D : ℝ≥0, IsDoubling D (surface d) := by
  obtain ⟨D, hD⟩ := exists_mDoubling_surface hd
  exact ⟨D ^ 2, hD.isDoubling⟩

/-- The surface measure is invariant under rotations. -/
theorem measurePreserving_rot {a b : EuclideanSpace ℝ (Fin (d + 1))} (h : IsONPair a b) (t : ℝ) :
    MeasurePreserving (rot h t) (surface d) (surface d) := by
  let R : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := rotVec a b t
      map_add' := fun x y ↦ by
        simp only [rotVec, inner_add_left]
        module
      map_smul' := fun c x ↦ by
        simp only [rotVec, real_inner_smul_left, RingHom.id_apply]
        module }
  let I : EuclideanSpace ℝ (Fin (d + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    ⟨R, norm_rotVec h t⟩
  exact measurePreserving_sphereMap (I.toLinearIsometryEquiv rfl) (rot h t) fun _ ↦ rfl

/-- The surface measure has no atoms. -/
theorem surface_singleton (hd : 1 ≤ d) (u : Sph d) : surface d {u} = 0 := by
  obtain ⟨c, C, -, h⟩ := exists_surface_ball_bounds hd
  have hlim : Filter.Tendsto (fun δ : ℝ ↦ (C : ℝ≥0∞) * ENNReal.ofReal (δ ^ d))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (δ ^ d)) (nhds 0) (nhds 0) := by
      have := ENNReal.tendsto_ofReal ((continuous_pow d).tendsto (0 : ℝ))
      rwa [zero_pow (by omega), ENNReal.ofReal_zero] at this
    have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_two' ℝ)] with δ hδ
  exact (measure_mono (singleton_subset_iff.2 (mem_ball_self hδ.1))).trans (h u δ hδ.1 hδ.2).2

end ENS
