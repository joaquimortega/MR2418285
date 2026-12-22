/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Surface

/-!
# Relative density and harmonic measure (M17): Lemma 1.7

## Implementation notes

* The harmonic measure of a set which need not be measurable is compared with the lower Lebesgue
  integral of the kernel for `σ.restrict F`, which is only split with measurable balls.
* NOTEBOOK: in the tail estimate of the second half the paper prints `2^{-dj}` for the `j`-th dyadic
  shell; the computation gives `2^{-j}`, whose sum is also finite.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- The Poisson kernel at `x = s z`, in terms of the chordal distance. -/
theorem norm_smul_sub_sq (s : ℝ) (z u : Sph d) :
    ‖s • (z : EuclideanSpace ℝ (Fin (d + 1))) - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      (1 - s) ^ 2 + s * dist z u ^ 2 := by
  have hz : ‖(z : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by simp
  have hu : ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := by simp
  rw [norm_sub_sq_real, real_inner_smul_left, inner_eq_one_sub, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, hz, hu]
  ring

/-- The Poisson kernel, without the normalisation by `σ(𝕊^d)`. -/
private def poissonK (x : EuclideanSpace ℝ (Fin (d + 1))) (u : Sph d) : ℝ :=
  (1 - ‖x‖ ^ 2) / ‖x - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ (d + 1)

private theorem poissonK_nonneg {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : ‖x‖ < 1)
    (u : Sph d) : 0 ≤ poissonK x u := by
  have : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx.le
  exact div_nonneg (by linarith) (by positivity)

private theorem continuous_poissonK {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : ‖x‖ < 1) :
    Continuous (poissonK (d := d) x) := by
  refine continuous_const.div (by fun_prop) fun u ↦ pow_ne_zero _ ?_
  rw [norm_ne_zero_iff, sub_ne_zero]
  rintro rfl
  simp at hx

private theorem surface_real_univ_pos (d : ℕ) : 0 < (surface d).real univ :=
  ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (surface_ne_zero d)) (measure_ne_top _ _)

/-- The harmonic measure as a lower Lebesgue integral; `F` need not be measurable. -/
private theorem ofReal_mul_harmonicMeasure {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : ‖x‖ < 1)
    (F : Set (Sph d)) :
    ENNReal.ofReal ((surface d).real univ * harmonicMeasure x F) =
      ∫⁻ u in F, ENNReal.ofReal (poissonK x u) ∂(surface d) := by
  have hint : Integrable (poissonK x) ((surface d).restrict F) :=
    (continuous_poissonK hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (poissonK_nonneg hx))]
  unfold harmonicMeasure
  rw [mul_inv_cancel_left₀ (surface_real_univ_pos d).ne']
  rfl

/-- Every point of norm `s` is `s z` with `z` on the sphere. -/
private theorem exists_eq_smul_sph {x : EuclideanSpace ℝ (Fin (d + 1))} {s : ℝ} (hx : ‖x‖ = s) :
    ∃ z : Sph d, x = s • (z : EuclideanSpace ℝ (Fin (d + 1))) := by
  rcases eq_or_ne x 0 with h0 | h0
  · refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
    rw [← hx, h0, norm_zero, zero_smul]
  · refine ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h0)⟩, ?_⟩
    rw [← hx]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) x).symm

/-- The upper bound `σ(B(z, t)) ≤ C t^d`, for all radii `t > 0`. -/
private theorem exists_surface_ball_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (z : Sph d) (t : ℝ),
    0 < t → surface d (ball z t) ≤ ENNReal.ofReal (C * t ^ d) := by
  obtain ⟨c, C, -, h⟩ := exists_surface_ball_bounds hd
  have hV := surface_real_univ_pos d
  refine ⟨C + (surface d).real univ, by positivity, fun z t ht ↦ ?_⟩
  rcases le_or_gt t 2 with h2 | h2
  · refine (h z t ht h2).2.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (by gcongr; exact le_add_of_nonneg_right hV.le)
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ t ^ d := one_le_pow₀ (by linarith)
    calc (surface d).real univ ≤ (C + (surface d).real univ) * 1 := by
          rw [mul_one]; exact le_add_of_nonneg_left C.coe_nonneg
      _ ≤ _ := by gcongr

/-- The tail of the Poisson kernel: the part of a kernel bounded by `L^d (Lτ)^{-(d+1)}`, outside
the ball of radius `R / L`, is `O(1/R)`. -/
private theorem exists_tail_le (hd : 1 ≤ d) : ∃ K : ℝ, ∀ (z : Sph d) (L R : ℝ),
    0 < L → 0 < R → ∀ f : Sph d → ℝ,
    (∀ u, R / L ≤ dist u z → f u ≤ 2 ^ (d + 2) * L ^ d / (L * dist u z) ^ (d + 1)) →
      ∫⁻ u in (ball z (R / L))ᶜ, ENNReal.ofReal (f u) ∂(surface d) ≤ ENNReal.ofReal (K / R) := by
  obtain ⟨C, hC, hball⟩ := exists_surface_ball_le hd
  refine ⟨C * 2 ^ (2 * d + 3), fun z L R hL hR f hf ↦ ?_⟩
  set S : ℕ → Set (Sph d) := fun j ↦
    ball z (2 ^ (j + 1) * (R / L)) \ ball z (2 ^ j * (R / L))
  have hRL : 0 < R / L := div_pos hR hL
  have hcover : (ball z (R / L))ᶜ ⊆ ⋃ j, S j := by
    intro u hu
    rw [mem_compl_iff, mem_ball, not_lt] at hu
    obtain ⟨j, h1, h2⟩ := exists_nat_pow_near ((one_le_div hRL).2 hu) (one_lt_two (α := ℝ))
    rw [le_div_iff₀ hRL] at h1
    rw [div_lt_iff₀ hRL] at h2
    exact mem_iUnion.2 ⟨j, mem_ball.2 h2, fun h ↦ (mem_ball.1 h).not_ge h1⟩
  have hshell : ∀ j, ∫⁻ u in S j, ENNReal.ofReal (f u) ∂(surface d) ≤
      ENNReal.ofReal (C * 2 ^ (2 * d + 2) / R * (1 / 2) ^ j) := by
    intro j
    set M : ℝ := 2 ^ (d + 2) * L ^ d / (2 ^ j * R) ^ (d + 1) with hM
    have hM0 : 0 ≤ M := by positivity
    have hle : ∀ u ∈ S j, ENNReal.ofReal (f u) ≤ ENNReal.ofReal M := by
      intro u hu
      have h1 : 2 ^ j * (R / L) ≤ dist u z := not_lt.1 hu.2
      have h2 : 2 ^ j * R ≤ L * dist u z := by
        rw [← mul_div_assoc, div_le_iff₀' hL] at h1
        exact h1
      refine ENNReal.ofReal_le_ofReal ((hf u ?_).trans ?_)
      · exact (le_mul_of_one_le_left hRL.le (one_le_pow₀ one_le_two)).trans h1
      · rw [hM]
        gcongr
    calc ∫⁻ u in S j, ENNReal.ofReal (f u) ∂(surface d)
        ≤ ∫⁻ _ in S j, ENNReal.ofReal M ∂(surface d) :=
          setLIntegral_mono measurable_const hle
      _ = ENNReal.ofReal M * surface d (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (C * (2 ^ (j + 1) * (R / L)) ^ d) := by
          gcongr
          exact (measure_mono sdiff_subset).trans (hball z _ (by positivity))
      _ = _ := by
          rw [← ENNReal.ofReal_mul hM0, hM]
          congr 1
          rw [div_pow 1, one_pow, mul_pow _ (R / L), div_pow R L]
          field_simp
          ring
  calc ∫⁻ u in (ball z (R / L))ᶜ, ENNReal.ofReal (f u) ∂(surface d)
      ≤ ∫⁻ u in ⋃ j, S j, ENNReal.ofReal (f u) ∂(surface d) := lintegral_mono_set hcover
    _ ≤ ∑' j, ∫⁻ u in S j, ENNReal.ofReal (f u) ∂(surface d) := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (C * 2 ^ (2 * d + 2) / R * (1 / 2) ^ j) :=
        tsum_le_tsum hshell
    _ = ENNReal.ofReal (C * 2 ^ (2 * d + 3) / R) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
          (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
        congr 1
        ring

/-- **Lemma 1.7**, first half, for one set and one degree. -/
theorem exists_le_harmonicMeasure (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ α : ℝ, 0 < α ∧ ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d),
      DenseBound (surface d) r ρ L E → ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        ‖x‖ = 1 - 1 / (L : ℝ) → α ≤ harmonicMeasure x E := by
  obtain ⟨D, hD⟩ := exists_isDoubling_surface hd
  obtain ⟨c, C, hc, hbounds⟩ := exists_surface_ball_bounds hd
  have hV := surface_real_univ_pos d
  set m : ℝ := min r 2
  have hm0 : 0 < m := lt_min hr two_pos
  set a : ℝ := Real.sqrt (1 + r ^ 2) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  set δ : ℝ := (ρ : ℝ) * c * m ^ d / ((D + 1) * a ^ (d + 1)) with hδ
  have hδ0 : 0 < δ := by
    have : (0 : ℝ) < ρ := hρ
    have : (0 : ℝ) < c := hc
    positivity
  refine ⟨δ / (surface d).real univ, div_pos hδ0 hV, fun L hL E hE x hx ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hinv : 1 / (L : ℝ) ≤ 1 := (div_le_one hL0).2 hL1
  have hinv0 : 0 < 1 / (L : ℝ) := by positivity
  have hx1 : ‖x‖ < 1 := by rw [hx]; linarith
  obtain ⟨z, hz⟩ := exists_eq_smul_sph hx
  set B : Set (Sph d) := ball z (r / L)
  -- the kernel is large on `B`
  have hker : ∀ u ∈ B, (L : ℝ) ^ d / a ^ (d + 1) ≤ poissonK x u := by
    intro u hu
    have hdist : dist z u ≤ r / L := by
      rw [dist_comm]
      exact (mem_ball.1 hu).le
    have hsq : ‖x - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 ≤ (a / L) ^ 2 := by
      have h1 : (1 - 1 / (L : ℝ)) * dist z u ^ 2 ≤ 1 * (r / L) ^ 2 :=
        mul_le_mul (by linarith) (by gcongr) (by positivity) zero_le_one
      have h2 : (a / L) ^ 2 = (1 / (L : ℝ)) ^ 2 + (r / L) ^ 2 := by
        rw [div_pow a, ha, Real.sq_sqrt (by positivity)]
        ring
      have h3 := norm_smul_sub_sq (1 - 1 / (L : ℝ)) z u
      rw [← hz, sub_sub_cancel] at h3
      rw [h3, h2]
      linarith
    have hnorm : ‖x - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ a / L :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    have hpos : 0 < ‖x - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
      have h1 := norm_sub_norm_le (u : EuclideanSpace ℝ (Fin (d + 1))) x
      rw [norm_sub_rev, show ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 by simp] at h1
      linarith
    have hnum : 1 / (L : ℝ) ≤ 1 - ‖x‖ ^ 2 := by
      rw [hx]
      nlinarith
    calc (L : ℝ) ^ d / a ^ (d + 1) = (1 / L) / (a / L) ^ (d + 1) := by
          rw [div_pow a, pow_succ (L : ℝ)]
          field_simp
      _ ≤ poissonK x u := by
          unfold poissonK
          exact div_le_div₀ (hinv0.le.trans hnum) hnum (by positivity) (by gcongr)
  -- the size of `B` and of `E ∩ B`
  have hBlow : (c : ℝ) * (m / L) ^ d ≤ (surface d).real B := by
    have h2 : m / L ≤ 2 := (div_le_self hm0.le hL1).trans (min_le_right _ _)
    have h := (hbounds z (m / L) (by positivity) h2).1
    have hsub : ball z (m / L) ⊆ B := ball_subset_ball (by gcongr; exact min_le_left _ _)
    have h' := ENNReal.toReal_mono (measure_ne_top _ _) (h.trans (measure_mono hsub))
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at h'
  have hEB : (ρ : ℝ) * (surface d).real B ≤ (D + 1) * (surface d).real (E ∩ B) := by
    have h := hE.ball hD hr hL z
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at h'
    refine h'.trans ?_
    gcongr
    · exact le_add_of_nonneg_right zero_le_one
    · exact le_rfl
  have hint : (L : ℝ) ^ d / a ^ (d + 1) * (surface d).real (E ∩ B) ≤
      (surface d).real univ * harmonicMeasure x E := by
    have hnn : 0 ≤ (surface d).real univ * harmonicMeasure x E := by
      refine mul_nonneg hV.le (mul_nonneg (inv_nonneg.2 hV.le) ?_)
      exact integral_nonneg (poissonK_nonneg hx1)
    refine (ENNReal.ofReal_le_ofReal_iff hnn).1 ?_
    rw [ofReal_mul_harmonicMeasure hx1, ENNReal.ofReal_mul (by positivity), ofReal_measureReal,
      inter_comm, ← Measure.restrict_apply (measurableSet_ball : MeasurableSet B),
      ← setLIntegral_const]
    exact (setLIntegral_mono (continuous_poissonK hx1).measurable.ennreal_ofReal
      fun u hu ↦ ENNReal.ofReal_le_ofReal (hker u hu)).trans (setLIntegral_le_lintegral _ _)
  rw [div_le_iff₀' hV]
  refine le_trans ?_ hint
  have h1 : (ρ : ℝ) * (c * (m / L) ^ d) / (D + 1) ≤ (surface d).real (E ∩ B) := by
    rw [div_le_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_left hBlow ρ.coe_nonneg).trans hEB
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [hδ, div_pow m]
  field_simp

/-- **Lemma 1.7**, second half, for one set and one degree: `r` and `ρ` depend only on `d` and
`α`. -/
theorem exists_denseBound_of_le_harmonicMeasure (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d),
      (∀ x : EuclideanSpace ℝ (Fin (d + 1)), ‖x‖ = 1 - 1 / (L : ℝ) → α ≤ harmonicMeasure x E) →
        DenseBound (surface d) r ρ L E := by
  obtain ⟨D, hD⟩ := exists_isDoubling_surface hd
  obtain ⟨C, hC, hball⟩ := exists_surface_ball_le hd
  obtain ⟨K, htail⟩ := exists_tail_le hd
  have hV := surface_real_univ_pos d
  set V := (surface d).real univ with hVdef
  set R : ℝ := max 2 (2 * K / (α * V)) with hRdef
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hKR : K / R ≤ α * V / 2 := by
    have h := le_max_right 2 (2 * K / (α * V))
    rw [← hRdef, div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ hR0]
    linarith
  set θ : ℝ := α * V / (4 * C * R ^ d) with hθ
  have hθ0 : 0 < θ := by positivity
  set ρ : ℝ≥0 := min (θ / (D + 1)).toNNReal α.toNNReal
  have hρ0 : 0 < ρ := lt_min (Real.toNNReal_pos.2 (by positivity)) (Real.toNNReal_pos.2 hα)
  refine ⟨2 * R, by positivity, ρ, hρ0, fun L hL E hE ↦ ?_⟩
  rcases hL.eq_or_lt with rfl | hL2
  -- `L = 1`: the only point is `x = 0`, and `h_0(E) = σ(E) / σ(𝕊^d)`
  · intro u
    have hcap : scaledCap u (2 * R) 1 = univ := by
      refine eq_univ_of_forall fun v ↦ ?_
      change ((1 : ℕ) : ℝ) * geoDist u v < 2 * R
      rw [Nat.cast_one, one_mul]
      linarith [geoDist_le_pi u v, Real.pi_lt_four]
    have h0 := hE 0 (by simp)
    have h1 : harmonicMeasure (0 : EuclideanSpace ℝ (Fin (d + 1))) E =
        V⁻¹ * (surface d).real E := by
      have : ∀ u : Sph d, (1 - ‖(0 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) /
          ‖0 - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ (d + 1) = 1 := by simp
      simp only [harmonicMeasure, this, setIntegral_const, smul_eq_mul, mul_one, ← hVdef]
    rw [h1, le_inv_mul_iff₀ hV] at h0
    rw [hcap, inter_univ, ← ofReal_measureReal, ← hVdef, ← ofReal_measureReal (s := E),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ρ.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ h0)
    rw [mul_comm V]
    gcongr
    exact (NNReal.coe_le_coe.2 (min_le_right _ _)).trans (Real.coe_toNNReal α hα.le).le
  -- `L ≥ 2`
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL2' : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  refine denseBound_of_ball hD hR0 hL fun z ↦ ?_
  set s : ℝ := 1 - 1 / (L : ℝ) with hs
  set x : EuclideanSpace ℝ (Fin (d + 1)) := s • (z : EuclideanSpace ℝ (Fin (d + 1))) with hxdef
  have hinv0 : 0 < 1 / (L : ℝ) := by positivity
  have hinv : 1 / (L : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL2'
  have hs2 : 1 / 2 ≤ s := by linarith
  have hx : ‖x‖ = s := by
    rw [hxdef, norm_smul, Real.norm_of_nonneg (by linarith),
      show ‖(z : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 by simp, mul_one]
  have hx1 : ‖x‖ < 1 := by rw [hx]; linarith
  set B : Set (Sph d) := ball z (R / L)
  have hsq : ∀ u : Sph d, ‖x - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      (1 / (L : ℝ)) ^ 2 + s * dist u z ^ 2 := by
    intro u
    rw [hxdef, norm_smul_sub_sq, dist_comm, hs, sub_sub_cancel]
  have hnum : 1 - ‖x‖ ^ 2 ≤ 2 / L := by
    have h2 : 2 / (L : ℝ) = 2 * (1 / L) := by ring
    rw [hx, h2, hs]
    nlinarith [sq_nonneg (1 / (L : ℝ))]
  -- the kernel is at most `2 L^d` everywhere
  have hker : ∀ u : Sph d, poissonK x u ≤ 2 * (L : ℝ) ^ d := by
    intro u
    have h1 : 1 / (L : ℝ) ≤ ‖x - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
      refine (sq_le_sq₀ hinv0.le (norm_nonneg _)).1 ?_
      rw [hsq]
      exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _))
    calc poissonK x u ≤ (2 / L) / (1 / L) ^ (d + 1) := by
          unfold poissonK
          exact div_le_div₀ (by positivity) hnum (by positivity) (by gcongr)
      _ = 2 * (L : ℝ) ^ d := by
          rw [div_pow 1, one_pow, pow_succ (L : ℝ)]
          field_simp
  -- and it decays away from `z`
  have hdecay : ∀ u : Sph d, R / L ≤ dist u z →
      poissonK x u ≤ 2 ^ (d + 2) * (L : ℝ) ^ d / (L * dist u z) ^ (d + 1) := by
    intro u hu
    have hτ : 0 < dist u z := (div_pos hR0 hL0).trans_le hu
    have h1 : dist u z / 2 ≤ ‖x - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
      rw [hsq]
      have := mul_le_mul_of_nonneg_right hs2 (sq_nonneg (dist u z))
      nlinarith [sq_nonneg (1 / (L : ℝ))]
    calc poissonK x u ≤ (2 / L) / (dist u z / 2) ^ (d + 1) := by
          unfold poissonK
          exact div_le_div₀ (by positivity) hnum (by positivity) (by gcongr)
      _ = 2 ^ (d + 2) * (L : ℝ) ^ d / (L * dist u z) ^ (d + 1) := by
          rw [div_pow (dist u z), mul_pow, pow_succ (L : ℝ), pow_succ (2 : ℝ) (d + 1)]
          field_simp
  -- split the integral over `E` with the ball `B`
  have hsplit : α * V ≤ 2 * (L : ℝ) ^ d * (surface d).real (E ∩ B) + α * V / 2 := by
    have h0 : ENNReal.ofReal (α * V) ≤
        ∫⁻ u in E, ENNReal.ofReal (poissonK x u) ∂(surface d) := by
      rw [← ofReal_mul_harmonicMeasure hx1, ← hVdef, mul_comm α]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hE x hx) hV.le)
    have h1 : ∫⁻ u in B, ENNReal.ofReal (poissonK x u) ∂((surface d).restrict E) ≤
        ENNReal.ofReal (2 * (L : ℝ) ^ d * (surface d).real (E ∩ B)) := by
      refine (setLIntegral_mono measurable_const
        fun u _ ↦ ENNReal.ofReal_le_ofReal (hker u)).trans_eq ?_
      rw [setLIntegral_const, Measure.restrict_apply (measurableSet_ball : MeasurableSet B),
        inter_comm, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ) ^ d),
        ofReal_measureReal]
    have h2 : ∫⁻ u in Bᶜ, ENNReal.ofReal (poissonK x u) ∂((surface d).restrict E) ≤
        ENNReal.ofReal (α * V / 2) :=
      (lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
        le_rfl).trans ((htail z L R hL0 hR0 _ hdecay).trans (ENNReal.ofReal_le_ofReal hKR))
    have h3 := (lintegral_add_compl _ (measurableSet_ball : MeasurableSet B)).symm.trans_le
      (add_le_add h1 h2)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h0.trans h3)
  have hρθ : (D : ℝ) * ρ ≤ θ := by
    have h1 : (ρ : ℝ) ≤ θ / (D + 1) :=
      (NNReal.coe_le_coe.2 (min_le_left _ _)).trans
        (Real.coe_toNNReal _ (by positivity)).le
    calc (D : ℝ) * ρ ≤ (D + 1) * (θ / (D + 1)) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) h1 ρ.coe_nonneg (by positivity)
      _ = θ := mul_div_cancel₀ _ (by positivity)
  calc (D : ℝ≥0∞) * ρ * surface d B
      ≤ ENNReal.ofReal θ * ENNReal.ofReal (C * (R / L) ^ d) := by
        gcongr
        · rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hρθ
        · exact hball z _ (by positivity)
    _ ≤ surface d (E ∩ B) := by
        rw [← ENNReal.ofReal_mul hθ0.le, ← ofReal_measureReal (s := E ∩ B)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : α * V / (4 * (L : ℝ) ^ d) ≤ (surface d).real (E ∩ B) := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        refine le_of_eq_of_le ?_ h1
        rw [hθ, div_pow R]
        field_simp

/-- **Lemma 1.7.** A sequence of sets is relatively dense, for `L ≥ 1`, if and only if the harmonic
measures `h_x(E_L)`, `|x| = 1 - 1/L`, are bounded below. -/
theorem lemma1_7 (hd : 1 ≤ d) {E : ℕ → Set (Sph d)} :
    (∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ L, 1 ≤ L → DenseBound (surface d) r ρ L (E L)) ↔
      ∃ α : ℝ, 0 < α ∧ ∀ L : ℕ, 1 ≤ L → ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        ‖x‖ = 1 - 1 / (L : ℝ) → α ≤ harmonicMeasure x (E L) := by
  constructor
  · rintro ⟨r, hr, ρ, hρ, h⟩
    obtain ⟨α, hα, H⟩ := exists_le_harmonicMeasure hd hr hρ
    exact ⟨α, hα, fun L hL ↦ H L hL _ (h L hL)⟩
  · rintro ⟨α, hα, h⟩
    obtain ⟨r, hr, ρ, hρ, H⟩ := exists_denseBound_of_le_harmonicMeasure hd hα
    exact ⟨r, hr, ρ, hρ, fun L hL ↦ H L hL _ (h L hL)⟩

end ENS
