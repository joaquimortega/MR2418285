/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Surface

/-!
# Relative density and harmonic measure (M17): Lemma 1.7

A sequence of sets `E_L ⊂ 𝕊^d` is relatively dense if and only if the harmonic measures `h_x(E_L)`,
`|x| = 1 - 1/L`, are bounded below (`ENS.lemma1_7`, Lemma 1.7 of the paper). For one direction the
Poisson kernel at `x = (1 - 1/L) z` is at least a multiple of `L^d` on `B(z, r/L)`. For the other
it is at most `2 L^d`, and its integral outside `B(z, R/L)` is `O(1/R)`.

## Implementation notes

* The harmonic measure of a set which need not be measurable is compared with the lower Lebesgue
  integral of the kernel for `σ.restrict F`, which is only split with measurable balls.
* The tail estimate is an application of the bound for polynomial kernels
  `AnalysisToolkit.lintegral_one_add_dist_div_rpow_le`.
* NOTEBOOK: in the tail estimate of the second half the paper prints `2^{-dj}` for the `j`-th dyadic
  shell; the computation gives `2^{-j}`, whose sum is also finite.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- `‖s z - u‖² = (1 - s)² + s ‖z - u‖²` for points `z`, `u` of the sphere: the denominator of the
Poisson kernel at `x = s z` in terms of the chordal distance. -/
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
  have : NeZero (surface d) := ⟨surface_ne_zero d⟩
  measureReal_univ_pos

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
  refine ⟨C * 2 ^ (2 * d + 3) * (1 + 2 * 2 ^ d), fun z L R hL hR f hf ↦ ?_⟩
  have hρ : 0 < R / L := div_pos hR hL
  set M : ℝ := 2 ^ (2 * d + 3) * L ^ d / R ^ (d + 1) with hM
  have hM0 : 0 ≤ M := by positivity
  have hpt : ∀ u ∈ (ball z (R / L))ᶜ, ENNReal.ofReal (f u) ≤
      ENNReal.ofReal M * ENNReal.ofReal ((1 + dist z u / (R / L)) ^ (-((d + 1 : ℕ) : ℝ))) := by
    intro u hu
    rw [mem_compl_iff, mem_ball, not_lt] at hu
    have hτ : 0 < dist u z := hρ.trans_le hu
    have h1 : 1 + dist u z / (R / L) ≤ 2 * (L * dist u z) / R := by
      have h2 : 2 * (L * dist u z) / R = dist u z / (R / L) + dist u z / (R / L) := by
        field_simp
        ring
      rw [h2]
      exact add_le_add ((one_le_div hρ).2 hu) le_rfl
    rw [← ENNReal.ofReal_mul hM0, dist_comm z u, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← div_eq_mul_inv]
    refine ENNReal.ofReal_le_ofReal ((hf u hu).trans ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left hM0 (by positivity)
      (pow_le_pow_left₀ (by positivity) h1 (d + 1)))
    rw [hM, div_pow (2 * (L * dist u z)), mul_pow (2 : ℝ),
      show 2 * d + 3 = d + 2 + (d + 1) by omega, pow_add (2 : ℝ) (d + 2)]
    field_simp
  have hker : ∫⁻ u, ENNReal.ofReal ((1 + dist z u / (R / L)) ^ (-((d + 1 : ℕ) : ℝ)))
      ∂(surface d) ≤ ENNReal.ofReal (C * (R / L) ^ d) * (1 + 2 * 2 ^ d) := by
    refine AnalysisToolkit.lintegral_one_add_dist_div_rpow_le (surface d) z hρ
      (Nat.cast_nonneg _) ?_ fun k ↦ (hball z _ (by positivity)).trans_eq ?_
    · rw [ENNReal.rpow_natCast, pow_succ']
    · rw [show (2 : ℝ≥0∞) ^ d = ENNReal.ofReal (2 ^ d) by
          rw [ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k]
      ring
  refine (setLIntegral_mono' measurableSet_ball.compl hpt).trans
    ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hker _).trans_eq ?_
  rw [show (1 + 2 * 2 ^ d : ℝ≥0∞) = ENNReal.ofReal (1 + 2 * 2 ^ d) by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul two_pos.le,
        ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM0]
  congr 1
  rw [hM, div_pow R, pow_succ R]
  field_simp

/-- `‖(1 - 1/L) z‖ = 1 - 1/L` for `L ≥ 1` and `z` on the sphere. -/
private theorem norm_one_sub_inv_smul {L : ℕ} (hL : 1 ≤ L) (z : Sph d) :
    ‖(1 - 1 / (L : ℝ)) • (z : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 - 1 / (L : ℝ) := by
  have h : 1 / (L : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.2 (by omega))).2 (by exact_mod_cast hL)
  rw [norm_smul, Real.norm_of_nonneg (by linarith),
    show ‖(z : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 by simp, mul_one]

/-- At `x = (1 - 1/L) z` the Poisson kernel is at least a multiple of `L^d` on the ball
`B(z, r/L)`. -/
private theorem le_poissonK_smul {L : ℕ} (hL : 1 ≤ L) {r : ℝ} {z u : Sph d}
    (hdist : dist z u ≤ r / L) :
    (L : ℝ) ^ d / √(1 + r ^ 2) ^ (d + 1) ≤
      poissonK ((1 - 1 / (L : ℝ)) • (z : EuclideanSpace ℝ (Fin (d + 1)))) u := by
  set a : ℝ := √(1 + r ^ 2) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  set x : EuclideanSpace ℝ (Fin (d + 1)) :=
    (1 - 1 / (L : ℝ)) • (z : EuclideanSpace ℝ (Fin (d + 1))) with hz
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hinv : 1 / (L : ℝ) ≤ 1 := (div_le_one hL0).2 hL1
  have hinv0 : 0 < 1 / (L : ℝ) := by positivity
  have hx : ‖x‖ = 1 - 1 / (L : ℝ) := norm_one_sub_inv_smul (by omega) z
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
    positivity
  refine ⟨δ / (surface d).real univ, div_pos hδ0 hV, fun L hL E hE x hx ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hinv0 : 0 < 1 / (L : ℝ) := by positivity
  have hx1 : ‖x‖ < 1 := by rw [hx]; linarith
  obtain ⟨z, hz⟩ := exists_eq_smul_sph hx
  set B : Set (Sph d) := ball z (r / L)
  have hker : ∀ u ∈ B, (L : ℝ) ^ d / a ^ (d + 1) ≤ poissonK x u := fun u hu ↦ by
    rw [ha, hz]
    exact le_poissonK_smul hL (mem_ball'.1 hu).le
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

/-- At `x = 0` the harmonic measure is the normalised surface measure. -/
private theorem harmonicMeasure_zero (E : Set (Sph d)) :
    harmonicMeasure (0 : EuclideanSpace ℝ (Fin (d + 1))) E =
      ((surface d).real univ)⁻¹ * (surface d).real E := by
  have : ∀ u : Sph d, (1 - ‖(0 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2) /
      ‖0 - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ (d + 1) = 1 := by simp
  simp only [harmonicMeasure, this, setIntegral_const, smul_eq_mul, mul_one]

/-- The case `L = 1` of the second half of Lemma 1.7: the only point is `x = 0`, and the scaled cap
of radius `r ≥ 4` is the whole sphere. -/
private theorem denseBound_one_of_le_harmonicMeasure {α r : ℝ} {ρ : ℝ≥0} (hr : 4 ≤ r)
    (hρ : (ρ : ℝ) ≤ α) {E : Set (Sph d)}
    (hE : α ≤ harmonicMeasure (0 : EuclideanSpace ℝ (Fin (d + 1))) E) :
    DenseBound (surface d) r ρ 1 E := by
  have hV := surface_real_univ_pos d
  intro u
  have hcap : scaledCap u r 1 = univ := by
    refine eq_univ_of_forall fun v ↦ ?_
    change ((1 : ℕ) : ℝ) * geoDist u v < r
    rw [Nat.cast_one, one_mul]
    linarith [geoDist_le_pi u v, Real.pi_lt_four]
  rw [harmonicMeasure_zero, le_inv_mul_iff₀ hV] at hE
  rw [hcap, inter_univ, ← ofReal_measureReal, ← ofReal_measureReal (s := E),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ρ.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hE)
  rw [mul_comm ((surface d).real univ)]
  gcongr

/-- For `|x| = 1 - 1/L` the numerator of the Poisson kernel is at most `2 / L`. -/
private theorem one_sub_sq_le_two_div {L : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : ‖x‖ = 1 - 1 / (L : ℝ)) : 1 - ‖x‖ ^ 2 ≤ 2 / L := by
  have h2 : 2 / (L : ℝ) = 2 * (1 / L) := by ring
  rw [hx, h2]
  nlinarith [sq_nonneg (1 / (L : ℝ))]

/-- At `x = (1 - 1/L) z` the Poisson kernel is at most `2 L^d`. -/
private theorem poissonK_le {L : ℕ} (hL : 1 ≤ L) {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : ‖x‖ = 1 - 1 / (L : ℝ)) (u : Sph d) : poissonK x u ≤ 2 * (L : ℝ) ^ d := by
  have h1 : 1 / (L : ℝ) ≤ ‖x - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
    have h := norm_sub_norm_le (u : EuclideanSpace ℝ (Fin (d + 1))) x
    rw [norm_sub_rev, show ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 by simp, hx] at h
    linarith
  calc poissonK x u ≤ (2 / L) / (1 / L) ^ (d + 1) := by
        unfold poissonK
        exact div_le_div₀ (by positivity) (one_sub_sq_le_two_div hx) (by positivity) (by gcongr)
    _ = 2 * (L : ℝ) ^ d := by
        rw [div_pow 1, one_pow, pow_succ (L : ℝ)]
        field_simp

/-- At `x = (1 - 1/L) z`, `L ≥ 2`, the Poisson kernel decays away from `z`. -/
private theorem poissonK_smul_le_of_dist_pos {L : ℕ} (hL : 2 ≤ L) {z u : Sph d}
    (hτ : 0 < dist u z) :
    poissonK ((1 - 1 / (L : ℝ)) • (z : EuclideanSpace ℝ (Fin (d + 1)))) u ≤
      2 ^ (d + 2) * (L : ℝ) ^ d / (L * dist u z) ^ (d + 1) := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hinv : 1 / (L : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hL2
  set x : EuclideanSpace ℝ (Fin (d + 1)) :=
    (1 - 1 / (L : ℝ)) • (z : EuclideanSpace ℝ (Fin (d + 1))) with hxdef
  have hx : ‖x‖ = 1 - 1 / (L : ℝ) := norm_one_sub_inv_smul (by omega) z
  have h1 : dist u z / 2 ≤ ‖x - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    rw [hxdef, norm_smul_sub_sq, dist_comm, sub_sub_cancel]
    have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - 1 / (L : ℝ) by linarith)
      (sq_nonneg (dist u z))
    nlinarith [sq_nonneg (1 / (L : ℝ))]
  calc poissonK x u ≤ (2 / L) / (dist u z / 2) ^ (d + 1) := by
        unfold poissonK
        exact div_le_div₀ (by positivity) (one_sub_sq_le_two_div hx) (by positivity) (by gcongr)
    _ = 2 ^ (d + 2) * (L : ℝ) ^ d / (L * dist u z) ^ (d + 1) := by
        rw [div_pow (dist u z), mul_pow, pow_succ (L : ℝ), pow_succ (2 : ℝ) (d + 1)]
        field_simp

/-- If `h_x(E) ≥ α` and the kernel is at most `M` everywhere and its integral outside `B` is at
most `ε`, then `α σ(𝕊^d) ≤ M σ(E ∩ B) + ε`. -/
private theorem mul_le_of_le_harmonicMeasure {α M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : ‖x‖ < 1) {E B : Set (Sph d)}
    (hB : MeasurableSet B) (hE : α ≤ harmonicMeasure x E) (hker : ∀ u, poissonK x u ≤ M)
    (htail : ∫⁻ u in Bᶜ, ENNReal.ofReal (poissonK x u) ∂(surface d) ≤ ENNReal.ofReal ε) :
    α * (surface d).real univ ≤ M * (surface d).real (E ∩ B) + ε := by
  have h0 : ENNReal.ofReal (α * (surface d).real univ) ≤
      ∫⁻ u in E, ENNReal.ofReal (poissonK x u) ∂(surface d) := by
    rw [← ofReal_mul_harmonicMeasure hx, mul_comm α]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hE (surface_real_univ_pos d).le)
  have h1 : ∫⁻ u in B, ENNReal.ofReal (poissonK x u) ∂((surface d).restrict E) ≤
      ENNReal.ofReal (M * (surface d).real (E ∩ B)) := by
    refine (setLIntegral_mono measurable_const
      fun u _ ↦ ENNReal.ofReal_le_ofReal (hker u)).trans_eq ?_
    rw [setLIntegral_const, Measure.restrict_apply hB, inter_comm, ENNReal.ofReal_mul hM,
      ofReal_measureReal]
  have h2 : ∫⁻ u in Bᶜ, ENNReal.ofReal (poissonK x u) ∂((surface d).restrict E) ≤
      ENNReal.ofReal ε :=
    (lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
      le_rfl).trans htail
  have h3 := (lintegral_add_compl _ hB).symm.trans_le (add_le_add h1 h2)
  rw [← ENNReal.ofReal_add (by positivity) hε] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h0.trans h3)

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
  set V := (surface d).real univ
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
  · exact denseBound_one_of_le_harmonicMeasure (by linarith)
      ((NNReal.coe_le_coe.2 (min_le_right _ _)).trans (Real.coe_toNNReal α hα.le).le)
      (hE 0 (by simp))
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  refine denseBound_of_ball hD hR0 hL fun z ↦ ?_
  set x : EuclideanSpace ℝ (Fin (d + 1)) :=
    (1 - 1 / (L : ℝ)) • (z : EuclideanSpace ℝ (Fin (d + 1)))
  have hinv0 : 0 < 1 / (L : ℝ) := by positivity
  have hx : ‖x‖ = 1 - 1 / (L : ℝ) := norm_one_sub_inv_smul (by omega) z
  have hx1 : ‖x‖ < 1 := by rw [hx]; linarith
  set B : Set (Sph d) := ball z (R / L)
  have hdecay : ∀ u : Sph d, R / L ≤ dist u z →
      poissonK x u ≤ 2 ^ (d + 2) * (L : ℝ) ^ d / (L * dist u z) ^ (d + 1) := fun u hu ↦
    poissonK_smul_le_of_dist_pos hL2 ((div_pos hR0 hL0).trans_le hu)
  have hsplit : α * V ≤ 2 * (L : ℝ) ^ d * (surface d).real (E ∩ B) + α * V / 2 :=
    mul_le_of_le_harmonicMeasure (by positivity) (by positivity) hx1 measurableSet_ball
      (hE x hx) (poissonK_le hL hx)
      ((htail z L R hL0 hR0 _ hdecay).trans (ENNReal.ofReal_le_ofReal hKR))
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
