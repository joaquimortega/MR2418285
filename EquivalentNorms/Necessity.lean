/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Peak

/-!
# Logvinenko–Sereda sequences are relatively dense (M07): Proposition 2.1

## Implementation notes

* NOTEBOOK: order of the constants. The paper chooses the exponent `ℓ` of the peaking polynomial
  last, although the implicit constants of its estimates depend on `ℓ`. Here the exponent `M` is
  fixed first, from the doubling constant and `p`, then the constant of `ENS.exists_peak`, and only
  then the radius `R`.
* The set `E` need not be measurable: `∫_E |J|^p` is split along the measurable ball.
* No case `μ = 0` is needed, and the absorption of the tail is done in `ℝ`, the measures being
  finite.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- A peaking polynomial stays above `1/2` on the ball of radius `1 / (36 L)`. -/
private theorem measure_ball_le_lintegral_peak (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (μ : Measure (Sph d)) {L : ℕ} (hL : 1 ≤ L) {J : C(Sph d, ℂ)} (hJ : J ∈ polySpace d L)
    {z : Sph d} (hz : J z = 1) (h1 : ‖J‖ ≤ 1) :
    (2⁻¹ : ℝ≥0∞) ^ p * μ (ball z (1 / 36 / L)) ≤ ∫⁻ u, ‖J u‖ₑ ^ p ∂μ := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hlow : ∀ v ∈ ball z (1 / 36 / L), (2⁻¹ : ℝ≥0∞) ^ p ≤ ‖J v‖ₑ ^ p := by
    intro v hv
    refine ENNReal.rpow_le_rpow ?_ hp.le
    have h2 := norm_sub_le_of_mem_polySpace hd hJ z v
    rw [hz] at h2
    have h3 : 18 * L * ‖J‖ * dist z v ≤ 1 / 2 := by
      rw [mem_ball, dist_comm] at hv
      have h4 : (L : ℝ) * dist z v ≤ 1 / 36 := by
        rw [mul_comm, ← le_div_iff₀ hL0]
        exact hv.le
      calc 18 * L * ‖J‖ * dist z v ≤ 18 * L * 1 * dist z v := by gcongr
        _ = 18 * (L * dist z v) := by ring
        _ ≤ 1 / 2 := by linarith
    have h5 : (1 / 2 : ℝ) ≤ ‖J v‖ := by
      have := norm_sub_norm_le (1 : ℂ) (J v)
      rw [norm_one] at this
      linarith
    have h6 := ENNReal.ofReal_le_ofReal h5
    rwa [ofReal_norm, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at h6
  calc (2⁻¹ : ℝ≥0∞) ^ p * μ (ball z (1 / 36 / L))
      = ∫⁻ _ in ball z (1 / 36 / L), (2⁻¹ : ℝ≥0∞) ^ p ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ u in ball z (1 / 36 / L), ‖J u‖ₑ ^ p ∂μ :=
        setLIntegral_mono' measurableSet_ball hlow
    _ ≤ ∫⁻ u, ‖J u‖ₑ ^ p ∂μ := setLIntegral_le_lintegral _ _

/-- The pointwise decay of a peaking polynomial away from the centre. -/
private theorem rpow_le_of_mul_pow_le {x T CJ R p : ℝ} {M m : ℕ} (hx : 0 ≤ x) (hp : 0 < p)
    (hR : 0 ≤ R) (hT : 1 + R ≤ T) (hMp : (m : ℝ) + 1 ≤ M * p) (h : x * T ^ M ≤ CJ) :
    x ^ p ≤ CJ ^ p * (1 + R)⁻¹ * T ^ (-(m : ℝ)) := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have h1 : x ^ p * T ^ ((M : ℝ) * p) ≤ CJ ^ p := by
    rw [Real.rpow_mul hT0.le, Real.rpow_natCast, ← Real.mul_rpow hx (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h hp.le
  have h2 : (1 + R) * T ^ (m : ℝ) ≤ T ^ ((M : ℝ) * p) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hT1 hMp)
    rw [Real.rpow_add hT0, Real.rpow_one, mul_comm]
    gcongr
  have h3 : x ^ p * ((1 + R) * T ^ (m : ℝ)) ≤ CJ ^ p :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  rw [Real.rpow_neg hT0.le, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact h3

/-- The integral of `|J|^p` away from the centre is small compared with `μ(B(z, 1/L))`. -/
private theorem setLIntegral_compl_ball_peak_le {p : ℝ} (hp : 0 < p) {D : ℝ≥0}
    {μ : Measure (Sph d)} (hμ : MDoubling D μ) {L : ℕ} (hL : 1 ≤ L) {J : C(Sph d, ℂ)}
    {z : Sph d} {CJ R : ℝ} {M m : ℕ} (hR : 0 ≤ R) (hm : 2 * D ≤ 2 ^ m)
    (hMp : (m : ℝ) + 1 ≤ M * p) (hJ : ∀ u, ‖J u‖ * (1 + L * dist u z) ^ M ≤ CJ) :
    ∫⁻ u in (ball z (R / L))ᶜ, ‖J u‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (CJ ^ p * (1 + R)⁻¹) * ((1 + 2 * D) * μ (ball z (1 / L))) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hCJ : 0 ≤ CJ := le_trans (by positivity) (hJ z)
  have hpt : ∀ u ∈ (ball z (R / L))ᶜ, ‖J u‖ₑ ^ p ≤ ENNReal.ofReal (CJ ^ p * (1 + R)⁻¹) *
      ENNReal.ofReal ((1 + dist z u / (1 / L)) ^ (-(m : ℝ))) := by
    intro u hu
    rw [mem_compl_iff, mem_ball, not_lt] at hu
    have hRT : 1 + R ≤ 1 + L * dist u z := by
      rw [div_le_iff₀ hL0, mul_comm] at hu
      linarith
    have heq : dist z u / (1 / L) = L * dist u z := by
      rw [dist_comm, div_div_eq_mul_div, div_one, mul_comm]
    rw [heq, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    exact ENNReal.ofReal_le_ofReal
      (rpow_le_of_mul_pow_le (norm_nonneg _) hp hR hRT hMp (hJ u))
  have hker : ∫⁻ u, ENNReal.ofReal ((1 + dist z u / (1 / L)) ^ (-(m : ℝ))) ∂μ ≤
      μ (ball z (1 / L)) * (1 + 2 * D) := by
    refine AnalysisToolkit.lintegral_one_add_dist_div_rpow_le μ z (by positivity)
      (Nat.cast_nonneg m) ?_ fun k ↦ ?_
    · rw [ENNReal.rpow_natCast]
      exact_mod_cast hm
    · rw [mul_comm (μ (ball z (1 / L)))]
      exact hμ.measure_ball_le z k le_rfl
  calc ∫⁻ u in (ball z (R / L))ᶜ, ‖J u‖ₑ ^ p ∂μ
      ≤ ∫⁻ u in (ball z (R / L))ᶜ, ENNReal.ofReal (CJ ^ p * (1 + R)⁻¹) *
          ENNReal.ofReal ((1 + dist z u / (1 / L)) ^ (-(m : ℝ))) ∂μ :=
        setLIntegral_mono' measurableSet_ball.compl hpt
    _ ≤ ∫⁻ u, ENNReal.ofReal (CJ ^ p * (1 + R)⁻¹) *
          ENNReal.ofReal ((1 + dist z u / (1 / L)) ^ (-(m : ℝ))) ∂μ :=
        setLIntegral_le_lintegral _ _
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm (1 + 2 * (D : ℝ≥0∞))]
        gcongr

/-- **Proposition 2.1** for one set and one degree, in chordal balls. -/
theorem exists_dense_ball_of_lsBound (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D C : ℝ≥0) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      MDoubling D μ → ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d), LSBound p μ C L E →
        ∀ u : Sph d, ρ * μ (ball u (r / L)) ≤ μ (E ∩ ball u (r / L)) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * D) (one_lt_two (α := ℝ≥0))
  obtain ⟨M, hM⟩ := exists_nat_ge (((m : ℝ) + 1) / p)
  have hMp : (m : ℝ) + 1 ≤ M * p := (div_le_iff₀ hp).1 hM
  obtain ⟨CJ, hCJ, hpeak⟩ := exists_peak hd M
  -- the constant in front of `μ(B(z, a/L))` in the tail
  set h : ℝ := (2⁻¹ : ℝ) ^ p with hh
  have h0 : 0 < h := by positivity
  set A : ℝ := C * CJ ^ p * ((1 + 2 * D) * D ^ 6) with hA
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * A / h) (one_lt_two (α := ℝ))
  set R : ℝ := 2 ^ k with hR
  have hR0 : 0 < R := by positivity
  have hsmall : A * (1 + R)⁻¹ ≤ h / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ h0] at hk
    nlinarith
  set c : ℝ≥0 := h.toNNReal / 2 with hc
  set ρ : ℝ≥0 := c / ((C + 1) * (D + 1) ^ (k + 6)) with hρ
  have hc0 : 0 < c := div_pos (Real.toNNReal_pos.2 h0) two_pos
  have hρ0 : 0 < ρ := div_pos hc0 (by positivity)
  refine ⟨R, hR0, ρ, hρ0, fun μ _ hμ L hL E hE z ↦ ?_⟩
  obtain ⟨J, hJ, hJz, hJ1, -, hJd⟩ := hpeak L z
  set a := μ (ball z (1 / 36 / L)) 
  set e := μ (E ∩ ball z (R / L)) 
  have h36 : μ (ball z (1 / L)) ≤ (D : ℝ≥0∞) ^ 6 * a := by
    refine hμ.measure_ball_le z 6 ?_
    rw [← mul_div_assoc]
    gcongr
    norm_num
  have hsplit : ∫⁻ u in E, ‖J u‖ₑ ^ p ∂μ ≤
      e + ∫⁻ u in (ball z (R / L))ᶜ, ‖J u‖ₑ ^ p ∂μ := by
    rw [← lintegral_inter_add_sdiff (fun u ↦ ‖J u‖ₑ ^ p) E
      (measurableSet_ball (x := z) (ε := R / L))]
    refine add_le_add ?_ (lintegral_mono_set fun x hx ↦ hx.2)
    refine (setLIntegral_mono measurable_const fun u _ ↦ ?_).trans_eq (setLIntegral_one _)
    refine ENNReal.rpow_le_one ?_ hp.le
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact (J.norm_coe_le_norm u).trans hJ1
  have htail := setLIntegral_compl_ball_peak_le (R := R) hp hμ hL (z := z) hR0.le hm.le hMp hJd
  have hmain : (2⁻¹ : ℝ≥0∞) ^ p * a ≤ C * (e + ENNReal.ofReal (CJ ^ p * (1 + R)⁻¹) *
      ((1 + 2 * D) * ((D : ℝ≥0∞) ^ 6 * a))) := by
    refine (measure_ball_le_lintegral_peak hd hp μ hL hJ hJz hJ1).trans ((hE J hJ).trans ?_)
    gcongr
    refine hsplit.trans ?_
    gcongr
    exact htail.trans (by gcongr)
  -- absorption, in `ℝ`
  have hat : a ≠ ∞ := measure_ne_top _ _
  have het : e ≠ ∞ := measure_ne_top _ _
  have habs : c * a ≤ C * e := by
    have h2 : (2⁻¹ : ℝ≥0∞) ^ p = ENNReal.ofReal h := by
      rw [hh, ← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    obtain ⟨a', ha'⟩ : ∃ a' : ℝ≥0, a = a' := ⟨a.toNNReal, (ENNReal.coe_toNNReal hat).symm⟩
    obtain ⟨e', he'⟩ : ∃ e' : ℝ≥0, e = e' := ⟨e.toNNReal, (ENNReal.coe_toNNReal het).symm⟩
    rw [h2, ha', he'] at hmain
    rw [ha', he']
    have h3 : h * a' ≤ C * (e' + CJ ^ p * (1 + R)⁻¹ * ((1 + 2 * D) * (D ^ 6 * a'))) := by
      have hq : 0 ≤ CJ ^ p * (1 + R)⁻¹ := by positivity
      have := ENNReal.toReal_mono (by finiteness) hmain
      simpa [ENNReal.toReal_add, ENNReal.add_eq_top, ENNReal.mul_eq_top,
        ENNReal.toReal_ofReal h0.le, ENNReal.toReal_ofReal hq] using this
    have h4 : h / 2 * a' ≤ C * e' := by
      have h5 : A * (1 + R)⁻¹ * a' ≤ h / 2 * a' := by gcongr
      have : C * (e' + CJ ^ p * (1 + R)⁻¹ * ((1 + 2 * D) * (D ^ 6 * a'))) =
          C * e' + A * (1 + R)⁻¹ * a' := by rw [hA]; ring
      linarith
    have h7 : (c : ℝ) = h / 2 := by
      rw [hc, NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_ofNat]
    rw [← h7] at h4
    exact_mod_cast h4
  have hbig : μ (ball z (R / L)) ≤ (D : ℝ≥0∞) ^ (k + 6) * a := by
    refine hμ.measure_ball_le z (k + 6) ?_
    rw [← mul_div_assoc]
    gcongr
    rw [pow_add, ← hR]
    linarith
  have hfin : ρ * (D : ℝ≥0) ^ (k + 6) * (C : ℝ≥0) ≤ c := by
    rw [hρ, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc,
      mul_comm (D ^ (k + 6))]
    gcongr
    · exact le_self_add
    · exact le_self_add
  have hfin' : (ρ : ℝ≥0∞) * (D : ℝ≥0∞) ^ (k + 6) * a ≤ e := by
    rcases eq_or_ne C 0 with hC | hC
    · have : a = 0 := by
        rw [hC, ENNReal.coe_zero, zero_mul] at habs
        exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 habs)).resolve_left
          (ENNReal.coe_ne_zero.2 hc0.ne')
      simp [this]
    · refine (ENNReal.mul_le_mul_iff_right (a := (C : ℝ≥0∞)) (ENNReal.coe_ne_zero.2 hC)
        ENNReal.coe_ne_top).1 ?_
      calc (C : ℝ≥0∞) * (ρ * (D : ℝ≥0∞) ^ (k + 6) * a)
          = ((ρ * D ^ (k + 6) * C : ℝ≥0) : ℝ≥0∞) * a := by push_cast; ring
        _ ≤ c * a := by gcongr
        _ ≤ C * e := habs
  calc (ρ : ℝ≥0∞) * μ (ball z (R / L)) ≤ ρ * ((D : ℝ≥0∞) ^ (k + 6) * a) := by gcongr
    _ = ρ * (D : ℝ≥0∞) ^ (k + 6) * a := (mul_assoc _ _ _).symm
    _ ≤ e := hfin'

/-- **Proposition 2.1**, quantitative: if `∫ |Q|^p dμ ≤ C ∫_E |Q|^p dμ` for all `Q ∈ Π_L`, then
`μ(E ∩ B(u, r/L)) ≥ ρ μ(B(u, r/L))` for all `u`, where `r` and `ρ` depend only on `d`, `p`, `C` and
the doubling constant. -/
theorem proposition2_1 (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D C : ℝ≥0) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      IsDoubling D μ → ∀ (L : ℕ) (E : Set (Sph d)), LSBound p μ C L E →
        DenseBound μ r ρ L E := by
  obtain ⟨r, hr, ρ, hρ, h⟩ := exists_dense_ball_of_lsBound hd hp (D ^ 2) C
  set ρ' : ℝ≥0 := min (ρ / (D + 1)) (C + 1)⁻¹
  have hρ'0 : 0 < ρ' := lt_min (div_pos hρ (by positivity)) (by positivity)
  refine ⟨2 * r, by positivity, ρ', hρ'0, fun μ _ hμ L E hE ↦ ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · intro u
    rw [scaledCap_zero u (by positivity), inter_univ]
    have h1 : (1 : C(Sph d, ℂ)) ∈ polySpace d 0 :=
      mem_polySpace.2 ⟨1, by simp, map_one _⟩
    have h2 : μ univ ≤ C * μ E := by simpa using hE 1 h1
    have h3 : ρ' * C ≤ 1 := by
      calc ρ' * C ≤ (C + 1)⁻¹ * (C + 1) := mul_le_mul' (min_le_right _ _) le_self_add
        _ = 1 := inv_mul_cancel₀ (by positivity)
    calc (ρ' : ℝ≥0∞) * μ univ ≤ ρ' * (C * μ E) := by gcongr
      _ = ((ρ' * C : ℝ≥0) : ℝ≥0∞) * μ E := by rw [ENNReal.coe_mul, mul_assoc]
      _ ≤ 1 * μ E := by gcongr; exact_mod_cast h3
      _ = μ E := one_mul _
  · refine denseBound_of_ball hμ hr hL fun u ↦ ?_
    refine le_trans ?_ (h μ hμ.mDoubling L hL E hE u)
    gcongr
    have h1 : D * ρ' ≤ ρ := by
      calc D * ρ' ≤ (D + 1) * (ρ / (D + 1)) := mul_le_mul' le_self_add (min_le_left _ _)
        _ = ρ := mul_div_cancel₀ _ (by positivity)
    exact_mod_cast h1

end ENS
