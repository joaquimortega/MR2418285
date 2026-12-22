/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Peak

/-!
# Logvinenko–Sereda sequences are relatively dense (M07): Proposition 2.1

For a doubling measure `μ`, if `∫ |Q|^p dμ ≤ C ∫_{E_L} |Q|^p dμ` for all `Q ∈ Π_L`, then `E_L` is
relatively dense, with constants depending only on `d`, `p`, `C` and the doubling constant. The
inequality is applied to the peaking polynomial `J` of `ENS.exists_peak` at a point `z`: its
integral is at least `2^{-p} μ(B(z, 1/(36 L)))`, and the part of `∫_E |J|^p dμ` outside
`B(z, R/L)` is `O(1/R)` times `μ(B(z, 1/(36 L)))`, so it can be absorbed for `R` large.

## Implementation notes

* NOTEBOOK: order of the constants. The paper chooses the exponent `ℓ` of the peaking polynomial
  last, although the implicit constants of its estimates depend on `ℓ`. Here the exponent `M` is
  fixed first, from the doubling constant and `p`, then the constant of `ENS.exists_peak`, and only
  then the radius `R`.
* The set `E` need not be measurable: `∫_E |J|^p` is split along the measurable ball.
* No case `μ = 0` is needed; the absorption of the tail is done in `ℝ≥0∞`, the measure of the
  small ball being finite.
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

/-- `∫_E |J|^p` for `|J| ≤ 1` is at most `μ(E ∩ B)` plus the integral outside the ball `B`. -/
private lemma setLIntegral_le_measure_inter_ball_add {p : ℝ} (hp : 0 ≤ p) (μ : Measure (Sph d))
    {J : C(Sph d, ℂ)} (h1 : ‖J‖ ≤ 1) (E : Set (Sph d)) (z : Sph d) (r : ℝ) :
    ∫⁻ u in E, ‖J u‖ₑ ^ p ∂μ ≤
      μ (E ∩ ball z r) + ∫⁻ u in (ball z r)ᶜ, ‖J u‖ₑ ^ p ∂μ := by
  rw [← lintegral_inter_add_sdiff (fun u ↦ ‖J u‖ₑ ^ p) E (measurableSet_ball (x := z) (ε := r))]
  refine add_le_add ?_ (lintegral_mono_set fun x hx ↦ hx.2)
  refine (setLIntegral_mono measurable_const fun u _ ↦ ?_).trans_eq (setLIntegral_one _)
  refine ENNReal.rpow_le_one ?_ hp
  rw [← ofReal_norm, ENNReal.ofReal_le_one]
  exact (J.norm_coe_le_norm u).trans h1

/-- Absorption: a term `k a` with `k ≤ h / 2` on the right of `h a ≤ b + k a` can be removed. -/
private lemma half_mul_le_of_mul_le_add {a b : ℝ≥0∞} {h k : ℝ≥0} (ha : a ≠ ∞) (hk : k ≤ h / 2)
    (H : h * a ≤ b + k * a) : ((h / 2 : ℝ≥0) : ℝ≥0∞) * a ≤ b := by
  refine (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := h / 2)) ha)).1 ?_
  rw [← add_mul, ← ENNReal.coe_add, add_halves]
  exact H.trans (by gcongr)

/-- From `c a ≤ C e` to the density `(c / ((C + 1) M)) (N a) ≤ e` for `N ≤ M`. -/
private lemma div_mul_le_of_mul_le_mul {a e : ℝ≥0∞} {c C N M : ℝ≥0} (hM : M ≠ 0) (hNM : N ≤ M)
    (H : c * a ≤ C * e) : ((c / ((C + 1) * M) : ℝ≥0) : ℝ≥0∞) * (N * a) ≤ e := by
  have h1 : c / ((C + 1) * M) * M = (C + 1)⁻¹ * c := by
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hM, div_eq_inv_mul]
  have h2 : (C + 1)⁻¹ * C ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_self_add
  calc ((c / ((C + 1) * M) : ℝ≥0) : ℝ≥0∞) * (N * a)
      ≤ ((c / ((C + 1) * M) : ℝ≥0) : ℝ≥0∞) * (M * a) := by gcongr
    _ = ((C + 1)⁻¹ : ℝ≥0) * (c * a) := by
        rw [← mul_assoc, ← ENNReal.coe_mul, h1, ENNReal.coe_mul, mul_assoc]
    _ ≤ ((C + 1)⁻¹ : ℝ≥0) * (C * e) := by gcongr
    _ = (((C + 1)⁻¹ * C : ℝ≥0) : ℝ≥0∞) * e := by rw [ENNReal.coe_mul, mul_assoc]
    _ ≤ 1 * e := by gcongr; exact_mod_cast h2
    _ = e := one_mul _

/-- **Proposition 2.1** for one set and one degree, in chordal balls. -/
theorem exists_dense_ball_of_lsBound (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D C : ℝ≥0) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      MDoubling D μ → ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d), LSBound p μ C L E →
        ∀ u : Sph d, ρ * μ (ball u (r / L)) ≤ μ (E ∩ ball u (r / L)) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * D) (one_lt_two (α := ℝ≥0))
  obtain ⟨M, hM⟩ := exists_nat_ge (((m : ℝ) + 1) / p)
  have hMp : (m : ℝ) + 1 ≤ M * p := (div_le_iff₀ hp).1 hM
  obtain ⟨CJ, hCJ, hpeak⟩ := exists_peak hd M
  -- `h = 2^{-p}`, and `K` is the constant in front of `μ(B(z, a/L))` in the tail
  set h : ℝ≥0 := 2⁻¹ ^ p
  have h0 : 0 < h := NNReal.rpow_pos (by norm_num)
  set K : ℝ≥0 := (1 + 2 * D) * D ^ 6 with hK
  set A : ℝ := C * CJ ^ p * K
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * A / h) (one_lt_two (α := ℝ))
  set R : ℝ := 2 ^ k with hR
  have hR0 : 0 < R := by positivity
  set q : ℝ≥0 := (CJ ^ p * (1 + R)⁻¹).toNNReal with hq
  have hsmall : C * q * K ≤ h / 2 := by
    have h0' : (0 : ℝ) < h := h0
    have h1 : A * (1 + R)⁻¹ ≤ h / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ h0'] at hk
      nlinarith
    rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat,
      hq, Real.coe_toNNReal _ (by positivity)]
    exact le_of_eq_of_le (by ring) h1
  set c : ℝ≥0 := h / 2
  have hc0 : 0 < c := div_pos h0 two_pos
  refine ⟨R, hR0, c / ((C + 1) * (D + 1) ^ (k + 6)), div_pos hc0 (by positivity),
    fun μ _ hμ L hL E hE z ↦ ?_⟩
  obtain ⟨J, hJ, hJz, hJ1, -, hJd⟩ := hpeak L z
  set a := μ (ball z (1 / 36 / L))
  set e := μ (E ∩ ball z (R / L))
  have h36 : μ (ball z (1 / L)) ≤ (D : ℝ≥0∞) ^ 6 * a := by
    refine hμ.measure_ball_le z 6 ?_
    rw [← mul_div_assoc]
    gcongr
    norm_num
  have htail : ∫⁻ u in (ball z (R / L))ᶜ, ‖J u‖ₑ ^ p ∂μ ≤ q * (K * a) := by
    refine (setLIntegral_compl_ball_peak_le (R := R) hp hμ hL (z := z) hR0.le hm.le hMp
      hJd).trans ?_
    change (q : ℝ≥0∞) * _ ≤ _
    rw [hK, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_one,
      ENNReal.coe_ofNat, ENNReal.coe_pow, mul_assoc (1 + 2 * (D : ℝ≥0∞))]
    gcongr
  have hmain : (h : ℝ≥0∞) * a ≤ C * e + (C * q * K : ℝ≥0) * a := by
    have h2 : (2⁻¹ : ℝ≥0∞) ^ p = h := by
      rw [ENNReal.coe_rpow_of_nonneg _ hp.le, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    rw [← h2, ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc, ← mul_add]
    refine (measure_ball_le_lintegral_peak hd hp μ hL hJ hJz hJ1).trans ((hE J hJ).trans ?_)
    gcongr
    refine (setLIntegral_le_measure_inter_ball_add hp.le μ hJ1 E z (R / L)).trans ?_
    gcongr
  have habs : c * a ≤ C * e := half_mul_le_of_mul_le_add (measure_ne_top _ _) hsmall hmain
  have hbig : μ (ball z (R / L)) ≤ ((D ^ (k + 6) : ℝ≥0) : ℝ≥0∞) * a := by
    rw [ENNReal.coe_pow]
    refine hμ.measure_ball_le z (k + 6) ?_
    rw [← mul_div_assoc]
    gcongr
    rw [pow_add, ← hR]
    linarith
  refine le_trans (by gcongr) (div_mul_le_of_mul_le_mul (by positivity) ?_ habs)
  gcongr
  exact le_self_add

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
