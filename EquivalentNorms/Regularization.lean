/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Peak
public import EquivalentNorms.Surface

/-!
# Regularization of a doubling measure (M08)

The two results of F. Dai (J. Funct. Anal. 235 (2006)) quoted in the proof of Proposition 2.2 of
J. Marzo and J. Ortega-Cerdà, for all doubling measures `μ` on the sphere, with `p > 0` and
`μ_L = regDensity μ L`: `∫ |Q|^p dμ ∼ ∫ |Q|^p μ_L dσ` for `Q ∈ Π_L` (Corollary 3.4), and `μ_L` is
comparable to the `p`-th power of a nonnegative element of `Π_L` (Lemma 4.6). The first follows from
a weighted sub-mean value property (`exists_peak_mul_le`) and Tonelli's theorem, which also give
Bernstein's inequality for the angular derivatives in `L^p(σ)`; for the second, `μ_L ^ (1/p)` is
integrated against a zonal peaking polynomial.

## Implementation notes

* In `exists_peak_mul_le` one multiplies by `|J|` instead of dividing by it, so neither the
  non-vanishing of `J` near the maximum nor the case `QJ = 0` has to be treated.
* The three uses of Tonelli's theorem are the private lemma `lintegral_div_le_of_kernel`, which
  needs no measurability of the function on the left: the function `u ↦ ‖Q J_u‖` is only used in a
  pointwise bound.
* In `exists_polynomial_equiv_regDensity` the membership in `Π_L` is obtained from an explicit
  polynomial (expansion of `⟨u, v⟩ ^ k`), not from a vector-valued integral.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Polynomial

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- The regularized measure `μ_L(u) = μ(B(u, 1/L)) / σ(B(u, 1/L))`, a density with respect to `σ`;
in terms of chordal balls. -/
def regDensity (μ : Measure (Sph d)) (L : ℕ) (u : Sph d) : ℝ≥0∞ :=
  μ (ball u (1 / L)) / surface d (ball u (1 / L))

/-- Surface measures of balls of the same radius `δ ≤ 2` are comparable. -/
private theorem exists_surface_ball_comparable (hd : 1 ≤ d) : ∃ K : ℝ≥0,
    ∀ (u v : Sph d) (δ : ℝ), 0 < δ → δ ≤ 2 →
      surface d (ball u δ) ≠ 0 ∧ surface d (ball u δ) ≤ K * surface d (ball v δ) := by
  obtain ⟨c, C, hc, h⟩ := exists_surface_ball_bounds hd
  refine ⟨C / c, fun u v δ hδ hδ2 ↦ ?_⟩
  have hδd : ENNReal.ofReal (δ ^ d) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨?_, ?_⟩
  · intro h0
    have := (h u δ hδ hδ2).1
    rw [h0] at this
    exact mul_ne_zero hc' hδd (le_antisymm this zero_le)
  · calc surface d (ball u δ) ≤ C * ENNReal.ofReal (δ ^ d) := (h u δ hδ hδ2).2
      _ = ((C / c : ℝ≥0) : ℝ≥0∞) * (c * ENNReal.ofReal (δ ^ d)) := by
          rw [← mul_assoc, ENNReal.coe_div hc.ne', ENNReal.div_mul_cancel hc' ENNReal.coe_ne_top]
      _ ≤ ((C / c : ℝ≥0) : ℝ≥0∞) * surface d (ball v δ) := by
          gcongr
          exact (h v δ hδ hδ2).1

private theorem one_div_natCast_pos_le {L : ℕ} (hL : 1 ≤ L) :
    (0 : ℝ) < 1 / L ∧ (1 : ℝ) / L ≤ 2 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem dist_div_one_div (u v : Sph d) (L : ℕ) : dist u v / (1 / L) = L * dist u v := by
  rw [div_div_eq_mul_div, div_one, mul_comm]

/-- The integral of the polynomial kernel against a doubling measure. -/
private theorem exists_lintegral_kernel_le (D : ℝ≥0) : ∃ (m₀ : ℕ) (A : ℝ≥0),
    ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ m : ℕ, m₀ ≤ m →
      ∀ (v : Sph d) (s : ℝ), 0 < s →
        ∫⁻ u, ENNReal.ofReal (((1 + dist u v / s) ^ m)⁻¹) ∂μ ≤ A * μ (ball v s) := by
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (2 * (D : ℝ)) one_lt_two
  refine ⟨m₀, 1 + 2 * D, fun μ _ h m hm v s hs ↦ ?_⟩
  have hq : 2 * (D : ℝ≥0∞) ≤ 2 ^ (m₀ : ℝ) := by
    rw [ENNReal.rpow_natCast]
    have : 2 * D ≤ (2 : ℝ≥0) ^ m₀ := by exact_mod_cast hm₀.le
    exact_mod_cast this
  have hint := AnalysisToolkit.lintegral_one_add_dist_div_rpow_le μ v (ρ := s) (m := m₀)
    (B := μ (ball v s)) (q := D) hs (Nat.cast_nonneg _) hq fun k ↦ by
      rw [mul_comm (μ (ball v s))]
      exact h.measure_ball_le v k le_rfl
  have hpt : ∀ u, ENNReal.ofReal (((1 + dist u v / s) ^ m)⁻¹) ≤
      ENNReal.ofReal ((1 + dist v u / s) ^ (-(m₀ : ℝ))) := by
    intro u
    rw [dist_comm v u]
    have h1 : 1 ≤ 1 + dist u v / s := le_add_of_nonneg_right (by positivity)
    rw [Real.rpow_neg (zero_le_one.trans h1), Real.rpow_natCast]
    gcongr
  refine (lintegral_mono hpt).trans (hint.trans_eq ?_)
  rw [mul_comm]
  push_cast
  rfl

/-- Tonelli, for a kernel divided by a weight `w` in the outer variable. No measurability of `F`
is needed. -/
private theorem lintegral_div_le_of_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {F w : X → ℝ≥0∞} {g K : Y → ℝ≥0∞}
    {k : X → Y → ℝ≥0∞} {A : ℝ≥0∞} (hw : Measurable w) (hg : Measurable g)
    (hk : Measurable (Function.uncurry k)) (hF : ∀ u, F u ≤ A * ∫⁻ v, g v * k u v ∂ν)
    (hK : ∀ v, ∫⁻ u, k u v / w u ∂μ ≤ K v) :
    ∫⁻ u, F u / w u ∂μ ≤ A * ∫⁻ v, g v * K v ∂ν := by
  have hm : Measurable (Function.uncurry fun u v ↦ g v * (k u v / w u)) :=
    (hg.comp measurable_snd).mul (hk.div (hw.comp measurable_fst))
  have hpt : ∀ u, F u / w u ≤ A * ∫⁻ v, g v * (k u v / w u) ∂ν := by
    intro u
    have e : ∫⁻ v, g v * (k u v / w u) ∂ν = (∫⁻ v, g v * k u v ∂ν) / w u := by
      simp only [div_eq_mul_inv, ← mul_assoc]
      exact lintegral_mul_const _ (hg.mul (hk.comp measurable_prodMk_left))
    rw [e, ← mul_div_assoc]
    gcongr
    exact hF u
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ (show Measurable fun u ↦ ∫⁻ v, g v * (k u v / w u) ∂ν from
    hm.lintegral_prod_right'), lintegral_lintegral_swap hm.aemeasurable]
  gcongr with v
  rw [lintegral_const_mul _ (show Measurable fun u ↦ k u v / w u from
    (hk.comp measurable_prodMk_right).div hw)]
  gcongr
  exact hK v

/-- The regularized measure varies slowly. -/
theorem exists_regDensity_le (hd : 1 ≤ d) (D : ℝ≥0) : ∃ (m : ℕ) (A : ℝ≥0),
    ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L → ∀ u v : Sph d,
      regDensity μ L u ≤ A * ENNReal.ofReal ((1 + L * dist u v) ^ m) * regDensity μ L v := by
  obtain ⟨m, A, hμ⟩ := exists_measure_ball_le_pow_dist (X := Sph d) D
  obtain ⟨K, hK⟩ := exists_surface_ball_comparable hd
  refine ⟨m, A * K, fun μ _ h L hL u v ↦ ?_⟩
  obtain ⟨hs, hs2⟩ := one_div_natCast_pos_le hL
  have h1 := hμ μ h u v (1 / L) hs
  rw [dist_div_one_div] at h1
  obtain ⟨-, h2⟩ := hK v u _ hs hs2
  have h0v := (hK v u _ hs hs2).1
  unfold regDensity
  refine ENNReal.div_le_of_le_mul (h1.trans ?_)
  have h3 : 1 ≤ (K : ℝ≥0∞) * surface d (ball u (1 / L)) / surface d (ball v (1 / L)) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl h0v) (Or.inl (measure_ne_top _ _)), one_mul]
    exact h2
  refine (le_mul_of_one_le_right' h3).trans_eq ?_
  simp only [div_eq_mul_inv, ENNReal.coe_mul]
  ring

/-- The pointwise estimate on the ball of radius `1/(72 L)` around a maximum `w` of `|Q J|`, where
`|J|` decays away from `u`: there `|Q J|` is at least half its maximum, by Bernstein's
inequality. -/
private theorem rpow_norm_mul_le_of_mem_ball (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) {m m₁ M : ℕ}
    (hMp : ((m + m₁ : ℕ) : ℝ) ≤ M * p) {CJ : ℝ} (hCJ : 1 ≤ CJ) {L : ℕ} (hL : 1 ≤ L)
    {u v w : Sph d} {Q J : C(Sph d, ℂ)} (hPmem : Q * J ∈ polySpace d (L + L))
    (hw : ‖(Q * J) w‖ = ‖Q * J‖) (hJv : ‖J v‖ * (1 + L * dist u v) ^ M ≤ CJ)
    (hv : v ∈ ball w (1 / (72 * L))) :
    ‖Q * J‖ ^ p * (1 + L * dist u w) ^ m₁ ≤
      (2 * CJ) ^ p * 2 ^ m₁ * (‖Q v‖ ^ p * ((1 + L * dist u v) ^ m)⁻¹) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hCJ0 : 0 < 2 * CJ := by linarith
  set P := Q * J with hP
  set S := ‖P‖ with hS
  have hS0 : 0 ≤ S := norm_nonneg _
  set a : ℝ := 1 / (72 * L) with ha
  set y := 1 + L * dist u w with hy
  have hvw : dist v w < a := mem_ball.1 hv
  have hLa : L * a = 1 / 72 := by rw [ha]; field_simp
  have hLvw : L * dist v w ≤ 1 / 72 :=
    hLa ▸ mul_le_mul_of_nonneg_left hvw.le hL0.le
  have hPv : S / 2 ≤ ‖P v‖ := by
    have h1 := norm_sub_le_of_mem_polySpace hd hPmem w v
    rw [← hS, dist_comm] at h1
    push_cast at h1
    have h2 : 18 * ((L : ℝ) + L) * S * dist v w ≤ S / 2 := by
      have : 18 * ((L : ℝ) + L) * S * dist v w = 36 * S * (L * dist v w) := by ring
      rw [this]
      nlinarith
    have h3 := norm_sub_norm_le (P w) (P v)
    rw [hw] at h3
    linarith
  set x := 1 + L * dist u v with hx
  have hx1 : 1 ≤ x := le_add_of_nonneg_right (by positivity)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hyx : y ≤ 2 * x := by
    have htri := mul_le_mul_of_nonneg_left (dist_triangle u v w) hL0.le
    have : (0 : ℝ) ≤ L * dist u v := by positivity
    rw [hy, hx]
    linarith
  have h4 : S / 2 * x ^ M ≤ CJ * ‖Q v‖ := by
    calc S / 2 * x ^ M ≤ ‖P v‖ * x ^ M := by gcongr
      _ = ‖Q v‖ * (‖J v‖ * x ^ M) := by rw [hP, mul_apply, norm_mul, mul_assoc]
      _ ≤ ‖Q v‖ * CJ := by gcongr
      _ = CJ * ‖Q v‖ := mul_comm _ _
  have h5 : S * x ^ M ≤ 2 * CJ * ‖Q v‖ := by linarith
  have h6 : S ^ p * x ^ (m + m₁) ≤ (2 * CJ) ^ p * ‖Q v‖ ^ p := by
    have h7 : x ^ (m + m₁) ≤ (x ^ M) ^ p := by
      rw [← Real.rpow_natCast x (m + m₁), ← Real.rpow_natCast x M, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hMp
    calc S ^ p * x ^ (m + m₁) ≤ S ^ p * (x ^ M) ^ p := by gcongr
      _ = (S * x ^ M) ^ p := (Real.mul_rpow hS0 (by positivity)).symm
      _ ≤ (2 * CJ * ‖Q v‖) ^ p := Real.rpow_le_rpow (by positivity) h5 hp.le
      _ = (2 * CJ) ^ p * ‖Q v‖ ^ p := Real.mul_rpow hCJ0.le (norm_nonneg _)
  have h8 : S ^ p * x ^ m₁ ≤ (2 * CJ) ^ p * (‖Q v‖ ^ p * (x ^ m)⁻¹) := by
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, ← pow_add,
      add_comm m₁]
    exact h6
  calc S ^ p * y ^ m₁ ≤ S ^ p * (2 * x) ^ m₁ := by gcongr
    _ = 2 ^ m₁ * (S ^ p * x ^ m₁) := by rw [mul_pow]; ring
    _ ≤ 2 ^ m₁ * ((2 * CJ) ^ p * (‖Q v‖ ^ p * (x ^ m)⁻¹)) := by gcongr
    _ = _ := by ring

/-- A weighted sub-mean value property, for any doubling measure: if `J ∈ Π_L` peaks at `u`, then
the maximum of `|Q J|` is controlled by an average of `|Q|^p` around `u`. -/
theorem exists_peak_mul_le (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D : ℝ≥0) (m : ℕ) :
    ∃ A : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L →
      ∀ u : Sph d, ∃ J ∈ polySpace d L, J u = 1 ∧ ‖J‖ ≤ 1 ∧ ∀ Q ∈ polySpace d L,
        ‖Q * J‖ₑ ^ p * μ (ball u (1 / L)) ≤
          A * ∫⁻ v, ‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂μ := by
  obtain ⟨m₁, A₁, hμ⟩ := exists_measure_ball_le_pow_dist (X := Sph d) D
  set M : ℕ := ⌈((m + m₁ : ℕ) : ℝ) / p⌉₊
  have hMp : ((m + m₁ : ℕ) : ℝ) ≤ M * p := by
    rw [← div_le_iff₀ hp]
    exact Nat.le_ceil _
  obtain ⟨CJ, hCJ, hpeak⟩ := exists_peak hd M
  set B : ℝ≥0 := Real.toNNReal ((2 * CJ) ^ p) with hB
  refine ⟨A₁ * D ^ 7 * 2 ^ m₁ * B, fun μ _ h L hL u ↦ ?_⟩
  obtain ⟨J, hJ, hJu, hJ1, -, hJdec⟩ := hpeak L u
  refine ⟨J, hJ, hJu, hJ1, fun Q hQ ↦ ?_⟩
  obtain ⟨hs, -⟩ := one_div_natCast_pos_le hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set P := Q * J
  have hPmem : P ∈ polySpace d (L + L) := mul_mem_polySpace hQ hJ
  obtain ⟨w, hw⟩ := exists_norm_eq P
  set S := ‖P‖
  set a : ℝ := 1 / (72 * L) with ha
  set y := 1 + L * dist u w
  have hpt : ∀ v ∈ ball w a, S ^ p * y ^ m₁ ≤
      (2 * CJ) ^ p * 2 ^ m₁ * (‖Q v‖ ^ p * ((1 + L * dist u v) ^ m)⁻¹) := by
    intro v hv
    refine rpow_norm_mul_le_of_mem_ball hd hp hMp hCJ hL hPmem hw ?_ hv
    have := hJdec v
    rwa [dist_comm] at this
  have hPe : ‖P‖ₑ ^ p = ENNReal.ofReal (S ^ p) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  set I := ∫⁻ v, ‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂μ
  have hE : ENNReal.ofReal (S ^ p * y ^ m₁) * μ (ball w a) ≤ (B * 2 ^ m₁ : ℝ≥0) * I := by
    have hBe : ((B * 2 ^ m₁ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((2 * CJ) ^ p * 2 ^ m₁) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, hB]
      push_cast
      rfl
    rw [← setLIntegral_const, hBe]
    calc ∫⁻ _ in ball w a, ENNReal.ofReal (S ^ p * y ^ m₁) ∂μ
        ≤ ∫⁻ v in ball w a, ENNReal.ofReal ((2 * CJ) ^ p * 2 ^ m₁) *
            (‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹)) ∂μ := by
          refine setLIntegral_mono' measurableSet_ball fun v hv ↦ ?_
          rw [← ofReal_norm (Q v), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt v hv)
      _ ≤ ∫⁻ v, ENNReal.ofReal ((2 * CJ) ^ p * 2 ^ m₁) *
            (‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹)) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hball : μ (ball u (1 / L)) ≤ A₁ * ENNReal.ofReal (y ^ m₁) * (D ^ 7 * μ (ball w a)) := by
    have h1 := hμ μ h u w (1 / L) hs
    rw [dist_div_one_div] at h1
    refine h1.trans ?_
    gcongr
    refine h.measure_ball_le w 7 ?_
    rw [ha, mul_one_div, div_le_div_iff₀ hL0 (by positivity)]
    nlinarith
  calc ‖P‖ₑ ^ p * μ (ball u (1 / L))
      ≤ ENNReal.ofReal (S ^ p) *
          (A₁ * ENNReal.ofReal (y ^ m₁) * (D ^ 7 * μ (ball w a))) := by
        rw [hPe]
        gcongr
    _ = (A₁ * D ^ 7) * (ENNReal.ofReal (S ^ p * y ^ m₁) * μ (ball w a)) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        ring
    _ ≤ (A₁ * D ^ 7) * ((B * 2 ^ m₁ : ℝ≥0) * I) := by gcongr
    _ = _ := by
        push_cast
        ring

/-- If `J(u) = 1` then `|Q(u)|^p ≤ ‖Q J‖^p`. -/
private theorem enorm_rpow_le_enorm_mul_rpow {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {p : ℝ} (hp : 0 ≤ p) (Q : C(X, ℂ)) {J : C(X, ℂ)} {u : X} (hJ : J u = 1) :
    ‖Q u‖ₑ ^ p ≤ ‖Q * J‖ₑ ^ p := by
  refine ENNReal.rpow_le_rpow ?_ hp
  have := (Q * J).norm_coe_le_norm u
  rw [mul_apply, hJ, mul_one] at this
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal this

/-- The inequality `∫ |Q|^p dμ ≲ ∫ |Q|^p μ_L dσ`, from the sub-mean value property of `|Q|^p` for
`σ` and a bound for the integrals of the kernel against `μ`. -/
private theorem lintegral_le_lintegral_regDensity {p : ℝ} {μ : Measure (Sph d)} [SFinite μ]
    {L m : ℕ} (Q : C(Sph d, ℂ)) {A K B : ℝ≥0}
    (hσ0 : ∀ u : Sph d, surface d (ball u (1 / L)) ≠ 0)
    (hK : ∀ u v : Sph d, surface d (ball u (1 / L)) ≤ K * surface d (ball v (1 / L)))
    (hker : ∀ v : Sph d, ∫⁻ u, ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂μ ≤
      B * μ (ball v (1 / L)))
    (hsub : ∀ u : Sph d, ‖Q u‖ₑ ^ p * surface d (ball u (1 / L)) ≤
      A * ∫⁻ v, ‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂(surface d)) :
    ∫⁻ u, ‖Q u‖ₑ ^ p ∂μ ≤
      (A * (K * B) : ℝ≥0) * ∫⁻ u, ‖Q u‖ₑ ^ p * regDensity μ L u ∂(surface d) := by
  have hσt : ∀ u : Sph d, surface d (ball u (1 / L)) ≠ ∞ := fun u ↦ measure_ne_top _ _
  set k : Sph d → Sph d → ℝ≥0∞ := fun u v ↦ ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) with hk
  have hbr : ∀ v, ∫⁻ u, k u v / surface d (ball u (1 / L)) ∂μ ≤
      (K * B : ℝ≥0) * regDensity μ L v := by
    intro v
    have hpt : ∀ u, k u v / surface d (ball u (1 / L)) ≤
        (K / surface d (ball v (1 / L))) * k u v := by
      intro u
      rw [mul_comm, div_eq_mul_inv]
      gcongr
      rw [ENNReal.le_div_iff_mul_le (Or.inl (hσ0 v)) (Or.inl (hσt v)), mul_comm,
        ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul (hK v u)
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.div_ne_top ENNReal.coe_ne_top (hσ0 v))]
    refine (mul_le_mul_right (hker v) _).trans_eq ?_
    simp only [regDensity, div_eq_mul_inv, ENNReal.coe_mul]
    ring
  have h := lintegral_div_le_of_kernel (μ := μ) (ν := surface d)
    (F := fun u ↦ ‖Q u‖ₑ ^ p * surface d (ball u (1 / L))) (w := fun u ↦ surface d (ball u (1 / L)))
    (g := fun v ↦ ‖Q v‖ₑ ^ p) (measurable_measure_ball _) (by fun_prop)
    (show Measurable (Function.uncurry k) by
      simp only [hk, Function.uncurry_def]
      fun_prop) hsub hbr
  simp only [ENNReal.mul_div_cancel_right (hσ0 _) (hσt _), mul_left_comm (‖Q _‖ₑ ^ p)] at h
  rwa [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← mul_assoc, ← ENNReal.coe_mul] at h

/-- The inequality `∫ |Q|^p μ_L dσ ≲ ∫ |Q|^p dμ`, from the sub-mean value property of `|Q|^p` for
`μ` and a bound for the integrals of the kernel against `σ`. -/
private theorem lintegral_regDensity_le_lintegral {p : ℝ} {μ : Measure (Sph d)} [IsFiniteMeasure μ]
    {L m : ℕ} (Q : C(Sph d, ℂ)) {A B : ℝ≥0}
    (hker : ∀ v : Sph d, ∫⁻ u, ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) /
      surface d (ball u (1 / L)) ∂(surface d) ≤ B)
    (hsub : ∀ u : Sph d, ‖Q u‖ₑ ^ p * μ (ball u (1 / L)) ≤
      A * ∫⁻ v, ‖Q v‖ₑ ^ p * ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) ∂μ) :
    ∫⁻ u, ‖Q u‖ₑ ^ p * regDensity μ L u ∂(surface d) ≤ (A * B : ℝ≥0) * ∫⁻ u, ‖Q u‖ₑ ^ p ∂μ := by
  set k : Sph d → Sph d → ℝ≥0∞ := fun u v ↦ ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) with hk
  have h := lintegral_div_le_of_kernel (μ := surface d) (ν := μ)
    (F := fun u ↦ ‖Q u‖ₑ ^ p * μ (ball u (1 / L))) (w := fun u ↦ surface d (ball u (1 / L)))
    (g := fun v ↦ ‖Q v‖ₑ ^ p) (measurable_measure_ball _) (by fun_prop)
    (show Measurable (Function.uncurry k) by
      simp only [hk, Function.uncurry_def]
      fun_prop) hsub hker
  simp only [mul_div_assoc] at h
  rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top, mul_comm _ (B : ℝ≥0∞), ← mul_assoc,
    ← ENNReal.coe_mul] at h
  exact h

/-- **Corollary 3.4 of Dai**: `∫ |Q|^p dμ ∼ ∫ |Q|^p μ_L dσ` for `Q ∈ Π_L`. -/
theorem exists_lintegral_regDensity_equiv (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L →
      ∀ Q ∈ polySpace d L,
        ∫⁻ u, ‖Q u‖ₑ ^ p ∂μ ≤ C * ∫⁻ u, ‖Q u‖ₑ ^ p * regDensity μ L u ∂(surface d) ∧
        ∫⁻ u, ‖Q u‖ₑ ^ p * regDensity μ L u ∂(surface d) ≤ C * ∫⁻ u, ‖Q u‖ₑ ^ p ∂μ := by
  obtain ⟨Ds, hDs⟩ := exists_mDoubling_surface hd
  obtain ⟨K, hK⟩ := exists_surface_ball_comparable hd
  obtain ⟨ma, Aa, ha⟩ := exists_lintegral_kernel_le (d := d) D
  obtain ⟨mb, Ab, hb⟩ := exists_lintegral_kernel_div_measure_ball_le (X := Sph d) Ds
  set m := max ma mb
  obtain ⟨A1, h1⟩ := exists_peak_mul_le hd hp Ds m
  obtain ⟨A2, h2⟩ := exists_peak_mul_le hd hp D m
  refine ⟨max (A1 * (K * Aa)) (A2 * Ab), fun μ _ h L hL Q hQ ↦ ?_⟩
  obtain ⟨hs, hs2⟩ := one_div_natCast_pos_le hL
  have hσ0 : ∀ u : Sph d, surface d (ball u (1 / L)) ≠ 0 := fun u ↦ (hK u u _ hs hs2).1
  refine ⟨?_, ?_⟩
  · refine (lintegral_le_lintegral_regDensity (m := m) (A := A1) (K := K) (B := Aa) Q hσ0
      (fun u v ↦ (hK u v _ hs hs2).2) (fun v ↦ ?_) fun u ↦ ?_).trans
      (by gcongr; exact le_max_left _ _)
    · have h3 := ha μ h m (le_max_left _ _) v (1 / L) hs
      simpa only [dist_div_one_div] using h3
    · obtain ⟨J, -, hJu, -, hJ⟩ := h1 (surface d) hDs L hL u
      refine le_trans ?_ (hJ Q hQ)
      gcongr ?_ * _
      exact enorm_rpow_le_enorm_mul_rpow hp.le Q hJu
  · refine (lintegral_regDensity_le_lintegral (m := m) (A := A2) (B := Ab) Q (fun v ↦ ?_)
      fun u ↦ ?_).trans (by gcongr; exact le_max_right _ _)
    · refine le_trans (lintegral_mono fun u ↦ ?_) (hb (surface d) hDs v (1 / L) hs)
      simp only [dist_div_one_div]
      have h5 : 1 ≤ 1 + L * dist u v := le_add_of_nonneg_right (by positivity)
      gcongr
      exact le_max_right _ _
    · obtain ⟨J, -, hJu, -, hJ⟩ := h2 μ h L hL u
      refine le_trans ?_ (hJ Q hQ)
      gcongr ?_ * _
      exact enorm_rpow_le_enorm_mul_rpow hp.le Q hJu

/-- A zonal polynomial of degree at most `L` with `G(1) = 1` and `0 ≤ G ≤ 1` is at least `1/2` on
the ball of radius `1/(36 L)` around its pole. -/
private theorem half_le_eval_zonal (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) {G : ℝ[X]}
    (hG : G.natDegree ≤ L) (hG1 : G.eval 1 = 1)
    (hG01 : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ G.eval x ∧ G.eval x ≤ 1) {u v : Sph d}
    (hv : dist u v ≤ 1 / (36 * L)) :
    (1 : ℝ) / 2 ≤ G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) := by
  obtain ⟨Z, hZ, hZu⟩ := exists_zonal_mem_polySpace u hG
  have hZ1 : ‖Z‖ ≤ 1 := by
    refine (Z.norm_le zero_le_one).2 fun w ↦ ?_
    have hw := hG01 (inner ℝ (w : 𝔼 d) (u : 𝔼 d))
      (real_inner_mem_Icc_of_norm_eq_one (norm_eq_of_mem_sphere w) (norm_eq_of_mem_sphere u))
    rw [hZu, Complex.norm_real, Real.norm_of_nonneg hw.1]
    exact hw.2
  have h1 := norm_sub_le_of_mem_polySpace hd hZ u v
  have h2 : 18 * (L : ℝ) * ‖Z‖ * dist u v ≤ 1 / 2 := by
    calc 18 * (L : ℝ) * ‖Z‖ * dist u v ≤ 18 * L * 1 * (1 / (36 * L)) := by gcongr
      _ = 1 / 2 := by field_simp; norm_num
  rw [hZu, hZu, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, hG1,
    ← Complex.ofReal_sub, Complex.norm_real, real_inner_comm] at h1
  have h3 := (le_abs_self _).trans (h1.trans h2)
  linarith

/-- The `p`-th root of the regularized measure varies slowly. -/
private theorem exists_rpow_regDensity_le (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D : ℝ≥0) :
    ∃ (m : ℕ) (A : ℝ≥0), ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ →
      ∀ L : ℕ, 1 ≤ L → ∀ u v : Sph d, regDensity μ L u ^ (1 / p) ≤
        A * ENNReal.ofReal ((1 + L * dist u v) ^ m) * regDensity μ L v ^ (1 / p) := by
  obtain ⟨m, A, hreg⟩ := exists_regDensity_le hd D
  set m₂ : ℕ := ⌈(m : ℝ) / p⌉₊
  have hm₂p : (m : ℝ) ≤ m₂ * p := by
    rw [← div_le_iff₀ hp]
    exact Nat.le_ceil _
  refine ⟨m₂, A ^ (1 / p), fun μ _ h L hL u v ↦ ?_⟩
  have h1 : 1 ≤ 1 + L * dist u v := le_add_of_nonneg_right (by positivity)
  have h0 : 0 ≤ 1 + L * dist u v := zero_le_one.trans h1
  have h2 := ENNReal.rpow_le_rpow (hreg μ h L hL u v) (one_div_nonneg.2 hp.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp.le),
    ← ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.2 hp.le)] at h2
  refine h2.trans ?_
  gcongr
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg h0 _) (one_div_nonneg.2 hp.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_natCast _ m, ← Real.rpow_mul h0, ← Real.rpow_natCast _ m₂]
  refine Real.rpow_le_rpow_of_exponent_le h1 ?_
  rw [mul_one_div, div_le_iff₀ hp]
  exact hm₂p

/-- Integrating a zonal polynomial against a bounded density gives an element of `Π_L`. -/
private theorem exists_mem_polySpace_integral {L : ℕ} {G : ℝ[X]} (hG : G.natDegree ≤ L)
    {g : Sph d → ℝ} (hg : Measurable g) {b : ℝ} (hb : ∀ v, ‖g v‖ ≤ b) :
    ∃ R ∈ polySpace d L, ∀ u : Sph d,
      R u = ((∫ v, g v * G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) ∂(surface d) : ℝ) : ℂ) := by
  set P : (k : ℕ) → (Fin k → Fin (d + 1)) → Sph d → ℝ :=
    fun k σ v ↦ ∏ j, (v : 𝔼 d) (σ j) with hP
  set c : (k : ℕ) → (Fin k → Fin (d + 1)) → ℝ :=
    fun k σ ↦ ∫ v, g v * (G.coeff k * P k σ v) ∂(surface d)
  have hint : ∀ k σ, Integrable (fun v ↦ g v * (G.coeff k * P k σ v)) (surface d) := by
    intro k σ
    have hPc : Continuous (P k σ) := by
      simp only [hP]
      fun_prop
    exact (hPc.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.bdd_mul (c := b) hg.aestronglyMeasurable
      (ae_of_all _ hb)
  set q : MvPolynomial (Fin (d + 1)) ℂ :=
    ∑ k ∈ Finset.range (L + 1), ∑ σ : Fin k → Fin (d + 1),
      MvPolynomial.C (c k σ : ℂ) * ∏ j, MvPolynomial.X (σ j) with hq
  refine ⟨evalSph d q, mem_polySpace.2 ⟨q, ?_, rfl⟩, fun u ↦ ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦
      MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp only [MvPolynomial.totalDegree_X, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hexp : ∀ v : Sph d, g v * G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) =
      ∑ k ∈ Finset.range (L + 1), ∑ σ : Fin k → Fin (d + 1),
        g v * (G.coeff k * P k σ v) * P k σ u := by
    intro v
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hG), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PiLp.inner_apply, Fintype.sum_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [hP, RCLike.inner_apply, conj_trivial, Finset.prod_mul_distrib]
    ring
  have hI : ∫ v, g v * G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) ∂(surface d) =
      ∑ k ∈ Finset.range (L + 1), ∑ σ : Fin k → Fin (d + 1), c k σ * P k σ u := by
    simp only [hexp]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun σ _ ↦ (hint k σ).mul_const _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun σ _ ↦ (hint k σ).mul_const _]
    exact Finset.sum_congr rfl fun σ _ ↦ integral_mul_const _ _
  rw [hI, evalSph_apply, hq]
  simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, hP,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]

/-- For a bounded density `γ` and a zonal kernel `G` of degree at most `L`, the function
`u ↦ S⁻¹ ∫ γ(v) G(⟨u, v⟩) dσ(v)` is a nonnegative element of `Π_L`. -/
private theorem exists_mem_polySpace_enorm_eq {L : ℕ} {G : ℝ[X]} (hG : G.natDegree ≤ L)
    (hG01 : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ G.eval x ∧ G.eval x ≤ 1) {γ : Sph d → ℝ≥0∞}
    (hγm : Measurable γ) {M : ℝ≥0∞} (hM : M ≠ ∞) (hγM : ∀ v, γ v ≤ M) {S : ℝ≥0∞} (hS0 : S ≠ 0)
    (hSt : S ≠ ∞) : ∃ R ∈ polySpace d L, ∀ u : Sph d, 0 ≤ (R u).re ∧ (R u).im = 0 ∧
      ‖R u‖ₑ = (∫⁻ v, γ v * ENNReal.ofReal (G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)))
        ∂(surface d)) / S := by
  set g : Sph d → ℝ := fun v ↦ (γ v).toReal
  have hgm : Measurable g := hγm.ennreal_toReal
  have hgb : ∀ v, ‖g v‖ ≤ M.toReal := fun v ↦ by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hM (hγM v)
  obtain ⟨R₀, hR₀, hR₀u⟩ := exists_mem_polySpace_integral hG hgm hgb
  have hSr : 0 < S.toReal := ENNReal.toReal_pos hS0 hSt
  refine ⟨((S.toReal⁻¹ : ℝ) : ℂ) • R₀, Submodule.smul_mem _ _ hR₀, fun u ↦ ?_⟩
  have hinner : ∀ v : Sph d, inner ℝ (u : 𝔼 d) (v : 𝔼 d) ∈ Icc (-1 : ℝ) 1 := fun v ↦
    real_inner_mem_Icc_of_norm_eq_one (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v)
  set I := ∫ v, g v * G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) ∂(surface d) with hI
  have hfnn : ∀ v, 0 ≤ g v * G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) := fun v ↦
    mul_nonneg ENNReal.toReal_nonneg (hG01 _ (hinner v)).1
  have hfi : Integrable (fun v ↦ g v * G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d))) (surface d) := by
    refine Integrable.of_bound (hgm.mul (by fun_prop)).aestronglyMeasurable M.toReal
      (ae_of_all _ fun v ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hG01 _ (hinner v)).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hG01 _ (hinner v)).2).trans (hgb v)
  have hIJ : ENNReal.ofReal I =
      ∫⁻ v, γ v * ENNReal.ofReal (G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d))) ∂(surface d) := by
    rw [hI, ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hfnn)]
    refine lintegral_congr fun v ↦ ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hM (hγM v))]
  have hRu : (((S.toReal⁻¹ : ℝ) : ℂ) • R₀) u = ((S.toReal⁻¹ * I : ℝ) : ℂ) := by
    rw [smul_apply, hR₀u, smul_eq_mul, Complex.ofReal_mul]
  have hr0 : 0 ≤ S.toReal⁻¹ * I := mul_nonneg (inv_nonneg.2 hSr.le) (integral_nonneg hfnn)
  refine ⟨by rw [hRu, Complex.ofReal_re]; exact hr0, by rw [hRu, Complex.ofReal_im], ?_⟩
  rw [hRu, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr0,
    ENNReal.ofReal_mul (inv_nonneg.2 hSr.le), ENNReal.ofReal_inv_of_pos hSr,
    ENNReal.ofReal_toReal hSt, hIJ, mul_comm, ← div_eq_mul_inv]

/-- The lower bound in Dai's Lemma 4.6: a slowly varying function `γ` is controlled by its average
against the zonal kernel `G`, which is at least `1/2` on the ball of radius `1/(36 L)`. -/
private theorem mul_le_mul_lintegral_zonal (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) {G : ℝ[X]}
    (hG : G.natDegree ≤ L) (hG1 : G.eval 1 = 1)
    (hG01 : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ G.eval x ∧ G.eval x ≤ 1) {γ : Sph d → ℝ≥0∞} {m : ℕ}
    {A B : ℝ≥0} (hslow : ∀ u v, γ u ≤ A * ENNReal.ofReal ((1 + L * dist u v) ^ m) * γ v)
    {u : Sph d} {S : ℝ≥0∞} (hball : S ≤ B * surface d (ball u (1 / (36 * L)))) :
    γ u * S ≤ (2 * A * 2 ^ m * B : ℝ≥0) *
      ∫⁻ v, γ v * ENNReal.ofReal (G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d))) ∂(surface d) := by
  set J := ∫⁻ v, γ v * ENNReal.ofReal (G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d))) ∂(surface d)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set a : ℝ := 1 / (36 * L) with ha
  have hGhalf : ∀ v ∈ ball u a, (1 : ℝ) / 2 ≤ G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) := by
    intro v hv
    refine half_le_eval_zonal hd hL hG hG1 hG01 ?_
    rw [dist_comm]
    exact (mem_ball.1 hv).le
  set c : ℝ≥0∞ := γ u / (A * 2 ^ m) * 2⁻¹ with hc
  have hpt : ∀ v ∈ ball u a,
      c ≤ γ v * ENNReal.ofReal (G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d))) := by
    intro v hv
    rw [hc]
    gcongr
    · refine ENNReal.div_le_of_le_mul' ((hslow u v).trans ?_)
      gcongr
      have h2e : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal (2 ^ m) := by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      rw [h2e]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
      have hva : dist u v ≤ a := by
        rw [dist_comm]
        exact (mem_ball.1 hv).le
      have h1 : (L : ℝ) * a = 1 / 36 := by rw [ha]; field_simp
      have h2 := mul_le_mul_of_nonneg_left hva hL0.le
      linarith
    · have h1 := ENNReal.ofReal_le_ofReal (hGhalf v hv)
      rwa [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at h1
  have hcJ : c * surface d (ball u a) ≤ J := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' measurableSet_ball hpt).trans (setLIntegral_le_lintegral _ _)
  have hA2 : γ u ≤ (2 * A * 2 ^ m) * c := by
    rcases eq_or_ne A 0 with h0 | h0
    · have h1 := hslow u u
      rw [h0, ENNReal.coe_zero, zero_mul, zero_mul] at h1
      exact h1.trans zero_le
    have hq0 : (A : ℝ≥0∞) * 2 ^ m ≠ 0 :=
      mul_ne_zero (ENNReal.coe_ne_zero.2 h0) (pow_ne_zero _ two_ne_zero)
    have hqt : (A : ℝ≥0∞) * 2 ^ m ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    refine le_of_eq ?_
    calc γ u = (A * 2 ^ m) * (γ u / (A * 2 ^ m)) * (2 * 2⁻¹) := by
          rw [ENNReal.mul_div_cancel hq0 hqt,
            ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
      _ = _ := by rw [hc]; ring
  calc γ u * S ≤ ((2 * A * 2 ^ m) * c) * (B * surface d (ball u a)) := by gcongr
    _ = (2 * A * 2 ^ m * B : ℝ≥0) * (c * surface d (ball u a)) := by
        push_cast
        ring
    _ ≤ (2 * A * 2 ^ m * B : ℝ≥0) * J := by gcongr

/-- The upper bound in Dai's Lemma 4.6: the average of a slowly varying function `γ` against the
zonal kernel `G` is controlled by `γ(u)`, since `G` decays faster than `γ` varies. -/
private theorem lintegral_zonal_le_mul {L : ℕ} {G : ℝ[X]} {γ : Sph d → ℝ≥0∞} {m n : ℕ} {A : ℝ≥0}
    (hslow : ∀ u v, γ u ≤ A * ENNReal.ofReal ((1 + L * dist u v) ^ m) * γ v) {C : ℝ} (hC : 0 ≤ C)
    {u : Sph d} (hu : γ u ≠ ∞)
    (hdec : ∀ v : Sph d, G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) * (1 + L * dist u v) ^ (m + n) ≤ C)
    {I : ℝ≥0∞}
    (hker : ∫⁻ v, ENNReal.ofReal (((1 + dist v u / (1 / L)) ^ n)⁻¹) ∂(surface d) ≤ I) :
    ∫⁻ v, γ v * ENNReal.ofReal (G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d))) ∂(surface d) ≤
      A * C.toNNReal * γ u * I := by
  have hpt : ∀ v, γ v * ENNReal.ofReal (G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d))) ≤
      (A * C.toNNReal * γ u) * ENNReal.ofReal (((1 + dist v u / (1 / L)) ^ n)⁻¹) := by
    intro v
    rw [dist_div_one_div, dist_comm v u]
    set x := 1 + L * dist u v with hx
    have hx0 : 0 < x := by positivity
    have h1 : G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) ≤ C * (x ^ (m + n))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hx0 _)]
      exact hdec v
    have h2 := hslow v u
    rw [dist_comm v u, ← hx] at h2
    have h3 : ENNReal.ofReal (x ^ m) * ENNReal.ofReal (C * (x ^ (m + n))⁻¹) =
        C.toNNReal * ENNReal.ofReal ((x ^ n)⁻¹) := by
      change _ = ENNReal.ofReal C * _
      rw [← ENNReal.ofReal_mul (pow_nonneg hx0.le _), ← ENNReal.ofReal_mul hC]
      congr 1
      rw [pow_add]
      field_simp
    calc γ v * ENNReal.ofReal (G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)))
        ≤ (A * ENNReal.ofReal (x ^ m) * γ u) * ENNReal.ofReal (C * (x ^ (m + n))⁻¹) := by
          gcongr
      _ = A * γ u * (ENNReal.ofReal (x ^ m) * ENNReal.ofReal (C * (x ^ (m + n))⁻¹)) := by
          ring
      _ = _ := by rw [h3]; ring
  have hfin : (A : ℝ≥0∞) * C.toNNReal * γ u ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hu
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ hfin]
  exact mul_le_mul_right hker _

/-- **Lemma 4.6 of Dai**: the regularized measure is comparable to the `p`-th power of a nonnegative
polynomial of degree at most `L`. -/
theorem exists_polynomial_equiv_regDensity (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → ∀ L : ℕ, 1 ≤ L →
      ∃ R ∈ polySpace d L, ∀ u, 0 ≤ (R u).re ∧ (R u).im = 0 ∧
        regDensity μ L u ≤ C * ‖R u‖ₑ ^ p ∧ ‖R u‖ₑ ^ p ≤ C * regDensity μ L u := by
  obtain ⟨Ds, hDs⟩ := exists_mDoubling_surface hd
  obtain ⟨K, hK⟩ := exists_surface_ball_comparable hd
  obtain ⟨m₂, A', hreg⟩ := exists_rpow_regDensity_le hd hp D
  obtain ⟨m₀, A₀, hker⟩ := exists_lintegral_kernel_le (d := d) Ds
  obtain ⟨CJ, hCJ, hpeak⟩ := exists_zonal_peak hd (m₂ + m₀)
  set C₁ : ℝ≥0 := 2 * A' * 2 ^ m₂ * (K * Ds ^ 6)
  set C₂ : ℝ≥0 := A' * CJ.toNNReal * A₀ * K with hC₂
  refine ⟨max (C₁ ^ p) (C₂ ^ p), fun μ _ h L hL ↦ ?_⟩
  obtain ⟨hs, hs2⟩ := one_div_natCast_pos_le hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨z₀⟩ : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  set S := surface d (ball z₀ (1 / L))
  have hS0 : S ≠ 0 := (hK z₀ z₀ _ hs hs2).1
  have hSt : S ≠ ∞ := measure_ne_top _ _
  obtain ⟨G, hGdeg, hG1, hG01, hGdec⟩ := hpeak L
  set γ : Sph d → ℝ≥0∞ := fun v ↦ regDensity μ L v ^ (1 / p) with hγ
  have hγm : Measurable γ :=
    ((measurable_measure_ball _).div (measurable_measure_ball _)).pow_const _
  have hslow : ∀ u v, γ u ≤ A' * ENNReal.ofReal ((1 + L * dist u v) ^ m₂) * γ v :=
    hreg μ h L hL
  set M : ℝ≥0∞ := (μ univ / (S / K)) ^ (1 / p)
  have hMt : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.div_ne_top (measure_ne_top _ _) (ENNReal.div_ne_zero.2 ⟨hS0, ENNReal.coe_ne_top⟩))
  have hγM : ∀ v, γ v ≤ M := fun v ↦ by
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    exact ENNReal.div_le_div (measure_mono (subset_univ _))
      (ENNReal.div_le_of_le_mul' (hK z₀ v _ hs hs2).2)
  obtain ⟨R, hR, hR'⟩ := exists_mem_polySpace_enorm_eq hGdeg hG01 hγm hMt hγM hS0 hSt
  refine ⟨R, hR, fun u ↦ ?_⟩
  obtain ⟨hre, him, hRe⟩ := hR' u
  set J := ∫⁻ v, γ v * ENNReal.ofReal (G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d))) ∂(surface d)
  have hγp : ∀ v, γ v ^ p = regDensity μ L v := fun v ↦ by
    rw [hγ]
    simp only [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hlow : γ u ≤ C₁ * (J / S) := by
    have hball : S ≤ (K * Ds ^ 6 : ℝ≥0) * surface d (ball u (1 / (36 * L))) := by
      rw [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]
      refine (hK z₀ u _ hs hs2).2.trans ?_
      gcongr
      refine hDs.measure_ball_le u 6 ?_
      rw [mul_one_div, div_le_div_iff₀ hL0 (by positivity)]
      nlinarith
    rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hS0) (Or.inl hSt)]
    exact mul_le_mul_lintegral_zonal hd hL hGdeg hG1 hG01 hslow hball
  have hup : J / S ≤ C₂ * γ u := by
    refine ENNReal.div_le_of_le_mul ?_
    refine (lintegral_zonal_le_mul hslow (zero_le_one.trans hCJ)
      (ne_top_of_le_ne_top hMt (hγM u)) (hGdec u) ((hker (surface d) hDs m₀ le_rfl u _ hs).trans
        (mul_le_mul_right (hK u z₀ _ hs hs2).2 _))).trans_eq ?_
    rw [hC₂]
    push_cast
    ring
  refine ⟨hre, him, ?_, ?_⟩
  · rw [hRe, ← hγp]
    refine (ENNReal.rpow_le_rpow hlow hp.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    gcongr
    rw [← ENNReal.coe_rpow_of_nonneg _ hp.le]
    exact ENNReal.coe_le_coe.2 (le_max_left _ _)
  · rw [hRe, ← hγp]
    refine (ENNReal.rpow_le_rpow hup hp.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    gcongr
    rw [← ENNReal.coe_rpow_of_nonneg _ hp.le]
    exact ENNReal.coe_le_coe.2 (le_max_right _ _)

/-- Leibniz' rule at a peak: if `J ∈ Π_L` with `‖J‖ ≤ 1` and `J(u) = 1`, then
`|D_{ij} q (u)| ≤ 27 L ‖q J‖`. -/
private theorem norm_evalSph_angDeriv_le_of_peak {L : ℕ} {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hq : q.totalDegree ≤ L) (i j : Fin (d + 1)) {J : C(Sph d, ℂ)} (hJmem : J ∈ polySpace d L)
    {u : Sph d} (hJu : J u = 1) (hJ1 : ‖J‖ ≤ 1) :
    ‖evalSph d (angDeriv i j q) u‖ ≤ 27 * L * ‖evalSph d q * J‖ := by
  set Q := evalSph d q with hQdef
  obtain ⟨r, hr, hrJ⟩ := mem_polySpace.1 hJmem
  have hleib : angDeriv i j (q * r) = angDeriv i j q * r + q * angDeriv i j r := by
    simp only [angDeriv, MvPolynomial.pderiv_mul]
    ring
  have e : evalSph d (angDeriv i j q) u =
      evalSph d (angDeriv i j (q * r)) u - Q u * evalSph d (angDeriv i j r) u := by
    rw [hleib, map_add, map_mul, map_mul, hrJ, add_apply,
      mul_apply, mul_apply, hJu, mul_one, add_sub_cancel_right]
  have hqr : (q * r).totalDegree ≤ L + L :=
    (MvPolynomial.totalDegree_mul q r).trans (add_le_add hq hr)
  have h1 := (evalSph d (angDeriv i j (q * r))).norm_coe_le_norm u
  have h2 := norm_evalSph_angDeriv_le i j hqr
  rw [map_mul, hrJ, ← hQdef] at h2
  push_cast at h2
  have h3 := (evalSph d (angDeriv i j r)).norm_coe_le_norm u
  have h4 := norm_evalSph_angDeriv_le i j hr
  rw [hrJ] at h4
  have h5 : ‖Q u‖ ≤ ‖Q * J‖ := by
    have := (Q * J).norm_coe_le_norm u
    rwa [mul_apply, hJu, mul_one] at this
  have h6 : ‖evalSph d (angDeriv i j r) u‖ ≤ 9 * L :=
    (h3.trans h4).trans (mul_le_of_le_one_right (by positivity) hJ1)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h7 := mul_le_mul h5 h6 (norm_nonneg _) (norm_nonneg _)
  linarith [h1.trans h2]

/-- **Bernstein's inequality in `L^p(σ)`** for the angular derivatives. -/
theorem exists_lintegral_angDeriv_le (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) : ∃ C : ℝ≥0, ∀ L : ℕ,
    1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ, q.totalDegree ≤ L → ∀ i j : Fin (d + 1),
      ∫⁻ u, ‖evalSph d (angDeriv i j q) u‖ₑ ^ p ∂(surface d) ≤
        C * (L : ℝ≥0∞) ^ p * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d) := by
  obtain ⟨Ds, hDs⟩ := exists_mDoubling_surface hd
  obtain ⟨K, hK⟩ := exists_surface_ball_comparable hd
  obtain ⟨m, Ab, hb⟩ := exists_lintegral_kernel_div_measure_ball_le (X := Sph d) Ds
  obtain ⟨A, hA⟩ := exists_peak_mul_le hd hp Ds m
  set B : ℝ≥0 := Real.toNNReal ((27 : ℝ) ^ p)
  refine ⟨B * A * Ab, fun L hL q hq i j ↦ ?_⟩
  obtain ⟨hs, hs2⟩ := one_div_natCast_pos_le hL
  have hσ0 : ∀ u : Sph d, surface d (ball u (1 / L)) ≠ 0 := fun u ↦ (hK u u _ hs hs2).1
  have hσt : ∀ u : Sph d, surface d (ball u (1 / L)) ≠ ∞ := fun u ↦ measure_ne_top _ _
  set k : Sph d → Sph d → ℝ≥0∞ := fun u v ↦ ENNReal.ofReal (((1 + L * dist u v) ^ m)⁻¹) with hk
  have hkm : Measurable (Function.uncurry k) := by
    simp only [hk, Function.uncurry_def]
    fun_prop
  set Q := evalSph d q with hQdef
  have hQ : Q ∈ polySpace d L := mem_polySpace.2 ⟨q, hq, rfl⟩
  have hQm : Measurable fun v ↦ ‖Q v‖ₑ ^ p := by fun_prop
  have hwm : Measurable fun u : Sph d ↦ surface d (ball u (1 / L)) := measurable_measure_ball _
  set c : ℝ≥0∞ := B * (L : ℝ≥0∞) ^ p with hc
  have hF : ∀ u, ‖evalSph d (angDeriv i j q) u‖ₑ ^ p * surface d (ball u (1 / L)) ≤
      (c * A) * ∫⁻ v, ‖Q v‖ₑ ^ p * k u v ∂(surface d) := by
    intro u
    obtain ⟨J, hJmem, hJu, hJ1, hJ⟩ := hA (surface d) hDs L hL u
    have hpt := norm_evalSph_angDeriv_le_of_peak hq i j hJmem hJu hJ1
    rw [← hQdef] at hpt
    have hpe : ‖evalSph d (angDeriv i j q) u‖ₑ ^ p ≤ c * ‖Q * J‖ₑ ^ p := by
      have h1 : ‖evalSph d (angDeriv i j q) u‖ₑ ≤ 27 * (L : ℝ≥0∞) * ‖Q * J‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hpt).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      refine (ENNReal.rpow_le_rpow h1 hp.le).trans_eq ?_
      have hBe : (B : ℝ≥0∞) = (27 : ℝ≥0∞) ^ p := by
        rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos (by norm_num)]
        rfl
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le, hc, hBe]
    calc ‖evalSph d (angDeriv i j q) u‖ₑ ^ p * surface d (ball u (1 / L))
        ≤ c * ‖Q * J‖ₑ ^ p * surface d (ball u (1 / L)) := by gcongr
      _ = c * (‖Q * J‖ₑ ^ p * surface d (ball u (1 / L))) := mul_assoc _ _ _
      _ ≤ c * (A * ∫⁻ v, ‖Q v‖ₑ ^ p * k u v ∂(surface d)) := by
          exact mul_le_mul_right (hJ Q hQ) _
      _ = _ := (mul_assoc _ _ _).symm
  have hbr : ∀ v, ∫⁻ u, k u v / surface d (ball u (1 / L)) ∂(surface d) ≤ (Ab : ℝ≥0∞) := by
    intro v
    have := hb (surface d) hDs v (1 / L) hs
    simpa only [dist_div_one_div] using this
  have h4 := lintegral_div_le_of_kernel (μ := surface d) (ν := surface d)
    (F := fun u ↦ ‖evalSph d (angDeriv i j q) u‖ₑ ^ p * surface d (ball u (1 / L)))
    hwm hQm hkm hF hbr
  simp only [ENNReal.mul_div_cancel_right (hσ0 _) (hσt _)] at h4
  rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top] at h4
  refine h4.trans_eq ?_
  rw [hc]
  push_cast
  ring

end ENS
