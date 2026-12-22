/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Slicing
public import Mathlib.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# The uniform norm (M14): Theorem 3.1 and the remark after it

J. Marzo, J. Ortega-Cerdà, *Equivalent norms for polynomials on the sphere*, Theorem 3.1.
Relatively dense sequences are `L^∞`-Logvinenko–Sereda.

## Main results

* `ENS.log_norm_eval_le`: inequality (14), the two-constants theorem for a polynomial in the disc.
* `ENS.exists_large_of_isTrig`: the one-dimensional case, for trigonometric polynomials.
* `ENS.exists_iSup_le_of_denseBound`, `ENS.theorem3_1`: Theorem 3.1.
* `ENS.theorem3_1_converse_false`: the converse of Theorem 3.1 is false.

## Proof

Inequality (14) follows from the Poisson–Jensen formula. In dimension one it is applied at the point
`x = 1 - 1 / (16 L)` of the disc, where the polynomial is still large by Bernstein's inequality. In
higher dimensions one restricts the polynomial to a great circle through a maximum point along which
`E` has positive density.

## Implementation notes

* In `ENS.exists_large_of_isTrig` the constant is `exp (-1 / α)` instead of `2 ^ (-1 / α) / 2`,
  with `α` the lower bound for the harmonic measure.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Polynomial ComplexConjugate

namespace ENS

variable {d : ℕ}

/-- The denominator of the Poisson kernel at a real point of the unit disc is positive. -/
private theorem poisson_den_pos {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (θ : ℝ) :
    0 < 1 - 2 * x * Real.cos θ + x ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hx
  have h2 : 0 < (1 - x) ^ 2 := by
    have : 0 < 1 - x := by linarith
    positivity
  nlinarith

private theorem poissonKernel_circleMap (x θ : ℝ) :
    poissonKernel 0 x (circleMap 0 1 θ) =
      (1 - x ^ 2) / (1 - 2 * x * Real.cos θ + x ^ 2) := by
  have h : ‖Complex.exp (θ * Complex.I) - x‖ ^ 2 = 1 - 2 * x * Real.cos θ + x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    linear_combination Real.sin_sq_add_cos_sq θ
  rw [poissonKernel_def]
  simp only [sub_zero, circleMap_zero, Complex.ofReal_one, one_mul]
  rw [h, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_pow]

private theorem log_norm_canonicalFactor_nonneg {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    0 ≤ Real.log ‖Complex.canonicalFactor 1 a w‖ := by
  rcases eq_or_ne w a with rfl | h
  · simp [Complex.canonicalFactor]
  have hpos : 0 < ‖w - a‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  refine Real.log_nonneg ?_
  simp only [Complex.canonicalFactor, Complex.ofReal_one, one_pow, one_mul, norm_div]
  rw [one_le_div hpos]
  exact (TauCeti.norm_sub_lt_norm_one_sub_conj_mul_of_norm_lt_one hw ha).le

/-- Poisson–Jensen for a polynomial: the zeros only decrease `log |q|`. -/
private theorem log_norm_eval_le_circleAverage (q : ℂ[X]) {w : ℂ} (hw : ‖w‖ < 1)
    (hqw : q.eval w ≠ 0) :
    Real.log ‖q.eval w‖ ≤
      Real.circleAverage (poissonKernel 0 w • (fun z ↦ Real.log ‖q.eval z‖)) 0 1 := by
  have han : ∀ U : Set ℂ, AnalyticOnNhd ℂ (fun z ↦ q.eval z) U := fun U z _ ↦
    (q.differentiable.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)
  have hwa : AnalyticAt ℂ (fun z ↦ q.eval z) w := han univ w (mem_univ w)
  have h₁w : w ∈ ball (0 : ℂ) 1 := by simpa using hw
  have h₂w : meromorphicOrderAt (fun z ↦ q.eval z) w = 0 := by
    rw [hwa.meromorphicOrderAt_eq, hwa.analyticOrderAt_eq_zero.2 hqw]
    rfl
  have h := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt h₁w h₂w
    (han (closedBall 0 1)).meromorphicOn
  rw [hwa.meromorphicTrailingCoeffAt_of_ne_zero hqw] at h
  rw [h]
  refine sub_le_self _ (finsum_nonneg fun a ↦ ?_)
  by_cases ha : a ∈ ball (0 : ℂ) 1
  · rw [sub_zero, sub_zero]
    refine mul_nonneg ?_ (log_norm_canonicalFactor_nonneg (by simpa using ha) hw)
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg (han (ball 0 1)) a
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ ha]

/-- **Inequality (14)**: for a polynomial `q` with `|q| ≤ 1` on the unit circle and `|q| ≤ m` on
the set of the `e^{iθ}`, `θ ∈ T`, `log |q(x)|` is at most `log m` times the harmonic measure of
this set. -/
theorem log_norm_eval_le (q : ℂ[X]) (h1 : ∀ θ : ℝ, ‖q.eval (Complex.exp (θ * Complex.I))‖ ≤ 1)
    {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioo 0 Real.pi) {m : ℝ}
    (hq : ∀ θ ∈ T, ‖q.eval (Complex.exp (θ * Complex.I))‖ ≤ m) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hqx : q.eval (x : ℂ) ≠ 0) : Real.log ‖q.eval (x : ℂ)‖ ≤
      (2 * Real.pi)⁻¹ * (∫ θ in T, (1 - x ^ 2) / (1 - 2 * x * Real.cos θ + x ^ 2)) *
        Real.log m := by
  set P : ℝ → ℝ := fun θ ↦ (1 - x ^ 2) / (1 - 2 * x * Real.cos θ + x ^ 2)
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hP0 : ∀ θ, 0 ≤ P θ := fun θ ↦ div_nonneg hx2 (poisson_den_pos hx hx1 θ).le
  have hPc : Continuous P := continuous_const.div (by fun_prop)
    fun θ ↦ (poisson_den_pos hx hx1 θ).ne'
  have hxn : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hx]
  refine (log_norm_eval_le_circleAverage q hxn hqx).trans ?_
  have hπ := Real.pi_pos
  set F : ℝ → ℝ := fun θ ↦ P θ * Real.log ‖q.eval (circleMap 0 1 θ)‖ with hF
  have hFeq : (fun θ ↦ (poissonKernel 0 (x : ℂ) • fun z ↦ Real.log ‖q.eval z‖)
      (circleMap 0 1 θ)) = F := by
    funext θ
    rw [Pi.smul_apply', poissonKernel_circleMap, smul_eq_mul]
  rw [Real.circleAverage_def, hFeq, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hFint : IntervalIntegrable F volume 0 (2 * Real.pi) := by
    have : CircleIntegrable (fun z ↦ Real.log ‖q.eval z‖) 0 1 :=
      MeromorphicOn.circleIntegrable_log_norm
        (q.differentiable.differentiableOn.analyticOnNhd isOpen_univ |>.mono
          (subset_univ _)).meromorphicOn
    exact IntervalIntegrable.continuousOn_mul this hPc.continuousOn
  have hGint : IntegrableOn (fun θ ↦ P θ * Real.log m) (Ioc 0 (2 * Real.pi)) :=
    (hPc.mul continuous_const).integrableOn_Ioc
  have hsub : T ⊆ Ioc 0 (2 * Real.pi) := fun θ hθ ↦
    ⟨(hTs hθ).1, by linarith [(hTs hθ).2]⟩
  have hR : (∫ θ in T, P θ) * Real.log m =
      ∫ θ in Ioc 0 (2 * Real.pi), T.indicator (fun θ ↦ P θ * Real.log m) θ := by
    rw [setIntegral_indicator hT, inter_eq_right.2 hsub, integral_mul_const]
  rw [hR, intervalIntegral.integral_of_le (by positivity)]
  refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 hFint)
    (hGint.indicator hT) (ae_restrict_of_ae ?_)
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hqx
  have hbad : {θ : ℝ | q.eval (circleMap 0 1 θ) = 0}.Countable :=
    (Polynomial.finite_setOfPred_isRoot hq0).countable.preimage_circleMap 0 one_ne_zero
  filter_upwards [hbad.ae_notMem volume] with θ hθ
  have hθ0 : 0 < ‖q.eval (circleMap 0 1 θ)‖ := norm_pos_iff.2 hθ
  have he : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by simp [circleMap_zero]
  by_cases hθT : θ ∈ T
  · rw [indicator_of_mem hθT]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log hθ0 ?_) (hP0 θ)
    rw [he]
    exact hq θ hθT
  · rw [indicator_of_notMem hθT]
    refine mul_nonpos_of_nonneg_of_nonpos (hP0 θ) (Real.log_nonpos hθ0.le ?_)
    rw [he]
    exact h1 θ

/-- Normalisation of a trigonometric polynomial that has its maximum modulus at `0`: its modulus is
`‖f 0‖` times that of a polynomial `p` of degree at most `2 L` with `p 1 = 1` and `‖p‖ ≤ 1` on the
unit circle. -/
private lemma exists_normalized_polynomial {L : ℕ} {f : ℝ → ℂ} (hf : IsTrig L f)
    (hmax : ∀ t, ‖f t‖ ≤ ‖f 0‖) (h0 : f 0 ≠ 0) :
    ∃ p : ℂ[X], p.natDegree ≤ 2 * L ∧ p.eval 1 = 1 ∧ (∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ 1) ∧
      ∀ t : ℝ, ‖f t‖ = ‖f 0‖ * ‖p.eval (Complex.exp (t * Complex.I))‖ := by
  obtain ⟨q, hqdeg, hfq⟩ := hf
  have hnorm : ∀ t : ℝ, ‖f t‖ = ‖q.eval (Complex.exp (t * Complex.I))‖ := by
    intro t
    have : -((L : ℂ) * t * Complex.I) = ((-(L * t) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hfq t, norm_mul, this, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hq1 : q.eval 1 = f 0 := by
    rw [hfq 0]
    simp
  have hn0 : 0 < ‖f 0‖ := norm_pos_iff.2 h0
  set p : ℂ[X] := Polynomial.C (f 0)⁻¹ * q with hp
  have hpeval : ∀ z, ‖p.eval z‖ = ‖q.eval z‖ / ‖f 0‖ := by
    intro z
    rw [hp, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_inv, inv_mul_eq_div]
  refine ⟨p, (Polynomial.natDegree_C_mul_le _ _).trans hqdeg, ?_, fun z hz ↦ ?_, fun t ↦ ?_⟩
  · rw [hp, Polynomial.eval_mul, Polynomial.eval_C, hq1, inv_mul_cancel₀ h0]
  · have hz' : Complex.exp (z.arg * Complex.I) = z := by
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
    rw [hpeval, div_le_one hn0, ← hz', ← hnorm]
    exact hmax _
  · rw [hpeval, mul_div_cancel₀ _ hn0.ne', hnorm]

private lemma one_sub_one_div_mem_Ico {L : ℕ} (hL : 1 ≤ L) :
    1 - 1 / (16 * (L : ℝ)) ∈ Ico (0 : ℝ) 1 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : 1 / (16 * (L : ℝ)) ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 0 < 1 / (16 * (L : ℝ)) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- By Bernstein's inequality, a polynomial of degree at most `2 L` with `p 1 = 1` and `‖p‖ ≤ 1` on
the unit circle has modulus at least `1 / 2` at `1 - 1 / (16 L)`. -/
private lemma half_le_norm_eval {p : ℂ[X]} {L : ℕ} (hL : 1 ≤ L) (hpdeg : p.natDegree ≤ 2 * L)
    (hp1 : p.eval 1 = 1) (hpcirc : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ 1) :
    1 / 2 ≤ ‖p.eval ((1 - 1 / (16 * L) : ℝ) : ℂ)‖ := by
  set x : ℝ := 1 - 1 / (16 * L) with hx
  obtain ⟨hx0, hx1⟩ : x ∈ Ico (0 : ℝ) 1 := one_sub_one_div_mem_Ico hL
  have hmv := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z ↦ p.eval z) (f' := fun z ↦ p.derivative.eval z) (C := 8 * L * 1)
    (x := 1) (y := (x : ℂ)) (fun z _ ↦ (p.hasDerivAt z).hasDerivWithinAt)
    (fun z hz ↦ norm_eval_derivative_le hpdeg hpcirc (by simpa using hz))
    (by simp) (by simpa [abs_of_nonneg hx0] using hx1.le)
  have h2 : ‖(x : ℂ) - 1‖ = 1 / (16 * L) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith), hx]
    ring
  have h3 : 8 * (L : ℝ) * 1 * (1 / (16 * L)) = 1 / 2 := by
    field_simp
    ring
  rw [hp1, h2, h3] at hmv
  have h4 := norm_sub_norm_le (1 : ℂ) (p.eval (x : ℂ))
  rw [norm_one, norm_sub_rev] at h4
  linarith

/-- The harmonic measure at `1 - 1 / (16 L)` of a subset of `(0, r / L)` of length at least `η / L`
is bounded below independently of `L`. -/
private lemma le_integral_poisson {r η : ℝ} (hη : 0 < η) {L : ℕ} (hL : 1 ≤ L) {T : Set ℝ}
    (hTsub : T ⊆ Ioo 0 (min (r / L) Real.pi)) (hT : MeasurableSet T)
    (hvol : ENNReal.ofReal (η / L) ≤ volume T) {x : ℝ} (hx : x = 1 - 1 / (16 * L)) :
    η / (16 * (1 / 256 + r ^ 2)) ≤
      ∫ θ in T, (1 - x ^ 2) / (1 - 2 * x * Real.cos θ + x ^ 2) := by
  obtain ⟨hx0, hx1⟩ : x ∈ Ico (0 : ℝ) 1 := hx ▸ one_sub_one_div_mem_Ico hL
  set P : ℝ → ℝ := fun θ ↦ (1 - x ^ 2) / (1 - 2 * x * Real.cos θ + x ^ 2)
  have hPc : Continuous P := continuous_const.div (by fun_prop)
    fun θ ↦ (poisson_den_pos hx0 hx1 θ).ne'
  have hTπ : T ⊆ Ioo 0 Real.pi := hTsub.trans (Ioo_subset_Ioo_right (min_le_right _ _))
  set k : ℝ := L / (16 * (1 / 256 + r ^ 2)) with hk
  have hk0 : 0 ≤ k := by positivity
  have hkP : ∀ θ ∈ T, k ≤ P θ := by
    intro θ hθ
    have hθ0 : 0 < θ := (hTsub hθ).1
    have hθr : θ ≤ r / L := ((hTsub hθ).2.trans_le (min_le_left _ _)).le
    have hden : 1 - 2 * x * Real.cos θ + x ^ 2 ≤ (1 / 256 + r ^ 2) / L ^ 2 := by
      have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
      have hc1 := Real.cos_le_one θ
      have h1 : θ ^ 2 ≤ (r / L) ^ 2 := pow_le_pow_left₀ hθ0.le hθr 2
      have h2 : (1 - x) ^ 2 + (r / L) ^ 2 = (1 / 256 + r ^ 2) / L ^ 2 := by
        rw [hx]
        field_simp
        ring
      nlinarith [mul_nonneg (sub_nonneg.2 hx1.le) (sub_nonneg.2 hc1)]
    have hnum : 1 / (16 * (L : ℝ)) ≤ 1 - x ^ 2 := by nlinarith
    have h3 : k = (1 / (16 * L)) / ((1 / 256 + r ^ 2) / L ^ 2) := by
      rw [hk]
      field_simp
    rw [h3]
    exact div_le_div₀ (by nlinarith) hnum (poisson_den_pos hx0 hx1 θ) hden
  have hTfin : volume T ≠ ∞ := measure_ne_top_of_subset hTπ (by simp)
  have hvol' : η / L ≤ volume.real T := (ENNReal.ofReal_le_iff_le_toReal hTfin).1 hvol
  have hPint : IntegrableOn P T :=
    (hPc.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set (hTπ.trans Ioo_subset_Icc_self)
  have h1 : ∫ _ in T, k ≤ ∫ θ in T, P θ :=
    setIntegral_mono_on (integrableOn_const hTfin) hPint hT hkP
  rw [setIntegral_const, smul_eq_mul] at h1
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hvol' hk0).trans h1)
  rw [hk]
  field_simp

/-- **The one-dimensional case**: a trigonometric polynomial of degree at most `L` that has its
maximum modulus at `0` is not small on all of a subset of `(0, r/L)` of positive density. -/
theorem exists_large_of_isTrig {r η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧
    ∀ L : ℕ, 1 ≤ L → ∀ f : ℝ → ℂ, IsTrig L f → (∀ t, ‖f t‖ ≤ ‖f 0‖) →
      ∀ T ⊆ Ioo 0 (min (r / L) Real.pi), MeasurableSet T → ENNReal.ofReal (η / L) ≤ volume T →
        ∃ t ∈ T, c * ‖f 0‖ ≤ ‖f t‖ := by
  set α : ℝ := (2 * Real.pi)⁻¹ * (η / (16 * (1 / 256 + r ^ 2)))
  have hα0 : 0 < α := by
    have := Real.pi_pos
    positivity
  refine ⟨Real.exp (-1 / α), Real.exp_pos _, fun L hL f hf hmax T hTsub hT hvol ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hTne : T.Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) fun h0 ↦ ?_
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hvol
    exact absurd hvol (not_le.2 (div_pos hη hL0))
  rcases eq_or_ne (f 0) 0 with h0 | h0
  · obtain ⟨t, ht⟩ := hTne
    exact ⟨t, ht, by simp [h0]⟩
  by_contra! hsmall
  have hn0 : 0 < ‖f 0‖ := norm_pos_iff.2 h0
  obtain ⟨p, hpdeg, hp1, hpcirc, hnorm⟩ := exists_normalized_polynomial hf hmax h0
  have hhalf := half_le_norm_eval hL hpdeg hp1 hpcirc
  set x : ℝ := 1 - 1 / (16 * L) with hx
  obtain ⟨hx0, hx1⟩ : x ∈ Ico (0 : ℝ) 1 := one_sub_one_div_mem_Ico hL
  have hpx : p.eval (x : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hhalf
    norm_num at hhalf
  have hTπ : T ⊆ Ioo 0 Real.pi := hTsub.trans (Ioo_subset_Ioo_right (min_le_right _ _))
  have hlog := log_norm_eval_le p (fun θ ↦ hpcirc _ (Complex.norm_exp_ofReal_mul_I θ)) hT hTπ
    (m := Real.exp (-1 / α)) (fun θ hθ ↦ by
      refine le_of_mul_le_mul_left ?_ hn0
      rw [← hnorm, mul_comm]
      exact (hsmall θ hθ).le) hx0 hx1 hpx
  rw [Real.log_exp] at hlog
  have hαI : α ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in T, (1 - x ^ 2) / (1 - 2 * x * Real.cos θ + x ^ 2) := by
    have := Real.pi_pos
    exact mul_le_mul_of_nonneg_left (le_integral_poisson hη hL hTsub hT hvol hx) (by positivity)
  have hfin := mul_le_mul_of_nonpos_right hαI
    (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hα0.le)
  rw [mul_div_cancel₀ _ hα0.ne'] at hfin
  have hlow := Real.log_le_log (by norm_num) hhalf
  rw [one_div, Real.log_inv] at hlow
  have := Real.log_two_lt_d9
  linarith

/-- A set that is relatively dense at degree `0` has positive surface measure. -/
private lemma surface_ne_zero_of_denseBound_zero {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ)
    {E : Set (Sph d)} (h : DenseBound (surface d) r ρ 0 E) (z : Sph d) : surface d E ≠ 0 := by
  intro h0
  have h1 := h z
  rw [scaledCap_zero z hr, inter_univ, h0, nonpos_iff_eq_zero, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact hρ.ne' (by exact_mod_cast h1)
  · exact surface_ne_zero d (Measure.measure_univ_eq_zero.1 h1)

/-- **Theorem 3.1**, quantitative. -/
theorem exists_iSup_le_of_denseBound (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0, ∀ (L : ℕ) (E : Set (Sph d)), MeasurableSet E → DenseBound (surface d) r ρ L E →
      ∀ Q ∈ polySpace d L, ⨆ u, ‖Q u‖ₑ ≤ C * ⨆ u ∈ E, ‖Q u‖ₑ := by
  obtain ⟨c₀, hc₀, hdir⟩ := exists_direction hd
  have hmin : 0 < min r Real.pi := lt_min hr Real.pi_pos
  have : (0 : ℝ) < ρ := by exact_mod_cast hρ
  obtain ⟨c, hc, hlarge⟩ := exists_large_of_isTrig (r := r) (η := c₀ * ρ * min r Real.pi)
    (by positivity)
  refine ⟨max 1 c⁻¹.toNNReal, fun L E hE hdense Q hQ ↦ iSup_le fun u ↦ ?_⟩
  have hC1 : (1 : ℝ≥0∞) ≤ (max 1 c⁻¹.toNNReal : ℝ≥0) := by exact_mod_cast le_max_left _ _
  obtain ⟨z, hz⟩ := exists_norm_eq Q
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain ⟨a, ha⟩ := exists_eq_const_of_mem_polySpace_zero hQ
    have hEne : E.Nonempty :=
      nonempty_of_measure_ne_zero (surface_ne_zero_of_denseBound_zero hr hρ hdense z)
    obtain ⟨v, hv⟩ := hEne
    calc ‖Q u‖ₑ = 1 * ‖Q v‖ₑ := by rw [one_mul, ha u, ha v]
      _ ≤ _ := mul_le_mul' hC1 (le_iSup₂ (f := fun w (_ : w ∈ E) ↦ ‖Q w‖ₑ) v hv)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set δ := min (r / L) Real.pi with hδ
  have hδ0 : 0 < δ := lt_min (div_pos hr hL0) Real.pi_pos
  have hdens : (ρ : ℝ≥0∞) * surface d (cap z δ) ≤ surface d (E ∩ cap z δ) := by
    have h := hdense z
    rw [scaledCap_eq_cap z r hL] at h
    rcases le_or_gt (r / L) Real.pi with hle | hgt
    · rwa [hδ, min_eq_left hle]
    have hfull : cap z (r / L) = univ :=
      eq_univ_of_forall fun v ↦ (geoDist_le_pi z v).trans_lt hgt
    have hnull : surface d (cap z Real.pi)ᶜ = 0 := by
      let z' : Sph d := ⟨-(z : EuclideanSpace ℝ (Fin (d + 1))), by simp⟩
      refine measure_mono_null (fun v hv ↦ ?_) (surface_singleton hd z')
      have hzv : geoDist z v = Real.pi := le_antisymm (geoDist_le_pi z v) (not_lt.1 hv)
      obtain ⟨b, -, hb⟩ := exists_isONPair hd z v
      rw [hzv, Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul] at hb
      exact Subtype.ext hb
    have hae : cap z Real.pi =ᵐ[surface d] (univ : Set (Sph d)) := ae_eq_univ.2 hnull
    rw [hfull, inter_univ] at h
    rw [hδ, min_eq_right hgt.le, measure_congr hae,
      measure_congr (ae_eq_set_inter Filter.EventuallyEqSet.rfl hae), inter_univ]
    exact h
  obtain ⟨b, hb, hvol⟩ := hdir z δ hδ0 (min_le_right _ _) E ρ hE hdens
  set T : Set ℝ := {t ∈ Ioo 0 δ | rot hb t z ∈ E}
  have hrot : Continuous fun t ↦ rot hb t z := by
    refine Continuous.subtype_mk ?_ _
    unfold rotVec
    fun_prop
  have hT : MeasurableSet T := measurableSet_Ioo.inter (hrot.measurable hE)
  have hηT : ENNReal.ofReal (c₀ * ρ * min r Real.pi / L) ≤ volume T := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hvol
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
    · exact div_le_div_of_nonneg_right (min_le_left _ _) hL0.le
    · exact (div_le_self hmin.le hL1).trans (min_le_right _ _)
  obtain ⟨q, hq, rfl⟩ := mem_polySpace.1 hQ
  have hmax : ∀ t, ‖evalSph d q (rot hb t z)‖ ≤ ‖evalSph d q (rot hb 0 z)‖ := by
    intro t
    rw [rot_zero, hz]
    exact (evalSph d q).norm_coe_le_norm _
  obtain ⟨t, ht, htle⟩ := hlarge L hL _ (isTrig_evalSph_rot hb hq z) hmax T
    (fun t ht ↦ ht.1) hT hηT
  rw [rot_zero, hz] at htle
  have hreal : ‖evalSph d q u‖ ≤ c⁻¹ * ‖evalSph d q (rot hb t z)‖ := by
    refine ((evalSph d q).norm_coe_le_norm u).trans ?_
    rwa [le_inv_mul_iff₀ hc]
  calc ‖evalSph d q u‖ₑ ≤ (c⁻¹.toNNReal : ℝ≥0∞) * ‖evalSph d q (rot hb t z)‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        change _ ≤ ENNReal.ofReal c⁻¹ * _
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
        exact ENNReal.ofReal_le_ofReal hreal
    _ ≤ _ := mul_le_mul' (by exact_mod_cast le_max_right _ _)
        (le_iSup₂ (f := fun w (_ : w ∈ E) ↦ ‖evalSph d q w‖ₑ) (rot hb t z) ht.2)

/-- **Theorem 3.1.** Relatively dense sequences are `L^∞`-Logvinenko–Sereda. -/
theorem theorem3_1 (hd : 1 ≤ d) {E : ℕ → Set (Sph d)} (hE : ∀ L, MeasurableSet (E L))
    (hdense : IsRelDense (surface d) E) :
    ∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L, ⨆ u, ‖Q u‖ₑ ≤ C * ⨆ u ∈ E L, ‖Q u‖ₑ := by
  obtain ⟨r, hr, ρ, hρ, h⟩ := hdense
  obtain ⟨C, hC⟩ := exists_iSup_le_of_denseBound hd hr hρ
  exact ⟨C, fun L ↦ hC L (E L) (hE L) (h L)⟩

/-- **Remark after Theorem 3.1**: the converse is false, there are finite sets with the comparison
property. -/
theorem theorem3_1_converse_false (hd : 1 ≤ d) : ∃ E : ℕ → Set (Sph d), (∀ L, (E L).Finite) ∧
    (∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L, ⨆ u, ‖Q u‖ₑ ≤ C * ⨆ u ∈ E L, ‖Q u‖ₑ) ∧
      ¬ IsRelDense (surface d) E := by
  have hnet : ∀ L : ℕ, ∃ t : Set (Sph d), t.Finite ∧
      univ ⊆ ⋃ y ∈ t, ball y (1 / (36 * (L + 1))) := fun L ↦
    Metric.totallyBounded_iff.1 isCompact_univ.totallyBounded _ (by positivity)
  choose E hfin hcov using hnet
  refine ⟨E, hfin, ⟨2, fun L Q hQ ↦ iSup_le fun u ↦ ?_⟩, ?_⟩
  · obtain ⟨z, hz⟩ := exists_norm_eq Q
    obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 (hcov L (mem_univ z))
    have h1 := norm_sub_le_of_mem_polySpace hd hQ z v
    have h2 : 18 * (L : ℝ) * ‖Q‖ * dist z v ≤ ‖Q‖ / 2 := by
      refine (mul_le_mul_of_nonneg_left (mem_ball.1 hzv).le (by positivity)).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg Q]
    have h3 := norm_sub_norm_le (Q z) (Q v)
    have h4 : ‖Q u‖ ≤ 2 * ‖Q v‖ := by
      have := Q.norm_coe_le_norm u
      linarith
    have h5 : ‖Q u‖ₑ ≤ 2 * ‖Q v‖ₑ := by
      refine (ofReal_norm (Q u)).symm.le.trans ((ENNReal.ofReal_le_ofReal h4).trans_eq ?_)
      rw [ENNReal.ofReal_mul zero_le_two, ofReal_norm, ENNReal.ofReal_ofNat]
    calc ‖Q u‖ₑ ≤ 2 * ‖Q v‖ₑ := h5
      _ ≤ _ := mul_le_mul' le_rfl (le_iSup₂ (f := fun w (_ : w ∈ E L) ↦ ‖Q w‖ₑ) v hv)
  · rintro ⟨r, hr, ρ, hρ, h⟩
    obtain ⟨z, -⟩ := exists_norm_eq (0 : C(Sph d, ℂ))
    have hE0 : surface d (E 0) = 0 := by
      rw [← biUnion_of_singleton (E 0), measure_biUnion_null_iff (hfin 0).countable]
      exact fun v _ ↦ surface_singleton hd v
    exact surface_ne_zero_of_denseBound_zero hr hρ (h 0) z hE0

end ENS
