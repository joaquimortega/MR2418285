/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Geodesic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Zero sets of harmonic functions on spheres and planes (M10)

The sphere through `0` of centre `-N/κ` and radius `1/κ`, or the plane `N^⊥` if `κ = 0`, is the set
`2 ⟨y, N⟩ + κ |y|² = 0`. A doubling measure on it does not charge the zeros of a function that is
harmonic near it and does not vanish at `0`. The paper treats the zero set as a submanifold, which
it need not be; the proof here uses that zeros of analytic functions are porous points.

## Implementation notes

* SIMPLIFICATION: in the chart of the quadric, the inverse only needs `κ ‖y‖ ≠ 2` (so that its
  denominator does not vanish), not `κ ‖y‖ < 2`; Cauchy-Schwarz is not used.
* SIMPLIFICATION: the porosity of the point antipodal to `0` is obtained without trigonometry:
  `y ↦ a - y` preserves the quadric, where `a` is the antipode, so one takes `y = a - G(s e)`
  with `G` the chart and `e` a unit vector orthogonal to `N`.
* Both uses of the Besicovitch density theorem are one private lemma on porous sets; it iterates the
  doubling hypothesis in the form `m (ball y r) ≤ A m (ball y (3 r / 4))`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology ContDiff

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- The sphere of curvature `κ` through the origin with normal vector `N` there (a hyperplane if
`κ = 0`). -/
def quadric (N : 𝔼 d) (κ : ℝ) : Set (𝔼 d) := {y | 2 * inner ℝ y N + κ * ‖y‖ ^ 2 = 0}

/-- **Zeros of analytic functions are porous points.** If `g` is analytic on a connected set
`Ω` of a normed space and `g ≠ 0` somewhere, then near a point `x` of `Ω`, at every
small scale `s`, there is a ball of radius `c s` at distance at most `s` from `x` where `g` has no
zeros. -/
theorem exists_ball_ne_zero_of_analyticOnNhd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℂ} {Ω : Set F} (hc : IsPreconnected Ω)
    (hg : AnalyticOnNhd ℝ g Ω) {w₀ x : F} (hw₀ : w₀ ∈ Ω) (hne : g w₀ ≠ 0) (hx : x ∈ Ω) :
    ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∃ y, dist y x ≤ s ∧
      ∀ z ∈ ball y (c * s), g z ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := hg x hx
  have hex : ∃ k, ∃ e : F, p k (fun _ ↦ e) ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [hp.eventually_hasSum_sub] with z hz
      simp only [h] at hz
      exact hz.unique hasSum_zero
    exact hne (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h0 hw₀)
  set k := Nat.find hex
  obtain ⟨e₀, he₀⟩ := Nat.find_spec hex
  set P : F → ℂ := fun v ↦ p k (fun _ ↦ v) with hP
  have hPs : ∀ (t : ℝ) (v : F), P (t • v) = t ^ k • P v := by
    intro t v
    have := (p k).map_smul_univ (fun _ ↦ t) (fun _ ↦ v)
    simpa [hP] using this
  have hPc : Continuous P := (p k).cont.comp (continuous_pi fun _ ↦ continuous_id)
  set t : ℝ := (2 * (‖e₀‖ + 1))⁻¹ with ht
  have ht0 : 0 < t := by positivity
  set e : F := t • e₀ with he
  have hPe : P e ≠ 0 := by
    rw [he, hPs]
    exact smul_ne_zero (pow_ne_zero _ ht0.ne') he₀
  have hen : ‖e‖ ≤ 1 / 2 := by
    rw [he, norm_smul, Real.norm_of_nonneg ht0.le, ht, inv_mul_le_iff₀ (by positivity)]
    linarith
  set a : ℝ := ‖P e‖ / 2 with ha
  have ha0 : 0 < a := by
    have := norm_pos_iff.2 hPe
    positivity
  have hev : ∀ᶠ v in 𝓝 e, a < ‖P v‖ :=
    hPc.norm.continuousAt.eventually_const_lt (by
      have := norm_pos_iff.2 hPe
      rw [ha]; linarith)
  obtain ⟨c₁, hc₁, hc₁'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set c : ℝ := min c₁ (1 / 2)
  have hc0 : 0 < c := lt_min hc₁ (by norm_num)
  obtain ⟨B, hB, hB'⟩ := (hp.isBigO_sub_partialSum_pow (k + 1)).exists_pos
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 hB'.bound
  have hpart : ∀ v, p.partialSum (k + 1) v = P v := by
    intro v
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    intro i hi
    have := Nat.find_min hex (Finset.mem_range.1 hi)
    push Not at this
    exact this v
  refine ⟨c, min (a / B) δ, hc0, lt_min (div_pos ha0 hB) hδ, fun s hs hs' ↦ ?_⟩
  refine ⟨x + s • e, ?_, fun z hz hz0 ↦ ?_⟩
  · rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith
  set v : F := s⁻¹ • (z - x) with hv
  have hzv : z = x + s • v := by
    rw [hv, smul_inv_smul₀ hs.ne', add_sub_cancel]
  have hve : dist v e < c := by
    rw [mem_ball, hzv, dist_add_left, dist_smul₀, Real.norm_of_nonneg hs.le, mul_comm c] at hz
    exact lt_of_mul_lt_mul_left hz hs.le
  have hv1 : ‖v‖ ≤ 1 := by
    have h1 := norm_le_norm_add_norm_sub' v e
    rw [← dist_eq_norm] at h1
    have h2 : c ≤ 1 / 2 := min_le_right _ _
    linarith
  have hsv : ‖s • v‖ ≤ s := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_right hs.le hv1
  have hmem : s • v ∈ ball (0 : F) δ := by
    rw [mem_ball_zero_iff]
    exact hsv.trans_lt (hs'.trans_le (min_le_right _ _))
  have h3 := hδ' _ hmem
  rw [← hzv, hz0, hpart, zero_sub, norm_neg, hPs, norm_smul, norm_pow, norm_pow, norm_norm,
    Real.norm_of_nonneg hs.le] at h3
  have h4 : a < ‖P v‖ := hc₁' v (mem_ball.2 (hve.trans_le (min_le_left _ _)))
  have h5 : s ^ k * a < s ^ k * (B * s) := by
    calc s ^ k * a < s ^ k * ‖P v‖ := by gcongr
      _ ≤ B * ‖s • v‖ ^ (k + 1) := h3
      _ ≤ B * s ^ (k + 1) := by gcongr
      _ = s ^ k * (B * s) := by ring
  have h6 : a < B * s := lt_of_mul_lt_mul_left h5 (by positivity)
  have h7 : s < a / B := hs'.trans_le (min_le_left _ _)
  rw [lt_div_iff₀ hB] at h7
  linarith


/-- The chart of the quadric over `N^⊥`. -/
private def chart (N : 𝔼 d) (κ : ℝ) (w : 𝔼 d) : 𝔼 d :=
  (1 + κ ^ 2 * ‖w‖ ^ 2 / 4)⁻¹ • (w - (κ * ‖w‖ ^ 2 / 2) • N)

/-- The inverse of `chart`. -/
private def unchart (N : 𝔼 d) (κ : ℝ) (y : 𝔼 d) : 𝔼 d :=
  (1 - κ ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ • (y + (κ * ‖y‖ ^ 2 / 2) • N)

private lemma chart_den_pos (κ : ℝ) (w : 𝔼 d) : 0 < 1 + κ ^ 2 * ‖w‖ ^ 2 / 4 := by positivity

private lemma norm_sq_chart {N : 𝔼 d} (hN : ‖N‖ = 1) (κ : ℝ) {w : 𝔼 d} (hw : inner ℝ w N = 0) :
    ‖chart N κ w‖ ^ 2 = ‖w‖ ^ 2 / (1 + κ ^ 2 * ‖w‖ ^ 2 / 4) := by
  have := chart_den_pos κ w
  have h : ‖w - (κ * ‖w‖ ^ 2 / 2) • N‖ ^ 2 = ‖w‖ ^ 2 * (1 + κ ^ 2 * ‖w‖ ^ 2 / 4) := by
    rw [norm_sub_sq_real, inner_smul_right, hw, norm_smul, mul_pow, hN, Real.norm_eq_abs, sq_abs]
    ring
  rw [chart, norm_smul, mul_pow, h, Real.norm_eq_abs, sq_abs]
  field_simp

private lemma chart_mem_quadric {N : 𝔼 d} (hN : ‖N‖ = 1) (κ : ℝ) {w : 𝔼 d}
    (hw : inner ℝ w N = 0) : chart N κ w ∈ quadric N κ := by
  have := chart_den_pos κ w
  change 2 * inner ℝ (chart N κ w) N + κ * ‖chart N κ w‖ ^ 2 = 0
  rw [norm_sq_chart hN κ hw, chart, real_inner_smul_left, inner_sub_left, hw,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hN]
  field_simp
  ring

private lemma unchart_chart {N : 𝔼 d} (hN : ‖N‖ = 1) (κ : ℝ) {w : 𝔼 d} (hw : inner ℝ w N = 0) :
    unchart N κ (chart N κ w) = w := by
  have := chart_den_pos κ w
  have h1 : 1 - κ ^ 2 * (‖w‖ ^ 2 / (1 + κ ^ 2 * ‖w‖ ^ 2 / 4)) / 4 =
      (1 + κ ^ 2 * ‖w‖ ^ 2 / 4)⁻¹ := by
    field_simp
    ring
  have h2 : κ * (‖w‖ ^ 2 / (1 + κ ^ 2 * ‖w‖ ^ 2 / 4)) / 2 =
      (1 + κ ^ 2 * ‖w‖ ^ 2 / 4)⁻¹ * (κ * ‖w‖ ^ 2 / 2) := by
    field_simp
  rw [unchart, norm_sq_chart hN κ hw, h1, h2, inv_inv, chart, mul_smul, ← smul_add,
    sub_add_cancel, smul_inv_smul₀ this.ne']

private lemma inner_unchart {N : 𝔼 d} (hN : ‖N‖ = 1) {κ : ℝ} {y : 𝔼 d} (hy : y ∈ quadric N κ) :
    inner ℝ (unchart N κ y) N = 0 := by
  have h : inner ℝ y N + κ * ‖y‖ ^ 2 / 2 = 0 := by
    have : 2 * inner ℝ y N + κ * ‖y‖ ^ 2 = 0 := hy
    linarith
  rw [unchart, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hN, one_pow, mul_one, h, mul_zero]

private lemma chart_unchart {N : 𝔼 d} (hN : ‖N‖ = 1) {κ : ℝ} {y : 𝔼 d} (hy : y ∈ quadric N κ)
    (hE : 1 - κ ^ 2 * ‖y‖ ^ 2 / 4 ≠ 0) : chart N κ (unchart N κ y) = y := by
  have h : inner ℝ y N = -(κ * ‖y‖ ^ 2 / 2) := by
    have : 2 * inner ℝ y N + κ * ‖y‖ ^ 2 = 0 := hy
    linarith
  have hn : ‖unchart N κ y‖ ^ 2 = ‖y‖ ^ 2 / (1 - κ ^ 2 * ‖y‖ ^ 2 / 4) := by
    have h' : ‖y + (κ * ‖y‖ ^ 2 / 2) • N‖ ^ 2 = ‖y‖ ^ 2 * (1 - κ ^ 2 * ‖y‖ ^ 2 / 4) := by
      rw [norm_add_sq_real, inner_smul_right, h, norm_smul, mul_pow, hN, Real.norm_eq_abs, sq_abs]
      ring
    rw [unchart, norm_smul, mul_pow, h', Real.norm_eq_abs, sq_abs]
    field_simp
  have h1 : 1 + κ ^ 2 * (‖y‖ ^ 2 / (1 - κ ^ 2 * ‖y‖ ^ 2 / 4)) / 4 =
      (1 - κ ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ := by
    generalize ‖y‖ ^ 2 = q at hE ⊢
    refine eq_inv_of_mul_eq_one_left ?_
    have h4 : (1 - κ ^ 2 * q / 4) * (q / (1 - κ ^ 2 * q / 4)) = q := mul_div_cancel₀ _ hE
    linear_combination (κ ^ 2 / 4) * h4
  have h2 : κ * (‖y‖ ^ 2 / (1 - κ ^ 2 * ‖y‖ ^ 2 / 4)) / 2 =
      (1 - κ ^ 2 * ‖y‖ ^ 2 / 4)⁻¹ * (κ * ‖y‖ ^ 2 / 2) := by
    generalize ‖y‖ ^ 2 = q
    ring
  rw [chart, hn, h1, h2, inv_inv, unchart, mul_smul, ← smul_sub, add_sub_cancel_right,
    smul_inv_smul₀ hE]

private lemma contDiff_chart (N : 𝔼 d) (κ : ℝ) : ContDiff ℝ ω (chart N κ) := by
  have h : ContDiff ℝ ω fun w : 𝔼 d ↦ ‖w‖ ^ 2 := contDiff_norm_sq ℝ
  refine ContDiff.smul (ContDiff.inv ?_ fun w ↦ (chart_den_pos κ w).ne') ?_
  · exact contDiff_const.add ((contDiff_const.mul h).div_const _)
  · exact contDiff_id.sub (((contDiff_const.mul h).div_const _).smul contDiff_const)

private lemma contDiffAt_unchart (N : 𝔼 d) (κ : ℝ) {y : 𝔼 d}
    (hE : 1 - κ ^ 2 * ‖y‖ ^ 2 / 4 ≠ 0) : ContDiffAt ℝ 1 (unchart N κ) y := by
  have h : ContDiff ℝ 1 fun w : 𝔼 d ↦ ‖w‖ ^ 2 := contDiff_norm_sq ℝ
  have hden : ContDiff ℝ 1 fun w : 𝔼 d ↦ 1 - κ ^ 2 * ‖w‖ ^ 2 / 4 :=
    contDiff_const.sub ((contDiff_const.mul h).div_const _)
  have hnum : ContDiff ℝ 1 fun w : 𝔼 d ↦ w + (κ * ‖w‖ ^ 2 / 2) • N :=
    contDiff_id.add (((contDiff_const.mul h).div_const _).smul contDiff_const)
  exact (hden.contDiffAt.inv hE).smul hnum.contDiffAt

/-- The same on the quadric, except at the point antipodal to `0`. -/
theorem exists_ball_quadric_ne_zero {N : 𝔼 d} (hN : ‖N‖ = 1) {κ R : ℝ} (hκ : 0 ≤ κ) {f : (𝔼 d) → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball 0 R)) (h0 : f 0 ≠ 0) {x : 𝔼 d}
    (hx : x ∈ quadric N κ) (hxR : ‖x‖ < R) (hxκ : κ * ‖x‖ ≠ 2) :
    ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∃ y ∈ quadric N κ, dist y x ≤ s ∧
      ∀ z ∈ ball y (c * s) ∩ quadric N κ, f z ≠ 0 := by
  have hR : 0 < R := (norm_nonneg x).trans_lt hxR
  have hEx : 1 - κ ^ 2 * ‖x‖ ^ 2 / 4 ≠ 0 := by
    intro h
    have h1 : (κ * ‖x‖ - 2) * (κ * ‖x‖ + 2) = 0 := by linear_combination (-4 : ℝ) * h
    have h2 : 0 ≤ κ * ‖x‖ := mul_nonneg hκ (norm_nonneg x)
    rcases mul_eq_zero.1 h1 with h3 | h3
    · exact hxκ (by linarith)
    · linarith
  set W : Submodule ℝ (𝔼 d) := (ℝ ∙ N)ᗮ with hW
  have hmemW : ∀ w : 𝔼 d, w ∈ W ↔ inner ℝ w N = 0 := fun w ↦ by
    rw [hW, Submodule.mem_orthogonal_singleton_iff_inner_left]
  set Ω : Set W := {w | ‖chart N κ (w : 𝔼 d)‖ < R}
  set g : W → ℂ := fun w ↦ f (chart N κ (w : 𝔼 d)) with hg
  have hchart0 : chart N κ (0 : 𝔼 d) = 0 := by simp [chart]
  have hΩiff : ∀ w : W, w ∈ Ω ↔
      ‖(w : 𝔼 d)‖ ^ 2 < R ^ 2 * (1 + κ ^ 2 * ‖(w : 𝔼 d)‖ ^ 2 / 4) := by
    intro w
    change ‖chart N κ (w : 𝔼 d)‖ < R ↔ _
    rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero,
      norm_sq_chart hN κ ((hmemW _).1 w.property), div_lt_iff₀ (chart_den_pos _ _)]
  have h0Ω : (0 : W) ∈ Ω := by
    change ‖chart N κ (0 : 𝔼 d)‖ < R
    rwa [hchart0, norm_zero]
  have hstar : StarConvex ℝ (0 : W) Ω := by
    refine starConvex_zero_iff.2 fun w hw t ht0 ht1 ↦ ?_
    rw [hΩiff] at hw ⊢
    rw [Submodule.coe_smul, norm_smul, Real.norm_of_nonneg ht0, mul_pow]
    set q := ‖(w : 𝔼 d)‖ ^ 2
    have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
    have hR2 : 0 < R ^ 2 := by positivity
    rcases ht0.eq_or_lt with rfl | htpos
    · simpa using hR2
    have h1 : 0 < t ^ 2 * (R ^ 2 * (1 + κ ^ 2 * q / 4) - q) :=
      mul_pos (by positivity) (sub_pos.2 hw)
    have h2 : 0 ≤ (1 - t ^ 2) * R ^ 2 := mul_nonneg (by linarith) hR2.le
    linear_combination h1 + h2
  have hΩc : IsPreconnected Ω := (hstar.isPathConnected h0Ω).isConnected.isPreconnected
  have hga : AnalyticOnNhd ℝ g Ω := by
    intro w hw
    have h1 : AnalyticAt ℝ f (chart N κ (w : 𝔼 d)) :=
      hf.analyticOnNhd _ (mem_ball_zero_iff.2 hw)
    have h2 : AnalyticAt ℝ (chart N κ) (w : 𝔼 d) := (contDiff_chart N κ).contDiffAt.analyticAt
    have h3 : AnalyticAt ℝ (fun w : W ↦ chart N κ (w : 𝔼 d)) w :=
      h2.comp (W.subtypeL.analyticAt w)
    exact AnalyticAt.comp (g := f) (f := fun w : W ↦ chart N κ (w : 𝔼 d)) h1 h3
  set wx : 𝔼 d := unchart N κ x
  have hwxW : wx ∈ W := (hmemW _).2 (inner_unchart hN hx)
  have hchartwx : chart N κ wx = x := chart_unchart hN hx hEx
  have hwxΩ : (⟨wx, hwxW⟩ : W) ∈ Ω := by
    change ‖chart N κ wx‖ < R
    rwa [hchartwx]
  have hg0 : g 0 ≠ 0 := by
    change f (chart N κ (0 : 𝔼 d)) ≠ 0
    rwa [hchart0]
  obtain ⟨c', s₀', hc', hs₀', H⟩ :=
    exists_ball_ne_zero_of_analyticOnNhd hΩc hga h0Ω hg0 hwxΩ
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ :=
    ((contDiff_chart N κ).contDiffAt.of_le (by simp) :
      ContDiffAt ℝ 1 (chart N κ) wx).exists_lipschitzOnWith
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := (contDiffAt_unchart N κ hEx).exists_lipschitzOnWith
  have hEev : ∀ᶠ y in 𝓝 x, 1 - κ ^ 2 * ‖y‖ ^ 2 / 4 ≠ 0 :=
    (by fun_prop : Continuous fun y : 𝔼 d ↦ 1 - κ ^ 2 * ‖y‖ ^ 2 / 4).continuousAt.eventually_ne hEx
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.Eventually.and ht₂ hEev)
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := Metric.mem_nhds_iff.1 ht₁
  set K : ℝ := max (max (K₁ : ℝ) K₂) 1
  have hK0 : 0 < K := one_pos.trans_le (le_max_right _ _)
  have hK1 : (K₁ : ℝ) ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : (K₂ : ℝ) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  set c : ℝ := c' / K ^ 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, min (min (s₀' * K) (ρ₁ * K)) (ρ / (1 + c)), hc0,
    lt_min (lt_min (by positivity) (by positivity)) (by positivity), fun s hs hss ↦ ?_⟩
  have hss1 : s / K < s₀' := by
    rw [div_lt_iff₀ hK0]
    exact hss.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hss2 : s / K < ρ₁ := by
    rw [div_lt_iff₀ hK0]
    exact hss.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hss3 : s * (1 + c) < ρ := by
    rw [← lt_div_iff₀ (by positivity)]
    exact hss.trans_le (min_le_right _ _)
  obtain ⟨w', hw', Hw'⟩ := H (s / K) (by positivity) hss1
  have hw'N : inner ℝ (w' : 𝔼 d) N = 0 := (hmemW _).1 w'.property
  have hw'd : dist (w' : 𝔼 d) wx ≤ s / K := hw'
  set y : 𝔼 d := chart N κ (w' : 𝔼 d) with hy
  have hyx : dist y x ≤ s := by
    have h1 := hL₁.dist_le_mul _ (hρ₁' (mem_ball.2 (hw'd.trans_lt hss2))) _
      (mem_of_mem_nhds ht₁)
    rw [hchartwx] at h1
    calc dist y x ≤ K₁ * dist (w' : 𝔼 d) wx := h1
      _ ≤ K * (s / K) := by gcongr
      _ = s := mul_div_cancel₀ _ hK0.ne'
  refine ⟨y, chart_mem_quadric hN κ hw'N, hyx, fun z hz ↦ ?_⟩
  have hzy : dist z y < c * s := hz.1
  have hcs : 0 ≤ c * s := by positivity
  have hyρ : y ∈ ball x ρ := mem_ball.2 (hyx.trans_lt (by linarith))
  have hzρ : z ∈ ball x ρ := by
    have := dist_triangle z y x
    exact mem_ball.2 (by linarith)
  have hEz := (hρ' z hzρ).2
  have hzW : unchart N κ z ∈ W := (hmemW _).2 (inner_unchart hN hz.2)
  have hdist : dist (unchart N κ z) w' < c' * (s / K) := by
    have h1 := hL₂.dist_le_mul _ (hρ' z hzρ).1 _ (hρ' y hyρ).1
    rw [hy, unchart_chart hN κ hw'N, ← hy] at h1
    calc dist (unchart N κ z) w' ≤ K₂ * dist z y := h1
      _ ≤ K * dist z y := by gcongr
      _ < K * (c * s) := by gcongr
      _ = c' * (s / K) := by rw [hc]; field_simp
  have := Hw' ⟨_, hzW⟩ hdist
  rwa [hg, show (fun w : W ↦ f (chart N κ (w : 𝔼 d))) ⟨_, hzW⟩ =
    f (chart N κ (unchart N κ z)) from rfl, chart_unchart hN hz.2 hEz] at this


/-- A porous subset of the quadric in the closed unit ball is null for a measure that is doubling
there. -/
private lemma measure_eq_zero_of_porous {N : 𝔼 d} {κ : ℝ} (m : Measure (𝔼 d)) [IsFiniteMeasure m]
    {A : ℝ≥0} {s₁ : ℝ} (hs₁ : 0 < s₁)
    (hdoub : ∀ y ∈ quadric N κ, ‖y‖ ≤ 5 / 4 → ∀ s, 0 < s → s ≤ s₁ →
      m (ball y (2 * s)) ≤ A * m (closedBall y s))
    {S : Set (𝔼 d)} (hSm : MeasurableSet S) (hS1 : ∀ x ∈ S, ‖x‖ ≤ 1)
    (hpor : ∀ x ∈ S, ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ →
      ∃ y ∈ quadric N κ, dist y x ≤ s ∧ Disjoint (ball y (c * s)) S) :
    m S = 0 := by
  by_contra hS
  have : (ae (m.restrict S)).NeBot := ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
  obtain ⟨x, hx, hxS⟩ :=
    ((Besicovitch.ae_tendsto_measure_inter_div m S).and (ae_restrict_mem hSm)).exists
  obtain ⟨c, s₀, hc, hs₀, H⟩ := hpor x hxS
  set c₁ : ℝ := min c 1
  have : 0 < c₁ := lt_min hc one_pos
  set M : ℝ≥0 := max A 1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < c₁ / 4 by positivity)
    (show (3 / 4 : ℝ) < 1 by norm_num)
  have hstep : ∀ y ∈ quadric N κ, ‖y‖ ≤ 5 / 4 → ∀ r, 0 < r → r ≤ 2 * s₁ →
      m (ball y r) ≤ M * m (ball y (3 / 4 * r)) := by
    intro y hy hy' r hr hr'
    have h := hdoub y hy hy' (r / 2) (by positivity) (by linarith)
    rw [mul_div_cancel₀ r two_ne_zero] at h
    exact h.trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left _ _))
      (measure_mono (closedBall_subset_ball (by linarith))))
  have hiter : ∀ y ∈ quadric N κ, ‖y‖ ≤ 5 / 4 → ∀ r, 0 < r → r ≤ 2 * s₁ → ∀ k : ℕ,
      m (ball y r) ≤ (M : ℝ≥0∞) ^ k * m (ball y ((3 / 4) ^ k * r)) := by
    intro y hy hy' r hr hr' k
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : (3 / 4 : ℝ) ^ k * r ≤ r :=
        mul_le_of_le_one_left hr.le (pow_le_one₀ (by norm_num) (by norm_num))
      refine ih.trans ?_
      rw [pow_succ (M : ℝ≥0∞), mul_assoc, pow_succ' (3 / 4 : ℝ), mul_assoc (3 / 4 : ℝ)]
      gcongr
      exact hstep y hy hy' _ (by positivity) (hle.trans hr')
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast le_max_right A 1)
  have hlim : Filter.Tendsto (fun r ↦ (m (S ∩ closedBall x r) / m (closedBall x r)).toReal)
      (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hx
  have hev := hlim.eventually_const_lt
    (show 1 - ((M : ℝ) ^ n)⁻¹ < 1 by
      have : 0 < ((M : ℝ) ^ n)⁻¹ := by positivity
      linarith)
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (min (min s₀ s₁) (1 / 2)) :=
    Ioo_mem_nhdsGT (lt_min (lt_min hs₀ hs₁) (by norm_num))
  obtain ⟨s, hratio, hs, hs'⟩ := (hev.and hsmall).exists
  have hss₀ : s < s₀ := hs'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hss₁ : s < s₁ := hs'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hs2 : s < 1 / 2 := hs'.trans_le (min_le_right _ _)
  obtain ⟨y, hy, hyx, hdisj⟩ := H (s / 2) (by positivity) (by linarith)
  have hy' : ‖y‖ ≤ 5 / 4 := by
    have h := norm_le_norm_add_norm_sub' y x
    rw [← dist_eq_norm] at h
    have := hS1 x hxS
    linarith
  set B : Set (𝔼 d) := ball y (c₁ * (s / 2)) with hB
  have hcs : c₁ * (s / 2) ≤ s / 2 := mul_le_of_le_one_left (by positivity) (min_le_right _ _)
  have hBsub : B ⊆ closedBall x s := by
    intro z hz
    have h1 : dist z y < c₁ * (s / 2) := hz
    have := dist_triangle z y x
    exact mem_closedBall.2 (by linarith)
  have hBS : Disjoint (S ∩ closedBall x s) B := by
    refine (hdisj.mono_left (ball_subset_ball ?_)).symm.mono_left inter_subset_left
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have hsum : m.real (S ∩ closedBall x s) + m.real B ≤ m.real (closedBall x s) := by
    rw [← measureReal_union hBS measurableSet_ball]
    exact measureReal_mono (union_subset inter_subset_right hBsub)
  have hdbl : m (closedBall x s) ≤ (M : ℝ≥0∞) ^ n * m B := by
    have h1 : closedBall x s ⊆ ball y (2 * s) := by
      intro z hz
      have h2 : dist z x ≤ s := hz
      have := dist_triangle_right z y x
      exact mem_ball.2 (by linarith)
    refine (measure_mono h1).trans
      ((hiter y hy hy' (2 * s) (by positivity) (by linarith) n).trans ?_)
    gcongr
    refine ball_subset_ball ?_
    have := mul_le_mul_of_nonneg_right hn.le (show 0 ≤ 2 * s by positivity)
    linarith
  have hdblr : m.real (closedBall x s) ≤ (M : ℝ) ^ n * m.real B := by
    have := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (measure_ne_top m B)) hdbl
    simpa [measureReal_def] using this
  rw [ENNReal.toReal_div, ← measureReal_def, ← measureReal_def] at hratio
  set a := m.real (closedBall x s)
  set b := m.real (S ∩ closedBall x s)
  have hinv : ((M : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have ha : 0 < a := by
    refine measureReal_nonneg.lt_of_ne fun h ↦ ?_
    rw [show a = 0 from h.symm, div_zero] at hratio
    linarith
  rw [lt_div_iff₀ ha] at hratio
  have h3 : ((M : ℝ) ^ n)⁻¹ * a ≤ m.real B := by
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hdblr
  linarith

/-- **The zero set is null.** Let `m` be a finite measure carried by the quadric and doubling for
small balls centred at points of the quadric in the ball of radius `5/4`. If `f` is harmonic on a
neighbourhood of the closed unit ball and `f(0) ≠ 0`, then `m` does not charge the zeros of `f` in
the closed unit ball. -/
theorem measure_zeroSet_eq_zero (hd : 1 ≤ d) {N : 𝔼 d} (hN : ‖N‖ = 1) {κ R : ℝ} (hκ : 0 ≤ κ)
    (hR : 1 < R) {f : (𝔼 d) → ℂ} (hf : InnerProductSpace.HarmonicOnNhd f (ball 0 R)) (h0 : f 0 ≠ 0)
    (m : Measure (𝔼 d)) [IsFiniteMeasure m] (hm : m (quadric N κ)ᶜ = 0) {A : ℝ≥0} {s₁ : ℝ}
    (hs₁ : 0 < s₁) (hdoub : ∀ y ∈ quadric N κ, ‖y‖ ≤ 5 / 4 → ∀ s, 0 < s → s ≤ s₁ →
      m (ball y (2 * s)) ≤ A * m (closedBall y s)) :
    m {y ∈ closedBall 0 1 | f y = 0} = 0 := by
  have hquad : IsClosed (quadric N κ) := isClosed_eq (by fun_prop) continuous_const
  have hzero : IsClosed {y ∈ closedBall (0 : 𝔼 d) 1 | f y = 0} :=
    ((hf.analyticOnNhd.continuousOn).mono (closedBall_subset_ball hR)).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_singleton
  set F : Set (𝔼 d) := {y ∈ closedBall 0 1 | f y = 0} ∩ quadric N κ
  have hFm : MeasurableSet F := (hzero.inter hquad).measurableSet
  have hanti : MeasurableSet {y : 𝔼 d | κ * ‖y‖ = 2} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hF1 : ∀ x ∈ F, ‖x‖ ≤ 1 := fun x hx ↦ mem_closedBall_zero_iff.1 hx.1.1
  have h1 : m (F \ {y | κ * ‖y‖ = 2}) = 0 := by
    refine measure_eq_zero_of_porous m hs₁ hdoub (MeasurableSet.diff hFm hanti)
      (fun x hx ↦ hF1 x hx.1) fun x hx ↦ ?_
    obtain ⟨c, s₀, hc, hs₀, H⟩ := exists_ball_quadric_ne_zero hN hκ hf h0 hx.1.2
      ((hF1 x hx.1).trans_lt hR) hx.2
    refine ⟨c, s₀, hc, hs₀, fun s hs hs' ↦ ?_⟩
    obtain ⟨y, hy, hyx, hz⟩ := H s hs hs'
    exact ⟨y, hy, hyx, disjoint_left.2 fun z hzb hzF ↦ hz z ⟨hzb, hzF.1.2⟩ hzF.1.1.2⟩
  have h2 : m (F ∩ {y | κ * ‖y‖ = 2}) = 0 := by
    refine measure_eq_zero_of_porous m hs₁ hdoub (MeasurableSet.inter hFm hanti)
      (fun x hx ↦ hF1 x hx.1) fun x hx ↦ ?_
    have hκ0 : 0 < κ := hκ.lt_of_ne fun h ↦ by
      have h2 : κ * ‖x‖ = 2 := hx.2
      rw [← h, zero_mul] at h2
      norm_num at h2
    -- the only point of the quadric with `κ‖y‖ = 2` is the antipode of `0`
    have hant : ∀ z ∈ quadric N κ, κ * ‖z‖ = 2 → z = -(2 / κ) • N := by
      intro z hz hz2
      have hzn : ‖z‖ = 2 / κ := by
        rw [eq_div_iff hκ0.ne', mul_comm, hz2]
      have hzi : inner ℝ z N = -(κ * ‖z‖ ^ 2 / 2) := by
        have : 2 * inner ℝ z N + κ * ‖z‖ ^ 2 = 0 := hz
        linarith
      have h : ‖z + (2 / κ) • N‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, inner_smul_right, hzi, norm_smul, mul_pow, hN, Real.norm_eq_abs,
          sq_abs, hzn]
        field_simp
        ring
      rw [sq_eq_zero_iff, norm_eq_zero, add_eq_zero_iff_eq_neg] at h
      rw [h, neg_smul]
    have hxa := hant x hx.1.2 hx.2
    obtain ⟨e, heN, he⟩ : ∃ e : 𝔼 d, inner ℝ e N = 0 ∧ ‖e‖ = 1 := by
      have hN0 : N ≠ 0 := by
        rw [← norm_ne_zero_iff, hN]
        exact one_ne_zero
      have hrank := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ N)
      rw [finrank_span_singleton hN0, finrank_euclideanSpace_fin] at hrank
      obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.1
        (show 0 < Module.finrank ℝ (ℝ ∙ N)ᗮ by omega)
      have hw0 : (w : 𝔼 d) ≠ 0 := by simpa using hw
      refine ⟨‖(w : 𝔼 d)‖⁻¹ • (w : 𝔼 d), ?_, norm_smul_inv_norm hw0⟩
      rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.property,
        mul_zero]
    refine ⟨1 / 2, 2 / κ, by norm_num, by positivity, fun s hs hs' ↦ ?_⟩
    have hseN : inner ℝ (s • e) N = 0 := by rw [real_inner_smul_left, heN, mul_zero]
    set w : 𝔼 d := chart N κ (s • e) with hw
    have hwq : w ∈ quadric N κ := chart_mem_quadric hN κ hseN
    have hκs : κ * s < 2 := by
      rw [lt_div_iff₀ hκ0] at hs'
      linarith
    have hwn : ‖w‖ ^ 2 = s ^ 2 / (1 + κ ^ 2 * s ^ 2 / 4) := by
      rw [hw, norm_sq_chart hN κ hseN, norm_smul, he, mul_one, Real.norm_of_nonneg hs.le]
    have hD : 0 < 1 + κ ^ 2 * s ^ 2 / 4 := by positivity
    have hwle : ‖w‖ ≤ s := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) hs.le two_ne_zero).1 ?_
      rw [hwn]
      exact div_le_self (sq_nonneg s) (le_add_of_nonneg_right (by positivity))
    have hwge : s / 2 ≤ ‖w‖ := by
      refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
      rw [hwn, le_div_iff₀ hD]
      have h4 : (κ * s) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hκs.le 2
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg s)]
    have hdist : dist (x - w) x = ‖w‖ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    refine ⟨x - w, ?_, hdist.trans_le hwle, disjoint_left.2 fun z hzb hzF ↦ ?_⟩
    · have hxq : 2 * inner ℝ x N + κ * ‖x‖ ^ 2 = 0 := hx.1.2
      have hwq' : 2 * inner ℝ w N + κ * ‖w‖ ^ 2 = 0 := hwq
      have hxw : κ * inner ℝ x w = -(2 * inner ℝ w N) := by
        rw [hxa, real_inner_smul_left, real_inner_comm w N]
        field_simp
      change 2 * inner ℝ (x - w) N + κ * ‖x - w‖ ^ 2 = 0
      rw [inner_sub_left, norm_sub_sq_real]
      linear_combination hxq + hwq' - 2 * hxw
    · have hzx : z = x := (hant z hzF.1.2 hzF.2).trans hxa.symm
      rw [hzx, mem_ball, dist_comm, hdist] at hzb
      linarith
  have hFnull : m F = 0 := by
    rw [← nonpos_iff_eq_zero, ← measure_inter_add_sdiff F hanti, h1, h2, add_zero]
  refine measure_mono_null (t := F ∪ (quadric N κ)ᶜ) (fun y hy ↦ ?_) (measure_union_null hFnull hm)
  by_cases h : y ∈ quadric N κ
  · exact Or.inl ⟨hy, h⟩
  · exact Or.inr h

end ENS
