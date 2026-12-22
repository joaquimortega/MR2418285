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
harmonic near it and does not vanish at `0` (`measure_zeroSet_eq_zero`). This is the last step of
the proof of Proposition 2.2 of the paper (M10 of the blueprint). The paper treats the zero set as a
submanifold, which it need not be; the proof here has three steps:

* a porous set is null for a measure that is doubling at the centres of the holes
  (`measure_eq_zero_of_porous`);
* the zeros of an analytic function are porous points (`exists_ball_ne_zero_of_analyticOnNhd`);
* through a chart of the quadric, the same holds for the zeros on the quadric of a harmonic
  function, except at the point antipodal to `0` (`exists_ball_quadric_ne_zero`), and that point is
  a porous subset of the quadric by itself.

## Implementation notes

* SIMPLIFICATION: in the chart of the quadric, the inverse only needs `κ ‖y‖ ≠ 2` (so that its
  denominator does not vanish), not `κ ‖y‖ < 2`; Cauchy-Schwarz is not used.
* SIMPLIFICATION: the porosity of the point antipodal to `0` is obtained without trigonometry:
  `y ↦ a - y` preserves the quadric, where `a` is the antipode, so one takes `y = a - G(s e)`
  with `G` the chart and `e` a unit vector orthogonal to `N`.
* Both uses of the Besicovitch density theorem are one lemma on porous sets; it iterates the
  doubling hypothesis in the form `m (ball y r) ≤ A m (ball y (3 r / 4))`.
* `AnalysisToolkit.IsPorous.measure_eq_zero` is not applicable: it asks for doubling at all centres
  and uniform porosity constants.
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

/-- Iterated doubling at a point where the radius `2s` is controlled by the radius `s` for all
`s ≤ s₁`, in steps of ratio `3/4`. -/
private lemma measure_ball_le_pow_three_quarters {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {m : Measure X} {A : ℝ≥0∞} {s₁ : ℝ} {y : X}
    (hdoub : ∀ s, 0 < s → s ≤ s₁ → m (ball y (2 * s)) ≤ A * m (closedBall y s))
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 * s₁) (k : ℕ) :
    m (ball y r) ≤ A ^ k * m (ball y ((3 / 4) ^ k * r)) := by
  have hstep : ∀ t, 0 < t → t ≤ 2 * s₁ → m (ball y t) ≤ A * m (ball y (3 / 4 * t)) := by
    intro t ht ht'
    have h := hdoub (t / 2) (by positivity) (by linarith)
    rw [mul_div_cancel₀ t two_ne_zero] at h
    exact h.trans (mul_le_mul_right (measure_mono (closedBall_subset_ball (by linarith))) _)
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : (3 / 4 : ℝ) ^ k * r ≤ r :=
      mul_le_of_le_one_left hr.le (pow_le_one₀ (by norm_num) (by norm_num))
    refine ih.trans ?_
    rw [pow_succ A, mul_assoc, pow_succ' (3 / 4 : ℝ), mul_assoc (3 / 4 : ℝ)]
    exact mul_le_mul_right (hstep _ (by positivity) (hle.trans hr')) _

/-- **Porous sets are null.** Let `m` be a locally finite measure, `Q` a set of centres at which
`m (ball y (2s)) ≤ A m (closedBall y s)` for `0 < s ≤ s₁`, and `S` a set which is porous at each of
its points `x` with holes centred in `Q`: at every small scale `s` there is `y ∈ Q` at distance at
most `s` from `x` with `ball y (c s)` disjoint from `S`. Then `m S = 0`. The constants `c` and the
smallness of `s` may depend on `x`, and `S` need not be measurable. -/
theorem measure_eq_zero_of_porous {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] (m : Measure X)
    [IsLocallyFiniteMeasure m] {Q S : Set X} {A : ℝ≥0} {s₁ : ℝ} (hs₁ : 0 < s₁)
    (hdoub : ∀ y ∈ Q, ∀ s, 0 < s → s ≤ s₁ → m (ball y (2 * s)) ≤ A * m (closedBall y s))
    (hpor : ∀ x ∈ S, ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ →
      ∃ y ∈ Q, dist y x ≤ s ∧ Disjoint (ball y (c * s)) S) :
    m S = 0 := by
  -- no point of `S` is a density point of `S`
  have key : ∀ x ∈ S, ¬ Filter.Tendsto (fun r ↦ m (S ∩ closedBall x r) / m (closedBall x r))
      (𝓝[>] 0) (𝓝 1) := by
    intro x hxS htend
    obtain ⟨c, s₀, hc, hs₀, H⟩ := hpor x hxS
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < min c 1 / 4 by
      have := lt_min hc one_pos
      positivity) (show (3 / 4 : ℝ) < 1 by norm_num)
    obtain ⟨U, hU, hUfin⟩ := m.finiteAt_nhds x
    obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
    set M : ℝ≥0 := max A 1
    set a : ℝ≥0∞ := ((M : ℝ≥0∞) ^ n)⁻¹
    have ha : a ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (min (min s₀ s₁) δ) :=
      Ioo_mem_nhdsGT (lt_min (lt_min hs₀ hs₁) hδ)
    have hratio : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        m (S ∩ closedBall x s) / m (closedBall x s) ≤ 1 - a := by
      filter_upwards [hsmall] with s ⟨hs, hs'⟩
      have hss₀ : s < s₀ := hs'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hss₁ : s < s₁ := hs'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hsδ : s < δ := hs'.trans_le (min_le_right _ _)
      have hfin : m (closedBall x s) ≠ ⊤ :=
        ((measure_mono ((closedBall_subset_closedBall hsδ.le).trans hδU)).trans_lt hUfin).ne
      obtain ⟨y, hy, hyx, hdisj⟩ := H (s / 2) (by positivity) (by linarith)
      set B : Set X := ball y (min c 1 * (s / 2))
      have hcs : min c 1 * (s / 2) ≤ s / 2 :=
        mul_le_of_le_one_left (by positivity) (min_le_right _ _)
      have hBsub : B ⊆ closedBall x s := by
        intro z hz
        have h1 : dist z y < min c 1 * (s / 2) := hz
        have := dist_triangle z y x
        exact mem_closedBall.2 (by linarith)
      have hBS : Disjoint (S ∩ closedBall x s) B :=
        (hdisj.mono_left (ball_subset_ball
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))).symm.mono_left
            inter_subset_left
      have hsum : m (S ∩ closedBall x s) + m B ≤ m (closedBall x s) := by
        rw [← measure_union hBS measurableSet_ball]
        exact measure_mono (union_subset inter_subset_right hBsub)
      have hdbl : m (closedBall x s) ≤ (M : ℝ≥0∞) ^ n * m B := by
        have h1 : closedBall x s ⊆ ball y (2 * s) := by
          intro z hz
          have h2 : dist z x ≤ s := hz
          have := dist_triangle_right z y x
          exact mem_ball.2 (by linarith)
        have hdoubM : ∀ t, 0 < t → t ≤ s₁ → m (ball y (2 * t)) ≤ M * m (closedBall y t) :=
          fun t ht ht' ↦ (hdoub y hy t ht ht').trans
            (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_left A 1)) _)
        refine (measure_mono h1).trans ((measure_ball_le_pow_three_quarters hdoubM
          (by positivity) (by linarith) n).trans ?_)
        refine mul_le_mul_right (measure_mono (ball_subset_ball ?_)) _
        have := mul_le_mul_of_nonneg_right hn.le (show 0 ≤ 2 * s by positivity)
        linarith
      have haB : a * m (closedBall x s) ≤ m B :=
        (ENNReal.inv_mul_le_iff (pow_ne_zero n (ENNReal.coe_ne_zero.2
          (zero_lt_one.trans_le (le_max_right A 1)).ne' : (M : ℝ≥0∞) ≠ 0))
            (ENNReal.pow_ne_top ENNReal.coe_ne_top)).2 hdbl
      refine ENNReal.div_le_of_le_mul ?_
      rw [ENNReal.sub_mul fun _ _ ↦ hfin, one_mul]
      refine (ENNReal.le_sub_of_add_le_right ?_ hsum).trans (tsub_le_tsub_left haB _)
      exact ((measure_mono hBsub).trans_lt hfin.lt_top).ne
    exact (le_of_tendsto htend hratio).not_gt
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ha)
  have h : m.restrict S S = 0 := measure_mono_null (fun x hx ↦ key x hx)
    (ae_iff.1 (Besicovitch.ae_tendsto_measure_inter_div m S))
  refine nonpos_iff_eq_zero.1 (h ▸ ?_)
  simpa only [inter_self] using Measure.le_restrict_apply (μ := m) S S

/-- A function that is analytic on a connected set and not identically zero has at every point `x`
of the set a first nonzero homogeneous term `P`, of some degree `k`, and
`g (x + v) = P v + O(‖v‖^{k+1})`. -/
private lemma exists_homogeneous_approx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℂ} {Ω : Set F} (hc : IsPreconnected Ω)
    (hg : AnalyticOnNhd ℝ g Ω) {w₀ x : F} (hw₀ : w₀ ∈ Ω) (hne : g w₀ ≠ 0) (hx : x ∈ Ω) :
    ∃ (k : ℕ) (P : F → ℂ), Continuous P ∧ (∀ (t : ℝ) v, P (t • v) = t ^ k • P v) ∧
      (∃ e, P e ≠ 0) ∧ ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
        ∀ v ∈ ball (0 : F) δ, ‖g (x + v) - P v‖ ≤ B * ‖v‖ ^ (k + 1) := by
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
  set P : F → ℂ := fun v ↦ p k (fun _ ↦ v) with hP
  obtain ⟨B, hB, hB'⟩ := (hp.isBigO_sub_partialSum_pow (k + 1)).exists_pos
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 hB'.bound
  have hpart : ∀ v, p.partialSum (k + 1) v = P v := by
    intro v
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    intro i hi
    have := Nat.find_min hex (Finset.mem_range.1 hi)
    push Not at this
    exact this v
  refine ⟨k, P, (p k).cont.comp (continuous_pi fun _ ↦ continuous_id), fun t v ↦ ?_,
    Nat.find_spec hex, B, δ, hB, hδ, fun v hv ↦ ?_⟩
  · have := (p k).map_smul_univ (fun _ ↦ t) (fun _ ↦ v)
    simpa [hP] using this
  · have h := hδ' v hv
    rwa [hpart, norm_pow, norm_norm] at h

/-- **Zeros of analytic functions are porous points.** If `g` is analytic on a connected set
`Ω` of a normed space and `g ≠ 0` somewhere, then near a point `x` of `Ω`, at every
small scale `s`, there is a ball of radius `c s` at distance at most `s` from `x` where `g` has no
zeros. -/
theorem exists_ball_ne_zero_of_analyticOnNhd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℂ} {Ω : Set F} (hc : IsPreconnected Ω)
    (hg : AnalyticOnNhd ℝ g Ω) {w₀ x : F} (hw₀ : w₀ ∈ Ω) (hne : g w₀ ≠ 0) (hx : x ∈ Ω) :
    ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∃ y, dist y x ≤ s ∧
      ∀ z ∈ ball y (c * s), g z ≠ 0 := by
  obtain ⟨k, P, hPc, hPs, ⟨e₀, he₀⟩, B, δ, hB, hδ, hrem⟩ :=
    exists_homogeneous_approx hc hg hw₀ hne hx
  set t : ℝ := (2 * (‖e₀‖ + 1))⁻¹ with ht
  have ht0 : 0 < t := by positivity
  set e : F := t • e₀ with he
  have hPe : 0 < ‖P e‖ := by
    rw [norm_pos_iff, he, hPs]
    exact smul_ne_zero (pow_ne_zero _ ht0.ne') he₀
  have hen : ‖e‖ ≤ 1 / 2 := by
    rw [he, norm_smul, Real.norm_of_nonneg ht0.le, ht, inv_mul_le_iff₀ (by positivity)]
    linarith
  set a : ℝ := ‖P e‖ / 2 with ha
  have ha0 : 0 < a := by positivity
  have hev : ∀ᶠ v in 𝓝 e, a < ‖P v‖ :=
    hPc.norm.continuousAt.eventually_const_lt (by rw [ha]; linarith)
  obtain ⟨c₁, hc₁, hc₁'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set c : ℝ := min c₁ (1 / 2)
  have hc0 : 0 < c := lt_min hc₁ (by norm_num)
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
  have h3 := hrem (s • v)
    (mem_ball_zero_iff.2 (hsv.trans_lt (hs'.trans_le (min_le_right _ _))))
  rw [← hzv, hz0, zero_sub, norm_neg, hPs, norm_smul, norm_pow, Real.norm_of_nonneg hs.le] at h3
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

/-- The preimage under the chart of the ball of radius `R` is connected: it is star-shaped. -/
private lemma isPreconnected_norm_chart_lt {N : 𝔼 d} (hN : ‖N‖ = 1) (κ : ℝ) {R : ℝ} (hR : 0 < R) :
    IsPreconnected {w : (ℝ ∙ N)ᗮ | ‖chart N κ (w : 𝔼 d)‖ < R} := by
  have hΩiff : ∀ w : (ℝ ∙ N)ᗮ, ‖chart N κ (w : 𝔼 d)‖ < R ↔
      ‖(w : 𝔼 d)‖ ^ 2 < R ^ 2 * (1 + κ ^ 2 * ‖(w : 𝔼 d)‖ ^ 2 / 4) := by
    intro w
    rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero,
      norm_sq_chart hN κ (Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.property),
      div_lt_iff₀ (chart_den_pos _ _)]
  have h0Ω : (0 : (ℝ ∙ N)ᗮ) ∈ {w : (ℝ ∙ N)ᗮ | ‖chart N κ (w : 𝔼 d)‖ < R} := by
    simpa [chart] using hR
  have hstar : StarConvex ℝ (0 : (ℝ ∙ N)ᗮ) {w : (ℝ ∙ N)ᗮ | ‖chart N κ (w : 𝔼 d)‖ < R} := by
    refine starConvex_zero_iff.2 fun w hw t ht0 ht1 ↦ ?_
    rw [mem_ofPred_eq, hΩiff] at hw ⊢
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
  exact (hstar.isPathConnected h0Ω).isConnected.isPreconnected

/-- A harmonic function read in the chart is analytic. -/
private lemma analyticOnNhd_comp_chart (N : 𝔼 d) (κ : ℝ) {R : ℝ} {f : (𝔼 d) → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball 0 R)) :
    AnalyticOnNhd ℝ (fun w : (ℝ ∙ N)ᗮ ↦ f (chart N κ (w : 𝔼 d)))
      {w : (ℝ ∙ N)ᗮ | ‖chart N κ (w : 𝔼 d)‖ < R} := by
  intro w hw
  have h1 : AnalyticAt ℝ f (chart N κ (w : 𝔼 d)) :=
    hf.analyticOnNhd _ (mem_ball_zero_iff.2 hw)
  have h2 : AnalyticAt ℝ (chart N κ) (w : 𝔼 d) := (contDiff_chart N κ).contDiffAt.analyticAt
  have h3 : AnalyticAt ℝ (fun w : (ℝ ∙ N)ᗮ ↦ chart N κ (w : 𝔼 d)) w :=
    h2.comp ((ℝ ∙ N)ᗮ.subtypeL.analyticAt w)
  exact AnalyticAt.comp (g := f) (f := fun w : (ℝ ∙ N)ᗮ ↦ chart N κ (w : 𝔼 d)) h1 h3

/-- The chart and its inverse are locally Lipschitz, so porosity of the zeros of `f ∘ chart` at
`unchart x` gives porosity on the quadric of the zeros of `f` at `x`. -/
private lemma exists_ball_quadric_ne_zero_of_chart {N : 𝔼 d} (hN : ‖N‖ = 1) {κ : ℝ}
    {f : (𝔼 d) → ℂ} {x : 𝔼 d} (hx : x ∈ quadric N κ) (hEx : 1 - κ ^ 2 * ‖x‖ ^ 2 / 4 ≠ 0)
    (H : ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ →
      ∃ w : (ℝ ∙ N)ᗮ, dist (w : 𝔼 d) (unchart N κ x) ≤ s ∧
        ∀ v : (ℝ ∙ N)ᗮ, dist v w < c * s → f (chart N κ (v : 𝔼 d)) ≠ 0) :
    ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∃ y ∈ quadric N κ, dist y x ≤ s ∧
      ∀ z ∈ ball y (c * s) ∩ quadric N κ, f z ≠ 0 := by
  have hmemW : ∀ w : 𝔼 d, w ∈ (ℝ ∙ N)ᗮ ↔ inner ℝ w N = 0 := fun w ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left
  obtain ⟨c', s₀', hc', hs₀', H⟩ := H
  set wx : 𝔼 d := unchart N κ x
  have hchartwx : chart N κ wx = x := chart_unchart hN hx hEx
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
  set y : 𝔼 d := chart N κ (w' : 𝔼 d) with hy
  have hyx : dist y x ≤ s := by
    have h1 := hL₁.dist_le_mul _ (hρ₁' (mem_ball.2 (hw'.trans_lt hss2))) _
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
  have hzW : unchart N κ z ∈ (ℝ ∙ N)ᗮ := (hmemW _).2 (inner_unchart hN hz.2)
  have hdist : dist (unchart N κ z) w' < c' * (s / K) := by
    have h1 := hL₂.dist_le_mul _ (hρ' z hzρ).1 _ (hρ' y hyρ).1
    rw [hy, unchart_chart hN κ hw'N, ← hy] at h1
    calc dist (unchart N κ z) w' ≤ K₂ * dist z y := h1
      _ ≤ K * dist z y := by gcongr
      _ < K * (c * s) := by gcongr
      _ = c' * (s / K) := by rw [hc]; field_simp
  have := Hw' ⟨_, hzW⟩ hdist
  rwa [chart_unchart hN hz.2 (hρ' z hzρ).2] at this

/-- **Porosity of the zeros on the quadric.** If `f` is harmonic on the ball of radius `R` and
`f 0 ≠ 0`, then near a point `x` of the quadric in that ball, other than the antipode of `0`, at
every small scale `s` there is a point `y` of the quadric at distance at most `s` from `x` such that
`f` has no zeros on the quadric in the ball of radius `c s` around `y`. -/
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
  have hwxW : unchart N κ x ∈ (ℝ ∙ N)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.2 (inner_unchart hN hx)
  have hchart0 : chart N κ (0 : 𝔼 d) = 0 := by simp [chart]
  refine exists_ball_quadric_ne_zero_of_chart hN hx hEx ?_
  exact exists_ball_ne_zero_of_analyticOnNhd (isPreconnected_norm_chart_lt hN κ hR)
    (analyticOnNhd_comp_chart N κ hf) (w₀ := 0) (x := ⟨_, hwxW⟩) (by simpa [hchart0] using hR)
    (by simpa [hchart0] using h0) (by simpa [chart_unchart hN hx hEx] using hxR)

/-- The only point of the quadric with `κ ‖y‖ = 2` is the antipode `-(2/κ) N` of `0`. -/
private lemma eq_antipode {N : 𝔼 d} (hN : ‖N‖ = 1) {κ : ℝ} (hκ : 0 < κ) {z : 𝔼 d}
    (hz : z ∈ quadric N κ) (hz2 : κ * ‖z‖ = 2) : z = -(2 / κ) • N := by
  have hzn : ‖z‖ = 2 / κ := by
    rw [eq_div_iff hκ.ne', mul_comm, hz2]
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

/-- **The antipode of `0` is porous** in the quadric: at every small scale `s` there is a point of
the quadric at distance at most `s` from it and at least `s/2`. -/
private lemma exists_mem_quadric_near_antipode (hd : 1 ≤ d) {N : 𝔼 d} (hN : ‖N‖ = 1) {κ : ℝ}
    (hκ : 0 < κ) {x : 𝔼 d} (hx : x ∈ quadric N κ) (hx2 : κ * ‖x‖ = 2) {s : ℝ} (hs : 0 < s)
    (hs' : s < 2 / κ) : ∃ y ∈ quadric N κ, dist y x ≤ s ∧ s / 2 ≤ dist y x := by
  obtain ⟨e, he⟩ : ∃ e : 𝔼 d, IsONPair N e := by
    obtain ⟨e, he, -⟩ := exists_isONPair hd ⟨N, mem_sphere_zero_iff_norm.2 hN⟩
      ⟨N, mem_sphere_zero_iff_norm.2 hN⟩
    exact ⟨e, he⟩
  have hseN : inner ℝ (s • e) N = 0 := by
    rw [real_inner_smul_left, real_inner_comm, he.inner_eq_zero, mul_zero]
  set w : 𝔼 d := chart N κ (s • e) with hw
  have hκs : κ * s < 2 := by
    rw [lt_div_iff₀ hκ] at hs'
    linarith
  have hwn : ‖w‖ ^ 2 = s ^ 2 / (1 + κ ^ 2 * s ^ 2 / 4) := by
    rw [hw, norm_sq_chart hN κ hseN, norm_smul, he.norm_right, mul_one, Real.norm_of_nonneg hs.le]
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
  refine ⟨x - w, ?_, hdist.trans_le hwle, hwge.trans_eq hdist.symm⟩
  have hxq : 2 * inner ℝ x N + κ * ‖x‖ ^ 2 = 0 := hx
  have hwq : 2 * inner ℝ w N + κ * ‖w‖ ^ 2 = 0 := chart_mem_quadric hN κ hseN
  have hxw : κ * inner ℝ x w = -(2 * inner ℝ w N) := by
    rw [eq_antipode hN hκ hx hx2, real_inner_smul_left, real_inner_comm w N]
    field_simp
  change 2 * inner ℝ (x - w) N + κ * ‖x - w‖ ^ 2 = 0
  rw [inner_sub_left, norm_sub_sq_real]
  linear_combination hxq + hwq - 2 * hxw

/-- **The zero set is null.** Let `m` be a locally finite measure carried by the quadric and
doubling for small balls centred at points of the quadric in the ball of radius `5/4`. If `f` is
harmonic on a neighbourhood of the closed unit ball and `f(0) ≠ 0`, then `m` does not charge the
zeros of `f` in the closed unit ball. -/
theorem measure_zeroSet_eq_zero (hd : 1 ≤ d) {N : 𝔼 d} (hN : ‖N‖ = 1) {κ R : ℝ} (hκ : 0 ≤ κ)
    (hR : 1 < R) {f : (𝔼 d) → ℂ} (hf : InnerProductSpace.HarmonicOnNhd f (ball 0 R)) (h0 : f 0 ≠ 0)
    (m : Measure (𝔼 d)) [IsLocallyFiniteMeasure m] (hm : m (quadric N κ)ᶜ = 0)
    {A : ℝ≥0} {s₁ : ℝ} (hs₁ : 0 < s₁)
    (hdoub : ∀ y ∈ quadric N κ, ‖y‖ ≤ 5 / 4 → ∀ s, 0 < s → s ≤ s₁ →
      m (ball y (2 * s)) ≤ A * m (closedBall y s)) :
    m {y ∈ closedBall 0 1 | f y = 0} = 0 := by
  set F : Set (𝔼 d) := {y ∈ closedBall 0 1 | f y = 0} ∩ quadric N κ
  have hanti : MeasurableSet {y : 𝔼 d | κ * ‖y‖ = 2} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hF1 : ∀ x ∈ F, ‖x‖ ≤ 1 := fun x hx ↦ mem_closedBall_zero_iff.1 hx.1.1
  -- the centres of the holes are the points of the quadric in the ball of radius `5/4`
  have hdoubQ : ∀ y ∈ quadric N κ ∩ closedBall 0 (5 / 4), ∀ s, 0 < s → s ≤ s₁ →
      m (ball y (2 * s)) ≤ A * m (closedBall y s) := fun y hy ↦
    hdoub y hy.1 (mem_closedBall_zero_iff.1 hy.2)
  have hQ : ∀ x ∈ F, ∀ y ∈ quadric N κ, dist y x < 1 / 4 →
      y ∈ quadric N κ ∩ closedBall 0 (5 / 4) := by
    intro x hx y hy hyx
    have h := norm_le_norm_add_norm_sub' y x
    rw [← dist_eq_norm] at h
    exact ⟨hy, mem_closedBall_zero_iff.2 (by linarith [hF1 x hx])⟩
  have h1 : m (F \ {y | κ * ‖y‖ = 2}) = 0 := by
    refine measure_eq_zero_of_porous m hs₁ hdoubQ fun x hx ↦ ?_
    obtain ⟨c, s₀, hc, hs₀, H⟩ := exists_ball_quadric_ne_zero hN hκ hf h0 hx.1.2
      ((hF1 x hx.1).trans_lt hR) hx.2
    refine ⟨c, min s₀ (1 / 4), hc, lt_min hs₀ (by norm_num), fun s hs hs' ↦ ?_⟩
    obtain ⟨y, hy, hyx, hz⟩ := H s hs (hs'.trans_le (min_le_left _ _))
    exact ⟨y, hQ x hx.1 y hy (hyx.trans_lt (hs'.trans_le (min_le_right _ _))), hyx,
      disjoint_left.2 fun z hzb hzF ↦ hz z ⟨hzb, hzF.1.2⟩ hzF.1.1.2⟩
  have h2 : m (F ∩ {y | κ * ‖y‖ = 2}) = 0 := by
    refine measure_eq_zero_of_porous m hs₁ hdoubQ fun x hx ↦ ?_
    have hκ0 : 0 < κ := hκ.lt_of_ne fun h ↦ by
      have h2 : κ * ‖x‖ = 2 := hx.2
      rw [← h, zero_mul] at h2
      norm_num at h2
    refine ⟨1 / 2, min (2 / κ) (1 / 4), by norm_num, lt_min (by positivity) (by norm_num),
      fun s hs hs' ↦ ?_⟩
    obtain ⟨y, hy, hyx, hfar⟩ := exists_mem_quadric_near_antipode hd hN hκ0 hx.1.2 hx.2 hs
      (hs'.trans_le (min_le_left _ _))
    refine ⟨y, hQ x hx.1 y hy (hyx.trans_lt (hs'.trans_le (min_le_right _ _))), hyx,
      disjoint_left.2 fun z hzb hzF ↦ ?_⟩
    have hzx : z = x :=
      (eq_antipode hN hκ0 hzF.1.2 hzF.2).trans (eq_antipode hN hκ0 hx.1.2 hx.2).symm
    rw [hzx, mem_ball, dist_comm] at hzb
    linarith
  have hFnull : m F = 0 := by
    rw [← nonpos_iff_eq_zero, ← measure_inter_add_sdiff F hanti, h1, h2, add_zero]
  refine measure_mono_null (t := F ∪ (quadric N κ)ᶜ) (fun y hy ↦ ?_) (measure_union_null hFnull hm)
  by_cases h : y ∈ quadric N κ
  · exact Or.inl ⟨hy, h⟩
  · exact Or.inr h

end ENS
