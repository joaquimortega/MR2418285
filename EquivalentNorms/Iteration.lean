/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Doubling
public import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Self-improvement of the `A_∞` condition for two doubling measures (M15)

If sets of small relative `ν`-measure do not have full relative `ω`-measure, then the relative
`ω`-measure is bounded by a power of the relative `ν`-measure (Coifman, Fefferman). The roles of the
two measures can be exchanged, so this gives the equivalence of the usual definitions of `A_∞`.

This is the result of Stein, *Harmonic Analysis*, V.1.7, used in the remark after Definition 1.6 of
J. Marzo, J. Ortega-Cerdà, *Equivalent norms for polynomials on the sphere*. It is proved here in a
metric space, for balls and two doubling measures: `ENS.exists_isOpen_enlargement` covers an open
set `U` by balls chosen with the Vitali lemma, and `ENS.exists_rpow_bound` iterates this step.

## Implementation notes

* The doubling constant `D` is replaced by `max D 1` in both proofs.
* The radius `t x` is `2⁻¹ ^ (n x - 1) * r`, where `n x > j + 2` is the least exponent for which the
  ball is saturated by `U`. The Vitali lemma for closed balls is used with enlargement factor `5`,
  and the dilates by `8` (three doublings) of the open balls cover their union.
* In the iteration the number of steps is the least `k` with `ν B ≤ 2 ^ (a (2k + 1)) ν U`.
* The conclusion of `exists_rpow_bound` holds for every set `E`, by outer regularity.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

/-- The arithmetic of the first step: if `D⁴ ≤ lam 2^a`, then `D^(j+4) ≤ lam 2^(a(j+1))`. -/
private lemma pow_add_four_le {D lam : ℝ≥0} {a : ℕ} (hD : 1 ≤ D) (hlam : lam ≤ 1)
    (ha : D ^ 4 ≤ lam * 2 ^ a) (j : ℕ) : D ^ (j + 4) ≤ lam * 2 ^ (a * (j + 1)) :=
  calc D ^ (j + 4) ≤ D ^ (4 * (j + 1)) := pow_le_pow_right₀ hD (by lia)
    _ = (D ^ 4) ^ (j + 1) := pow_mul _ _ _
    _ ≤ (lam * 2 ^ a) ^ (j + 1) := by gcongr
    _ = lam ^ (j + 1) * 2 ^ (a * (j + 1)) := by rw [mul_pow, ← pow_mul]
    _ ≤ lam * 2 ^ (a * (j + 1)) := by
      gcongr
      exact pow_le_of_le_one zero_le hlam (by lia)

/-- The arithmetic of the exponents: a geometric gain `q^k` is a power of `2^(-a(2k+1))`. -/
private lemma exists_exponent {q : ℝ≥0} (hq : q < 1) {a : ℕ} (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ,
      (q : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ (a * (2 * k + 1))) ^ γ
        ≤ (((2 : ℝ≥0) ^ ((a : ℝ) * γ) : ℝ≥0) : ℝ≥0∞) := by
  set p : ℝ≥0 := max q 2⁻¹
  have hp0 : (0 : ℝ) < p := by
    have : (0 : ℝ≥0) < p := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    exact_mod_cast this
  have hp1 : (p : ℝ) < 1 := by
    have : p < 1 := max_lt hq (inv_lt_one_of_one_lt₀ one_lt_two)
    exact_mod_cast this
  have : (0 : ℝ) < a := by exact_mod_cast ha
  set γ : ℝ := -Real.logb 2 p / (2 * a) with hγ
  have hγ0 : 0 < γ :=
    div_pos (neg_pos.2 (Real.logb_neg one_lt_two hp0 hp1)) (by positivity)
  have h2 : (2 : ℝ≥0) ^ (2 * (a : ℝ) * γ) = p⁻¹ := by
    apply NNReal.coe_injective
    have : 2 * (a : ℝ) * γ = -Real.logb 2 p := by
      rw [hγ]
      field_simp
    rw [NNReal.coe_rpow, NNReal.coe_inv, this, NNReal.coe_ofNat,
      Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hp0]
  refine ⟨γ, hγ0, fun k ↦ ?_⟩
  have h3 : ((2 : ℝ≥0) ^ (a * (2 * k + 1))) ^ γ = 2 ^ ((a : ℝ) * γ) * (p⁻¹) ^ k := by
    rw [← h2, ← NNReal.rpow_natCast 2 (a * (2 * k + 1)), ← NNReal.rpow_mul,
      ← NNReal.rpow_mul_natCast, ← NNReal.rpow_add two_ne_zero]
    congr 1
    push_cast
    ring
  have h4 : q ^ k * ((2 : ℝ≥0) ^ (a * (2 * k + 1))) ^ γ ≤ 2 ^ ((a : ℝ) * γ) := by
    have hp' : p ≠ 0 := by
      intro h
      simp [h] at hp0
    calc q ^ k * ((2 : ℝ≥0) ^ (a * (2 * k + 1))) ^ γ
        ≤ p ^ k * ((2 : ℝ≥0) ^ (a * (2 * k + 1))) ^ γ := by
          gcongr
          exact le_max_left _ _
      _ = 2 ^ ((a : ℝ) * γ) * (p * p⁻¹) ^ k := by rw [h3, mul_pow]; ring
      _ = 2 ^ ((a : ℝ) * γ) := by rw [mul_inv_cancel₀ hp', one_pow, mul_one]
  have h5 : ((2 : ℝ≥0∞) ^ (a * (2 * k + 1))) ^ γ
      = ((((2 : ℝ≥0) ^ (a * (2 * k + 1))) ^ γ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_rpow_of_nonneg _ hγ0.le, ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [h5]
  exact_mod_cast h4

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The choice of the radius at a point `x` of `U`: the ball of radius `t` is not saturated by `U`,
but the ball of radius `t / 2` is. -/
private lemma exists_radius [OpensMeasurableSpace X] {ν : Measure X} {D lam : ℝ≥0} {a : ℕ}
    (hν : MDoubling D ν) (hD : 1 ≤ D) (hlam : lam ≤ 1) (ha : D ^ 4 ≤ lam * 2 ^ a)
    {u x : X} {r R : ℝ} (hr : 0 < r) (hR : R ≤ 2 * r) {U : Set X} (hUR : U ⊆ ball u R)
    (hU : IsOpen U) {j : ℕ} (hsmall : (2 : ℝ≥0∞) ^ (a * (j + 1)) * ν U < ν (ball u r))
    (hx : x ∈ U) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 2⁻¹ ^ (j + 2) * r ∧
      ν (U ∩ ball x t) ≤ lam * ν (ball x t) ∧
      (lam : ℝ≥0∞) * ν (ball x (t / 2)) ≤ ν (U ∩ ball x (t / 2)) := by
  let P : ℕ → Prop := fun m ↦ (lam : ℝ≥0∞) * ν (ball x (2⁻¹ ^ (j + 3 + m) * r))
    ≤ ν (U ∩ ball x (2⁻¹ ^ (j + 3 + m) * r))
  have hP : ∃ m, P m := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hr) (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨n, ?_⟩
    have hle : (2⁻¹ : ℝ) ^ (j + 3 + n) * r ≤ ε := by
      have h1 : (2⁻¹ : ℝ) ^ (j + 3 + n) ≤ 2⁻¹ ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
      exact ((le_div_iff₀ hr).1 (h1.trans hn.le))
    have hsub : ball x (2⁻¹ ^ (j + 3 + n) * r) ⊆ U := (ball_subset_ball hle).trans hεU
    change _ ≤ ν (U ∩ _)
    rw [inter_eq_self_of_subset_right hsub]
    exact mul_le_of_le_one_left zero_le (by exact_mod_cast hlam)
  have hhalf : ∀ m, (2⁻¹ : ℝ) ^ (j + 2 + m) * r / 2 = 2⁻¹ ^ (j + 3 + m) * r := by
    intro m
    rw [show j + 3 + m = j + 2 + m + 1 by lia, pow_succ]
    ring
  refine ⟨2⁻¹ ^ (j + 2 + Nat.find hP) * r, by positivity, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)) hr.le
  · rcases h : Nat.find hP with _ | m
    · rw [add_zero]
      have h4 : (2 : ℝ) ^ (j + 4) * (2⁻¹ ^ (j + 2) * r) = 4 * r := by
        rw [show j + 4 = j + 2 + 2 by lia, pow_add, inv_pow]
        field_simp
        ring
      have hdist : dist x u + r ≤ 2 ^ (j + 4) * (2⁻¹ ^ (j + 2) * r) := by
        have : dist x u < R := hUR hx
        rw [h4]
        linarith
      have h1 := hν.measure_ball_le_of_dist (j + 4) hdist
      have h2 : (D : ℝ≥0∞) ^ (j + 4) ≤ lam * 2 ^ (a * (j + 1)) := by
        exact_mod_cast pow_add_four_le hD hlam ha j
      have h3 : (2 : ℝ≥0∞) ^ (a * (j + 1)) * ν U
          ≤ 2 ^ (a * (j + 1)) * (lam * ν (ball x (2⁻¹ ^ (j + 2) * r))) := by
        refine hsmall.le.trans (h1.trans ?_)
        rw [← mul_assoc, mul_comm ((2 : ℝ≥0∞) ^ (a * (j + 1)))]
        gcongr
      refine (measure_mono inter_subset_left).trans ?_
      exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 h3
    · have hm : ¬P m := Nat.find_min hP (by lia)
      rw [show j + 2 + (m + 1) = j + 3 + m by lia]
      exact (not_le.1 hm).le
  · rw [hhalf]
    exact Nat.find_spec hP

omit [MeasurableSpace X] in
/-- The Vitali subfamily: a countable disjoint family of the balls `B(x, t x)`, `x ∈ U`, whose
dilates by `8` cover the union of all of them. -/
private lemma exists_vitali [TopologicalSpace.SeparableSpace X] {U : Set X} {t : X → ℝ} {T : ℝ}
    (ht : ∀ x ∈ U, 0 < t x) (hT : ∀ x ∈ U, t x ≤ T) :
    ∃ V ⊆ U, V.Countable ∧ V.PairwiseDisjoint (fun x ↦ ball x (t x)) ∧
      ⋃ x ∈ U, ball x (t x) ⊆ ⋃ x ∈ V, ball x (8 * t x) := by
  obtain ⟨V, hVU, hdisj, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall U id t T hT 5 (by norm_num)
  have hdisj' : V.PairwiseDisjoint (fun x ↦ ball x (t x)) :=
    hdisj.mono_on fun _ _ ↦ ball_subset_closedBall
  refine ⟨V, hVU, ?_, hdisj', ?_⟩
  · exact hdisj'.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
      fun x hx ↦ ⟨x, mem_ball_self (ht x (hVU hx))⟩
  · refine iUnion₂_subset fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    refine ball_subset_closedBall.trans (hxy.trans (subset_trans ?_ (subset_biUnion_of_mem hy)))
    exact closedBall_subset_ball (by have := ht y (hVU hy); change 5 * t y < 8 * t y; linarith)

/-- The estimate for `ν`: the union of the balls is not much larger than `U`. -/
private lemma measure_le_of_saturated [OpensMeasurableSpace X] {ν : Measure X} {D lam : ℝ≥0}
    (hν : MDoubling D ν) {U U' V : Set X} {t : X → ℝ} (hU : MeasurableSet U) (hV : V.Countable)
    (hdisj : V.PairwiseDisjoint (fun x ↦ ball x (t x))) (hcov : U' ⊆ ⋃ x ∈ V, ball x (8 * t x))
    (ht : ∀ x ∈ V, 0 < t x)
    (hsat : ∀ x ∈ V, (lam : ℝ≥0∞) * ν (ball x (t x / 2)) ≤ ν (U ∩ ball x (t x / 2))) :
    (lam : ℝ≥0∞) * ν U' ≤ D ^ 4 * ν U := by
  have : Countable V := hV.to_subtype
  have hstep : ∀ x : V, (lam : ℝ≥0∞) * ν (ball x.val (8 * t x.val))
      ≤ D ^ 4 * ν (U ∩ ball x.val (t x.val / 2)) := by
    intro x
    have h1 : ν (ball x.val (8 * t x.val)) ≤ (D : ℝ≥0∞) ^ 4 * ν (ball x.val (t x.val / 2)) :=
      hν.measure_ball_le x.val 4 (le_of_eq (by ring))
    calc (lam : ℝ≥0∞) * ν (ball x.val (8 * t x.val))
        ≤ lam * ((D : ℝ≥0∞) ^ 4 * ν (ball x.val (t x.val / 2))) := by gcongr
      _ = D ^ 4 * (lam * ν (ball x.val (t x.val / 2))) := mul_left_comm _ _ _
      _ ≤ D ^ 4 * ν (U ∩ ball x.val (t x.val / 2)) := by
        gcongr
        exact hsat x.val x.property
  have hdisj' : Pairwise (Function.onFun Disjoint fun x : V ↦ U ∩ ball x.val (t x.val / 2)) := by
    intro x y hxy
    have h := hdisj x.property y.property (Subtype.coe_injective.ne hxy)
    refine h.mono (inter_subset_right.trans (ball_subset_ball ?_))
      (inter_subset_right.trans (ball_subset_ball ?_))
    · linarith [ht x.val x.property]
    · linarith [ht y.val y.property]
  calc (lam : ℝ≥0∞) * ν U'
      ≤ lam * ∑' x : V, ν (ball x.val (8 * t x.val)) := by
        gcongr
        exact (measure_mono hcov).trans (measure_biUnion_le ν hV _)
    _ = ∑' x : V, (lam : ℝ≥0∞) * ν (ball x.val (8 * t x.val)) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' x : V, (D : ℝ≥0∞) ^ 4 * ν (U ∩ ball x.val (t x.val / 2)) := tsum_le_tsum hstep
    _ = D ^ 4 * ∑' x : V, ν (U ∩ ball x.val (t x.val / 2)) := ENNReal.tsum_mul_left
    _ ≤ D ^ 4 * ν U := by
      gcongr
      rw [← measure_iUnion hdisj' fun x ↦ hU.inter measurableSet_ball]
      exact measure_mono (iUnion_subset fun _ ↦ inter_subset_left)

/-- The estimate for `ω`: a fixed proportion of the union of the balls lies outside `U`. -/
private lemma measure_le_measure_diff [OpensMeasurableSpace X] {ω : Measure X} [IsFiniteMeasure ω]
    {D β : ℝ≥0} (hω : MDoubling D ω) {U U' V : Set X} {t : X → ℝ} (hU : MeasurableSet U)
    (hV : V.Countable) (hdisj : V.PairwiseDisjoint (fun x ↦ ball x (t x)))
    (hcov : U' ⊆ ⋃ x ∈ V, ball x (8 * t x)) (hsub : ∀ x ∈ V, ball x (t x) ⊆ U')
    (hsmall : ∀ x ∈ V, ω (U ∩ ball x (t x)) ≤ β * ω (ball x (t x))) :
    ((1 - β : ℝ≥0) : ℝ≥0∞) * ω U' ≤ D ^ 3 * ω (U' \ U) := by
  have : Countable V := hV.to_subtype
  have hstep : ∀ x : V, ((1 - β : ℝ≥0) : ℝ≥0∞) * ω (ball x.val (8 * t x.val))
      ≤ D ^ 3 * ω (ball x.val (t x.val) \ U) := by
    intro x
    have h1 : ω (ball x.val (8 * t x.val)) ≤ (D : ℝ≥0∞) ^ 3 * ω (ball x.val (t x.val)) :=
      hω.measure_ball_le x.val 3 (le_of_eq (by ring))
    have h2 : ((1 - β : ℝ≥0) : ℝ≥0∞) * ω (ball x.val (t x.val)) ≤ ω (ball x.val (t x.val) \ U) := by
      rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.sub_mul fun _ _ ↦ measure_ne_top _ _,
        one_mul, tsub_le_iff_left]
      calc ω (ball x.val (t x.val))
          = ω (ball x.val (t x.val) ∩ U) + ω (ball x.val (t x.val) \ U) :=
            (measure_inter_add_sdiff _ hU).symm
        _ ≤ β * ω (ball x.val (t x.val)) + ω (ball x.val (t x.val) \ U) := by
          rw [inter_comm]
          gcongr
          exact hsmall x.val x.property
    calc ((1 - β : ℝ≥0) : ℝ≥0∞) * ω (ball x.val (8 * t x.val))
        ≤ ((1 - β : ℝ≥0) : ℝ≥0∞) * ((D : ℝ≥0∞) ^ 3 * ω (ball x.val (t x.val))) := by gcongr
      _ = D ^ 3 * (((1 - β : ℝ≥0) : ℝ≥0∞) * ω (ball x.val (t x.val))) := mul_left_comm _ _ _
      _ ≤ D ^ 3 * ω (ball x.val (t x.val) \ U) := by gcongr
  have hdisj' : Pairwise (Function.onFun Disjoint fun x : V ↦ ball x.val (t x.val) \ U) := by
    intro x y hxy
    exact (hdisj x.property y.property (Subtype.coe_injective.ne hxy)).mono
      sdiff_subset sdiff_subset
  calc ((1 - β : ℝ≥0) : ℝ≥0∞) * ω U'
      ≤ ((1 - β : ℝ≥0) : ℝ≥0∞) * ∑' x : V, ω (ball x.val (8 * t x.val)) := by
        gcongr
        exact (measure_mono hcov).trans (measure_biUnion_le ω hV _)
    _ = ∑' x : V, ((1 - β : ℝ≥0) : ℝ≥0∞) * ω (ball x.val (8 * t x.val)) :=
      ENNReal.tsum_mul_left.symm
    _ ≤ ∑' x : V, (D : ℝ≥0∞) ^ 3 * ω (ball x.val (t x.val) \ U) := tsum_le_tsum hstep
    _ = D ^ 3 * ∑' x : V, ω (ball x.val (t x.val) \ U) := ENNReal.tsum_mul_left
    _ ≤ D ^ 3 * ω (U' \ U) := by
      gcongr
      rw [← measure_iUnion hdisj' fun x ↦ measurableSet_ball.diff hU]
      exact measure_mono (iUnion_subset fun x ↦ sdiff_subset_sdiff_left (hsub x.val x.property))

/-- From a fixed proportion of `U'` outside `U` to a gain by a factor. -/
private lemma le_div_one_add_mul {K : ℝ≥0} {m n d : ℝ≥0∞} (hmn : m ≤ n) (hnd : n ≤ K * d)
    (hsum : m + d = n) : m ≤ ((K / (1 + K) : ℝ≥0) : ℝ≥0∞) * n := by
  have hK : (1 + K : ℝ≥0) ≠ 0 := by positivity
  have h1 : ((1 + K : ℝ≥0) : ℝ≥0∞) * m ≤ K * n :=
    calc ((1 + K : ℝ≥0) : ℝ≥0∞) * m = m + K * m := by
          rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
      _ ≤ K * d + K * m := by gcongr; exact hmn.trans hnd
      _ = K * n := by rw [← hsum, mul_add, add_comm]
  rw [ENNReal.coe_div hK, ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hK)) (Or.inl ENNReal.coe_ne_top),
    mul_comm]
  exact h1

/-- The iteration of the enlargement step. -/
private lemma exists_iterate {ν ω : Measure X} {a : ℕ} {q : ℝ≥0} {u : X} {r : ℝ} (hr : 0 < r)
    (hstep : ∀ R : ℝ, R ≤ 2 * r → ∀ U ⊆ ball u R, IsOpen U → ∀ j : ℕ,
      (2 : ℝ≥0∞) ^ (a * (j + 1)) * ν U < ν (ball u r) →
      ∃ U', IsOpen U' ∧ U ⊆ U' ∧ U' ⊆ ball u (R + 2⁻¹ ^ (j + 1) * r) ∧
        ν U' ≤ 2 ^ a * ν U ∧ ω U ≤ q * ω U')
    {U : Set X} (hUr : U ⊆ ball u r) (hU : IsOpen U) (k : ℕ)
    (hk : ∀ i < k, (2 : ℝ≥0∞) ^ (a * (2 * i + 1)) * ν U < ν (ball u r)) :
    ∃ V, IsOpen V ∧ U ⊆ V ∧ V ⊆ ball u ((2 - 2⁻¹ ^ k) * r) ∧
      ν V ≤ 2 ^ (a * k) * ν U ∧ ω U ≤ (q : ℝ≥0∞) ^ k * ω V := by
  induction k with
  | zero =>
    refine ⟨U, hU, Subset.rfl, ?_, by simp, by simp⟩
    rwa [pow_zero, show (2 - 1 : ℝ) = 1 by norm_num, one_mul]
  | succ k ih =>
    obtain ⟨V, hV, hUV, hVball, hνV, hωV⟩ := ih fun i hi ↦ hk i (by lia)
    have hR : (2 - 2⁻¹ ^ k) * r ≤ 2 * r :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hr.le
    have hsmall : (2 : ℝ≥0∞) ^ (a * (k + 1)) * ν V < ν (ball u r) := by
      refine lt_of_le_of_lt ?_ (hk k (by lia))
      rw [show a * (2 * k + 1) = a * (k + 1) + a * k by ring, pow_add, mul_assoc]
      gcongr
    obtain ⟨W, hW, hVW, hWball, hνW, hωW⟩ := hstep _ hR V hVball hV k hsmall
    refine ⟨W, hW, hUV.trans hVW, ?_, ?_, ?_⟩
    · have : (2 - 2⁻¹ ^ k) * r + 2⁻¹ ^ (k + 1) * r = (2 - 2⁻¹ ^ (k + 1)) * r := by
        rw [pow_succ]
        ring
      rwa [this] at hWball
    · calc ν W ≤ 2 ^ a * ν V := hνW
        _ ≤ 2 ^ a * (2 ^ (a * k) * ν U) := by gcongr
        _ = 2 ^ (a * (k + 1)) * ν U := by
          rw [← mul_assoc, ← pow_add, mul_add_one, add_comm a]
    · calc ω U ≤ (q : ℝ≥0∞) ^ k * ω V := hωV
        _ ≤ (q : ℝ≥0∞) ^ k * (q * ω W) := by gcongr
        _ = (q : ℝ≥0∞) ^ (k + 1) * ω W := by rw [← mul_assoc, ← pow_succ]

variable [BorelSpace X] [SecondCountableTopology X]

/-- One step of the iteration: a set `U` that is open and of small `ν`-measure is contained in an
open set `U'` which is not much larger for `ν`, and larger by a fixed factor for `ω`. -/
theorem exists_isOpen_enlargement (D : ℝ≥0) {α β : ℝ≥0} (hα : 0 < α) (hβ : β < 1) :
    ∃ (a : ℕ) (q : ℝ≥0), 0 < a ∧ q < 1 ∧
      ∀ (ν ω : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ω],
      MDoubling D ν → MDoubling D ω →
      (∀ (u : X) (r : ℝ), 0 < r → ∀ E ⊆ ball u r, MeasurableSet E →
        ν E ≤ α * ν (ball u r) → ω E ≤ β * ω (ball u r)) →
      ∀ (u : X) (r R : ℝ), 0 < r → R ≤ 2 * r → ∀ U ⊆ ball u R, IsOpen U → ∀ j : ℕ,
        (2 : ℝ≥0∞) ^ (a * (j + 1)) * ν U < ν (ball u r) →
        ∃ U', IsOpen U' ∧ U ⊆ U' ∧ U' ⊆ ball u (R + 2⁻¹ ^ (j + 1) * r) ∧
          ν U' ≤ 2 ^ a * ν U ∧ ω U ≤ q * ω U' := by
  set D' : ℝ≥0 := max D 1
  have hD1 : 1 ≤ D' := le_max_right _ _
  set lam : ℝ≥0 := min α 1
  have hlam0 : 0 < lam := lt_min hα one_pos
  have hlam1 : lam ≤ 1 := min_le_right _ _
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (D' ^ 4 / lam) (one_lt_two (α := ℝ≥0))
  set a := n + 1
  have ha : D' ^ 4 ≤ lam * 2 ^ a := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hlam0).1 (hn.trans_le (pow_le_pow_right₀ one_le_two (by lia)))).le
  set K : ℝ≥0 := D' ^ 3 / (1 - β) with hK
  refine ⟨a, K / (1 + K), by lia, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    exact lt_add_of_pos_left K one_pos
  intro ν ω _ _ hν hω hAinf u r R hr hR U hUR hU j hsmall
  replace hν : MDoubling D' ν := hν.mono (le_max_left _ _)
  replace hω : MDoubling D' ω := hω.mono (le_max_left _ _)
  have hrad := fun x (hx : x ∈ U) ↦
    exists_radius hν hD1 hlam1 ha hr hR hUR hU hsmall hx
  choose! t ht0 htr htsmall htsat using hrad
  obtain ⟨V, hVU, hVc, hdisj, hcov⟩ := exists_vitali ht0 htr
  set U' := ⋃ x ∈ U, ball x (t x)
  have hUU' : U ⊆ U' := fun x hx ↦ mem_biUnion hx (mem_ball_self (ht0 x hx))
  have hsub : ∀ x ∈ V, ball x (t x) ⊆ U' := fun x hx ↦
    subset_biUnion_of_mem (u := fun x ↦ ball x (t x)) (hVU hx)
  refine ⟨U', isOpen_biUnion fun _ _ ↦ isOpen_ball, hUU', ?_, ?_, ?_⟩
  · refine iUnion₂_subset fun x hx ↦ ball_subset_ball' ?_
    have h1 : dist x u < R := hUR hx
    have h2 : (2⁻¹ : ℝ) ^ (j + 2) * r ≤ 2⁻¹ ^ (j + 1) * r :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)) hr.le
    linarith [htr x hx]
  · have h1 := measure_le_of_saturated hν hU.measurableSet hVc hdisj hcov
      (fun x hx ↦ ht0 x (hVU hx)) (fun x hx ↦ htsat x (hVU hx))
    have h2 : (D' : ℝ≥0∞) ^ 4 ≤ lam * 2 ^ a := by exact_mod_cast ha
    have h3 : (lam : ℝ≥0∞) * ν U' ≤ lam * (2 ^ a * ν U) := by
      rw [← mul_assoc]
      exact h1.trans (by gcongr)
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hlam0.ne')
      ENNReal.coe_ne_top).1 h3
  · have h1 : ((1 - β : ℝ≥0) : ℝ≥0∞) * ω U' ≤ (D' : ℝ≥0∞) ^ 3 * ω (U' \ U) := by
      refine measure_le_measure_diff hω hU.measurableSet hVc hdisj hcov hsub
        fun x hx ↦ ?_
      refine hAinf x (t x) (ht0 x (hVU hx)) _ inter_subset_right
        (hU.measurableSet.inter measurableSet_ball) ((htsmall x (hVU hx)).trans ?_)
      gcongr
      exact min_le_left _ _
    have hβ' : (1 - β : ℝ≥0) ≠ 0 := (tsub_pos_of_lt hβ).ne'
    have h2 : ω U' ≤ K * ω (U' \ U) := by
      rw [hK, ENNReal.coe_div hβ', ENNReal.coe_pow, ← ENNReal.mul_div_right_comm,
        ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hβ'))
          (Or.inl ENNReal.coe_ne_top), mul_comm]
      exact h1
    refine le_div_one_add_mul (measure_mono hUU') h2 ?_
    conv_rhs => rw [← measure_inter_add_sdiff U' hU.measurableSet,
      inter_eq_self_of_subset_right hUU']

/-- **Self-improvement**: the relative `ω`-measure is bounded by a power of the relative
`ν`-measure. -/
theorem exists_rpow_bound (D : ℝ≥0) {α β : ℝ≥0} (hα : 0 < α) (hβ : β < 1) :
    ∃ (A : ℝ≥0) (γ : ℝ), 0 < γ ∧ ∀ (ν ω : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ω],
      MDoubling D ν → MDoubling D ω →
      (∀ (u : X) (r : ℝ), 0 < r → ∀ E ⊆ ball u r, MeasurableSet E →
        ν E ≤ α * ν (ball u r) → ω E ≤ β * ω (ball u r)) →
      ∀ (u : X) (r : ℝ), 0 < r → ∀ E ⊆ ball u r,
        ν (ball u r) ^ γ * ω E ≤ A * ν E ^ γ * ω (ball u r) := by
  obtain ⟨a, q, ha, hq, hstep⟩ := exists_isOpen_enlargement (X := X) D hα hβ
  obtain ⟨γ, hγ, hexp⟩ := exists_exponent hq ha
  set D' : ℝ≥0 := max D 1
  refine ⟨D' * 2 ^ ((a : ℝ) * γ), γ, hγ, ?_⟩
  intro ν ω _ _ hν hω hAinf u r hr E hE
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp [ENNReal.zero_rpow_of_pos hγ]
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · simp
  have hbound : ∀ κ : ℝ≥0∞, κ ≠ 0 → ν (ball u r) ^ γ * ω E
      ≤ ((D' * 2 ^ ((a : ℝ) * γ) : ℝ≥0) : ℝ≥0∞) * (ν E + κ) ^ γ * ω (ball u r) := by
    intro κ hκ
    obtain ⟨W, hEW, hW, hνW⟩ := E.exists_isOpen_le_add ν hκ
    set U := W ∩ ball u r
    have hU : IsOpen U := hW.inter isOpen_ball
    have hEU : E ⊆ U := subset_inter hEW hE
    have hUr : U ⊆ ball u r := inter_subset_right
    have hνU : ν U ≠ 0 := by
      obtain ⟨x, hx⟩ := hEne
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x (hEU hx)
      exact ((hν.measure_ball_pos hν0 x hε).trans_le (measure_mono hεU)).ne'
    have hex : ∃ k : ℕ, ν (ball u r) ≤ 2 ^ (a * (2 * k + 1)) * ν U := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((ν (ball u r)).toNNReal / (ν U).toNNReal)
        (one_lt_two (α := ℝ≥0))
      refine ⟨k, ?_⟩
      have h0 : 0 < (ν U).toNNReal := ENNReal.toNNReal_pos hνU (measure_ne_top _ _)
      have h1 : (ν (ball u r)).toNNReal ≤ 2 ^ (a * (2 * k + 1)) * (ν U).toNNReal :=
        ((div_lt_iff₀ h0).1 (hk.trans_le (pow_le_pow_right₀ one_le_two
          ((by lia : k ≤ 2 * k + 1).trans (Nat.le_mul_of_pos_left _ ha))))).le
      rw [← ENNReal.coe_toNNReal (measure_ne_top ν (ball u r)),
        ← ENNReal.coe_toNNReal (measure_ne_top ν U)]
      exact_mod_cast h1
    set k := Nat.find hex
    obtain ⟨V, -, -, hVball, -, hωV⟩ := exists_iterate (ν := ν) (ω := ω) (q := q) hr
      (fun R hR U₁ h1 h2 j h3 ↦ hstep ν ω hν hω hAinf u r R hr hR U₁ h1 h2 j h3)
      hUr hU k fun i hi ↦ not_le.1 (Nat.find_min hex hi)
    have hV2 : ω V ≤ D' * ω (ball u r) := by
      have h1 : V ⊆ ball u (2 * r) := hVball.trans (ball_subset_ball
        (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hr.le))
      exact (measure_mono h1).trans
        (((hω.mono (le_max_left D 1)).measure_ball_le u 1
        (by rw [pow_one] : 2 * r ≤ 2 ^ 1 * r)).trans_eq (by rw [pow_one]))
    have h1 : ν (ball u r) ^ γ ≤ ((2 : ℝ≥0∞) ^ (a * (2 * k + 1))) ^ γ * ν U ^ γ := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hγ.le]
      exact ENNReal.rpow_le_rpow (Nat.find_spec hex) hγ.le
    have h2 : ν U ≤ ν E + κ := (measure_mono inter_subset_left).trans hνW
    calc ν (ball u r) ^ γ * ω E
        ≤ (((2 : ℝ≥0∞) ^ (a * (2 * k + 1))) ^ γ * ν U ^ γ)
            * ((q : ℝ≥0∞) ^ k * (D' * ω (ball u r))) :=
          mul_le_mul' h1 ((measure_mono hEU).trans (hωV.trans (by gcongr)))
      _ = ((q : ℝ≥0∞) ^ k * ((2 : ℝ≥0∞) ^ (a * (2 * k + 1))) ^ γ)
            * D' * ν U ^ γ * ω (ball u r) := by ring
      _ ≤ (((2 : ℝ≥0) ^ ((a : ℝ) * γ) : ℝ≥0) : ℝ≥0∞) * D' * (ν E + κ) ^ γ * ω (ball u r) := by
          gcongr
          exact hexp k
      _ = ((D' * 2 ^ ((a : ℝ) * γ) : ℝ≥0) : ℝ≥0∞) * (ν E + κ) ^ γ * ω (ball u r) := by
          rw [ENNReal.coe_mul, mul_comm (D' : ℝ≥0∞)]
  have hlim : Filter.Tendsto (fun κ : ℝ≥0∞ ↦
      ((D' * 2 ^ ((a : ℝ) * γ) : ℝ≥0) : ℝ≥0∞) * (ν E + κ) ^ γ * ω (ball u r))
      (nhdsWithin 0 (Ioi 0))
      (nhds (((D' * 2 ^ ((a : ℝ) * γ) : ℝ≥0) : ℝ≥0∞) * ν E ^ γ * ω (ball u r))) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top))
      (Or.inr (measure_ne_top _ _))
    have hc : Continuous fun κ : ℝ≥0∞ ↦ (ν E + κ) ^ γ :=
      ENNReal.continuous_rpow_const.comp (continuous_const.add continuous_id)
    have h := hc.tendsto 0
    rw [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun κ hκ ↦ hbound κ (ne_of_gt hκ))

end ENS
