/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Iteration
public import EquivalentNorms.Slicing

/-!
# The classes `A_∞` and `RH_∞` (M20)

J. Marzo, J. Ortega-Cerdà, *Equivalent norms for polynomials on the sphere*, Definitions 1.6 and
3.2 and the remarks after them.

## Main results

* `ENS.isAInfty_iff_isAInftyRev`: condition (7) is equivalent to the reversed one.
* `ENS.isRelDense_weightMeasure_iff`: for `ω ≠ 0` in `A_∞`, relative density for `ω dσ` and for `σ`
  is the same.
* `ENS.IsRHInfty.isAInfty`: `RH_∞ ⊆ A_∞`.
* `ENS.isRHInfty_iff_forall_reverseHolder`: `RH_∞` is given by the reverse Hölder inequalities with
  a uniform constant.

## Implementation notes

* Both `A_∞` conditions are inequalities without quotients; the powers of `σ(B)` are cancelled by
  `ENS.rpow_mul_le_mul_of_mul_le` and `ENS.le_mul_rpow_of_le_mul`.
* The equivalence of the two conditions uses the self-improvement lemma of
  `EquivalentNorms.Iteration`, with `(ν, ω)` equal to `(σ, ω dσ)` in one direction and to
  `(ω dσ, σ)` in the other one.
* In the arguments the constant `B₀` of `A_∞` is replaced by `max B₀ 1`; this removes the
  degenerate case `B₀ = 0`.
* For the reverse Hölder inequalities the limit `s → ∞` is taken along the integers `s = n`, through
  Markov's inequality.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}
variable {w : Sph d → ℝ≥0}

/-- The measure `ω dσ` of a weight is finite. -/
theorem IsWeight.isFiniteMeasure (hw : IsWeight w) : IsFiniteMeasure (weightMeasure w) :=
  isFiniteMeasure_withDensity hw.lintegral_ne_top

/-- **Reversed form of `A_∞`**: `ω(E) ≤ B₀ (σ(E)/σ(B))^β ω(B)` for `E ⊆ B`, without quotients. -/
def IsAInftyRev (w : Sph d → ℝ≥0) : Prop :=
  ∃ B₀ : ℝ≥0, ∃ β : ℝ, 0 < β ∧ ∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ E ⊆ cap u δ, MeasurableSet E →
    surface d (cap u δ) ^ β * weightMeasure w E ≤
      B₀ * surface d E ^ β * weightMeasure w (cap u δ)

/-- The centre of a geodesic ball of positive radius belongs to it. -/
theorem mem_cap_self (u : Sph d) {δ : ℝ} (hδ : 0 < δ) : u ∈ cap u δ := by
  simpa [cap, geoDist_self] using hδ

private lemma measure_add_sdiff_of_subset {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {B F : Set X} (hF : F ⊆ B) (hFm : MeasurableSet F) : μ F + μ (B \ F) = μ B := by
  rw [measure_add_sdiff hFm.nullMeasurableSet, union_eq_self_of_subset_left hF]

/-- A geodesic ball of positive radius has positive surface measure. -/
theorem surface_cap_ne_zero (u : Sph d) {δ : ℝ} (hδ : 0 < δ) : surface d (cap u δ) ≠ 0 :=
  ((isOpen_cap u δ).measure_pos (surface d) ⟨u, mem_cap_self u hδ⟩).ne'

/-- Cancellation of a power of `s` in an `A_∞` inequality: a lower bound `c s ≤ f` turns
`f ^ β n ≤ B₀ s ^ β m` into `c ^ β n ≤ B₀ m`. -/
theorem rpow_mul_le_mul_of_mul_le {s f n m c B₀ : ℝ≥0∞} {β : ℝ} (hβ : 0 ≤ β) (h0 : s ≠ 0)
    (htop : s ≠ ∞) (hf : c * s ≤ f) (h : f ^ β * n ≤ B₀ * s ^ β * m) : c ^ β * n ≤ B₀ * m := by
  have h0' : s ^ β ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h0, htop]
  refine (ENNReal.mul_le_mul_iff_right h0' (ENNReal.rpow_ne_top_of_nonneg hβ htop)).1 ?_
  calc s ^ β * (c ^ β * n) = (c * s) ^ β * n := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hβ]
        ring
    _ ≤ f ^ β * n := by gcongr
    _ ≤ B₀ * s ^ β * m := h
    _ = s ^ β * (B₀ * m) := by ring

/-- Cancellation of a power of `s` in an `A_∞` inequality: an upper bound `f ≤ c s` turns
`s ^ β m ≤ B₀ f ^ β n` into `m ≤ B₀ c ^ β n`. -/
theorem le_mul_rpow_of_le_mul {s f n m c B₀ : ℝ≥0∞} {β : ℝ} (hβ : 0 ≤ β) (h0 : s ≠ 0)
    (htop : s ≠ ∞) (hf : f ≤ c * s) (h : s ^ β * m ≤ B₀ * f ^ β * n) : m ≤ B₀ * c ^ β * n := by
  have h0' : s ^ β ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h0, htop]
  refine (ENNReal.mul_le_mul_iff_right h0' (ENNReal.rpow_ne_top_of_nonneg hβ htop)).1 (h.trans ?_)
  calc B₀ * f ^ β * n ≤ B₀ * (c * s) ^ β * n := by gcongr
    _ = s ^ β * (B₀ * c ^ β * n) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hβ]
        ring

private theorem exists_scaledCap_eq_cap (u : Sph d) {r : ℝ} (hr : 0 < r) (L : ℕ) :
    ∃ δ, 0 < δ ∧ scaledCap u r L = cap u δ := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨4, by norm_num, ?_⟩
    rw [scaledCap_zero u hr]
    exact (eq_univ_of_forall fun v ↦ (geoDist_le_pi u v).trans_lt Real.pi_lt_four).symm
  · exact ⟨r / L, div_pos hr (by exact_mod_cast hL), scaledCap_eq_cap u r hL⟩

private theorem exists_small_pow (B₀ : ℝ≥0) {β : ℝ} (hβ : 0 < β) :
    ∃ η : ℝ≥0, 0 < η ∧ η < 1 ∧ B₀ * (η : ℝ≥0∞) ^ β ≤ 2⁻¹ := by
  set x : ℝ≥0 := (2 * (B₀ + 1))⁻¹ with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    refine inv_lt_one_of_one_lt₀ ?_
    have : (1 : ℝ≥0) ≤ B₀ + 1 := le_add_self
    calc (1 : ℝ≥0) < 2 * 1 := by norm_num
      _ ≤ 2 * (B₀ + 1) := by gcongr
  refine ⟨x ^ (1 / β), NNReal.rpow_pos hx0, NNReal.rpow_lt_one hx1 (by positivity), ?_⟩
  have h1 : ((x ^ (1 / β) : ℝ≥0) : ℝ≥0∞) ^ β = x := by
    rw [← ENNReal.coe_rpow_of_nonneg _ hβ.le, ← NNReal.rpow_mul, one_div_mul_cancel hβ.ne',
      NNReal.rpow_one]
  rw [h1, ← ENNReal.coe_mul, ← ENNReal.coe_ofNat, ← ENNReal.coe_inv two_ne_zero,
    ENNReal.coe_le_coe, hx, mul_inv, ← mul_assoc, mul_comm B₀, mul_assoc]
  calc (2 : ℝ≥0)⁻¹ * (B₀ * (B₀ + 1)⁻¹) ≤ 2⁻¹ * 1 := by
        gcongr
        exact mul_inv_le_one_of_le₀ le_self_add zero_le
    _ = 2⁻¹ := mul_one _

private theorem IsAInfty.exists_one_le (h : IsAInfty w) :
    ∃ B₀ : ℝ≥0, 1 ≤ B₀ ∧ ∃ β : ℝ, 0 < β ∧ ∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ E ⊆ cap u δ,
      MeasurableSet E → surface d E ^ β * weightMeasure w (cap u δ) ≤
        B₀ * surface d (cap u δ) ^ β * weightMeasure w E := by
  obtain ⟨B₀, β, hβ, h⟩ := h
  refine ⟨max B₀ 1, le_max_right _ _, β, hβ, fun u δ hδ E hE hEm ↦ ?_⟩
  refine (h u δ hδ E hE hEm).trans ?_
  gcongr
  exact le_max_left _ _

/-- An `A_∞` weight defines a doubling measure. -/
theorem IsAInfty.exists_isDoubling (hd : 1 ≤ d) (h : IsAInfty w) :
    ∃ D : ℝ≥0, IsDoubling D (weightMeasure w) := by
  obtain ⟨B₀, β, hβ, h⟩ := h
  obtain ⟨D, hD⟩ := exists_isDoubling_surface hd
  refine ⟨B₀ * D ^ β, fun u δ hδ ↦ ?_⟩
  have hsub : cap u δ ⊆ cap u (2 * δ) := fun v (hv : geoDist u v < δ) ↦
    show geoDist u v < 2 * δ by linarith
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hβ.le]
  exact le_mul_rpow_of_le_mul hβ.le (surface_cap_ne_zero u hδ) (measure_ne_top _ _) (hD u δ hδ)
    (h u (2 * δ) (by positivity) (cap u δ) hsub (isOpen_cap u δ).measurableSet)

/-- The reversed condition implies doubling. -/
theorem IsAInftyRev.exists_isDoubling (hd : 1 ≤ d) (hw : IsWeight w) (h : IsAInftyRev w) :
    ∃ D : ℝ≥0, IsDoubling D (weightMeasure w) := by
  have := hw.isFiniteMeasure
  obtain ⟨B₀, β, hβ, h⟩ := h
  obtain ⟨η, hη, -, hηB⟩ := exists_small_pow B₀ hβ
  obtain ⟨t, ht0, ht1, ht⟩ := exists_surface_cap_diff_le hd hη
  have step : ∀ (u : Sph d) (δ : ℝ), 0 < δ →
      weightMeasure w (cap u δ) ≤ 2 * weightMeasure w (cap u ((1 - t) * δ)) := by
    intro u δ hδ
    set B := cap u δ
    set B' := cap u ((1 - t) * δ)
    have hsub : B' ⊆ B := fun v (hv : geoDist u v < (1 - t) * δ) ↦
      show geoDist u v < δ by nlinarith
    have hBm : MeasurableSet B := (isOpen_cap _ _).measurableSet
    have hB'm : MeasurableSet B' := (isOpen_cap _ _).measurableSet
    have h3 : weightMeasure w (B \ B') ≤ 2⁻¹ * weightMeasure w B :=
      (le_mul_rpow_of_le_mul hβ.le (surface_cap_ne_zero u hδ) (measure_ne_top _ _) (ht u δ hδ)
        (h u δ hδ (B \ B') sdiff_subset (hBm.diff hB'm))).trans (by gcongr)
    have h4 : weightMeasure w B = weightMeasure w B' + weightMeasure w (B \ B') :=
      (measure_add_sdiff_of_subset _ hsub hB'm).symm
    have h5 : weightMeasure w B / 2 + weightMeasure w B / 2 ≤
        weightMeasure w B' + weightMeasure w B / 2 := by
      rw [ENNReal.add_halves]
      refine h4.le.trans ?_
      gcongr
      rwa [ENNReal.div_eq_inv_mul]
    have h6 := (ENNReal.add_le_add_iff_right
      (ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero)).1 h5
    rw [ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top] at h6
    rwa [mul_comm]
  have iter : ∀ (k : ℕ) (u : Sph d) (δ : ℝ), 0 < δ →
      weightMeasure w (cap u δ) ≤ 2 ^ k * weightMeasure w (cap u ((1 - t) ^ k * δ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro u δ hδ
      have hpos : 0 < (1 - t) ^ k * δ := mul_pos (pow_pos (by linarith) _) hδ
      refine (ih u δ hδ).trans ?_
      rw [pow_succ (2 : ℝ≥0∞), pow_succ' (1 - t), mul_assoc (2 ^ k : ℝ≥0∞), mul_assoc (1 - t)]
      gcongr
      exact step u _ hpos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 2⁻¹ by norm_num)
    (show 1 - t < 1 by linarith)
  refine ⟨2 ^ k, fun u δ hδ ↦ ?_⟩
  refine (iter k u (2 * δ) (by positivity)).trans ?_
  rw [ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr
  intro v (hv : geoDist u v < (1 - t) ^ k * (2 * δ))
  have : (1 - t) ^ k * (2 * δ) ≤ δ := by nlinarith
  exact lt_of_lt_of_le hv this

/-- A weight of the class `RH_∞` satisfies the reversed condition with exponent `1`. -/
theorem IsRHInfty.isAInftyRev (h : IsRHInfty w) : IsAInftyRev w := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, 1, one_pos, fun u δ hδ E hE hEm ↦ ?_⟩
  simp only [ENNReal.rpow_one]
  have h1 : ∀ᵐ v ∂(surface d).restrict E,
      surface d (cap u δ) * w v ≤ C * weightMeasure w (cap u δ) :=
    ae_restrict_of_ae_restrict_of_subset hE (h u δ hδ)
  have h2 := lintegral_mono_ae h1
  rw [lintegral_const_mul' _ _ (measure_ne_top _ _), setLIntegral_const] at h2
  rw [weightMeasure, withDensity_apply _ hEm, ← weightMeasure]
  calc _ ≤ _ := h2
    _ = _ := by ring

/-- Relative density for `σ` implies relative density for an `A_∞` weight, for one set and one
degree. -/
theorem IsAInfty.exists_denseBound (h : IsAInfty w) (r : ℝ) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ ρ' : ℝ≥0, 0 < ρ' ∧ ∀ (L : ℕ) (E : Set (Sph d)), MeasurableSet E →
      DenseBound (surface d) r ρ L E → DenseBound (weightMeasure w) r ρ' L E := by
  obtain ⟨B₀, hB₀, β, hβ, h⟩ := h.exists_one_le
  have hB0 : B₀ ≠ 0 := (zero_lt_one.trans_le hB₀).ne'
  refine ⟨ρ ^ β / B₀, div_pos (NNReal.rpow_pos hρ) (pos_iff_ne_zero.2 hB0),
    fun L E hE hden u ↦ ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · have : scaledCap u r L = ∅ := by
      refine eq_empty_of_forall_notMem fun v (hv : (L : ℝ) * geoDist u v < r) ↦ ?_
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (geoDist_nonneg u v)
      linarith
    simp [this]
  obtain ⟨δ, hδ, hcap⟩ := exists_scaledCap_eq_cap u hr L
  have hden' := hden u
  rw [hcap] at hden' ⊢
  have h3 : (ρ : ℝ≥0∞) ^ β * weightMeasure w (cap u δ) ≤
      B₀ * weightMeasure w (E ∩ cap u δ) :=
    rpow_mul_le_mul_of_mul_le hβ.le (surface_cap_ne_zero u hδ) (measure_ne_top _ _) hden'
      (h u δ hδ (E ∩ cap u δ) inter_subset_right (hE.inter (isOpen_cap _ _).measurableSet))
  rw [ENNReal.coe_div hB0, ENNReal.coe_rpow_of_nonneg _ hβ.le, ENNReal.div_eq_inv_mul,
    mul_assoc]
  exact (ENNReal.inv_mul_le_iff (by exact_mod_cast hB0) ENNReal.coe_ne_top).2 h3

/-- Under `A_∞`, a part of a ball with at most half of the surface measure has at most the
proportion `1 - 2 ^ (-β) / B₀` of the `ω`-measure. -/
private lemma weightMeasure_le_of_surface_le [IsFiniteMeasure (weightMeasure w)] {B₀ : ℝ≥0}
    (hB0 : B₀ ≠ 0) {β : ℝ} (hβ : 0 < β) {u : Sph d} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ E ⊆ cap u δ, MeasurableSet E → surface d E ^ β * weightMeasure w (cap u δ) ≤
      B₀ * surface d (cap u δ) ^ β * weightMeasure w E)
    {F : Set (Sph d)} (hF : F ⊆ cap u δ) (hFm : MeasurableSet F)
    (hsmall : surface d F ≤ (2⁻¹ : ℝ≥0) * surface d (cap u δ)) :
    weightMeasure w F ≤ (1 - 2⁻¹ ^ β / B₀ : ℝ≥0) * weightMeasure w (cap u δ) := by
  set B := cap u δ
  have hBm : MeasurableSet B := (isOpen_cap _ _).measurableSet
  have h1 : 2⁻¹ * surface d B ≤ surface d (B \ F) := by
    have h2 : surface d B / 2 + surface d B / 2 ≤ surface d B / 2 + surface d (B \ F) := by
      rw [ENNReal.add_halves]
      refine (measure_add_sdiff_of_subset (surface d) hF hFm).ge.trans ?_
      gcongr
      rwa [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ← ENNReal.div_eq_inv_mul] at hsmall
    rw [← ENNReal.div_eq_inv_mul]
    exact (ENNReal.add_le_add_iff_left
      (ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero)).1 h2
  have h3 : (2⁻¹ : ℝ≥0∞) ^ β * weightMeasure w B ≤ B₀ * weightMeasure w (B \ F) :=
    rpow_mul_le_mul_of_mul_le hβ.le (surface_cap_ne_zero u hδ) (measure_ne_top _ _) h1
      (h (B \ F) sdiff_subset (hBm.diff hFm))
  have h4 : ((2⁻¹ ^ β / B₀ : ℝ≥0) : ℝ≥0∞) * weightMeasure w B ≤ weightMeasure w (B \ F) := by
    rw [ENNReal.coe_div hB0, ENNReal.coe_rpow_of_nonneg _ hβ.le,
      ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ENNReal.div_eq_inv_mul, mul_assoc]
    exact (ENNReal.inv_mul_le_iff (by exact_mod_cast hB0) ENNReal.coe_ne_top).2 h3
  rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.sub_mul fun _ _ ↦ measure_ne_top _ _, one_mul]
  refine ENNReal.le_sub_of_add_le_right
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) ?_
  refine le_trans ?_ (measure_add_sdiff_of_subset (weightMeasure w) hF hFm).le
  gcongr

/-- Condition (7) implies the reversed condition. -/
private lemma IsAInfty.isAInftyRev (hd : 1 ≤ d) (hw : IsWeight w) (hA : IsAInfty w) :
    IsAInftyRev w := by
  have := hw.isFiniteMeasure
  obtain ⟨Dσ, hDσ⟩ := exists_mDoubling_surface (d := d) hd
  obtain ⟨Dω, hDω⟩ := hA.exists_isDoubling hd
  obtain ⟨B₀, hB₀, β, hβ, h⟩ := hA.exists_one_le
  have hB0 : B₀ ≠ 0 := (zero_lt_one.trans_le hB₀).ne'
  have hc0 : (0 : ℝ≥0) < 2⁻¹ ^ β / B₀ :=
    div_pos (NNReal.rpow_pos (by norm_num)) (pos_iff_ne_zero.2 hB0)
  obtain ⟨A, γ, hγ, H⟩ := exists_rpow_bound (X := Sph d) (max Dσ (Dω ^ 2))
    (α := 2⁻¹) (β := 1 - 2⁻¹ ^ β / B₀) (by norm_num) (tsub_lt_self one_pos hc0)
  refine ⟨A, γ, hγ, fun u δ hδ E hE _ ↦ ?_⟩
  obtain ⟨δ', hδ', hb⟩ := exists_cap_eq_ball (d := d) hδ
  rw [hb u] at hE ⊢
  refine H (surface d) (weightMeasure w) (hDσ.mono (le_max_left _ _))
    (hDω.mDoubling.mono (le_max_right _ _)) (fun v r hr F hF hFm hsmall ↦ ?_) u δ' hδ' E hE
  obtain ⟨r', hr', hcap⟩ := exists_ball_eq_cap (d := d) hr
  rw [hcap v] at hF hsmall ⊢
  exact weightMeasure_le_of_surface_le hB0 hβ hr' (h v r' hr') hF hFm hsmall

/-- Under the reversed condition, a part of a ball with at most a quarter of the `ω`-measure has at
most the proportion `1 - η` of the surface measure, where `B₀ η ^ β ≤ 1 / 2`. -/
private lemma surface_le_of_weightMeasure_le [IsFiniteMeasure (weightMeasure w)] {B₀ η : ℝ≥0}
    {β : ℝ} (hβ : 0 < β) (hη1 : η ≤ 1) (hηB : B₀ * (η : ℝ≥0∞) ^ β ≤ 2⁻¹) {u : Sph d} {δ : ℝ}
    (hδ : 0 < δ) (hpos : weightMeasure w (cap u δ) ≠ 0)
    (h : ∀ E ⊆ cap u δ, MeasurableSet E → surface d (cap u δ) ^ β * weightMeasure w E ≤
      B₀ * surface d E ^ β * weightMeasure w (cap u δ))
    {F : Set (Sph d)} (hF : F ⊆ cap u δ) (hFm : MeasurableSet F)
    (hsmall : weightMeasure w F ≤ (4⁻¹ : ℝ≥0) * weightMeasure w (cap u δ)) :
    surface d F ≤ (1 - η : ℝ≥0) * surface d (cap u δ) := by
  set B := cap u δ
  have hBm : MeasurableSet B := (isOpen_cap _ _).measurableSet
  by_contra hcon
  rw [not_le] at hcon
  have h1 : surface d (B \ F) ≤ η * surface d B := by
    have h2 : surface d F + surface d (B \ F) ≤ surface d F + η * surface d B := by
      refine (measure_add_sdiff_of_subset (surface d) hF hFm).le.trans ?_
      calc surface d B = ((1 - η : ℝ≥0) : ℝ≥0∞) * surface d B + η * surface d B := by
            rw [← add_mul, ← ENNReal.coe_add, tsub_add_cancel_of_le hη1, ENNReal.coe_one,
              one_mul]
        _ ≤ _ := by gcongr
    exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).1 h2
  have h4 : weightMeasure w (B \ F) ≤ 2⁻¹ * weightMeasure w B :=
    (le_mul_rpow_of_le_mul hβ.le (surface_cap_ne_zero u hδ) (measure_ne_top _ _) h1
      (h (B \ F) sdiff_subset (hBm.diff hFm))).trans (by gcongr)
  have h5 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) hsmall
  have h6 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) (measure_ne_top _ _)) h4
  have h7 := congrArg ENNReal.toReal (measure_add_sdiff_of_subset (weightMeasure w) hF hFm)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h7
  have h8 := ENNReal.toReal_pos hpos (measure_ne_top _ _)
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h5 h6
  linarith

/-- The reversed condition implies condition (7). -/
private lemma IsAInftyRev.isAInfty (hd : 1 ≤ d) (hw : IsWeight w) (hR : IsAInftyRev w) :
    IsAInfty w := by
  have := hw.isFiniteMeasure
  rcases eq_or_ne (weightMeasure w) 0 with hw0 | hw0
  · exact ⟨0, 1, one_pos, fun u δ _ E _ _ ↦ by simp [hw0]⟩
  obtain ⟨Dσ, hDσ⟩ := exists_mDoubling_surface (d := d) hd
  obtain ⟨Dω, hDω⟩ := hR.exists_isDoubling hd hw
  obtain ⟨B₀, β, hβ, h⟩ := hR
  obtain ⟨η, hη, hη1, hηB⟩ := exists_small_pow B₀ hβ
  obtain ⟨A, γ, hγ, H⟩ := exists_rpow_bound (X := Sph d) (max Dσ (Dω ^ 2))
    (α := 4⁻¹) (β := 1 - η) (by norm_num) (tsub_lt_self one_pos hη)
  have hγ' : (0 : ℝ) ≤ 1 / γ := by positivity
  refine ⟨A ^ (1 / γ), 1 / γ, by positivity, fun u δ hδ E hE _ ↦ ?_⟩
  obtain ⟨δ', hδ', hb⟩ := exists_cap_eq_ball (d := d) hδ
  rw [hb u] at hE ⊢
  have key : weightMeasure w (ball u δ') ^ γ * surface d E ≤
      A * weightMeasure w E ^ γ * surface d (ball u δ') := by
    refine H (weightMeasure w) (surface d) (hDω.mDoubling.mono (le_max_right _ _))
      (hDσ.mono (le_max_left _ _)) (fun v r hr F hF hFm hsmall ↦ ?_) u δ' hδ' E hE
    have hpos : 0 < weightMeasure w (ball v r) := hDω.mDoubling.measure_ball_pos hw0 v hr
    obtain ⟨r', hr', hcap⟩ := exists_ball_eq_cap (d := d) hr
    rw [hcap v] at hF hsmall hpos ⊢
    exact surface_le_of_weightMeasure_le hβ hη1.le hηB hr' hpos.ne' (h v r' hr') hF hFm hsmall
  have h9 := ENNReal.rpow_le_rpow key hγ'
  have hγγ : γ * (1 / γ) = 1 := mul_one_div_cancel hγ.ne'
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hγ', ← ENNReal.rpow_mul, hγγ,
    ENNReal.rpow_one] at h9
  rw [ENNReal.coe_rpow_of_nonneg _ hγ', mul_comm (surface d E ^ (1 / γ))]
  refine h9.trans_eq ?_
  ring

/-- **Remark after Definition 1.6**: condition (7) is equivalent to the reversed one. -/
theorem isAInfty_iff_isAInftyRev (hd : 1 ≤ d) (hw : IsWeight w) :
    IsAInfty w ↔ IsAInftyRev w :=
  ⟨IsAInfty.isAInftyRev hd hw, IsAInftyRev.isAInfty hd hw⟩

/-- `RH_∞ ⊆ A_∞`. -/
theorem IsRHInfty.isAInfty (hd : 1 ≤ d) (hw : IsWeight w) (h : IsRHInfty w) : IsAInfty w :=
  (isAInfty_iff_isAInftyRev hd hw).2 h.isAInftyRev

/-- **Remark after Definition 1.6**: for a weight `ω ≠ 0` of the class `A_∞`, relative density for
`ω dσ` is the same as relative density for `σ`. -/
theorem isRelDense_weightMeasure_iff (hd : 1 ≤ d) (hw : IsWeight w) (h : IsAInfty w)
    (h0 : weightMeasure w ≠ 0) {E : ℕ → Set (Sph d)} (hE : ∀ L, MeasurableSet (E L)) :
    IsRelDense (weightMeasure w) E ↔ IsRelDense (surface d) E := by
  have := hw.isFiniteMeasure
  constructor
  · rintro ⟨r, hr, ρ, hρ, hden⟩
    obtain ⟨Dω, hDω⟩ := h.exists_isDoubling hd
    obtain ⟨B₀, β, hβ, hR⟩ := (isAInfty_iff_isAInftyRev hd hw).1 h
    set B₁ : ℝ≥0 := max B₀ 1
    have hB1 : B₁ ≠ 0 := (zero_lt_one.trans_le (le_max_right B₀ 1)).ne'
    refine ⟨r, hr, (ρ / B₁) ^ (1 / β),
      NNReal.rpow_pos (div_pos hρ (pos_iff_ne_zero.2 hB1)), fun L u ↦ ?_⟩
    obtain ⟨δ, hδ, hcap⟩ := exists_scaledCap_eq_cap u hr L
    have hden' := hden L u
    rw [hcap] at hden' ⊢
    set B := cap u δ with hB
    have hpos : weightMeasure w B ≠ 0 := by
      obtain ⟨δ', hδ', hb⟩ := exists_cap_eq_ball (d := d) hδ
      rw [hB, hb u]
      exact (hDω.mDoubling.measure_ball_pos h0 u hδ').ne'
    have h1 := hR u δ hδ (E L ∩ B) inter_subset_right
      ((hE L).inter (isOpen_cap _ _).measurableSet)
    have h2 : (ρ : ℝ≥0∞) * surface d B ^ β ≤ B₁ * surface d (E L ∩ B) ^ β := by
      refine (ENNReal.mul_le_mul_iff_left hpos (measure_ne_top _ _)).1 ?_
      calc (ρ : ℝ≥0∞) * surface d B ^ β * weightMeasure w B
          = surface d B ^ β * (ρ * weightMeasure w B) := by ring
        _ ≤ surface d B ^ β * weightMeasure w (E L ∩ B) := by gcongr
        _ ≤ B₀ * surface d (E L ∩ B) ^ β * weightMeasure w B := h1
        _ ≤ _ := by
          gcongr
          exact le_max_left _ _
    have hβ' : (0 : ℝ) ≤ 1 / β := by positivity
    have hββ : β * (1 / β) = 1 := mul_one_div_cancel hβ.ne'
    have h3 : ((ρ / B₁ : ℝ≥0) : ℝ≥0∞) * surface d B ^ β ≤ surface d (E L ∩ B) ^ β := by
      rw [ENNReal.coe_div hB1, ENNReal.div_eq_inv_mul, mul_assoc]
      exact (ENNReal.inv_mul_le_iff (by exact_mod_cast hB1) ENNReal.coe_ne_top).2 h2
    have h4 := ENNReal.rpow_le_rpow h3 hβ'
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hβ', ← ENNReal.rpow_mul, hββ,
      ENNReal.rpow_one] at h4
    rwa [ENNReal.coe_rpow_of_nonneg _ hβ']
  · rintro ⟨r, hr, ρ, hρ, hden⟩
    obtain ⟨ρ', hρ', H⟩ := h.exists_denseBound r hρ
    exact ⟨r, hr, ρ', hρ', fun L ↦ H L (E L) (hE L) (hden L)⟩

/-- An a.e. bound of `f` bounds all its normalised `L^s` means. -/
private lemma rpow_average_le_of_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {K : ℝ≥0∞} (h : ∀ᵐ x ∂μ, f x ≤ K) {s : ℝ} (hs : 0 < s) :
    ((μ univ)⁻¹ * ∫⁻ x, f x ^ s ∂μ) ^ (1 / s) ≤ K := by
  have h1 : ∫⁻ x, f x ^ s ∂μ ≤ K ^ s * μ univ := by
    rw [← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [h] with x hx
    exact ENNReal.rpow_le_rpow hx hs.le
  rw [one_div, ENNReal.rpow_inv_le_iff hs, mul_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul h1

/-- If all the normalised `L^s` means of `f`, `s > 1`, are at most `K`, then `f ≤ K` a.e. -/
private lemma ae_le_of_forall_rpow_average_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ≥0∞} (hf : Measurable f) {K : ℝ≥0∞}
    (h : ∀ s : ℝ, 1 < s → ((μ univ)⁻¹ * ∫⁻ x, f x ^ s ∂μ) ^ (1 / s) ≤ K) :
    ∀ᵐ x ∂μ, f x ≤ K := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have h0 : μ univ ≠ 0 := Measure.measure_univ_ne_zero.2 hμ
  refine (ae_le_const_iff_forall_gt_measure_zero f K).2 fun b hb ↦ ?_
  obtain ⟨l, hKl, hlb⟩ := exists_between hb
  refine measure_mono_null (t := {x | l ≤ f x}) (fun x (hx : b ≤ f x) ↦ hlb.le.trans hx) ?_
  have hltop : l ≠ ∞ := (hlb.trans_le le_top).ne
  have hl0 : l ≠ 0 := (zero_le.trans_lt hKl).ne'
  -- Markov's inequality for `f ^ n`
  have hn : ∀ n : ℕ, 2 ≤ n → μ {x | l ≤ f x} ≤ (K / l) ^ n * μ univ := by
    intro n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have h1 := h n hn1
    rw [one_div, ENNReal.rpow_inv_le_iff (by positivity)] at h1
    simp only [ENNReal.rpow_natCast] at h1
    rw [ENNReal.inv_mul_le_iff h0 (measure_ne_top _ _)] at h1
    have h2 : l ^ n * μ {x | l ≤ f x} ≤ K ^ n * μ univ := by
      rw [mul_comm (K ^ n)]
      refine le_trans ?_ h1
      refine le_trans ?_ (mul_meas_ge_le_lintegral₀ (hf.pow_const n).aemeasurable (l ^ n))
      exact mul_le_mul' le_rfl (measure_mono fun x (hx : l ≤ f x) ↦ pow_le_pow_left hx n)
    rw [ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow, mul_assoc]
    exact (ENNReal.mul_le_iff_le_inv (pow_ne_zero n hl0) (ENNReal.pow_ne_top hltop)).1 h2
  have hlt : K / l < 1 := ENNReal.div_lt_of_lt_mul (by rwa [one_mul])
  have hlim := ENNReal.Tendsto.mul_const (b := μ univ)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) (Or.inr (measure_ne_top _ _))
  rw [zero_mul] at hlim
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨2, hn⟩))

/-- **Reverse Hölder inequalities, with the constant**: (13) holds with the constant `C` if and only
if the reverse Hölder inequality holds for all `s > 1` with the same constant `C`. -/
theorem forall_ae_le_iff_forall_reverseHolder (hw : IsWeight w) (C : ℝ≥0) :
    (∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ᵐ v ∂(surface d).restrict (cap u δ),
      surface d (cap u δ) * w v ≤ C * weightMeasure w (cap u δ)) ↔
    ∀ s : ℝ, 1 < s → ∀ (u : Sph d) (δ : ℝ), 0 < δ →
      ((surface d (cap u δ))⁻¹ * ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ^ s ∂(surface d)) ^ (1 / s) ≤
        C * ((surface d (cap u δ))⁻¹ * ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ∂(surface d)) := by
  have := hw.isFiniteMeasure
  have hI : ∀ (u : Sph d) (δ : ℝ),
      ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ∂(surface d) = weightMeasure w (cap u δ) := fun u δ ↦
    (withDensity_apply _ (isOpen_cap u δ).measurableSet).symm
  have hpt : ∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ x : ℝ≥0∞,
      surface d (cap u δ) * x ≤ C * weightMeasure w (cap u δ) ↔
        x ≤ C * ((surface d (cap u δ))⁻¹ * weightMeasure w (cap u δ)) := by
    intro u δ hδ x
    rw [mul_left_comm]
    exact ENNReal.mul_le_iff_le_inv (surface_cap_ne_zero u hδ) (measure_ne_top _ _)
  simp only [hI]
  constructor
  · intro h s hs u δ hδ
    have h1 := rpow_average_le_of_ae_le (μ := (surface d).restrict (cap u δ))
      (f := fun v ↦ (w v : ℝ≥0∞)) ((h u δ hδ).mono fun v hv ↦ (hpt u δ hδ _).1 hv)
      (zero_lt_one.trans hs)
    rwa [Measure.restrict_apply_univ] at h1
  · intro h u δ hδ
    have h1 := ae_le_of_forall_rpow_average_le (μ := (surface d).restrict (cap u δ))
      (f := fun v ↦ (w v : ℝ≥0∞)) hw.measurable.coe_nnreal_ennreal
      (K := C * ((surface d (cap u δ))⁻¹ * weightMeasure w (cap u δ))) fun s hs ↦ by
        rw [Measure.restrict_apply_univ]
        exact h s hs u δ hδ
    exact h1.mono fun v hv ↦ (hpt u δ hδ _).2 hv

/-- **Reverse Hölder inequalities** (after Definition 3.2): `ω ∈ RH_∞` if and only if the reverse
Hölder inequality `(σ(B)⁻¹ ∫_B ω^s)^{1/s} ≤ C σ(B)⁻¹ ∫_B ω` holds for all `s > 1` with a constant
`C` independent of `s`. -/
theorem isRHInfty_iff_forall_reverseHolder (hw : IsWeight w) :
    IsRHInfty w ↔ ∃ C : ℝ≥0, ∀ s : ℝ, 1 < s → ∀ (u : Sph d) (δ : ℝ), 0 < δ →
      ((surface d (cap u δ))⁻¹ * ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ^ s ∂(surface d)) ^ (1 / s) ≤
        C * ((surface d (cap u δ))⁻¹ * ∫⁻ v in cap u δ, (w v : ℝ≥0∞) ∂(surface d)) :=
  exists_congr fun C ↦ forall_ae_le_iff_forall_reverseHolder hw C

end ENS
