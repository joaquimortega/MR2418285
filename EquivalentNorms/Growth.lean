/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Geodesic

/-!
# Growth of doubling measures (M19): inequality (4)

## Implementation notes

* The doubling constant is first replaced by `D₁ = max D 1`, so that the cases `μ = 0` and
  `D = 0` need no separate argument.
* The hypothesis `[IsFiniteMeasure μ]` of `exists_growth` is not needed by the proof: inequality
  (4) holds for every doubling measure.
* The constants are `A = 2 D₁` and `γ = log₂ D₁ + 1 / log₃ (1 + D₁⁻²)`.
* NOTEBOOK: the lower bound of inequality (4) is false, as printed, for `r > π`; see
  `growth_printed_false`, proved with `r' = 4` and `r = 4 (A + 2)^γ` (no limit needed).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- The doubling constant of geodesic balls may be increased. -/
private theorem isDoubling_mono {D D' : ℝ≥0} {μ : Measure (Sph d)} (h : IsDoubling D μ)
    (hD : D ≤ D') : IsDoubling D' μ := fun u δ hδ ↦
  (h u δ hδ).trans (by gcongr)

/-- Iterated doubling for geodesic balls. -/
private theorem measure_cap_le_pow {D : ℝ≥0} {μ : Measure (Sph d)} (h : IsDoubling D μ)
    (u : Sph d) {r' : ℝ} (hr' : 0 < r') (k : ℕ) :
    μ (cap u (2 ^ k * r')) ≤ (D : ℝ≥0∞) ^ k * μ (cap u r') := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (h u _ (by positivity)).trans (by gcongr)

/-- A reverse doubling inequality: the cap of radius `r ≤ π` also contains a second cap of radius
`r / 3`, disjoint from the concentric one. -/
private theorem mul_measure_cap_third_le (hd : 1 ≤ d) {D : ℝ≥0} (hD : 1 ≤ D)
    {μ : Measure (Sph d)} (h : IsDoubling D μ) (u : Sph d) {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ Real.pi) :
    ((1 + (D ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) * μ (cap u (r / 3)) ≤ μ (cap u r) := by
  obtain ⟨y, hy⟩ := exists_geoDist_eq_of_le_pi hd u (s := 2 * r / 3) (by positivity)
    (by linarith)
  have hsub : cap y (r / 3) ⊆ cap u r := fun v hv ↦ by
    change geoDist y v < r / 3 at hv
    change geoDist u v < r
    linarith [geoDist_triangle u y v]
  have hsub' : cap u (r / 3) ⊆ cap u r := fun v hv ↦ by
    change geoDist u v < r / 3 at hv
    change geoDist u v < r
    linarith
  have hdisj : Disjoint (cap u (r / 3)) (cap y (r / 3)) := by
    refine disjoint_left.2 fun v hu hv ↦ ?_
    change geoDist u v < r / 3 at hu
    change geoDist y v < r / 3 at hv
    rw [geoDist_comm] at hv
    linarith [geoDist_triangle u v y]
  have hbig : cap u (r / 3) ⊆ cap y (2 * (2 * (r / 3))) := fun v hv ↦ by
    change geoDist u v < r / 3 at hv
    change geoDist y v < 2 * (2 * (r / 3))
    have := geoDist_triangle y u v
    rw [geoDist_comm y u] at this
    linarith
  have hD0 : D ^ 2 ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le hD).ne'
  have h4 : μ (cap u (r / 3)) ≤ (D ^ 2 : ℝ≥0) * μ (cap y (r / 3)) := by
    refine (measure_mono hbig).trans ((h y _ (by positivity)).trans ?_)
    rw [ENNReal.coe_pow, sq, mul_assoc]
    gcongr
    exact h y _ (by positivity)
  have h5 : (((D ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) * μ (cap u (r / 3)) ≤ μ (cap y (r / 3)) := by
    rw [ENNReal.coe_inv hD0, ENNReal.inv_mul_le_iff (by exact_mod_cast hD0) ENNReal.coe_ne_top]
    exact h4
  rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
  refine (add_le_add le_rfl h5).trans ?_
  rw [← measure_union hdisj (isOpen_cap y _).measurableSet]
  exact measure_mono (union_subset hsub' hsub)

/-- **Inequality (4)**: for a doubling measure and `0 < r' ≤ r ≤ π`,
`(r/r')^{1/γ} ≲ μ(B(u, r)) / μ(B(u, r')) ≲ (r/r')^γ` with constants that depend only on the doubling
constant. -/
theorem exists_growth (hd : 1 ≤ d) (D : ℝ≥0) : ∃ (A : ℝ≥0) (γ : ℝ), 0 < γ ∧
    ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], IsDoubling D μ → ∀ (u : Sph d) (r r' : ℝ),
      0 < r' → r' ≤ r → μ (cap u r) ≤ A * ENNReal.ofReal ((r / r') ^ γ) * μ (cap u r') ∧
        (r ≤ Real.pi → ENNReal.ofReal ((r / r') ^ (1 / γ)) * μ (cap u r') ≤ A * μ (cap u r)) := by
  set D₁ : ℝ≥0 := max D 1
  have hD1 : 1 ≤ D₁ := le_max_right _ _
  have hD1r : (1 : ℝ) ≤ D₁ := by exact_mod_cast hD1
  set q : ℝ≥0 := 1 + (D₁ ^ 2)⁻¹ with hq
  have hq1 : 1 < q := lt_add_of_pos_right 1
    (inv_pos.2 (pow_pos (zero_lt_one.trans_le hD1) 2))
  have hq1r : (1 : ℝ) < q := by exact_mod_cast hq1
  have hq2 : q ≤ 2 := by
    rw [hq, show (2 : ℝ≥0) = 1 + 1 by norm_num]
    gcongr
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hD1)
  set α := Real.logb 2 D₁ with hα
  set β := Real.logb 3 q with hβ
  have hα0 : 0 ≤ α := Real.logb_nonneg one_lt_two hD1r
  have hβ0 : 0 < β := Real.logb_pos (by norm_num) hq1r
  have hγ : 0 < α + β⁻¹ := add_pos_of_nonneg_of_pos hα0 (inv_pos.2 hβ0)
  refine ⟨2 * D₁, α + β⁻¹, hγ, fun μ _ hμ u r r' hr' hrr ↦ ?_⟩
  have h : IsDoubling D₁ μ := isDoubling_mono hμ (le_max_left _ _)
  have hx : 1 ≤ r / r' := (one_le_div hr').2 hrr
  have hx0 : 0 < r / r' := zero_lt_one.trans_le hx
  constructor
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx one_lt_two
    have hr2 : r ≤ 2 ^ (n + 1) * r' := ((div_lt_iff₀ hr').1 hn2).le
    have hreal : (D₁ : ℝ) ^ (n + 1) ≤ 2 * D₁ * (r / r') ^ (α + β⁻¹) := by
      have h1 : (D₁ : ℝ) ^ n ≤ (r / r') ^ α := by
        calc (D₁ : ℝ) ^ n = ((2 : ℝ) ^ α) ^ n := by
              rw [hα, Real.rpow_logb two_pos (by norm_num) (by linarith)]
          _ = ((2 : ℝ) ^ n) ^ α := Real.rpow_pow_comm zero_le_two _ _
          _ ≤ (r / r') ^ α := by gcongr
      have h2 : (r / r') ^ α ≤ (r / r') ^ (α + β⁻¹) :=
        Real.rpow_le_rpow_of_exponent_le hx (le_add_of_nonneg_right (inv_nonneg.2 hβ0.le))
      calc (D₁ : ℝ) ^ (n + 1) = D₁ * D₁ ^ n := pow_succ' _ _
        _ ≤ 2 * D₁ * (r / r') ^ (α + β⁻¹) := by
          gcongr
          · linarith
          · exact h1.trans h2
    have hc : (D₁ : ℝ≥0∞) ^ (n + 1) ≤
        ((2 * D₁ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((r / r') ^ (α + β⁻¹)) := by
      rw [ENNReal.ofReal, ← ENNReal.coe_mul, ← ENNReal.coe_pow, ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ (Real.rpow_nonneg hx0.le _)]
      exact hreal
    calc μ (cap u r) ≤ μ (cap u (2 ^ (n + 1) * r')) :=
          measure_mono fun v hv ↦ lt_of_lt_of_le hv hr2
      _ ≤ (D₁ : ℝ≥0∞) ^ (n + 1) * μ (cap u r') := measure_cap_le_pow h u hr' _
      _ ≤ _ := by gcongr
  · intro hrπ
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 3)
    have hiter : ∀ j : ℕ, 3 ^ j * r' ≤ Real.pi →
        (q : ℝ≥0∞) ^ j * μ (cap u r') ≤ μ (cap u (3 ^ j * r')) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have hj' : (3 : ℝ) ^ j * r' ≤ Real.pi := by
          refine le_trans ?_ hj
          gcongr
          · norm_num
          · exact j.le_succ
        have hstep := mul_measure_cap_third_le hd hD1 h u
          (r := 3 ^ (j + 1) * r') (by positivity) hj
        rw [show (3 : ℝ) ^ (j + 1) * r' / 3 = 3 ^ j * r' by ring] at hstep
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_right (ih hj') _).trans hstep
    have h3 : (3 : ℝ) ^ k * r' ≤ r := (le_div_iff₀ hr').1 hk1
    have hreal : (r / r') ^ (1 / (α + β⁻¹)) ≤ 2 * D₁ * (q : ℝ) ^ k := by
      have he : 1 / (α + β⁻¹) ≤ β := by
        rw [one_div]
        exact inv_le_of_inv_le₀ hβ0 (le_add_of_nonneg_left hα0)
      calc (r / r') ^ (1 / (α + β⁻¹)) ≤ (r / r') ^ β := Real.rpow_le_rpow_of_exponent_le hx he
        _ ≤ ((3 : ℝ) ^ (k + 1)) ^ β := by gcongr
        _ = (q : ℝ) ^ (k + 1) := by
          rw [← Real.rpow_pow_comm (by norm_num), hβ,
            Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
        _ = q * (q : ℝ) ^ k := pow_succ' _ _
        _ ≤ 2 * D₁ * (q : ℝ) ^ k := by
          gcongr
          have : (q : ℝ) ≤ 2 := by exact_mod_cast hq2
          linarith
    have hc : ENNReal.ofReal ((r / r') ^ (1 / (α + β⁻¹))) ≤
        ((2 * D₁ : ℝ≥0) : ℝ≥0∞) * (q : ℝ≥0∞) ^ k := by
      rw [ENNReal.ofReal, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ (Real.rpow_nonneg hx0.le _)]
      exact hreal
    calc ENNReal.ofReal ((r / r') ^ (1 / (α + β⁻¹))) * μ (cap u r')
        ≤ ((2 * D₁ : ℝ≥0) : ℝ≥0∞) * (q : ℝ≥0∞) ^ k * μ (cap u r') := by gcongr
      _ = ((2 * D₁ : ℝ≥0) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ k * μ (cap u r')) := mul_assoc _ _ _
      _ ≤ ((2 * D₁ : ℝ≥0) : ℝ≥0∞) * μ (cap u r) := by
        gcongr
        exact (hiter k (h3.trans hrπ)).trans (measure_mono fun v hv ↦ lt_of_lt_of_le hv h3)

/-- The lower bound in (4), printed for all `r > r'`, fails for `r > π`, where the balls are the
whole sphere. -/
theorem growth_printed_false {μ : Measure (Sph d)} [IsFiniteMeasure μ] (h0 : μ ≠ 0) (A : ℝ≥0)
    {γ : ℝ} (hγ : 0 < γ) : ¬ ∀ (u : Sph d) (r r' : ℝ), 0 < r' → r' < r →
      ENNReal.ofReal ((r / r') ^ (1 / γ)) * μ (cap u r') ≤ A * μ (cap u r) := by
  intro h
  have : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨u⟩ := this
  have huniv : ∀ s : ℝ, 4 ≤ s → cap u s = univ := fun s hs ↦
    eq_univ_of_forall fun v ↦ (geoDist_le_pi u v).trans_lt (Real.pi_lt_four.trans_le hs)
  set x : ℝ := ((A : ℝ) + 2) ^ γ with hx
  have hx1 : 1 < x := Real.one_lt_rpow (by linarith [A.coe_nonneg]) hγ
  have h1 := h u (4 * x) 4 (by norm_num) (by linarith)
  have e : (4 * x / 4) ^ (1 / γ) = (A : ℝ) + 2 := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), hx, one_div,
      Real.rpow_rpow_inv (by positivity) hγ.ne']
  rw [e, huniv 4 le_rfl, huniv (4 * x) (by linarith)] at h1
  have hμ : μ univ ≠ 0 := by simpa using h0
  have h2 := (ENNReal.mul_le_mul_iff_left hμ (measure_ne_top _ _)).1 h1
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff A.coe_nonneg] at h2
  linarith

end ENS
