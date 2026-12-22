/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Measures.DoublingIntegrals
public import EquivalentNorms.Defs

/-!
# Doubling measures on a metric space (M02)

General facts on measures `μ` with `μ(B(x, 2r)) ≤ D μ(B(x, r))` for all balls of the metric: the
upper bound in inequality (4) of J. Marzo and J. Ortega-Cerdà, *Equivalent norms for polynomials on
the sphere*, its consequences for balls with different centres, and two forms of Schur's test.
The constants depend only on `D`.

The proofs iterate the doubling inequality (`AnalysisToolkit.measure_ball_le_pow`), and the test
for the polynomial kernel decomposes the space into dyadic balls
(`AnalysisToolkit.lintegral_one_add_dist_div_rpow_le`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

/-- `μ` is doubling with constant `D` for the balls of the metric of `X`. -/
def MDoubling (D : ℝ≥0) (μ : Measure X) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r → μ (ball x (2 * r)) ≤ D * μ (ball x r)

/-- Iterated doubling: `μ(B(x, s)) ≤ D^k μ(B(x, t))` if `s ≤ 2^k t`. -/
theorem MDoubling.measure_ball_le (h : MDoubling D μ) (x : X) {s t : ℝ} (k : ℕ)
    (hst : s ≤ 2 ^ k * t) : μ (ball x s) ≤ (D : ℝ≥0∞) ^ k * μ (ball x t) := by
  refine AnalysisToolkit.measure_ball_le_pow (R := max s 1) (fun y r _ ↦ ?_) x k hst
    (by linarith [le_max_left s 1, le_max_right s 1])
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
  · exact h y r hr

/-- Iterated doubling for balls with different centres:
`μ(B(y, s)) ≤ D^k μ(B(x, t))` if `d(x, y) + s ≤ 2^k t`. -/
theorem MDoubling.measure_ball_le_of_dist (h : MDoubling D μ) {x y : X} {s t : ℝ}
    (k : ℕ) (hst : dist x y + s ≤ 2 ^ k * t) :
    μ (ball y s) ≤ (D : ℝ≥0∞) ^ k * μ (ball x t) := by
  refine (measure_mono (ball_subset_ball' ?_)).trans (h.measure_ball_le x k hst)
  rw [dist_comm]; linarith

/-- A doubling measure with constant `D` is doubling with every constant `D' ≥ D`. -/
theorem MDoubling.mono (h : MDoubling D μ) {D' : ℝ≥0} (hD : D ≤ D') : MDoubling D' μ := fun x r hr ↦
  (h x r hr).trans (by gcongr)

/-- A nonzero doubling measure charges every ball. -/
theorem MDoubling.measure_ball_pos (h : MDoubling D μ) (hμ : μ ≠ 0) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μ (ball x r) := by
  refine pos_iff_ne_zero.2 fun h0 ↦ hμ (Measure.measure_univ_eq_zero.1 ?_)
  rw [← iUnion_ball_nat x]
  refine measure_iUnion_null fun n ↦ ?_
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((n : ℝ) / r) one_lt_two
  rw [div_lt_iff₀ hr] at hk
  exact le_antisymm ((h.measure_ball_le x k hk.le).trans (by simp [h0])) zero_le

/-- The doubling constant of a nonzero finite measure is at least `1`. -/
theorem MDoubling.one_le [IsFiniteMeasure μ] (h : MDoubling D μ) (hμ : μ ≠ 0) :
    1 ≤ D := by
  obtain ⟨x, -⟩ : (univ : Set X).Nonempty :=
    nonempty_of_measure_ne_zero (μ := μ) (by simpa using hμ)
  have h1 : 1 * μ (ball x 1) ≤ D * μ (ball x 1) := by
    rw [one_mul]
    exact (measure_mono (ball_subset_ball (by norm_num))).trans (h x 1 one_pos)
  exact_mod_cast (ENNReal.mul_le_mul_iff_left (h.measure_ball_pos hμ x one_pos).ne'
    (measure_ne_top _ _)).1 h1

/-- The measure of a ball depends on its centre in a measurable way. -/
theorem measurable_measure_ball [OpensMeasurableSpace X] [SecondCountableTopology X] [SFinite μ]
    (s : ℝ) : Measurable fun x ↦ μ (ball x s) := by
  have hS : MeasurableSet {p : X × X | dist p.2 p.1 < s} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact measurable_measure_prodMk_left (ν := μ) hS

/-- A power bound in `ℝ` for two elements of `ℝ≥0`, read in `ℝ≥0∞`. -/
theorem coe_pow_le_coe_mul_ofReal {a b : ℝ≥0} {n : ℕ} {y : ℝ} (h : (a : ℝ) ^ n ≤ b * y) :
    (a : ℝ≥0∞) ^ n ≤ b * ENNReal.ofReal y := by
  rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
    ← ENNReal.ofReal_pow a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h

/-- **Comparison of balls of the same radius**: polynomial growth in the distance of the
centres. -/
theorem exists_measure_ball_le_pow_dist (D : ℝ≥0) : ∃ (m : ℕ) (A : ℝ≥0), ∀ (μ : Measure X),
    MDoubling D μ → ∀ (x y : X) (s : ℝ), 0 < s →
      μ (ball x s) ≤ A * ENNReal.ofReal ((1 + dist x y / s) ^ m) * μ (ball y s) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (D : ℝ) one_lt_two
  refine ⟨m, 2 ^ m, fun μ h x y s hs ↦ ?_⟩
  set t := dist x y / s with ht
  have ht0 : 0 ≤ t := by positivity
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ 1 + t) one_lt_two
  have hxy : dist y x + s ≤ 2 ^ (n + 1) * s := by
    have e : dist y x = t * s := by rw [ht, div_mul_cancel₀ _ hs.ne', dist_comm]
    rw [e]
    nlinarith
  have hD : (D : ℝ) ^ (n + 1) ≤ ((2 ^ m : ℝ≥0) : ℝ) * (1 + t) ^ m := by
    push_cast
    calc (D : ℝ) ^ (n + 1) ≤ ((2 : ℝ) ^ m) ^ (n + 1) := by gcongr
      _ = (2 ^ (n + 1)) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 * (1 + t)) ^ m := by
        rw [pow_succ']
        gcongr
      _ = 2 ^ m * (1 + t) ^ m := mul_pow _ _ _
  exact (h.measure_ball_le_of_dist (n + 1) hxy).trans
    (by gcongr; exact coe_pow_le_coe_mul_ofReal hD)

/-- **Schur's test for the polynomial kernel**, in the variable that also appears in the measure of
the ball. -/
theorem exists_lintegral_kernel_div_measure_ball_le [OpensMeasurableSpace X] (D : ℝ≥0) :
    ∃ (m : ℕ) (A : ℝ≥0), ∀ (μ : Measure X) [IsFiniteMeasure μ], MDoubling D μ →
      ∀ (v : X) (s : ℝ), 0 < s →
        ∫⁻ u, ENNReal.ofReal (((1 + dist u v / s) ^ m)⁻¹) / μ (ball u s) ∂μ ≤ A := by
  obtain ⟨m₁, A₁, h₁⟩ := exists_measure_ball_le_pow_dist (X := X) D
  obtain ⟨m₂, hm₂⟩ := pow_unbounded_of_one_lt (2 * (D : ℝ)) one_lt_two
  refine ⟨m₁ + m₂, A₁ * (1 + 2 * D), fun μ _ h v s hs ↦ ?_⟩
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  set B := μ (ball v s)
  have hB0 : B ≠ 0 := (h.measure_ball_pos hμ v hs).ne'
  have hBt : B ≠ ∞ := measure_ne_top _ _
  have hpt : ∀ u, ENNReal.ofReal (((1 + dist u v / s) ^ (m₁ + m₂))⁻¹) / μ (ball u s) ≤
      (A₁ / B) * ENNReal.ofReal ((1 + dist v u / s) ^ (-(m₂ : ℝ))) := by
    intro u
    rw [dist_comm v u]
    set t := dist u v / s
    have ht0 : 0 < 1 + t := by positivity
    have hcomp : B ≤ A₁ * ENNReal.ofReal ((1 + t) ^ m₁) * μ (ball u s) := by
      have := h₁ μ h v u s hs
      rwa [dist_comm] at this
    have hsplit : ENNReal.ofReal (((1 + t) ^ (m₁ + m₂))⁻¹) * ENNReal.ofReal ((1 + t) ^ m₁) =
        ENNReal.ofReal ((1 + t) ^ (-(m₂ : ℝ))) := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg ht0.le, Real.rpow_natCast,
        pow_add, mul_inv, mul_comm ((1 + t) ^ m₁)⁻¹, inv_mul_cancel_right₀ (by positivity)]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← hsplit, ENNReal.div_eq_inv_mul]
    calc ENNReal.ofReal (((1 + t) ^ (m₁ + m₂))⁻¹)
        = B⁻¹ * B * ENNReal.ofReal (((1 + t) ^ (m₁ + m₂))⁻¹) := by
          rw [ENNReal.inv_mul_cancel hB0 hBt, one_mul]
      _ ≤ B⁻¹ * (A₁ * ENNReal.ofReal ((1 + t) ^ m₁) * μ (ball u s)) *
          ENNReal.ofReal (((1 + t) ^ (m₁ + m₂))⁻¹) := by gcongr
      _ = _ := by ring
  have hq : 2 * (D : ℝ≥0∞) ≤ 2 ^ (m₂ : ℝ) := by
    rw [ENNReal.rpow_natCast]
    have : 2 * D ≤ (2 : ℝ≥0) ^ m₂ := by exact_mod_cast hm₂.le
    exact_mod_cast this
  have hint := AnalysisToolkit.lintegral_one_add_dist_div_rpow_le μ v (ρ := s) (m := m₂)
    (B := B) (q := D) hs (Nat.cast_nonneg _) hq fun k ↦ by
      rw [mul_comm B]
      exact h.measure_ball_le v k le_rfl
  have hfin : (A₁ : ℝ≥0∞) / B ≠ ∞ := ENNReal.div_ne_top ENNReal.coe_ne_top hB0
  calc ∫⁻ u, ENNReal.ofReal (((1 + dist u v / s) ^ (m₁ + m₂))⁻¹) / μ (ball u s) ∂μ
      ≤ ∫⁻ u, (A₁ / B) * ENNReal.ofReal ((1 + dist v u / s) ^ (-(m₂ : ℝ))) ∂μ :=
        lintegral_mono hpt
    _ ≤ (A₁ / B) * (B * (1 + 2 * D)) := by
        rw [lintegral_const_mul' _ _ hfin]
        gcongr
    _ = ((A₁ * (1 + 2 * D) : ℝ≥0) : ℝ≥0∞) := by
        rw [← mul_assoc, ENNReal.div_mul_cancel hB0 hBt]
        push_cast
        rfl

/-- Schur's test for the kernel `χ_{B(u, s)}(v) / μ(B(u, s))`. -/
theorem MDoubling.lintegral_indicator_div_measure_ball_le [OpensMeasurableSpace X]
    [IsFiniteMeasure μ] (h : MDoubling D μ) (v : X) {s : ℝ} :
    ∫⁻ u, (ball v s).indicator 1 u / μ (ball u s) ∂μ ≤ D := by
  rcases eq_or_ne (μ (ball v s)) 0 with h0 | h0
  · have : ∀ᵐ u ∂μ, (ball v s).indicator 1 u / μ (ball u s) = (0 : ℝ≥0∞) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu
      simp [hu]
    rw [lintegral_congr_ae this]
    simp
  have hpt : ∀ u, (ball v s).indicator 1 u / μ (ball u s) ≤
      (ball v s).indicator (fun _ ↦ (D : ℝ≥0∞) / μ (ball v s)) u := by
    intro u
    by_cases hu : u ∈ ball v s
    · rw [indicator_of_mem hu, indicator_of_mem hu, Pi.one_apply]
      have hle : μ (ball v s) ≤ D * μ (ball u s) := by
        simpa using h.measure_ball_le_of_dist (x := u) (y := v) (s := s) (t := s) 1
          (by rw [pow_one]; linarith [mem_ball.1 hu])
      have hu0 : μ (ball u s) ≠ 0 := fun hz ↦ h0 (le_antisymm (by simpa [hz] using hle) zero_le)
      rw [ENNReal.div_le_iff_le_mul (Or.inl hu0) (Or.inl (measure_ne_top _ _)),
        ← ENNReal.mul_div_right_comm,
        ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (measure_ne_top _ _)), one_mul]
      exact hle
    · simp [hu]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator_const measurableSet_ball, ENNReal.div_mul_cancel h0 (measure_ne_top _ _)]

end ENS
