/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Growth
public import EquivalentNorms.Necessity
public import EquivalentNorms.Surface
public import EquivalentNorms.Uncertainty
public import EquivalentNorms.WeightedUniform

/-!
# Main theorems (M22): Theorem 1.5 and the theorem of the introduction

J. Marzo, J. Ortega-Cerdà, *Equivalent norms for polynomials on the sphere*, Theorem 1.5, the
theorem of the introduction and the comparison of norms for `A_∞` weights at the end of Section 1.

## Main results

* `ENS.theorem1_5`: for a doubling measure, `L^p(μ)`-Logvinenko–Sereda is the same as `μ`-relative
  density.
* `ENS.isLogvinenkoSereda_congr`: the property does not depend on `p`.
* `ENS.theorem_introduction`: the description by harmonic measure, for the surface measure.
* `ENS.isLogvinenkoSereda_weightMeasure_iff`: the case of `A_∞` weights.

## Proof

Theorem 1.5 combines Propositions 2.1 and 2.2. The theorem of the introduction follows from it and
from Lemma 1.7, after `E_0` has been replaced by the whole sphere. The statement for `A_∞` weights
follows from Theorem 1.5 for `ω dσ` and `ENS.isRelDense_weightMeasure_iff`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- **Theorem 1.5.** Let `μ` be a doubling measure on `𝕊^d` and `1 ≤ p < ∞`. A sequence of
sets is `L^p(μ)`-Logvinenko–Sereda if and only if it is `μ`-relatively dense. -/
theorem theorem1_5 (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) {D : ℝ≥0} {μ : Measure (Sph d)}
    [IsFiniteMeasure μ] (hμ : IsDoubling D μ) {E : ℕ → Set (Sph d)} :
    IsLogvinenkoSereda p μ E ↔ IsRelDense μ E := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨r, hr, ρ, hρ, h⟩ := proposition2_1 hd (p := p) (zero_lt_one.trans_le hp) D C
    exact ⟨r, hr, ρ, hρ, fun L ↦ h μ hμ L (E L) (hC L)⟩
  · rintro ⟨r, hr, ρ, hρ, h⟩
    obtain ⟨C, hC⟩ := proposition2_2 hd hp D hr hρ
    exact ⟨C, fun L ↦ hC μ hμ L (E L) (h L)⟩

/-- The Logvinenko–Sereda property does not depend on the exponent. -/
theorem isLogvinenkoSereda_congr (hd : 1 ≤ d) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) {D : ℝ≥0}
    {μ : Measure (Sph d)} [IsFiniteMeasure μ] (hμ : IsDoubling D μ) {E : ℕ → Set (Sph d)} :
    IsLogvinenkoSereda p μ E ↔ IsLogvinenkoSereda q μ E :=
  (theorem1_5 hd hp hμ).trans (theorem1_5 hd hq hμ).symm

/-- **Theorem of the introduction.** For the surface measure and `L ≥ 1`, the comparison of the
`L^p` norms on `E_L` and on the sphere is equivalent to `inf h_z(E_L) > 0`, `1 - |z| = 1/L`. -/
theorem theorem_introduction (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) {E : ℕ → Set (Sph d)} :
    (∃ C : ℝ≥0, ∀ L, 1 ≤ L → LSBound p (surface d) C L (E L)) ↔
      ∃ α : ℝ, 0 < α ∧ ∀ L : ℕ, 1 ≤ L → ∀ z : EuclideanSpace ℝ (Fin (d + 1)),
        1 - ‖z‖ = 1 / (L : ℝ) → α ≤ harmonicMeasure z (E L) := by
  obtain ⟨D, hD⟩ := exists_isDoubling_surface hd
  -- `E₀` is replaced by the whole sphere
  set E' : ℕ → Set (Sph d) := fun L ↦ if L = 0 then univ else E L
  have hE'L : ∀ L, 1 ≤ L → E' L = E L := fun L hL ↦ ite_eq_right (Nat.one_le_iff_ne_zero.1 hL)
  have hE'0 : E' 0 = univ := ite_eq_left rfl
  have hLS : (∃ C : ℝ≥0, ∀ L, 1 ≤ L → LSBound p (surface d) C L (E L)) ↔
      IsLogvinenkoSereda p (surface d) E' := by
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨max C 1, fun L Q hQ ↦ ?_⟩
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · rw [hE'0, Measure.restrict_univ]
        exact le_mul_of_one_le_left' (mod_cast le_max_right C 1)
      · rw [hE'L L hL]
        exact (hC L hL Q hQ).trans (by gcongr; exact le_max_left C 1)
    · rintro ⟨C, hC⟩
      exact ⟨C, fun L hL ↦ hE'L L hL ▸ hC L⟩
  have hdense : IsRelDense (surface d) E' ↔
      ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ L, 1 ≤ L → DenseBound (surface d) r ρ L (E L) := by
    constructor
    · rintro ⟨r, hr, ρ, hρ, h⟩
      exact ⟨r, hr, ρ, hρ, fun L hL ↦ hE'L L hL ▸ h L⟩
    · rintro ⟨r, hr, ρ, hρ, h⟩
      refine ⟨r, hr, min ρ 1, lt_min hρ zero_lt_one, fun L u ↦ ?_⟩
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · rw [hE'0, univ_inter]
        exact mul_le_of_le_one_left' (mod_cast min_le_right ρ 1)
      · rw [hE'L L hL]
        refine le_trans ?_ (h L hL u)
        gcongr
        exact min_le_left ρ 1
  rw [hLS, theorem1_5 hd hp hD, hdense, lemma1_7 hd]
  refine exists_congr fun α ↦ and_congr_right fun _ ↦ forall₂_congr fun L _ ↦
    forall_congr' fun z ↦ imp_congr_left ?_
  constructor <;> intro h <;> linarith

/-- **Comparison of norms for `A_∞` weights** (end of Section 1): it holds for a weight `ω ≠ 0` of
the class `A_∞` if and only if the sequence is relatively dense for the surface measure. -/
theorem isLogvinenkoSereda_weightMeasure_iff (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) {w : Sph d → ℝ≥0}
    (hw : IsWeight w) (h : IsAInfty w) (h0 : weightMeasure w ≠ 0) {E : ℕ → Set (Sph d)}
    (hE : ∀ L, MeasurableSet (E L)) :
    IsLogvinenkoSereda p (weightMeasure w) E ↔ IsRelDense (surface d) E := by
  have := hw.isFiniteMeasure
  obtain ⟨D, hD⟩ := h.exists_isDoubling hd
  exact (theorem1_5 hd hp hD).trans (isRelDense_weightMeasure_iff hd hw h h0 hE)

end ENS
