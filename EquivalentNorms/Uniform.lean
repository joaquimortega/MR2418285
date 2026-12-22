/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Slicing
public import Mathlib.Analysis.Complex.JensenFormula

/-!
# The uniform norm (M14): Theorem 3.1 and the remark after it
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal Polynomial

namespace ENS

variable {d : ℕ}

/-- **Inequality (14)**: for a polynomial `q` with `|q| ≤ 1` on the unit circle and `|q| ≤ m` on the set
of the `e^{iθ}`, `θ ∈ T`, `log |q(x)|` is at most `log m` times the harmonic measure of this set. -/
theorem log_norm_eval_le (q : ℂ[X]) (h1 : ∀ θ : ℝ, ‖q.eval (Complex.exp (θ * Complex.I))‖ ≤ 1)
    {T : Set ℝ} (hT : MeasurableSet T) (hTs : T ⊆ Ioo 0 Real.pi) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hq : ∀ θ ∈ T, ‖q.eval (Complex.exp (θ * Complex.I))‖ ≤ m) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hqx : q.eval (x : ℂ) ≠ 0) : Real.log ‖q.eval (x : ℂ)‖ ≤
      (2 * Real.pi)⁻¹ * (∫ θ in T, (1 - x ^ 2) / (1 - 2 * x * Real.cos θ + x ^ 2)) *
        Real.log m := by sorry

/-- **The one-dimensional case**: a trigonometric polynomial of degree at most `L` that has its maximum
modulus at `0` is not small on all of a subset of `(0, r/L)` of positive density. -/
theorem exists_large_of_isTrig {r η : ℝ} (hr : 0 < r) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧
    ∀ L : ℕ, 1 ≤ L → ∀ f : ℝ → ℂ, IsTrig L f → (∀ t, ‖f t‖ ≤ ‖f 0‖) →
      ∀ T ⊆ Ioo 0 (min (r / L) Real.pi), MeasurableSet T → ENNReal.ofReal (η / L) ≤ volume T →
        ∃ t ∈ T, c * ‖f 0‖ ≤ ‖f t‖ := by sorry

/-- **Theorem 3.1**, quantitative. -/
theorem exists_iSup_le_of_denseBound (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0, ∀ (L : ℕ) (E : Set (Sph d)), MeasurableSet E → DenseBound (surface d) r ρ L E →
      ∀ Q ∈ polySpace d L, ⨆ u, ‖Q u‖ₑ ≤ C * ⨆ u ∈ E, ‖Q u‖ₑ := by sorry

/-- **Theorem 3.1.** Relatively dense sequences are `L^∞`-Logvinenko–Sereda. -/
theorem theorem3_1 (hd : 1 ≤ d) {E : ℕ → Set (Sph d)} (hE : ∀ L, MeasurableSet (E L))
    (hdense : IsRelDense (surface d) E) :
    ∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L, ⨆ u, ‖Q u‖ₑ ≤ C * ⨆ u ∈ E L, ‖Q u‖ₑ := by sorry

/-- **Remark after Theorem 3.1**: the converse is false, there are finite sets with the comparison
property. -/
theorem theorem3_1_converse_false (hd : 1 ≤ d) : ∃ E : ℕ → Set (Sph d), (∀ L, (E L).Finite) ∧
    (∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L, ⨆ u, ‖Q u‖ₑ ≤ C * ⨆ u ∈ E L, ‖Q u‖ₑ) ∧
      ¬ IsRelDense (surface d) E := by sorry

end ENS
