/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.LocalEstimates
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville

/-!
# Trigonometric polynomials and Bernstein's inequality with some constant (M03)
-/

@[expose] public noncomputable section

open scoped Polynomial

namespace ENS

/-- `f` is a trigonometric polynomial of degree at most `n`: `f(t) = e^{-int} q(e^{it})` for a
polynomial `q` of degree at most `2n`. -/
def IsTrig (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ q : ℂ[X], q.natDegree ≤ 2 * n ∧
    ∀ t : ℝ, f t = Complex.exp (-(n * t * Complex.I)) * q.eval (Complex.exp (t * Complex.I))

/-- **Bernstein's inequality** for polynomials on the closed unit disc, not with the sharp
constant. -/
theorem norm_eval_derivative_le {n : ℕ} {q : Polynomial ℂ} (hq : q.natDegree ≤ 2 * n) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖q.derivative.eval z‖ ≤ 8 * n * M := by sorry

namespace IsTrig

variable {n m : ℕ} {f g : ℝ → ℂ}

theorem const (n : ℕ) (c : ℂ) : IsTrig n fun _ ↦ c := by sorry

theorem mono (hf : IsTrig n f) (h : n ≤ m) : IsTrig m f := by sorry

theorem add (hf : IsTrig n f) (hg : IsTrig n g) : IsTrig n (f + g) := by sorry

theorem mul (hf : IsTrig n f) (hg : IsTrig m g) : IsTrig (n + m) (f * g) := by sorry

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} (h : ∀ i ∈ s, IsTrig n (F i)) :
    IsTrig n fun t ↦ ∑ i ∈ s, F i t := by sorry

theorem cos : IsTrig 1 fun t ↦ (Real.cos t : ℂ) := by sorry

theorem sin : IsTrig 1 fun t ↦ (Real.sin t : ℂ) := by sorry

theorem differentiable (hf : IsTrig n f) : Differentiable ℝ f := by sorry

/-- **Bernstein's inequality** for the uniform norm, with the constant `9 n` instead of the sharp
`n`. -/
theorem norm_deriv_le (hf : IsTrig n f) {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) (t : ℝ) :
    ‖deriv f t‖ ≤ 9 * n * M := by sorry

end IsTrig

end ENS
