/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Defs
public import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# The Jacobi polynomials `P_n^{(1+λ, λ)}`, `λ = (d - 2)/2` (M05)

The reproducing kernel of `Π_L` is a multiple of `P_L^{(1+λ, λ)}(⟨u, v⟩)`. The proof of
Proposition 2.1 needs its maximum, its size at `± 1` and the upper bound contained in Szegő's
formula (3). All of them follow from the differential equation, with Sonin's method.
-/

@[expose] public noncomputable section

open Set
open scoped Polynomial

namespace ENS

variable {d : ℕ}

/-- The Jacobi polynomial `P_n^{(1+λ, λ)}`, `λ = (d - 2)/2`, that is, `P_n^{(d/2, d/2-1)}`. -/
def jacobiPoly (d n : ℕ) : ℝ[X] := Polynomial.jacobi ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) n

theorem natDegree_jacobiPoly_le (d n : ℕ) : (jacobiPoly d n).natDegree ≤ n := by sorry

/-- Size at `1`: `P_n(1) ∼ n^{d/2}`. -/
theorem exists_eval_one_jacobiPoly_bounds (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (n : ℝ) ^ ((d : ℝ) / 2) ≤ (jacobiPoly d n).eval 1 ∧
      (jacobiPoly d n).eval 1 ≤ C * (n : ℝ) ^ ((d : ℝ) / 2) := by sorry

/-- Size at `-1`: `|P_n(-1)| ≲ n^λ`. -/
theorem exists_abs_eval_neg_one_jacobiPoly_le (hd : 1 ≤ d) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(jacobiPoly d n).eval (-1)| ≤ C * (n : ℝ) ^ ((d : ℝ) / 2 - 1) := by sorry

/-- `P_n` attains the maximum of its absolute value on `[-1, 1]` at `1`. -/
theorem abs_eval_jacobiPoly_le_eval_one (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(jacobiPoly d n).eval x| ≤ (jacobiPoly d n).eval 1 := by sorry

/-- On `[-1, -1/d]` the maximum of `|P_n|` is attained at `-1`. -/
theorem abs_eval_jacobiPoly_le_abs_eval_neg_one (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : -1 ≤ x)
    (hx' : x ≤ -1 / d) : |(jacobiPoly d n).eval x| ≤ |(jacobiPoly d n).eval (-1)| := by sorry

/-- **Szegő's estimate**, the upper bound contained in (3):
`|P_n(cos θ)| ≤ C n^{-1/2} (sin (θ/2))^{-λ-3/2} (cos (θ/2))^{-λ-1/2}` for `c/n ≤ θ ≤ π - c/n`. -/
theorem exists_abs_eval_cos_jacobiPoly_le (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ θ : ℝ, c / n ≤ θ → θ ≤ Real.pi - c / n → |(jacobiPoly d n).eval (Real.cos θ)| ≤
      C * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.sin (θ / 2) ^ (-(((d : ℝ) + 1) / 2)) *
        Real.cos (θ / 2) ^ (-(((d : ℝ) - 1) / 2)) := by sorry

/-- The three regions together: `|P_n(cos θ)| ≤ C P_n(1) / (1 + n θ)` on `[0, π]`. -/
theorem exists_abs_eval_cos_jacobiPoly_mul_le (hd : 1 ≤ d) : ∃ C : ℝ, ∀ n : ℕ, ∀ θ : ℝ, 0 ≤ θ →
    θ ≤ Real.pi → |(jacobiPoly d n).eval (Real.cos θ)| * (1 + n * θ) ≤
      C * (jacobiPoly d n).eval 1 := by sorry

end ENS
