/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Liouville

/-!
# Trigonometric polynomials and Bernstein's inequality with some constant (M03)

`ENS.IsTrig n f` says that `f` is a trigonometric polynomial of degree at most `n`. These
functions are closed under sums and products, and they satisfy Bernstein's inequality
`‖f'‖_∞ ≤ 9 n ‖f‖_∞` (`ENS.IsTrig.norm_deriv_le`). J. Marzo and J. Ortega-Cerdà, *Equivalent
norms for polynomials on the sphere*, use the inequality, with the sharp constant `n`, in the
proofs of Proposition 2.1, Theorem 3.1 and Corollary 3.3; the sharp constant is not needed there.

For `f(t) = e^{-int} q(e^{it})` the proof bounds `q'` on the unit disc by Cauchy's inequality on
circles of radius `1 / n`, on which `q` is controlled by the maximum principle for `q` and for its
reflected polynomial.
-/

@[expose] public noncomputable section

open scoped Polynomial

namespace ENS

/-- `f` is a trigonometric polynomial of degree at most `n`: `f(t) = e^{-int} q(e^{it})` for a
polynomial `q` of degree at most `2n`. -/
def IsTrig (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ q : ℂ[X], q.natDegree ≤ 2 * n ∧
    ∀ t : ℝ, f t = Complex.exp (-(n * t * Complex.I)) * q.eval (Complex.exp (t * Complex.I))

/-- The maximum principle for a polynomial on the unit disc. -/
private theorem norm_eval_le_of_norm_le_one {q : ℂ[X]} {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖q.eval z‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
    Metric.isBounded_ball q.differentiable.diffContOnCl (fun w hw ↦ hM w ?_) ?_
  · rw [frontier_ball _ one_ne_zero] at hw
    simpa using hw
  · rw [closure_ball _ one_ne_zero]
    simpa using hz

/-- Growth of a polynomial outside the unit disc. -/
private theorem norm_eval_le_of_one_le_norm {N : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ N) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖q.eval z‖ ≤ ‖z‖ ^ N * M := by
  have key : ∀ x : ℂ, x ≠ 0 → q.eval x = (q.reflect N).eval x⁻¹ * x ^ N := by
    intro x hx
    have := invertibleOfNonzero hx
    have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) x N q hq
    rw [invOf_eq_inv] at h
    exact h.symm
  have hr : ∀ w : ℂ, ‖w‖ = 1 → ‖(q.reflect N).eval w‖ ≤ M := by
    intro w hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw
    have h := key w⁻¹ (inv_ne_zero hw0)
    rw [inv_inv] at h
    have h1 : ‖q.eval w⁻¹‖ = ‖(q.reflect N).eval w‖ := by
      rw [h, norm_mul, norm_pow, norm_inv, hw, inv_one, one_pow, mul_one]
    rw [← h1]
    exact hM _ (by rw [norm_inv, hw, inv_one])
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  rw [key z hz0, norm_mul, norm_pow, mul_comm]
  gcongr
  exact norm_eval_le_of_norm_le_one hr (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz)

/-- **Bernstein's inequality** for polynomials on the closed unit disc, not with the sharp
constant. -/
theorem norm_eval_derivative_le {n : ℕ} {q : Polynomial ℂ} (hq : q.natDegree ≤ 2 * n) {M : ℝ}
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖q.derivative.eval z‖ ≤ 8 * n * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 norm_one)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Polynomial.derivative_of_natDegree_zero (by omega)]
    simp
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (1 + 1 / (n : ℝ)) ^ (2 * n) ≤ 8 := by
    calc (1 + 1 / (n : ℝ)) ^ (2 * n) ≤ Real.exp (1 / n) ^ (2 * n) := by
          gcongr
          rw [add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp 1 ^ 2 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          congr 1
          push_cast
          field_simp
      _ ≤ 8 := by
          have h1 := Real.exp_one_lt_d9
          have h2 := Real.exp_pos 1
          nlinarith
  have hC : ∀ w ∈ Metric.sphere z (1 / n), ‖q.eval w‖ ≤ 8 * M := by
    intro w hw
    have hwn : ‖w‖ ≤ 1 + 1 / n := by
      have h1 : ‖w - z‖ = 1 / n := by simpa [dist_eq_norm] using hw
      have h2 := norm_le_norm_add_norm_sub' w z
      linarith
    rcases le_total ‖w‖ 1 with h | h
    · exact (norm_eval_le_of_norm_le_one hM h).trans (by linarith)
    · refine (norm_eval_le_of_one_le_norm hq hM h).trans ?_
      gcongr
      exact (pow_le_pow_left₀ (norm_nonneg _) hwn _).trans hpow
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : (0 : ℝ) < 1 / n)
    q.differentiable.diffContOnCl hC
  rw [Polynomial.deriv] at this
  refine this.trans_eq ?_
  field_simp

namespace IsTrig

variable {n m : ℕ} {f g : ℝ → ℂ}

/-- A constant is a trigonometric polynomial of every degree. -/
theorem const (n : ℕ) (c : ℂ) : IsTrig n fun _ ↦ c := by
  refine ⟨.C c * .X ^ n, (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega), fun t ↦ ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.exp_natCast_mul, mul_left_comm, ← Complex.exp_add]
  rw [show -(n * t * Complex.I) + n * (t * Complex.I) = 0 by ring, Complex.exp_zero, mul_one]

/-- A trigonometric polynomial of degree at most `n` has degree at most `m` if `n ≤ m`. -/
theorem mono (hf : IsTrig n f) (h : n ≤ m) : IsTrig m f := by
  obtain ⟨q, hq, hf⟩ := hf
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨q * .X ^ k, ?_, fun t ↦ ?_⟩
  · exact Polynomial.natDegree_mul_le.trans
      (by have := Polynomial.natDegree_X_pow_le (R := ℂ) k; omega)
  · rw [hf t, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      ← Complex.exp_natCast_mul, mul_left_comm (Complex.exp _),
      ← Complex.exp_add, mul_comm (q.eval _)]
    congr 2
    push_cast
    ring

/-- The sum of two trigonometric polynomials of degree at most `n` has degree at most `n`. -/
theorem add (hf : IsTrig n f) (hg : IsTrig n g) : IsTrig n (f + g) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  refine ⟨p + q, Polynomial.natDegree_add_le_of_degree_le hp hq, fun t ↦ ?_⟩
  rw [Pi.add_apply, hf t, hg t, Polynomial.eval_add, mul_add]

/-- The product of trigonometric polynomials of degrees at most `n` and `m` has degree at most
`n + m`. -/
theorem mul (hf : IsTrig n f) (hg : IsTrig m g) : IsTrig (n + m) (f * g) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  refine ⟨p * q, Polynomial.natDegree_mul_le.trans (by omega), fun t ↦ ?_⟩
  rw [Pi.mul_apply, hf t, hg t, Polynomial.eval_mul, mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- A finite sum of trigonometric polynomials of degree at most `n` has degree at most `n`. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} (h : ∀ i ∈ s, IsTrig n (F i)) :
    IsTrig n fun t ↦ ∑ i ∈ s, F i t := by
  induction s using Finset.cons_induction with
  | empty => simpa using const n 0
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- The cosine is a trigonometric polynomial of degree at most `1`. -/
theorem cos : IsTrig 1 fun t ↦ (Real.cos t : ℂ) := by
  refine ⟨.C (1 / 2) * (.X ^ 2 + 1), ?_, fun t ↦ ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le 2) (by simp)
  · have h1 : Complex.exp (-(t * Complex.I)) * Complex.exp (t * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simp only [Nat.cast_one, one_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    linear_combination (-(Complex.exp (t * Complex.I)) / 2) * h1

/-- The sine is a trigonometric polynomial of degree at most `1`. -/
theorem sin : IsTrig 1 fun t ↦ (Real.sin t : ℂ) := by
  refine ⟨.C (-Complex.I / 2) * (.X ^ 2 - 1), ?_, fun t ↦ ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · have h1 : Complex.exp (-(t * Complex.I)) * Complex.exp (t * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simp only [Nat.cast_one, one_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    linear_combination (Complex.I * Complex.exp (t * Complex.I) / 2) * h1

/-- The derivative of `t ↦ e^{-int} q(e^{it})`. -/
private theorem hasDerivAt_exp_mul_eval (n : ℕ) (q : ℂ[X]) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-(n * s * Complex.I)) *
        q.eval (Complex.exp (s * Complex.I)))
      (-(n * Complex.I) * (Complex.exp (-(n * t * Complex.I)) *
          q.eval (Complex.exp (t * Complex.I))) +
        Complex.exp (-(n * t * Complex.I)) *
          (q.derivative.eval (Complex.exp (t * Complex.I)) *
            (Complex.exp (t * Complex.I) * Complex.I))) t := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-(n * z * Complex.I)))
      (Complex.exp (-(n * t * Complex.I)) * -(n * Complex.I)) t := by
    have := (((hasDerivAt_id (t : ℂ)).const_mul (n : ℂ)).mul_const Complex.I).neg.cexp
    simpa using this
  have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    have := ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp
    simpa using this
  have h3 := (q.hasDerivAt (Complex.exp (t * Complex.I))).comp (t : ℂ) h2
  exact ((h1.mul h3).congr_deriv (by simp only [Function.comp_apply]; ring)).comp_ofReal

/-- A trigonometric polynomial is differentiable. -/
theorem differentiable (hf : IsTrig n f) : Differentiable ℝ f := by
  obtain ⟨q, -, hf⟩ := hf
  rw [funext hf]
  exact fun t ↦ (hasDerivAt_exp_mul_eval n q t).differentiableAt

/-- **Bernstein's inequality** for the uniform norm, with the constant `9 n` instead of the sharp
`n`. -/
theorem norm_deriv_le (hf : IsTrig n f) {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) (t : ℝ) :
    ‖deriv f t‖ ≤ 9 * n * M := by
  obtain ⟨q, hq, hf⟩ := hf
  have hexp : ∀ s : ℝ, ‖Complex.exp (-(n * s * Complex.I))‖ = 1 := by
    intro s
    rw [show -(n * s * Complex.I) = ((-(n * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ M := by
    intro z hz
    have h := hM z.arg
    have hz' : Complex.exp (z.arg * Complex.I) = z := by
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
    rwa [hf, norm_mul, hexp, one_mul, hz'] at h
  have hd := norm_eval_derivative_le hq hcirc
    (z := Complex.exp (t * Complex.I)) (Complex.norm_exp_ofReal_mul_I t).le
  rw [funext hf, (hasDerivAt_exp_mul_eval n q t).deriv, ← hf t]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul (Complex.exp _), norm_mul (q.derivative.eval _),
    norm_mul (Complex.exp _), hexp, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, norm_neg,
    norm_mul, Complex.norm_I, Complex.norm_natCast]
  have := mul_le_mul_of_nonneg_left (hM t) (Nat.cast_nonneg (α := ℝ) n)
  linarith

end IsTrig

end ENS
