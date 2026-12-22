/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Jacobi.Sonin

/-!
# The Jacobi polynomials `P_n^{(1+λ, λ)}`, `λ = (d - 2)/2` (M05)

The reproducing kernel of `Π_L` is a multiple of `P_L^{(1+λ, λ)}(⟨u, v⟩)`. The proof of
Proposition 2.1 needs its maximum, its size at `± 1` and the upper bound contained in Szegő's
formula (3). All of them follow from the differential equation, with Sonin's method. The maximum
theorems and the sizes at `± 1` are in `EquivalentNorms.Jacobi.Basic`, the energy argument is in
`EquivalentNorms.Jacobi.Sonin`; here are Szegő's estimate and the bound on `[0, π]`.

## Implementation notes

For `d = 1` the function `u = sin (θ/2) P_n(cos θ)` is smooth on `ℝ` and the energy is constant
there, so it is evaluated at `θ = 0`. With this the case `d = 1` of the last theorem needs no
splitting into regions. Both `d = 1` and `d ≥ 2` are gathered in `exists_weighted_sq_le`, with
`c = π (d + 1)`; only natural powers occur until the frozen statement.
-/


@[expose] public noncomputable section

open Set Filter Topology
open scoped Polynomial

namespace ENS

variable {d : ℕ}

/-! ### The case `d = 1` -/

/-- For `d = 1` the function `u = sin (θ/2) P_n(cos θ)` satisfies `u'' + (n + 1/2)² u = 0`. -/
private lemma sin_half_mul_abs_eval_le_eval_one {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    |(jacobiPoly 1 n).eval (Real.cos θ)| * |Real.sin (θ / 2)| ≤
      (jacobiPoly 1 n).eval 1 / (2 * n) := by
  set p := jacobiPoly 1 n with hp
  set N : ℝ := n + 1 / 2 with hN
  let u : ℝ → ℝ := fun t => Real.sin (t / 2) * p.eval (Real.cos t)
  let u' : ℝ → ℝ := fun t => Real.cos (t / 2) / 2 * p.eval (Real.cos t) +
    Real.sin (t / 2) * (-Real.sin t * p.derivative.eval (Real.cos t))
  have hu : ∀ t, HasDerivAt u (u' t) t := fun t =>
    (hasDerivAt_sin_half t).mul (hasDerivAt_eval_cos p t)
  have hu' : ∀ t, HasDerivAt u' (-(N ^ 2) * u t) t := by
    intro t
    have h := (((hasDerivAt_cos_half t).div_const 2).mul (hasDerivAt_eval_cos p t)).add
      ((hasDerivAt_sin_half t).mul
        ((Real.hasDerivAt_sin t).neg.mul (hasDerivAt_eval_cos p.derivative t)))
    refine h.congr_deriv ?_
    have ode := jacobiPoly_ode 1 n (Real.cos t)
    rw [← hp] at ode
    push_cast at ode
    obtain ⟨hs, hc, h1⟩ := sin_cos_half t
    have hS : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
    have hk : Real.cos (t / 2) * Real.sin t = Real.sin (t / 2) * (1 + Real.cos t) := by
      rw [hs, hc]
      linear_combination (Real.sin (t / 2)) * h1
    simp only [u, hN, Pi.neg_apply, Pi.mul_apply]
    linear_combination Real.sin (t / 2) * ode -
      p.derivative.eval (Real.cos t) * hk +
      Real.sin (t / 2) * p.derivative.derivative.eval (Real.cos t) * hS
  let E : ℝ → ℝ := fun t => N ^ 2 * u t ^ 2 + u' t ^ 2
  have hE : ∀ t, HasDerivAt E 0 t := fun t => by
    refine ((((hu t).pow 2).const_mul (N ^ 2)).add ((hu' t).pow 2)).congr_deriv ?_
    ring
  have hconst : E θ = E 0 :=
    is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt) (fun t => (hE t).deriv) θ 0
  have hE0 : E 0 = (p.eval 1 / 2) ^ 2 := by
    simp [E, u, u']
    ring
  have h1 : (N * u θ) ^ 2 ≤ (p.eval 1 / 2) ^ 2 := by
    rw [← hE0, ← hconst, mul_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hP : 0 < p.eval 1 := eval_one_jacobiPoly_pos 1 n
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : 0 < N := by positivity
  have h2 := abs_le_of_sq_le_sq h1 (by positivity)
  rw [abs_mul, abs_of_pos hN0] at h2
  have h3 : n * |u θ| ≤ N * |u θ| :=
    mul_le_mul_of_nonneg_right (by rw [hN]; linarith) (abs_nonneg _)
  rw [mul_comm, ← abs_mul, le_div_iff₀ (by positivity)]
  change |u θ| * (2 * n) ≤ p.eval 1
  linarith

private theorem exists_abs_eval_cos_jacobiPoly_one_mul_sin_le : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∀ θ ∈ Ioo 0 Real.pi, |(jacobiPoly 1 n).eval (Real.cos θ)| * Real.sin (θ / 2) ≤
      C * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨_, C, _, hC⟩ := exists_eval_one_jacobiPoly_bounds 1
  refine ⟨C / 2, fun n hn θ hθ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have h := sin_half_mul_abs_eval_le_eval_one hn θ
  rw [abs_of_nonneg hs] at h
  refine h.trans ?_
  have h2 := (hC n hn).2
  rw [Nat.cast_one] at h2
  have h3 : (n : ℝ) ^ ((1 : ℝ) / 2) = n ^ (-(1 / 2) : ℝ) * n := by
    rw [← Real.rpow_add_one hn'.ne']
    norm_num
  rw [h3] at h2
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- `cos (π - t) ≤ -1/d` for `0 ≤ t ≤ π/3` and `d ≥ 2`. -/
private lemma cos_pi_sub_le {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.pi / 3) :
    Real.cos (Real.pi - t) ≤ -1 / d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) ht
  rw [Real.cos_pi_div_three] at h1
  have h2 : (1 : ℝ) / d ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hd'
  rw [Real.cos_pi_sub, neg_div]
  linarith

/-- Sonin's bound for `d ≥ 2`, with `c = π (d + 1)`. -/
private lemma exists_weighted_sq_le_of_two_le (m : ℕ) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ,
    Real.pi * (m + 3) / n ≤ θ → θ ≤ Real.pi - Real.pi * (m + 3) / n →
    Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) *
      (jacobiPoly (m + 2) n).eval (Real.cos θ) ^ 2 ≤ C / n := by
  obtain ⟨_, C₁, _, hC₁⟩ := exists_eval_one_jacobiPoly_bounds (m + 2)
  obtain ⟨C₂, hC₂⟩ := exists_abs_eval_neg_one_jacobiPoly_le (d := m + 2) (by omega)
  set c : ℝ := Real.pi * (m + 3) with hc
  have hpi := Real.pi_pos
  have hc0 : 0 < c := by positivity
  set K₁ : ℝ := 11 * (c ^ (m + 3) * C₁ ^ 2 + c ^ (m + 1) * C₂ ^ 2) with hK₁
  set K₂ : ℝ := C₁ ^ 2 * (3 * (m + 3)) ^ (m + 3)
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + K₂, fun n hn θ h1 h2 => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcn : 0 < c / n := div_pos hc0 hn'
  have : 0 < θ := hcn.trans_le h1
  have : θ < Real.pi := by linarith
  have hsq : ∀ j : ℕ, ((n : ℝ) ^ (((j : ℕ) : ℝ) / 2)) ^ 2 = n ^ j := fun j => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_natCast (n : ℝ) j]
    congr 1
    push_cast
    ring
  have hP1 : (jacobiPoly (m + 2) n).eval 1 ^ 2 ≤ C₁ ^ 2 * n ^ (m + 2) := by
    have h := pow_le_pow_left₀ (eval_one_jacobiPoly_pos (m + 2) n).le (hC₁ n hn).2 2
    rwa [mul_pow, hsq] at h
  have hs0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hk0 : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hx : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  rcases lt_or_ge n (3 * (m + 3)) with hsmall | hlarge
  · have hv : (jacobiPoly (m + 2) n).eval (Real.cos θ) ^ 2 ≤
        (jacobiPoly (m + 2) n).eval 1 ^ 2 :=
      sq_le_sq.2 ((abs_eval_jacobiPoly_le_eval_one (by omega) n hx).trans (le_abs_self _))
    have hG : Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) ≤ 1 :=
      (mul_le_of_le_one_right (pow_nonneg hs0 _)
        (pow_le_one₀ hk0 (Real.cos_le_one _))).trans (pow_le_one₀ hs0 (Real.sin_le_one _))
    have h3 := (mul_le_of_le_one_left (sq_nonneg _) hG).trans (hv.trans hP1)
    refine h3.trans ((le_div_iff₀ hn').2 ?_)
    have h4 : (n : ℝ) ≤ 3 * (m + 3) := by exact_mod_cast hsmall.le
    calc C₁ ^ 2 * (n : ℝ) ^ (m + 2) * n = C₁ ^ 2 * n ^ (m + 3) := by ring
      _ ≤ K₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn'.le h4 _) (sq_nonneg _)
      _ ≤ K₁ + K₂ := le_add_of_nonneg_left hK₁0
  · have hcn3 : c / n ≤ Real.pi / 3 := by
      have h3 : (3 : ℝ) * (m + 3) ≤ n := by exact_mod_cast hlarge
      rw [div_le_iff₀ hn', hc]
      have := mul_le_mul_of_nonneg_left h3 hpi.le
      linarith
    have hcx : Real.pi - c / n ≤ Real.pi := by linarith
    have hx₂ := cos_pi_sub_le (d := m + 2) (by omega) hcn.le hcn3
    have hend₁ : Real.cos (c / n) ∈ Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have h3 : ((m : ℝ) + 3) / n = c / n / Real.pi := by
      rw [hc]
      field_simp
    have hsn : ((m : ℝ) + 3) / n ≤ Real.sin (c / n / 2) := by
      rw [h3]
      exact (div_pi_le_sin_cos hcn.le (by linarith)).1
    have hkn : ((m : ℝ) + 3) / n ≤ Real.cos ((Real.pi - c / n) / 2) := by
      rw [h3]
      have h := (div_pi_le_sin_cos (θ := Real.pi - c / n) (by linarith) hcx).2
      rwa [sub_sub_cancel] at h
    have hmain := sonin_endpoints m n (θ := θ) (θ₁ := c / n) (θ₂ := Real.pi - c / n)
      (M₁ := (jacobiPoly (m + 2) n).eval 1) (M₂ := (jacobiPoly (m + 2) n).eval (-1))
      ⟨h1, h2⟩ hcn (by linarith) hsn hkn hn
      (sonin_le (by omega) n hend₁)
      ((abs_eval_jacobiPoly_le_eval_one (by omega) n hend₁).trans (le_abs_self _))
      ((sonin_le_neg_one (by omega) n (Real.neg_one_le_cos _) hx₂).trans_eq
        (sonin_neg_one _ n))
      (abs_eval_jacobiPoly_le_abs_eval_neg_one (by omega) n (Real.neg_one_le_cos _) hx₂)
    refine hmain.trans (le_trans ?_ (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hK₂0) hn'.le))
    rw [hK₁, mul_div_assoc (11 : ℝ)]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num : (0 : ℝ) ≤ 11)
    · have hs : Real.sin (c / n / 2) ≤ c / n :=
        (Real.sin_le (by positivity)).trans (by linarith)
      have hs' : 0 ≤ Real.sin (c / n / 2) := le_trans (by positivity) hsn
      have hk : 0 ≤ Real.cos (c / n / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have hG : Real.sin (c / n / 2) ^ (m + 3) * Real.cos (c / n / 2) ^ (m + 1) ≤
          (c / n) ^ (m + 3) :=
        (mul_le_of_le_one_right (pow_nonneg hs' _)
          (pow_le_one₀ hk (Real.cos_le_one _))).trans (pow_le_pow_left₀ hs' hs _)
      refine (mul_le_mul hG hP1 (sq_nonneg _) (pow_nonneg hcn.le _)).trans ?_
      have e : (c / n) ^ (m + 3) * (C₁ ^ 2 * (n : ℝ) ^ (m + 2)) = c ^ (m + 3) * C₁ ^ 2 / n := by
        rw [div_pow, pow_succ (n : ℝ) (m + 2)]
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn'.le
    · have hk : Real.cos ((Real.pi - c / n) / 2) ≤ c / n := by
        rw [sub_div, Real.cos_pi_div_two_sub]
        exact (Real.sin_le (by positivity)).trans (by linarith)
      have hk' : 0 ≤ Real.cos ((Real.pi - c / n) / 2) := le_trans (by positivity) hkn
      have hs : 0 ≤ Real.sin ((Real.pi - c / n) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hG : Real.sin ((Real.pi - c / n) / 2) ^ (m + 3) *
          Real.cos ((Real.pi - c / n) / 2) ^ (m + 1) ≤ (c / n) ^ (m + 1) :=
        (mul_le_of_le_one_left (pow_nonneg hk' _)
          (pow_le_one₀ hs (Real.sin_le_one _))).trans (pow_le_pow_left₀ hk' hk _)
      have hM : (jacobiPoly (m + 2) n).eval (-1) ^ 2 ≤ C₂ ^ 2 * n ^ m := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hC₂ n hn) 2
        have e : (((m + 2 : ℕ)) : ℝ) / 2 - 1 = (m : ℝ) / 2 := by
          push_cast
          ring
        rwa [sq_abs, mul_pow, e, hsq] at h
      refine (mul_le_mul hG hM (sq_nonneg _) (pow_nonneg hcn.le _)).trans ?_
      have e : (c / n) ^ (m + 1) * (C₂ ^ 2 * (n : ℝ) ^ m) = c ^ (m + 1) * C₂ ^ 2 / n := by
        rw [div_pow, pow_succ (n : ℝ) m]
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hn'.le

/-- Sonin's bound in the form used for Szegő's estimate, for all `d ≥ 1`. -/
private lemma exists_weighted_sq_le (hd : 1 ≤ d) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ,
    Real.pi * (d + 1) / n ≤ θ → θ ≤ Real.pi - Real.pi * (d + 1) / n →
    Real.sin (θ / 2) ^ (d + 1) * Real.cos (θ / 2) ^ (d - 1) *
      (jacobiPoly d n).eval (Real.cos θ) ^ 2 ≤ C / n := by
  obtain rfl | ⟨m, rfl⟩ : d = 1 ∨ ∃ m, d = m + 2 := by
    rcases d with _ | _ | m
    · omega
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl⟩
  · obtain ⟨C, hC⟩ := exists_abs_eval_cos_jacobiPoly_one_mul_sin_le
    refine ⟨C ^ 2, fun n hn θ h1 h2 => ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : 0 < Real.pi * ((1 : ℕ) + 1) / n := by
      have := Real.pi_pos
      positivity
    have hθ : θ ∈ Ioo 0 Real.pi := ⟨hc.trans_le h1, by linarith⟩
    have hs : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hs) (hC n hn θ hθ) 2
    have e : ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_neg_one]
      norm_num
    rw [mul_pow, mul_pow, sq_abs, e, ← div_eq_mul_inv] at h
    refine le_of_eq_of_le ?_ h
    simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one]
    ring
  · obtain ⟨C, hC⟩ := exists_weighted_sq_le_of_two_le m
    refine ⟨C, fun n hn θ h1 h2 => ?_⟩
    have e : Real.pi * (((m + 2 : ℕ) : ℝ) + 1) = Real.pi * (m + 3) := by
      push_cast
      ring
    rw [e] at h1 h2
    exact hC n hn θ h1 h2

/-! ### Szegő's estimate and the bound on `[0, π]` -/

/-- **Szegő's estimate**, the upper bound contained in (3):
`|P_n(cos θ)| ≤ C n^{-1/2} (sin (θ/2))^{-λ-3/2} (cos (θ/2))^{-λ-1/2}` for `c/n ≤ θ ≤ π - c/n`. -/
theorem exists_abs_eval_cos_jacobiPoly_le (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ θ : ℝ, c / n ≤ θ → θ ≤ Real.pi - c / n → |(jacobiPoly d n).eval (Real.cos θ)| ≤
      C * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.sin (θ / 2) ^ (-(((d : ℝ) + 1) / 2)) *
        Real.cos (θ / 2) ^ (-(((d : ℝ) - 1) / 2)) := by
  obtain ⟨C, hC⟩ := exists_weighted_sq_le hd
  have := Real.pi_pos
  refine ⟨Real.pi * (d + 1), √C, by positivity, fun n hn θ h1 h2 => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < Real.pi * (d + 1) / n := by positivity
  have : 0 < θ := hc.trans_le h1
  have : θ < Real.pi := by linarith
  have hs : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hk : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h := Real.abs_le_sqrt (show (Real.sin (θ / 2) ^ (((d : ℝ) + 1) / 2) *
      Real.cos (θ / 2) ^ (((d : ℝ) - 1) / 2) * (jacobiPoly d n).eval (Real.cos θ)) ^ 2 ≤
      C / n by
    have e : ∀ x : ℝ, 0 < x → ∀ j : ℕ, (x ^ ((j : ℝ) / 2)) ^ 2 = x ^ j := fun x hx j => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x j]
      congr 1
      push_cast
      ring
    have e1 : ((d : ℝ) + 1) / 2 = ((d + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
    have e2 : ((d : ℝ) - 1) / 2 = ((d - 1 : ℕ) : ℝ) / 2 := by rw [Nat.cast_sub hd, Nat.cast_one]
    rw [mul_pow, mul_pow, e1, e2, e _ hs, e _ hk]
    exact hC n hn θ h1 h2)
  have hrhs : √(C / n) = √C * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_div' _ hn'.le, Real.rpow_neg hn'.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hs' := Real.rpow_pos_of_pos hs (((d : ℝ) + 1) / 2)
  have hk' := Real.rpow_pos_of_pos hk (((d : ℝ) - 1) / 2)
  rw [hrhs, abs_mul, abs_of_pos (mul_pos hs' hk'), mul_comm] at h
  rw [Real.rpow_neg hs.le, Real.rpow_neg hk.le, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div,
    le_div_iff₀ (mul_pos hs' hk')]
  exact h

/-- The middle region, left half: `θ ≤ π / 2`. -/
private lemma sq_mul_le_of_le_pi_div_two {m n : ℕ} {θ C v : ℝ} (hn : 1 ≤ n) (ht : 1 ≤ n * θ)
    (hsJ : θ / Real.pi ≤ Real.sin (θ / 2)) (hk : 1 / 2 ≤ Real.cos (θ / 2))
    (hmain : Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) * v ^ 2 ≤ C / n) :
    (|v| * (1 + n * θ)) ^ 2 ≤ 4 * (C * Real.pi ^ (m + 3) * 2 ^ (m + 1)) * n ^ (m + 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.pi_pos
  have : 0 < θ := pos_of_mul_pos_right (one_pos.trans_le ht) hn'.le
  have hs0 : 0 ≤ Real.sin (θ / 2) := le_trans (by positivity) hsJ
  have h3 : (θ / Real.pi) ^ (m + 3) * (1 / 2) ^ (m + 1) * v ^ 2 ≤ C / n := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀
      (by positivity) hsJ _) (pow_le_pow_left₀ (by norm_num) hk _) (by positivity)
      (pow_nonneg hs0 _)) (sq_nonneg _)) hmain
  have h4 := mul_le_mul_of_nonneg_left h3
    (by positivity : (0 : ℝ) ≤ Real.pi ^ (m + 3) * 2 ^ (m + 1) * n ^ (m + 3))
  have e1 : Real.pi ^ (m + 3) * 2 ^ (m + 1) * (n : ℝ) ^ (m + 3) *
      ((θ / Real.pi) ^ (m + 3) * (1 / 2) ^ (m + 1) * v ^ 2) =
      (n * θ) ^ (m + 3) * v ^ 2 := by
    rw [div_pow, div_pow, one_pow, mul_pow]
    field_simp
  have e2 : Real.pi ^ (m + 3) * 2 ^ (m + 1) * (n : ℝ) ^ (m + 3) * (C / n) =
      C * Real.pi ^ (m + 3) * 2 ^ (m + 1) * n ^ (m + 2) := by
    rw [pow_succ (n : ℝ) (m + 2)]
    field_simp
  rw [e1, e2] at h4
  have h5 : (n * θ) ^ 2 ≤ (n * θ) ^ (m + 3) := pow_le_pow_right₀ ht (by omega)
  have h6 : (1 + n * θ) ^ 2 ≤ 4 * (n * θ) ^ (m + 3) := by
    have := pow_le_pow_left₀ (by positivity) (show 1 + n * θ ≤ 2 * (n * θ) by linarith) 2
    linarith
  rw [mul_pow, sq_abs]
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg v)
  linarith

/-- The middle region, right half: `π / 2 ≤ θ`. -/
private lemma sq_mul_le_of_pi_div_two_le {m n : ℕ} {θ C v : ℝ} (hn : 1 ≤ n) (h0 : 0 ≤ θ)
    (hθ : θ ≤ Real.pi) (hs : 1 / 2 ≤ Real.sin (θ / 2)) (hk : 1 / (n : ℝ) ≤ Real.cos (θ / 2))
    (hC : 0 ≤ C)
    (hmain : Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) * v ^ 2 ≤ C / n) :
    (|v| * (1 + n * θ)) ^ 2 ≤ 25 * (C * 2 ^ (m + 3)) * n ^ (m + 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.pi_le_four
  have hs0 : 0 ≤ Real.sin (θ / 2) := le_trans (by norm_num) hs
  have h3 : (1 / 2) ^ (m + 3) * (1 / (n : ℝ)) ^ (m + 1) * v ^ 2 ≤ C / n := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀
      (by norm_num) hs _) (pow_le_pow_left₀ (by positivity) hk _) (by positivity)
      (pow_nonneg hs0 _)) (sq_nonneg _)) hmain
  have h4 := mul_le_mul_of_nonneg_left h3
    (by positivity : (0 : ℝ) ≤ 2 ^ (m + 3) * n ^ (m + 1))
  have e1 : 2 ^ (m + 3) * (n : ℝ) ^ (m + 1) *
      ((1 / 2) ^ (m + 3) * (1 / (n : ℝ)) ^ (m + 1) * v ^ 2) = v ^ 2 := by
    rw [div_pow, div_pow, one_pow, one_pow]
    field_simp
  have e2 : 2 ^ (m + 3) * (n : ℝ) ^ (m + 1) * (C / n) =
      C * 2 ^ (m + 3) * n ^ m := by
    rw [pow_succ (n : ℝ) m]
    field_simp
  rw [e1, e2] at h4
  have h5 : 1 + n * θ ≤ 5 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_left (hθ.trans Real.pi_le_four) hn'.le
    linarith
  have h6 := pow_le_pow_left₀ (by positivity) h5 2
  rw [mul_pow, sq_abs]
  refine (mul_le_mul h4 h6 (sq_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- The three regions together: `|P_n(cos θ)| ≤ C P_n(1) / (1 + n θ)` on `[0, π]`. -/
theorem exists_abs_eval_cos_jacobiPoly_mul_le (hd : 1 ≤ d) : ∃ C : ℝ, ∀ n : ℕ, ∀ θ : ℝ, 0 ≤ θ →
    θ ≤ Real.pi → |(jacobiPoly d n).eval (Real.cos θ)| * (1 + n * θ) ≤
      C * (jacobiPoly d n).eval 1 := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hx : ∀ θ : ℝ, Real.cos θ ∈ Icc (-1 : ℝ) 1 := fun θ =>
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hsimple : ∀ (n : ℕ) (θ M : ℝ), 0 ≤ θ → 1 + n * θ ≤ M →
      |(jacobiPoly d n).eval (Real.cos θ)| * (1 + n * θ) ≤ M * (jacobiPoly d n).eval 1 := by
    intro n θ M h0 hM
    rw [mul_comm M]
    exact mul_le_mul (abs_eval_jacobiPoly_le_eval_one hd n (hx θ)) hM (by positivity)
      (eval_one_jacobiPoly_pos d n).le
  have hzero : ∀ (C θ : ℝ), 1 ≤ C → 0 ≤ θ →
      |(jacobiPoly d 0).eval (Real.cos θ)| * (1 + (0 : ℕ) * θ) ≤ C * (jacobiPoly d 0).eval 1 := by
    intro C θ hC h0
    exact (hsimple 0 θ 1 h0 (by simp)).trans
      (mul_le_mul_of_nonneg_right hC (eval_one_jacobiPoly_pos d 0).le)
  rcases hd.eq_or_lt with h1 | h2
  · subst h1
    refine ⟨1 + Real.pi / 2, fun n θ h0 hθ => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hzero _ θ (by linarith) h0
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have := eval_one_jacobiPoly_pos 1 n
    have hs : θ / Real.pi ≤ |Real.sin (θ / 2)| :=
      (div_pi_le_sin_cos h0 hθ).1.trans (le_abs_self _)
    have h3 := (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
      (sin_half_mul_abs_eval_le_eval_one hn θ)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ Real.pi * n)
    have e1 : Real.pi * n * (|(jacobiPoly 1 n).eval (Real.cos θ)| * (θ / Real.pi)) =
        |(jacobiPoly 1 n).eval (Real.cos θ)| * (n * θ) := by field_simp
    have e2 : Real.pi * n * ((jacobiPoly 1 n).eval 1 / (2 * n)) =
        Real.pi / 2 * (jacobiPoly 1 n).eval 1 := by field_simp
    rw [e1, e2] at h4
    have h5 := abs_eval_jacobiPoly_le_eval_one le_rfl n (hx θ)
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨c₀, _, hc₀, hC₀⟩ := exists_eval_one_jacobiPoly_bounds (m + 2)
  obtain ⟨C₂, hC₂⟩ := exists_abs_eval_neg_one_jacobiPoly_le hd
  obtain ⟨C, hC⟩ := exists_weighted_sq_le hd
  set c : ℝ := Real.pi * (((m + 2 : ℕ) : ℝ) + 1) with hc
  have hc3 : c = Real.pi * (m + 3) := by
    rw [hc]
    push_cast
    ring
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  have hc1 : 1 ≤ c := by
    rw [hc3]
    nlinarith [Real.two_le_pi]
  have : 0 ≤ max C 0 := le_max_right _ _
  set K₁ : ℝ := √(4 * (max C 0 * Real.pi ^ (m + 3) * 2 ^ (m + 1)))
  set K₂ : ℝ := √(25 * (max C 0 * 2 ^ (m + 3)))
  set K : ℝ := (K₁ + K₂ + 5 * |C₂|) / c₀ with hK
  have hK₁0 : 0 ≤ K₁ := Real.sqrt_nonneg _
  have hK₂0 : 0 ≤ K₂ := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by positivity
  set L : ℝ := 1 + c + 15 * (m + 3) with hL
  have : 1 ≤ L := by
    rw [hL]
    linarith
  refine ⟨K + L, fun n θ h0 hθ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hzero _ θ (by linarith) h0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP := eval_one_jacobiPoly_pos (m + 2) n
  set v := (jacobiPoly (m + 2) n).eval (Real.cos θ)
  have hsmall : 1 + n * θ ≤ L → |v| * (1 + n * θ) ≤ (K + L) * (jacobiPoly (m + 2) n).eval 1 :=
    fun h => (hsimple n θ L h0 h).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK0) hP.le)
  have hbig : |v| * (1 + n * θ) ≤ (K₁ + K₂ + 5 * |C₂|) * (n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) →
      |v| * (1 + n * θ) ≤ (K + L) * (jacobiPoly (m + 2) n).eval 1 := by
    intro h
    refine h.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (hC₀ n hn).1 hK0
    have e : K * (c₀ * (n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2)) =
        (K₁ + K₂ + 5 * |C₂|) * (n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) := by
      rw [hK]
      field_simp
    rw [e] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by linarith)) hP.le)
  set R : ℝ := (n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) with hR
  have hR0 : 0 ≤ R := Real.rpow_nonneg hn'.le _
  have hR2 : R ^ 2 = (n : ℝ) ^ (m + 2) := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_natCast (n : ℝ) (m + 2)]
    congr 1
    push_cast
    ring
  have hsq : ∀ M : ℝ, (|v| * (1 + n * θ)) ^ 2 ≤ M * (n : ℝ) ^ (m + 2) →
      |v| * (1 + n * θ) ≤ √M * R := by
    intro M h
    have h3 := Real.le_sqrt_of_sq_le h
    rwa [← hR2, Real.sqrt_mul' _ (sq_nonneg R), Real.sqrt_sq hR0] at h3
  have hmono : ∀ M : ℝ, M ≤ K₁ + K₂ + 5 * |C₂| → |v| * (1 + n * θ) ≤ M * R →
      |v| * (1 + n * θ) ≤ (K + L) * (jacobiPoly (m + 2) n).eval 1 :=
    fun M hM h => hbig (h.trans (mul_le_mul_of_nonneg_right hM hR0))
  rcases le_or_gt θ (c / n) with hθ1 | hθ1
  · refine hsmall ?_
    have h3 := (le_div_iff₀ hn').1 hθ1
    rw [hL]
    linarith
  have hcθ : c ≤ n * θ := by
    have h3 := (div_lt_iff₀ hn').1 hθ1
    linarith
  obtain ⟨hsJ, hkJ⟩ := div_pi_le_sin_cos h0 hθ
  have : 0 ≤ Real.sin (θ / 2) := le_trans (by positivity) hsJ
  have : 0 ≤ Real.cos (θ / 2) := le_trans (div_nonneg (by linarith) hpi.le) hkJ
  rcases le_or_gt θ (Real.pi - c / n) with hθ2 | hθ2
  · have hmain : Real.sin (θ / 2) ^ (m + 3) * Real.cos (θ / 2) ^ (m + 1) * v ^ 2 ≤
        max C 0 / n :=
      (hC n hn θ hθ1.le hθ2).trans (div_le_div_of_nonneg_right (le_max_left _ _) hn'.le)
    rcases le_total θ (Real.pi / 2) with hθ3 | hθ3
    · refine hmono K₁ (by linarith [abs_nonneg C₂]) (hsq _ ?_)
      have hk : (1 : ℝ) / 2 ≤ Real.cos (θ / 2) := by
        refine le_trans ?_ hkJ
        rw [le_div_iff₀ hpi]
        linarith
      exact sq_mul_le_of_le_pi_div_two hn (hc1.trans hcθ) hsJ hk hmain
    · refine hmono K₂ (by linarith [abs_nonneg C₂]) (hsq _ ?_)
      have hs : (1 : ℝ) / 2 ≤ Real.sin (θ / 2) := by
        refine le_trans ?_ hsJ
        rw [le_div_iff₀ hpi]
        linarith
      have hk : 1 / (n : ℝ) ≤ Real.cos (θ / 2) := by
        refine le_trans ?_ hkJ
        rw [div_le_div_iff₀ hn' hpi, one_mul]
        have h3 : c / n ≤ Real.pi - θ := by linarith
        have h4 := (div_le_iff₀ hn').1 h3
        refine le_trans ?_ h4
        rw [hc3]
        exact le_mul_of_one_le_right hpi.le (by linarith)
      exact sq_mul_le_of_pi_div_two_le hn h0 hθ hs hk (le_max_right _ _) hmain
  · rcases le_or_gt (Real.cos θ) (-1 / (m + 2 : ℕ)) with hcos | hcos
    · refine hmono (5 * |C₂|) (by linarith) ?_
      have h3 : |v| ≤ |C₂| * (n : ℝ) ^ ((m : ℝ) / 2) := by
        refine (abs_eval_jacobiPoly_le_abs_eval_neg_one hd n (Real.neg_one_le_cos θ) hcos).trans
          ((hC₂ n hn).trans ?_)
        have e : (((m + 2 : ℕ)) : ℝ) / 2 - 1 = (m : ℝ) / 2 := by
          push_cast
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hn'.le _)
      have h5 : 1 + n * θ ≤ 5 * n := by
        have := mul_le_mul_of_nonneg_left (hθ.trans hpi4) hn'.le
        linarith
      have e : R = (n : ℝ) ^ ((m : ℝ) / 2) * n := by
        rw [hR, ← Real.rpow_add_one hn'.ne']
        congr 1
        push_cast
        ring
      refine (mul_le_mul h3 h5 (by positivity) (by positivity)).trans_eq ?_
      rw [e]
      ring
    · refine hsmall ?_
      have h3 : θ < 2 * Real.pi / 3 := by
        by_contra h
        have h4 := cos_pi_sub_le (d := m + 2) (by omega) (t := Real.pi - θ) (by linarith)
          (by linarith)
        rw [sub_sub_cancel] at h4
        exact hcos.not_ge h4
      have h4 : Real.pi / 3 < c / n := by linarith
      have h5 : (n : ℝ) ≤ 3 * (m + 3) := by
        rw [lt_div_iff₀ hn', hc3] at h4
        refine le_of_lt (lt_of_mul_lt_mul_left (a := Real.pi / 3) ?_ (by positivity))
        linarith
      have h6 := mul_le_mul_of_nonneg_left (hθ.trans hpi4) hn'.le
      rw [hL]
      linarith

end ENS
