/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.SpherePoly
public import EquivalentNorms.Jacobi

/-!
# Powers of the reproducing kernel (M06)

The test functions of the proof of Proposition 2.1: powers of `P_n^{(1+λ, λ)}(⟨v, z⟩)`, normalized.

## Implementation notes

* One polynomial is built for every degree `L` at once, namely `(P_n / P_n(1))^N` with
  `N = 2 M + 2` and `n = L / N` (natural division), so that no separate argument is needed for the
  degrees that are not multiples of the exponent.
* In `ENS.exists_zonal_peak` the comparison `1 + L ‖u - v‖ ≤ K (1 + n θ)` holds with
  `K = 1 + N π`.
-/

@[expose] public noncomputable section

open Metric Set
open scoped Polynomial

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- A polynomial in `⟨u, z⟩` is an element of `Π_L`. -/
theorem exists_zonal_mem_polySpace (z : Sph d) {L : ℕ} {g : ℝ[X]} (hg : g.natDegree ≤ L) :
    ∃ Q ∈ polySpace d L, ∀ u : Sph d,
      Q u = ((g.eval (inner ℝ (u : 𝔼 d) (z : 𝔼 d)) : ℝ) : ℂ) := by
  set l : MvPolynomial (Fin (d + 1)) ℂ :=
    ∑ i, MvPolynomial.C (((z : 𝔼 d) i : ℝ) : ℂ) * MvPolynomial.X i with hl
  have hldeg : l.totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  refine ⟨evalSph d (Polynomial.aeval l (g.map Complex.ofRealHom)),
    mem_polySpace.2 ⟨_, ?_, rfl⟩, fun u ↦ ?_⟩
  · rw [Polynomial.aeval_eq_sum_range]
    refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [Finset.mem_range, Polynomial.natDegree_map] at hk
    exact (Nat.mul_le_mul_left k hldeg).trans (by omega)
  · have hlu : MvPolynomial.eval (fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ)) l =
        ((inner ℝ (u : 𝔼 d) (z : 𝔼 d) : ℝ) : ℂ) := by
      simp [hl, PiLp.inner_apply]
    rw [evalSph_apply, ← MvPolynomial.coe_aeval_eq_eval]
    change (MvPolynomial.aeval fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ))
      (Polynomial.aeval l (g.map Complex.ofRealHom)) = _
    rw [← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (MvPolynomial.eval (fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ)) l)
      (g.map Complex.ofRealHom) = _
    rw [hlu, Polynomial.coe_aeval_eq_eval]
    exact Polynomial.eval_map_apply (f := Complex.ofRealHom) _

/-- **Zonal peaking polynomials**, powers of the reproducing kernel: for every `L` there is one
polynomial `G` of degree at most `L` with `G(1) = 1`, `0 ≤ G ≤ 1` on `[-1, 1]` and
`G(⟨u, v⟩) ≤ C (1 + L ‖u - v‖)^{-M}`, with `C` independent of `L`. -/
theorem exists_zonal_peak (hd : 1 ≤ d) (M : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∃ G : ℝ[X],
    G.natDegree ≤ L ∧ G.eval 1 = 1 ∧ (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ G.eval x ∧ G.eval x ≤ 1) ∧
      ∀ u v : Sph d, G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) * (1 + L * dist u v) ^ M ≤ C := by
  obtain ⟨C₀, hC₀⟩ := exists_abs_eval_cos_jacobiPoly_mul_le hd
  set C₁ := max C₀ 1
  set N := 2 * M + 2
  set K : ℝ := 1 + N * Real.pi with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hCK : 1 ≤ C₁ * K := one_le_mul_of_one_le_of_one_le (le_max_right _ _) hK1
  refine ⟨(C₁ * K) ^ N, one_le_pow₀ hCK, fun L ↦ ?_⟩
  set n := L / N with hn
  have hnN : n * N ≤ L := Nat.div_mul_le_self L N
  have hLn : L ≤ n * N + N := by
    have h1 := Nat.div_add_mod L N
    have h2 := Nat.mod_lt L (show 0 < N by omega)
    rw [← hn, mul_comm] at h1
    omega
  set P := jacobiPoly d n with hP
  have hP1 : 0 < P.eval 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [hP, h, jacobiPoly]
    · obtain ⟨c, _, hc, hb⟩ := exists_eval_one_jacobiPoly_bounds d
      have : (0 : ℝ) < n := Nat.cast_pos.2 h
      exact lt_of_lt_of_le (by positivity) (hb n h).1
  have heval : ∀ x : ℝ, (((Polynomial.C (P.eval 1)⁻¹ * P) ^ N).eval x) =
      (P.eval x / P.eval 1) ^ N := fun x ↦ by
    rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, inv_mul_eq_div]
  have heven : Even N := ⟨M + 1, by omega⟩
  have habs : ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x / P.eval 1| ≤ 1 := fun x hx ↦ by
    rw [abs_div, abs_of_pos hP1, div_le_one hP1]
    exact abs_eval_jacobiPoly_le_eval_one hd n hx
  refine ⟨(Polynomial.C (P.eval 1)⁻¹ * P) ^ N, ?_, ?_, fun x hx ↦ ?_, fun u v ↦ ?_⟩
  · refine Polynomial.natDegree_pow_le.trans ?_
    refine le_trans ?_ hnN
    rw [mul_comm]
    exact Nat.mul_le_mul_right N
      ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_jacobiPoly_le d n))
  · rw [heval, div_self hP1.ne', one_pow]
  · rw [heval]
    refine ⟨heven.pow_nonneg _, ?_⟩
    rw [← heven.pow_abs]
    exact pow_le_one₀ (abs_nonneg _) (habs x hx)
  · have hu : ‖(u : 𝔼 d)‖ = 1 := by simp
    have hv : ‖(v : 𝔼 d)‖ = 1 := by simp
    have hin : inner ℝ (u : 𝔼 d) (v : 𝔼 d) ∈ Icc (-1 : ℝ) 1 := by
      have := abs_real_inner_le_norm (u : 𝔼 d) (v : 𝔼 d)
      rw [hu, hv, one_mul] at this
      exact abs_le.1 this
    set θ := geoDist u v
    have hcos : Real.cos θ = inner ℝ (u : 𝔼 d) (v : 𝔼 d) := Real.cos_arccos hin.1 hin.2
    have hθ0 : 0 ≤ θ := geoDist_nonneg u v
    have hθπ : θ ≤ Real.pi := geoDist_le_pi u v
    have hdist : dist u v ≤ θ := dist_le_geoDist u v
    set p := P.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) / P.eval 1 with hp
    have h1 : |p| * (1 + n * θ) ≤ C₁ := by
      have h := hC₀ n θ hθ0 hθπ
      rw [hcos, ← hP] at h
      rw [hp, abs_div, abs_of_pos hP1, div_mul_eq_mul_div, div_le_iff₀ hP1]
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP1.le)
    have h2 : 1 + L * dist u v ≤ K * (1 + n * θ) := by
      have h3 : (L : ℝ) ≤ n * N + N := by exact_mod_cast hLn
      have h4 : (L : ℝ) * dist u v ≤ (n * N + N) * θ :=
        mul_le_mul h3 hdist dist_nonneg (by positivity)
      have h5 : (N : ℝ) * θ ≤ N * Real.pi := mul_le_mul_of_nonneg_left hθπ (by positivity)
      have h6 : (N : ℝ) * (n * θ) ≤ K * (n * θ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h7 : (N : ℝ) * 1 ≤ N * Real.pi :=
          mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) (by positivity)
        linarith
      rw [hK] at h6 ⊢
      nlinarith
    have h3 : |p| * (1 + L * dist u v) ≤ C₁ * K := by
      calc |p| * (1 + L * dist u v) ≤ |p| * (K * (1 + n * θ)) := by gcongr
        _ = |p| * (1 + n * θ) * K := by ring
        _ ≤ C₁ * K := by gcongr
    have hT : 1 ≤ 1 + L * dist u v := le_add_of_nonneg_right (by positivity)
    rw [heval, ← hp, ← heven.pow_abs]
    calc |p| ^ N * (1 + L * dist u v) ^ M ≤ |p| ^ N * (1 + L * dist u v) ^ N := by
          gcongr
          omega
      _ = (|p| * (1 + L * dist u v)) ^ N := (mul_pow _ _ _).symm
      _ ≤ (C₁ * K) ^ N := by gcongr

/-- **Peaking polynomials**: for every exponent `M` there are `J ∈ Π_L`, powers of the reproducing
kernel at `z`, with `J(z) = 1`, `|J| ≤ 1` and `|J(u)| ≤ C (1 + L ‖u - z‖)^{-M}`, with `C`
independent of `L` and `z`. -/
theorem exists_peak (hd : 1 ≤ d) (M : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) (z : Sph d),
    ∃ J ∈ polySpace d L, J z = 1 ∧ ‖J‖ ≤ 1 ∧ (∀ u, 0 ≤ (J u).re ∧ (J u).im = 0) ∧
      ∀ u, ‖J u‖ * (1 + L * dist u z) ^ M ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_zonal_peak hd M
  refine ⟨C, hC, fun L z ↦ ?_⟩
  obtain ⟨G, hG, hG1, hG01, hGb⟩ := h L
  obtain ⟨J, hJ, hJu⟩ := exists_zonal_mem_polySpace z hG
  have hin : ∀ u : Sph d, inner ℝ (u : 𝔼 d) (z : 𝔼 d) ∈ Icc (-1 : ℝ) 1 := fun u ↦ by
    have hu : ‖(u : 𝔼 d)‖ = 1 := by simp
    have hz : ‖(z : 𝔼 d)‖ = 1 := by simp
    have := abs_real_inner_le_norm (u : 𝔼 d) (z : 𝔼 d)
    rw [hu, hz, one_mul] at this
    exact abs_le.1 this
  have hnorm : ∀ u, ‖J u‖ = G.eval (inner ℝ (u : 𝔼 d) (z : 𝔼 d)) := fun u ↦ by
    rw [hJu, Complex.norm_of_nonneg (hG01 _ (hin u)).1]
  refine ⟨J, hJ, ?_, ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hz : ‖(z : 𝔼 d)‖ = 1 := by simp
    rw [hJu, real_inner_self_eq_norm_sq, hz, one_pow, hG1, Complex.ofReal_one]
  · refine (J.norm_le zero_le_one).2 fun u ↦ ?_
    rw [hnorm]
    exact (hG01 _ (hin u)).2
  · rw [hJu, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨(hG01 _ (hin u)).1, rfl⟩
  · rw [hnorm]
    exact hGb u z

end ENS
