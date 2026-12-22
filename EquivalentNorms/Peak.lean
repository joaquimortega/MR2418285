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

The test functions of the proof of Proposition 2.1 of the paper: powers of
`P_n^{(1+λ, λ)}(⟨v, z⟩)`, normalized to be `1` at `z`. For every exponent `M` there is, for each
degree `L` and each point `z`, an element `J` of `Π_L` with `J z = 1`, `0 ≤ J ≤ 1` and
`J u ≤ C (1 + L ‖u - z‖)^{-M}` (`ENS.exists_peak`); the polynomial of one variable behind it is
`ENS.exists_zonal_peak`. The decay comes from the bound
`ENS.exists_abs_eval_cos_jacobiPoly_mul_le` on the Jacobi polynomial.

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

/-- The normalized kernel decays: `|P_n(⟨u, v⟩) / P_n(1)| (1 + n θ) ≤ C`, where `θ` is the geodesic
distance. -/
private lemma exists_abs_eval_inner_div_mul_le (hd : 1 ≤ d) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ)
    (u v : Sph d), |(jacobiPoly d n).eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) /
      (jacobiPoly d n).eval 1| * (1 + n * geoDist u v) ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_eval_cos_jacobiPoly_mul_le hd
  refine ⟨max C 1, le_max_right _ _, fun n u v => ?_⟩
  have hin : inner ℝ (u : 𝔼 d) (v : 𝔼 d) ∈ Icc (-1 : ℝ) 1 :=
    real_inner_mem_Icc_of_norm_eq_one (by simp) (by simp)
  have hP := eval_one_jacobiPoly_pos d n
  have hcos : Real.cos (geoDist u v) = inner ℝ (u : 𝔼 d) (v : 𝔼 d) :=
    Real.cos_arccos hin.1 hin.2
  have h := hC n (geoDist u v) (geoDist_nonneg u v) (geoDist_le_pi u v)
  rw [hcos] at h
  rw [abs_div, abs_of_pos hP, div_mul_eq_mul_div, div_le_iff₀ hP]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le)

/-- With `n = L / N`, the weight `1 + L ‖u - v‖` is controlled by `1 + n θ`. -/
private lemma one_add_mul_dist_le {L n N : ℕ} (hN : 1 ≤ N) (hL : L ≤ n * N + N) (u v : Sph d) :
    1 + L * dist u v ≤ (1 + N * Real.pi) * (1 + n * geoDist u v) := by
  have hθ0 : 0 ≤ geoDist u v := geoDist_nonneg u v
  have h3 : (L : ℝ) ≤ n * N + N := by exact_mod_cast hL
  have h4 : (L : ℝ) * dist u v ≤ (n * N + N) * geoDist u v :=
    mul_le_mul h3 (dist_le_geoDist u v) dist_nonneg (by positivity)
  have h5 : (N : ℝ) * geoDist u v ≤ N * Real.pi :=
    mul_le_mul_of_nonneg_left (geoDist_le_pi u v) (by positivity)
  have h6 : (N : ℝ) * (n * geoDist u v) ≤ (1 + N * Real.pi) * (n * geoDist u v) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h7 : (N : ℝ) * 1 ≤ N * Real.pi :=
      mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) (by positivity)
    linarith
  nlinarith

/-- **Zonal peaking polynomials**, powers of the reproducing kernel: for every `L` there is one
polynomial `G` of degree at most `L` with `G(1) = 1`, `0 ≤ G ≤ 1` on `[-1, 1]` and
`G(⟨u, v⟩) ≤ C (1 + L ‖u - v‖)^{-M}`, with `C` independent of `L`. -/
theorem exists_zonal_peak (hd : 1 ≤ d) (M : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∃ G : ℝ[X],
    G.natDegree ≤ L ∧ G.eval 1 = 1 ∧ (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ G.eval x ∧ G.eval x ≤ 1) ∧
      ∀ u v : Sph d, G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) * (1 + L * dist u v) ^ M ≤ C := by
  obtain ⟨C₁, hC₁, hdecay⟩ := exists_abs_eval_inner_div_mul_le hd
  set N := 2 * M + 2
  set K : ℝ := 1 + N * Real.pi
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hCK : 1 ≤ C₁ * K := one_le_mul_of_one_le_of_one_le hC₁ hK1
  refine ⟨(C₁ * K) ^ N, one_le_pow₀ hCK, fun L ↦ ?_⟩
  set n := L / N with hn
  have hnN : n * N ≤ L := Nat.div_mul_le_self L N
  have hLn : L ≤ n * N + N := by
    have h1 := Nat.div_add_mod L N
    have h2 := Nat.mod_lt L (show 0 < N by omega)
    rw [← hn, mul_comm] at h1
    omega
  set P := jacobiPoly d n
  have hP1 : 0 < P.eval 1 := eval_one_jacobiPoly_pos d n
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
  · set p := P.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) / P.eval 1 with hp
    have h1 : |p| * (1 + n * geoDist u v) ≤ C₁ := hdecay n u v
    have h2 : 1 + L * dist u v ≤ K * (1 + n * geoDist u v) :=
      one_add_mul_dist_le (by omega) hLn u v
    have h3 : |p| * (1 + L * dist u v) ≤ C₁ * K := by
      calc |p| * (1 + L * dist u v) ≤ |p| * (K * (1 + n * geoDist u v)) := by gcongr
        _ = |p| * (1 + n * geoDist u v) * K := by ring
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
  have hin : ∀ u : Sph d, inner ℝ (u : 𝔼 d) (z : 𝔼 d) ∈ Icc (-1 : ℝ) 1 := fun u ↦
    real_inner_mem_Icc_of_norm_eq_one (by simp) (by simp)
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
