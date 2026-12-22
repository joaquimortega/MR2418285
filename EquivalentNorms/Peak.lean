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
      Q u = ((g.eval (inner ℝ (u : 𝔼 d) (z : 𝔼 d)) : ℝ) : ℂ) := by sorry

/-- **Zonal peaking polynomials**, powers of the reproducing kernel: for every `L` there is one
polynomial `G` of degree at most `L` with `G(1) = 1`, `0 ≤ G ≤ 1` on `[-1, 1]` and
`G(⟨u, v⟩) ≤ C (1 + L ‖u - v‖)^{-M}`, with `C` independent of `L`. -/
theorem exists_zonal_peak (hd : 1 ≤ d) (M : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∃ G : ℝ[X],
    G.natDegree ≤ L ∧ G.eval 1 = 1 ∧ (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ G.eval x ∧ G.eval x ≤ 1) ∧
      ∀ u v : Sph d, G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) * (1 + L * dist u v) ^ M ≤ C := by sorry

/-- **Peaking polynomials**: for every exponent `M` there are `J ∈ Π_L`, powers of the reproducing
kernel at `z`, with `J(z) = 1`, `|J| ≤ 1` and `|J(u)| ≤ C (1 + L ‖u - z‖)^{-M}`, with `C`
independent of `L` and `z`. -/
theorem exists_peak (hd : 1 ≤ d) (M : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) (z : Sph d),
    ∃ J ∈ polySpace d L, J z = 1 ∧ ‖J‖ ≤ 1 ∧ (∀ u, 0 ≤ (J u).re ∧ (J u).im = 0) ∧
      ∀ u, ‖J u‖ * (1 + L * dist u z) ^ M ≤ C := by sorry

end ENS
