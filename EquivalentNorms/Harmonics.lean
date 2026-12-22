/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Surface

/-!
# Spherical harmonics (M16)

`Π_L` is the sum of the spaces `ℋ_ℓ`, `ℓ ≤ L`; these spaces are orthogonal in `L²(σ)` and span a
dense subspace. The orthogonality comes from the angular derivatives, which are skew-adjoint, and
`∑_{i,j} (X_i ∂_j - X_j ∂_i)²` is `-2ℓ(ℓ + d - 1)` on `ℋ_ℓ`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace ENS

variable {d : ℕ}

/-- `Π_L` is the span of the spherical harmonics of degree at most `L`. -/
theorem polySpace_eq_iSup (d L : ℕ) : polySpace d L = ⨆ l ≤ L, harmonicSpace d l := by sorry

/-- The angular Laplacian on harmonic homogeneous polynomials. -/
theorem sum_angDeriv_angDeriv {l : ℕ} {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hq : q ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l) :
    ∑ i, ∑ j, angDeriv i j (angDeriv i j q) =
      MvPolynomial.C (-(2 * l * (l + d - 1)) : ℂ) * q := by sorry

/-- The integral of an angular derivative is zero. -/
theorem integral_evalSph_angDeriv (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    ∫ u, evalSph d (angDeriv i j q) u ∂(surface d) = 0 := by sorry

/-- Spherical harmonics of different degrees are orthogonal in `L²(σ)`. -/
theorem harmonicL2_isOrtho (hd : 1 ≤ d) {l m : ℕ} (hlm : l ≠ m) :
    harmonicL2 d l ⟂ harmonicL2 d m := by sorry

/-- The spherical harmonics span a dense subspace of `L²(σ)`. -/
theorem topologicalClosure_iSup_harmonicL2 (d : ℕ) :
    (⨆ l, harmonicL2 d l).topologicalClosure = ⊤ := by sorry

instance (d l : ℕ) : FiniteDimensional ℂ (harmonicL2 d l) := by
  unfold harmonicL2 harmonicSpace; infer_instance

/-- **Expansion in spherical harmonics**: `f = ∑ P_ℓ(f)` in `L²(σ)`. -/
theorem hasSum_starProjection_harmonicL2 (hd : 1 ≤ d) (f : Lp ℂ 2 (surface d)) :
    HasSum (fun l ↦ (harmonicL2 d l).starProjection f) f := by sorry

end ENS
