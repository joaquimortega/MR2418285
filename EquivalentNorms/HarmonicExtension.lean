/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Harmonics
public import EquivalentNorms.Regularization
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Harmonic extension of the polynomials on the sphere (M09)

An element of `Π_L` is the restriction of a harmonic polynomial `h` of degree at most `L`, and
`∫_{|1-|x|| < r/L} |h|^p dm ≲ L⁻¹ ∫ |h|^p dσ` (J. Marzo, J. Funct. Anal. 250 (2007), Corollary 4.3).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- The value of a polynomial at a point of `ℝ^{d+1}`. -/
def evalE (q : MvPolynomial (Fin (d + 1)) ℂ) (x : 𝔼 d) : ℂ :=
  MvPolynomial.eval (fun i ↦ ((x i : ℝ) : ℂ)) q

theorem evalE_coe (q : MvPolynomial (Fin (d + 1)) ℂ) (u : Sph d) : evalE q u = evalSph d q u := by
  sorry

/-- A polynomial with zero Laplacian is a harmonic function. -/
theorem harmonicOnNhd_evalE {q : MvPolynomial (Fin (d + 1)) ℂ} (hq : q.laplacian = 0)
    (s : Set (𝔼 d)) : InnerProductSpace.HarmonicOnNhd (evalE q) s := by sorry

/-- **Harmonic extension**: every `Q ∈ Π_L` is the restriction of a harmonic polynomial of degree at
most `L`. -/
theorem exists_harmonic_extension {L : ℕ} {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d L) :
    ∃ q : MvPolynomial (Fin (d + 1)) ℂ, q.totalDegree ≤ L ∧ q.laplacian = 0 ∧ evalSph d q = Q := by
  sorry

/-- The `L^p` means of a harmonic polynomial over spheres increase with the radius, `p ≥ 1`. -/
theorem lintegral_evalE_smul_mono {p : ℝ} (hp : 1 ≤ p) {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hq : q.laplacian = 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫⁻ u : Sph d, ‖evalE q (s • (u : 𝔼 d))‖ₑ ^ p ∂(surface d) ≤
      ∫⁻ u : Sph d, ‖evalE q (t • (u : 𝔼 d))‖ₑ ^ p ∂(surface d) := by sorry

/-- **Growth outside the sphere**: the `L^p` mean over the sphere of radius `1 + r/L` is
controlled by the mean over the unit sphere, for harmonic polynomials of degree at most `L`. -/
theorem exists_lintegral_evalE_smul_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (r : ℝ) : ∃ C : ℝ≥0,
    ∀ L : ℕ, 1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ, q.laplacian = 0 → q.totalDegree ≤ L →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 + r / L →
        ∫⁻ u : Sph d, ‖evalE q (t • (u : 𝔼 d))‖ₑ ^ p ∂(surface d) ≤
          C * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d) := by sorry

/-- **Corollary 4.3 of Marzo**: the `L^p` norm on a shell of width `r/L` around the sphere. -/
theorem exists_lintegral_shell_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ≥0, ∀ L : ℕ, 1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ, q.laplacian = 0 →
      q.totalDegree ≤ L → ∫⁻ x in {x : 𝔼 d | |1 - ‖x‖| < r / L}, ‖evalE q x‖ₑ ^ p ≤
        C * (L : ℝ≥0∞)⁻¹ * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d) := by sorry

end ENS
