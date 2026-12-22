/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Measures.DoublingIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Definitions for "Equivalent norms for polynomials on the sphere"

J. Marzo, J. Ortega-Cerdà, *Equivalent norms for polynomials on the sphere*, IMRN 2008, rnm154.

`Sph d` is the unit sphere `𝕊^d` of `ℝ^{d+1}`, `surface d` its surface measure `σ`, `cap u δ` the
geodesic ball `B(u, δ)` and `scaledCap u r L` the ball `B(u, r/L)`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

/-- The unit sphere `𝕊^d` of `ℝ^{d+1}`. -/
abbrev Sph (d : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

variable {d : ℕ}

/-- The geodesic distance `d(u, v) = arccos ⟨u, v⟩`. -/
def geoDist (u v : Sph d) : ℝ :=
  Real.arccos (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))))

/-- The geodesic ball (spherical cap) `B(u, δ)`. -/
def cap (u : Sph d) (δ : ℝ) : Set (Sph d) := {v | geoDist u v < δ}

/-- The geodesic ball `B(u, r/L)`, written without division: for `L = 0` (and `r > 0`) it is the
whole sphere. -/
def scaledCap (u : Sph d) (r : ℝ) (L : ℕ) : Set (Sph d) := {v | L * geoDist u v < r}

/-- The surface measure `σ` of `𝕊^d`. -/
abbrev surface (d : ℕ) : Measure (Sph d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-- The coordinate `u ↦ u_i` as a continuous complex function on the sphere. -/
def coord (d : ℕ) (i : Fin (d + 1)) : C(Sph d, ℂ) :=
  ⟨fun u ↦ (((u : EuclideanSpace ℝ (Fin (d + 1))) i : ℝ) : ℂ), by fun_prop⟩

/-- Restriction to the sphere of polynomials in `d + 1` variables with complex coefficients. -/
def evalSph (d : ℕ) : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] C(Sph d, ℂ) :=
  MvPolynomial.aeval (coord d)

/-- The space `Π_L` of the restrictions to `𝕊^d` of the polynomials of degree at most `L`. It is
the span of the spherical harmonics of degree at most `L`, see `ENS.polySpace_eq_iSup`. -/
def polySpace (d L : ℕ) : Submodule ℂ C(Sph d, ℂ) :=
  (MvPolynomial.restrictTotalDegree (Fin (d + 1)) ℂ L).map (evalSph d).toLinearMap

/-- The space `ℋ_ℓ` of the spherical harmonics of degree `ℓ`: restrictions to the sphere of the
homogeneous polynomials `p` of degree `ℓ` that are harmonic, `∑ᵢ ∂²p/∂Xᵢ² = 0`. -/
def harmonicSpace (d l : ℕ) : Submodule ℂ C(Sph d, ℂ) :=
  (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ l ⊓
    LinearMap.ker (∑ i, (MvPolynomial.pderiv i).toLinearMap ∘ₗ
      (MvPolynomial.pderiv i).toLinearMap)).map (evalSph d).toLinearMap

/-- `harmonicSpace` in terms of the harmonic polynomials of Tau Ceti. -/
theorem harmonicSpace_eq_map (d l : ℕ) : harmonicSpace d l =
    (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l).map (evalSph d).toLinearMap := by
  unfold harmonicSpace
  congr 1
  ext p
  simp [MvPolynomial.mem_harmonicSubmodule_iff, MvPolynomial.laplacian_apply]

/-- `μ` is **doubling** with constant `D`: `μ(B(u, 2δ)) ≤ D μ(B(u, δ))` (Definition 1.2). -/
def IsDoubling (D : ℝ≥0) (μ : Measure (Sph d)) : Prop :=
  ∀ (u : Sph d) (δ : ℝ), 0 < δ → μ (cap u (2 * δ)) ≤ D * μ (cap u δ)

/-- The inequality `∫ |Q|^p dμ ≤ C ∫_E |Q|^p dμ` for all `Q ∈ Π_L`: one set and one degree. -/
def LSBound (p : ℝ) (μ : Measure (Sph d)) (C : ℝ≥0) (L : ℕ) (E : Set (Sph d)) : Prop :=
  ∀ Q ∈ polySpace d L, ∫⁻ u, ‖Q u‖ₑ ^ p ∂μ ≤ C * ∫⁻ u in E, ‖Q u‖ₑ ^ p ∂μ

/-- The sequence of sets `E_L` is **`L^p(μ)`-Logvinenko–Sereda** (Definition 1.3). -/
def IsLogvinenkoSereda (p : ℝ) (μ : Measure (Sph d)) (E : ℕ → Set (Sph d)) : Prop :=
  ∃ C : ℝ≥0, ∀ L, LSBound p μ C L (E L)

/-- The inequality `μ(E ∩ B(u, r/L)) ≥ ρ μ(B(u, r/L))` for all `u`: one set and one degree. -/
def DenseBound (μ : Measure (Sph d)) (r : ℝ) (ρ : ℝ≥0) (L : ℕ) (E : Set (Sph d)) : Prop :=
  ∀ u : Sph d, ρ * μ (scaledCap u r L) ≤ μ (E ∩ scaledCap u r L)

/-- The sequence of sets `E_L` is **`μ`-relatively dense** (Definition 1.4). -/
def IsRelDense (μ : Measure (Sph d)) (E : ℕ → Set (Sph d)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ L, DenseBound μ r ρ L (E L)

/-- The harmonic measure `h_x(F)` of `F ⊆ 𝕊^d` from a point `x` of the ball: the Poisson integral
of the indicator function of `F`. -/
def harmonicMeasure (x : EuclideanSpace ℝ (Fin (d + 1))) (F : Set (Sph d)) : ℝ :=
  ((surface d).real univ)⁻¹ *
    ∫ u in F, (1 - ‖x‖ ^ 2) / ‖x - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ (d + 1) ∂(surface d)

/-- The measure `ω dσ` of a weight `ω ≥ 0`. -/
def weightMeasure (w : Sph d → ℝ≥0) : Measure (Sph d) :=
  (surface d).withDensity fun u ↦ (w u : ℝ≥0∞)

/-- A weight: a nonnegative measurable function with finite integral. -/
structure IsWeight (w : Sph d → ℝ≥0) : Prop where
  measurable : Measurable w
  lintegral_ne_top : ∫⁻ u, (w u : ℝ≥0∞) ∂(surface d) ≠ ∞

/-- The class `A_∞` (Definition 1.6), `ω(B) ≤ B₀ (σ(B)/σ(E))^β ω(E)` for `E ⊆ B`, written without
quotients. -/
def IsAInfty (w : Sph d → ℝ≥0) : Prop :=
  ∃ B₀ : ℝ≥0, ∃ β : ℝ, 0 < β ∧ ∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ E ⊆ cap u δ, MeasurableSet E →
    surface d E ^ β * weightMeasure w (cap u δ) ≤
      B₀ * surface d (cap u δ) ^ β * weightMeasure w E

/-- The class `RH_∞` (Definition 3.2): on every cap `B`, `ω ≤ C σ(B)⁻¹ ∫_B ω dσ` almost
everywhere. -/
def IsRHInfty (w : Sph d → ℝ≥0) : Prop :=
  ∃ C : ℝ≥0, ∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ᵐ v ∂(surface d).restrict (cap u δ),
    surface d (cap u δ) * w v ≤ C * weightMeasure w (cap u δ)

/-- The subspace of `L²(σ)` of the spherical harmonics of degree `ℓ`. -/
def harmonicL2 (d l : ℕ) : Submodule ℂ (Lp ℂ 2 (surface d)) :=
  (harmonicSpace d l).map (ContinuousMap.toLp (E := ℂ) 2 (surface d) ℂ).toLinearMap

end ENS
