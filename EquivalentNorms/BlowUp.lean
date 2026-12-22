/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.ZeroSet
public import EquivalentNorms.Doubling
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The blow-up argument (M11): inequality (9) in the proof of Proposition 2.2
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- **Compactness for harmonic functions** (normal families): a sequence of harmonic functions on the
ball of radius `2` with bounded `L^p` norm has a subsequence that converges uniformly on the ball of
radius `3/2` to a harmonic function. -/
theorem exists_subseq_tendstoUniformlyOn {p : ℝ} (hp : 1 ≤ p) {f : ℕ → (𝔼 d) → ℂ}
    (hf : ∀ n, InnerProductSpace.HarmonicOnNhd (f n) (ball 0 2)) {C : ℝ≥0}
    (hC : ∀ n, ∫⁻ x in ball (0 : 𝔼 d) 2, ‖f n x‖ₑ ^ p ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : (𝔼 d) → ℂ), StrictMono φ ∧
      InnerProductSpace.HarmonicOnNhd g (ball 0 (3 / 2)) ∧
      TendstoUniformlyOn (fun n ↦ f (φ n)) g Filter.atTop (ball 0 (3 / 2)) := by sorry

/-- The change of variables of the blow-up at `z`: `v ↦ s⁻¹ T⁻¹ (v - z)`, where the isometry `T` takes
the unit vector `N` to `z`. It sends the sphere into the quadric of curvature `s`. -/
def blowUp (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) (s : ℝ) (v : Sph d) : 𝔼 d :=
  s⁻¹ • T.symm ((v : 𝔼 d) - z)

theorem blowUp_mem_quadric {T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)} {z : Sph d} {N : 𝔼 d} (hT : T N = z) {s : ℝ}
    (hs : 0 < s) (v : Sph d) : blowUp T z s v ∈ quadric N s := by sorry

theorem dist_blowUp (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) {s : ℝ} (hs : 0 < s) (v w : Sph d) :
    dist (blowUp T z s v) (blowUp T z s w) = dist v w / s := by sorry

/-- **Weak limits of the rescaled measures**: the limit `m` of the measures and the limit `τ ≤ m` of
their restrictions to the sets `E_n`. -/
theorem exists_limit_measures (hd : 1 ≤ d) (D : ℝ≥0) {r : ℝ} {ρ : ℝ≥0} (hρ : 0 < ρ) {N : 𝔼 d}
    (hN : ‖N‖ = 1) {μ : ℕ → Measure (Sph d)} [∀ n, IsFiniteMeasure (μ n)] (h0 : ∀ n, μ n ≠ 0)
    (hμ : ∀ n, MDoubling D (μ n)) {T : ℕ → (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)} {z : ℕ → Sph d}
    (hT : ∀ n, T n N = z n) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hsr : ∀ n, s n ≤ r)
    {E : ℕ → Set (Sph d)} (hE : ∀ n, MeasurableSet (E n))
    (hdense : ∀ n, ρ * μ n (ball (z n) (s n)) ≤ μ n (E n ∩ ball (z n) (s n))) :
    ∃ (φ : ℕ → ℕ) (κ : ℝ) (m τ : Measure (𝔼 d)) (A : ℝ≥0), StrictMono φ ∧ 0 ≤ κ ∧
      IsFiniteMeasure m ∧ m (quadric N κ)ᶜ = 0 ∧
      (∀ y ∈ quadric N κ, ‖y‖ ≤ 5 / 4 → ∀ t, 0 < t → t ≤ 1 / 2 →
        m (ball y (2 * t)) ≤ A * m (closedBall y t)) ∧
      τ ≤ m ∧ τ (closedBall 0 1)ᶜ = 0 ∧ τ ≠ 0 ∧
      ∀ (g : ℕ → (𝔼 d) → ℝ) (g' : (𝔼 d) → ℝ), ContinuousOn g' (closedBall 0 1) → (∀ n y, 0 ≤ g n y) →
        TendstoUniformlyOn g g' Filter.atTop (closedBall 0 1) →
        Filter.liminf (fun n ↦ (μ (φ n) (ball (z (φ n)) (s (φ n))))⁻¹ *
          ∫⁻ v in E (φ n) ∩ ball (z (φ n)) (s (φ n)),
            ENNReal.ofReal (g n (blowUp (T (φ n)) (z (φ n)) (s (φ n)) v)) ∂(μ (φ n))) Filter.atTop = 0 →
          ∫⁻ y, ENNReal.ofReal (g' y) ∂τ = 0 := by sorry

/-- **Inequality (9)**, in terms of the harmonic function: if `|h(z)|^p` is comparable to the mean of
`|h|^p` over the ball of radius `2s`, and `E` has density at least `ρ` in the ball `B(z, s)` of the
sphere, then `|h(z)|^p` is controlled by the mean over `E ∩ B(z, s)`. The constant does not depend on
the measure, the radius `s ≤ r`, the set, the point and the function. -/
theorem exists_key_estimate (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (D : ℝ≥0) {r : ℝ} (hr : 0 < r)
    {ρ ε : ℝ≥0} (hρ : 0 < ρ) (hε : 0 < ε) : ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      MDoubling D μ → ∀ s : ℝ, 0 < s → s ≤ r → ∀ (E : Set (Sph d)) (z : Sph d), MeasurableSet E →
        ρ * μ (ball z s) ≤ μ (E ∩ ball z s) → ∀ h : (𝔼 d) → ℂ,
          InnerProductSpace.HarmonicOnNhd h (ball (z : 𝔼 d) (2 * s)) →
          ε * ⨍⁻ x in ball (z : 𝔼 d) (2 * s), ‖h x‖ₑ ^ p ≤ ‖h z‖ₑ ^ p →
            ‖h z‖ₑ ^ p * μ (ball z s) ≤ C * ∫⁻ v in E ∩ ball z s, ‖h v‖ₑ ^ p ∂μ := by sorry

end ENS
