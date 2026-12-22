/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.PoissonKernel
public import EquivalentNorms.Sufficiency

/-!
# The uncertainty principle (M18): Corollary 1.1

If the harmonic measure of `E ⊆ S^d` is at least `δ` at every point of the sphere of radius
`1 - 1/L`, then `∫ |f|² dσ ≤ C (∫_E |f|² dσ + ∑_{ℓ > L} ‖P_ℓ f‖²)` for `f ∈ L²(σ)`
(J. Marzo and J. Ortega-Cerdà, *Equivalent norms for polynomials on the sphere*, Corollary 1.1).

The proof is the argument of Havin and Jöricke: the hypothesis makes `E` relatively dense, and
Proposition 2.2 with `p = 2` is applied to the projection of `f` on the degrees at most `L`.

## Implementation notes

The tail `f - ∑_{ℓ ≤ L} P_ℓ f` is estimated by passing to the limit in finite Pythagorean
identities; only the two inequalities needed are proved.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace ENS

variable {d : ℕ}

private theorem lintegral_enorm_sq (g : Lp ℂ 2 (surface d)) :
    ∫⁻ u, ‖g u‖ₑ ^ 2 ∂(surface d) = ‖g‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := surface d) (p := 2) two_ne_zero
    (Lp.aestronglyMeasurable g)
  rw [Lp.eNorm_def]
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using h.symm

/-- Pythagoras for a finite sum of projections on the spherical harmonics. -/
private theorem enorm_sum_starProjection_sq (hd : 1 ≤ d) (f : Lp ℂ 2 (surface d))
    (s : Finset ℕ) : ‖∑ l ∈ s, (harmonicL2 d l).starProjection f‖ₑ ^ 2 =
      ∑ l ∈ s, ‖(harmonicL2 d l).starProjection f‖ₑ ^ 2 := by
  have hortho : OrthogonalFamily ℂ (fun l ↦ harmonicL2 d l)
      fun l ↦ (harmonicL2 d l).subtypeₗᵢ := fun l m hlm v w ↦
    Submodule.isOrtho_iff_inner_eq.1 (harmonicL2_isOrtho hd hlm) v v.property w w.property
  have h := hortho.norm_sum (fun l ↦ (harmonicL2 d l).orthogonalProjectionOnto f) s
  have h' : ‖∑ l ∈ s, (harmonicL2 d l).starProjection f‖ ^ 2 =
      ∑ l ∈ s, ‖(harmonicL2 d l).starProjection f‖ ^ 2 := h
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h', ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]

/-- The part of `f` of degrees larger than `L` is controlled by the projections. -/
private theorem enorm_sq_tail_le (hd : 1 ≤ d) (f : Lp ℂ 2 (surface d)) (L : ℕ) :
    let q := ∑ l ∈ Finset.range (L + 1), (harmonicL2 d l).starProjection f
    let T := ∑' l : {l : ℕ // L < l}, ‖(harmonicL2 d l).starProjection f‖ₑ ^ 2
    ‖f - q‖ₑ ^ 2 ≤ T ∧ ‖f‖ₑ ^ 2 ≤ ‖q‖ₑ ^ 2 + T := by
  intro q T
  have hlim := (hasSum_starProjection_harmonicL2 hd f).tendsto_sum_nat
  have htail : ∀ n, ∑ l ∈ Finset.Ico (L + 1) n, ‖(harmonicL2 d l).starProjection f‖ₑ ^ 2 ≤ T := by
    intro n
    have hT : T = ∑' l, (Set.Ioi L).indicator
        (fun l ↦ ‖(harmonicL2 d l).starProjection f‖ₑ ^ 2) l :=
      tsum_subtype (Set.Ioi L) fun l ↦ ‖(harmonicL2 d l).starProjection f‖ₑ ^ 2
    rw [hT]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l hl ↦ ?_)) (sum_le_tsum _)
    rw [Set.indicator_of_mem]
    exact Set.mem_Ioi.2 (Finset.mem_Ico.1 hl).1
  constructor
  · refine le_of_tendsto (((ENNReal.continuous_pow 2).comp continuous_eNorm).tendsto _ |>.comp
      (hlim.sub_const q)) ?_
    filter_upwards [Filter.eventually_ge_atTop (L + 1)] with n hn
    simp only [Function.comp_apply, q]
    rw [← Finset.sum_Ico_eq_sub _ hn, enorm_sum_starProjection_sq hd]
    exact htail n
  · refine le_of_tendsto (((ENNReal.continuous_pow 2).comp continuous_eNorm).tendsto _ |>.comp
      hlim) ?_
    filter_upwards [Filter.eventually_ge_atTop (L + 1)] with n hn
    simp only [Function.comp_apply, q]
    rw [enorm_sum_starProjection_sq hd, enorm_sum_starProjection_sq hd,
      ← Finset.sum_range_add_sum_Ico _ hn]
    gcongr
    exact htail n

/-- The projection of `f` on the degrees at most `L` is represented by an element of `Π_L`. -/
private theorem exists_mem_polySpace_ae_eq (f : Lp ℂ 2 (surface d)) (L : ℕ) :
    ∃ Q ∈ polySpace d L, ⇑Q =ᵐ[surface d]
      ⇑(∑ l ∈ Finset.range (L + 1), (harmonicL2 d l).starProjection f) := by
  have h : ∀ l, ∃ F ∈ harmonicSpace d l,
      ContinuousMap.toLp (E := ℂ) 2 (surface d) ℂ F = (harmonicL2 d l).starProjection f := by
    intro l
    exact Submodule.mem_map.1 ((harmonicL2 d l).starProjection_apply_mem f)
  choose F hF hFf using h
  refine ⟨∑ l ∈ Finset.range (L + 1), F l, ?_, ?_⟩
  · rw [polySpace_eq_iSup]
    refine Submodule.sum_mem _ fun l hl ↦ ?_
    have hlL : l ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    exact Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem hlL (hF l))
  · simp_rw [← hFf, ← map_sum]
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (surface d) _).symm

/-- **Corollary 1.1**, for relatively dense sets. The function `P ℓ` is the projection of `f` on the
spherical harmonics of degree `ℓ`. -/
theorem exists_lintegral_le_add_tsum (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0, ∀ (L : ℕ) (E : Set (Sph d)), DenseBound (surface d) r ρ L E →
      ∀ f : Lp ℂ 2 (surface d), ∫⁻ u, ‖f u‖ₑ ^ 2 ∂(surface d) ≤
        C * (∫⁻ u in E, ‖f u‖ₑ ^ 2 ∂(surface d) +
          ∑' l : {l : ℕ // L < l}, ‖(harmonicL2 d l).starProjection f‖ₑ ^ 2) := by
  obtain ⟨D, hD⟩ := exists_isDoubling_surface hd
  obtain ⟨C, hC⟩ := proposition2_2 hd (p := 2) one_le_two D hr hρ
  refine ⟨2 * C + 1, fun L E hE f ↦ ?_⟩
  obtain ⟨Q, hQ, hQq⟩ := exists_mem_polySpace_ae_eq f L
  obtain ⟨hg, hf⟩ := enorm_sq_tail_le hd f L
  set q := ∑ l ∈ Finset.range (L + 1), (harmonicL2 d l).starProjection f
  set T := ∑' l : {l : ℕ // L < l}, ‖(harmonicL2 d l).starProjection f‖ₑ ^ 2
  set I := ∫⁻ u in E, ‖f u‖ₑ ^ 2 ∂(surface d)
  have hLS := hC (surface d) hD L E hE Q hQ
  simp only [ENNReal.rpow_two] at hLS
  have hqQ : ‖q‖ₑ ^ 2 = ∫⁻ u, ‖Q u‖ₑ ^ 2 ∂(surface d) := by
    rw [← lintegral_enorm_sq]
    exact lintegral_congr_ae (hQq.mono fun u hu ↦ by simp only [hu])
  have hmeas : Measurable fun u ↦ ‖f u‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable f).eNorm.pow_const 2
  have hE' : ∫⁻ u in E, ‖Q u‖ₑ ^ 2 ∂(surface d) ≤ 2 * (I + T) := by
    have hpt : ∀ᵐ u ∂(surface d), ‖Q u‖ₑ ^ 2 ≤ 2 * (‖f u‖ₑ ^ 2 + ‖(f - q) u‖ₑ ^ 2) := by
      filter_upwards [hQq, Lp.coeFn_sub f q] with u hu hsub
      have h1 : Q u = f u - (f - q) u := by
        rw [hu, hsub, Pi.sub_apply, sub_sub_cancel]
      rw [h1]
      refine le_trans (pow_le_pow_left eNorm_sub_le 2) ?_
      have h2 := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖f u‖ₑ ‖(f - q) u‖ₑ one_le_two
      simp only [ENNReal.rpow_two] at h2
      rwa [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h2
    refine le_trans (lintegral_mono_ae (ae_restrict_of_ae hpt)) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left hmeas]
    gcongr
    exact le_trans (setLIntegral_le_lintegral _ _) (le_trans (lintegral_enorm_sq _).le hg)
  rw [lintegral_enorm_sq]
  calc ‖f‖ₑ ^ 2 ≤ ‖q‖ₑ ^ 2 + T := hf
    _ ≤ C * (2 * (I + T)) + (I + T) := by
        gcongr
        · rw [hqQ]
          exact le_trans hLS (by gcongr)
        · exact le_add_self
    _ = ((2 * C + 1 : ℝ≥0) : ℝ≥0∞) * (I + T) := by
        push_cast
        ring

/-- **Corollary 1.1** (uncertainty principle). Let `h_x(E) ≥ δ > 0` for all `x` with `|x| = 1 -
1/L`. Then `∫ |f|² dσ ≤ C (∫_E |f|² dσ + ∑_{ℓ > L} ‖P_ℓ f‖²)` for all `f ∈ L²(σ)`, where `C`
depends only on `δ` and the dimension. The projections `P_ℓ` on the spherical harmonics of degree
`ℓ` are given by their characteristic property. -/
theorem corollary1_1 (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ≥0, ∀ L : ℕ, 1 ≤ L →
    ∀ E : Set (Sph d),
      (∀ x : EuclideanSpace ℝ (Fin (d + 1)), ‖x‖ = 1 - 1 / (L : ℝ) → δ ≤ harmonicMeasure x E) →
        ∀ (f : Lp ℂ 2 (surface d)) (P : ℕ → Lp ℂ 2 (surface d)),
          (∀ l, P l ∈ harmonicL2 d l ∧ f - P l ∈ (harmonicL2 d l)ᗮ) →
            ∫⁻ u, ‖f u‖ₑ ^ 2 ∂(surface d) ≤
              C * (∫⁻ u in E, ‖f u‖ₑ ^ 2 ∂(surface d) + ∑' l : {l : ℕ // L < l}, ‖P l‖ₑ ^ 2) := by
  obtain ⟨r, hr, ρ, hρ, hdense⟩ := exists_denseBound_of_le_harmonicMeasure hd hδ
  obtain ⟨C, hC⟩ := exists_lintegral_le_add_tsum hd hr hρ
  refine ⟨C, fun L hL E hE f P hP ↦ ?_⟩
  have hPf : ∀ l, P l = (harmonicL2 d l).starProjection f := fun l ↦
    (Submodule.eq_starProjection_of_mem_orthogonal (hP l).1 (hP l).2).symm
  simp only [hPf]
  exact hC L E (hdense L hL E hE) f

end ENS
