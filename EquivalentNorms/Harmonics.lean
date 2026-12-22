/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Surface
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Spherical harmonics (M16)

`Π_L` is the sum of the spaces `ℋ_ℓ`, `ℓ ≤ L`; these spaces are orthogonal in `L²(σ)` and span a
dense subspace. The orthogonality comes from the angular derivatives, which are skew-adjoint, and
`∑_{i,j} (X_i ∂_j - X_j ∂_i)²` is `-2ℓ(ℓ + d - 1)` on `ℋ_ℓ`.

## Implementation notes

* The orthogonality is first proved for the bilinear form `∫ p q dσ`, without conjugation; the
  `L²(σ)` statement follows by applying it to the conjugate of one of the two polynomials.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace ENS

variable {d : ℕ}

/-- The polynomial `|X|²` restricts to the constant `1` on the sphere. -/
private theorem evalSph_normSq : evalSph d (MvPolynomial.normSq (Fin (d + 1)) ℂ) = 1 := by
  ext u
  have hu : ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.real_norm_sq_eq] at hu
  rw [evalSph_apply, MvPolynomial.eval_normSq, one_apply]
  exact_mod_cast hu

/-- `Π_L` is the span of the spherical harmonics of degree at most `L`. -/
theorem polySpace_eq_iSup (d L : ℕ) : polySpace d L = ⨆ l ≤ L, harmonicSpace d l := by
  refine le_antisymm (fun Q hQ ↦ ?_) (iSup₂_le fun l hl Q hQ ↦ ?_)
  · obtain ⟨q, hq, rfl⟩ := mem_polySpace.1 hQ
    rw [← MvPolynomial.sum_homogeneousComponent q, map_sum]
    refine Submodule.sum_mem _ fun e he ↦ ?_
    have heL : e ≤ L := by
      rw [Finset.mem_range] at he
      omega
    obtain ⟨h, hh, -⟩ := MvPolynomial.existsUnique_sum_normSq_pow_mul_eq
      (MvPolynomial.homogeneousComponent_isHomogeneous e q)
    rw [← hh, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_mul, map_pow, evalSph_normSq, one_pow, one_mul]
    refine Submodule.mem_iSup_of_mem (e - 2 * (k : ℕ)) (Submodule.mem_iSup_of_mem (by omega) ?_)
    rw [harmonicSpace_eq_map]
    exact Submodule.mem_map_of_mem (h k).property
  · rw [harmonicSpace_eq_map] at hQ
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 hQ
    exact mem_polySpace.2 ⟨q, (MvPolynomial.mem_harmonicSubmodule_iff.1 hq).1.totalDegree_le.trans
      hl, rfl⟩

/-- The square of an angular derivative, expanded. -/
private theorem angDeriv_angDeriv (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    angDeriv i j (angDeriv i j q) =
      .X i ^ 2 * MvPolynomial.pderiv j (MvPolynomial.pderiv j q) +
        .X j ^ 2 * MvPolynomial.pderiv i (MvPolynomial.pderiv i q) -
        2 * (.X i * (.X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j q))) -
        .X i * MvPolynomial.pderiv i q - .X j * MvPolynomial.pderiv j q +
        (if i = j then .X i * MvPolynomial.pderiv j q + .X j * MvPolynomial.pderiv i q
          else 0) := by
  split_ifs with h
  · subst h
    simp only [angDeriv, sub_self, mul_zero, map_zero]
    ring
  · simp only [angDeriv, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne h, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]
    rw [MvPolynomial.pderiv_comm j i q]
    ring

/-- The angular Laplacian on harmonic homogeneous polynomials. -/
theorem sum_angDeriv_angDeriv {l : ℕ} {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hq : q ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l) :
    ∑ i, ∑ j, angDeriv i j (angDeriv i j q) =
      MvPolynomial.C (-(2 * l * (l + d - 1)) : ℂ) * q := by
  obtain ⟨hom, hlap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.1 hq
  rw [MvPolynomial.laplacian_apply] at hlap
  have heuler : ∑ i, .X i * MvPolynomial.pderiv i q = (l : MvPolynomial (Fin (d + 1)) ℂ) * q := by
    rw [hom.sum_X_mul_pderiv, nsmul_eq_mul]
  have h1 : ∑ i : Fin (d + 1), ∑ j, .X i ^ 2 * MvPolynomial.pderiv j (MvPolynomial.pderiv j q)
      = 0 := by
    simp only [← Finset.mul_sum, hlap, mul_zero, Finset.sum_const_zero]
  have h2 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      .X j ^ 2 * MvPolynomial.pderiv i (MvPolynomial.pderiv i q) = 0 := by
    rw [Finset.sum_comm]
    exact h1
  have h3 : ∀ i, ∑ j, .X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j q) =
      (l : MvPolynomial (Fin (d + 1)) ℂ) * MvPolynomial.pderiv i q -
        MvPolynomial.pderiv i q := by
    intro i
    have h := congr(MvPolynomial.pderiv i $heuler)
    simp only [map_sum, MvPolynomial.pderiv_mul, Finset.sum_add_distrib, MvPolynomial.pderiv_X,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Derivation.map_natCast, zero_add] at h
    exact eq_sub_of_add_eq' h
  have h4 : ∑ i, ∑ j, .X i * (.X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j q)) =
      (l : MvPolynomial (Fin (d + 1)) ℂ) * (l * q) - l * q := by
    simp only [← Finset.mul_sum, h3, mul_sub, Finset.sum_sub_distrib, mul_left_comm _
      (l : MvPolynomial (Fin (d + 1)) ℂ), heuler]
  simp only [angDeriv_angDeriv, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum
    Finset.univ _ (2 : MvPolynomial (Fin (d + 1)) ℂ), h1, h2, h4, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    heuler]
  simp only [map_neg, map_mul, map_sub, map_add, map_natCast, map_ofNat, map_one]
  push_cast
  ring

/-- The integral of an angular derivative is zero. -/
theorem integral_evalSph_angDeriv (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    ∫ u, evalSph d (angDeriv i j q) u ∂(surface d) = 0 := by
  by_cases hij : i = j
  · subst hij
    simp [angDeriv]
  have h := isONPair_single hij
  have hmeas : ∀ (t : ℝ) (p : MvPolynomial (Fin (d + 1)) ℂ),
      AEStronglyMeasurable (fun u ↦ evalSph d p (rot h t u)) (surface d) := fun t p ↦
    ((map_continuous (evalSph d p)).measurable.comp
      (measurePreserving_rot h t).measurable).aestronglyMeasurable
  have hconst : ∀ t : ℝ, ∫ u, evalSph d q (rot h t u) ∂(surface d) =
      ∫ u, evalSph d q u ∂(surface d) := by
    intro t
    conv_rhs => rw [← (measurePreserving_rot h t).map_eq]
    rw [integral_map (measurePreserving_rot h t).measurable.aemeasurable
      (map_continuous (evalSph d q)).aestronglyMeasurable]
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := surface d) (x₀ := (0 : ℝ)) (s := univ)
    (F := fun t u ↦ evalSph d q (rot h t u))
    (F' := fun t u ↦ evalSph d (angDeriv i j q) (rot h t u))
    (bound := fun _ ↦ ‖evalSph d (angDeriv i j q)‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦ hmeas t q)
    (by
      simp only [rot_zero]
      exact (map_continuous (evalSph d q)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    (hmeas 0 _)
    (Filter.Eventually.of_forall fun u t _ ↦ (evalSph d _).norm_coe_le_norm _)
    (integrable_const _)
    (Filter.Eventually.of_forall fun u t _ ↦ by
      rw [← rotDeriv_single]
      exact hasDerivAt_evalSph_rot h q u t)).2
  simp only [hconst, rot_zero] at hderiv
  exact hderiv.unique (hasDerivAt_const _ _)

/-- Complex conjugation of the coefficients is complex conjugation on the sphere. -/
private theorem evalSph_map_conj (q : MvPolynomial (Fin (d + 1)) ℂ) :
    evalSph d (MvPolynomial.map (starRingEnd ℂ) q) = star (evalSph d q) := by
  ext u
  rw [ContinuousMap.star_apply, evalSph_apply, evalSph_apply, MvPolynomial.eval_map,
    ← starRingEnd_apply, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  congr 1
  funext i
  simp

private theorem integrable_evalSph (p : MvPolynomial (Fin (d + 1)) ℂ) :
    Integrable (evalSph d p) (surface d) :=
  (map_continuous (evalSph d p)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The angular derivatives are skew-adjoint for the bilinear form `∫ p q dσ`. -/
private theorem integral_angDeriv_mul (i j : Fin (d + 1)) (p q : MvPolynomial (Fin (d + 1)) ℂ) :
    ∫ u, evalSph d (angDeriv i j p * q) u ∂(surface d) =
      -∫ u, evalSph d (p * angDeriv i j q) u ∂(surface d) := by
  have hleib : angDeriv i j (p * q) = angDeriv i j p * q + p * angDeriv i j q := by
    simp only [angDeriv, MvPolynomial.pderiv_mul]
    ring
  have h := integral_evalSph_angDeriv i j (p * q)
  rw [hleib, map_add] at h
  simp only [add_apply] at h
  rw [integral_add (integrable_evalSph _) (integrable_evalSph _)] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Harmonic homogeneous polynomials of different degrees are orthogonal for `∫ p q dσ`. -/
private theorem integral_mul_eq_zero (hd : 1 ≤ d) {l m : ℕ} (hlm : l ≠ m)
    {p q : MvPolynomial (Fin (d + 1)) ℂ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l)
    (hq : q ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ m) :
    ∫ u, evalSph d (p * q) u ∂(surface d) = 0 := by
  have hsum : ∑ i, ∑ j, ∫ u, evalSph d (angDeriv i j (angDeriv i j p) * q) u ∂(surface d) =
      ∑ i, ∑ j, ∫ u, evalSph d (p * angDeriv i j (angDeriv i j q)) u ∂(surface d) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_angDeriv_mul, integral_angDeriv_mul i j p, neg_neg]
  have hpull : ∀ F : Fin (d + 1) → Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℂ,
      ∑ i, ∑ j, ∫ u, evalSph d (F i j) u ∂(surface d) =
        ∫ u, evalSph d (∑ i, ∑ j, F i j) u ∂(surface d) := by
    intro F
    simp only [map_sum, sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ integrable_evalSph _]
    exact Finset.sum_congr rfl fun i _ ↦
      (integral_finsetSum _ fun j _ ↦ integrable_evalSph _).symm
  have hC : ∀ (c : ℂ) (r : MvPolynomial (Fin (d + 1)) ℂ),
      ∫ u, evalSph d (.C c * r) u ∂(surface d) = c * ∫ u, evalSph d r u ∂(surface d) := by
    intro c r
    rw [← integral_const_mul]
    congr 1
    funext u
    rw [map_mul, mul_apply, evalSph_apply, MvPolynomial.eval_C]
  rw [hpull, hpull] at hsum
  simp only [← Finset.sum_mul, ← Finset.mul_sum] at hsum
  rw [sum_angDeriv_angDeriv hp, sum_angDeriv_angDeriv hq, mul_assoc, mul_left_comm p, hC, hC]
    at hsum
  have hne : (-(2 * l * (l + d - 1)) : ℂ) ≠ -(2 * m * (m + d - 1)) := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    intro h
    push_cast at h
    have h' : ((l * (l + e) : ℕ) : ℂ) = (m * (m + e) : ℕ) := by
      push_cast
      linear_combination (-1 / 2 : ℂ) * h
    have h'' : l * (l + e) = m * (m + e) := by exact_mod_cast h'
    rcases lt_or_gt_of_ne hlm with h0 | h0
    · exact (Nat.mul_lt_mul_of_lt_of_le h0 (by omega) (by omega)).ne h''
    · exact (Nat.mul_lt_mul_of_lt_of_le h0 (by omega) (by omega)).ne' h''
  by_contra h0
  exact hne (mul_right_cancel₀ h0 hsum)

/-- Spherical harmonics of different degrees are orthogonal in `L²(σ)`. -/
theorem harmonicL2_isOrtho (hd : 1 ≤ d) {l m : ℕ} (hlm : l ≠ m) :
    harmonicL2 d l ⟂ harmonicL2 d m := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro f hf g hg
  obtain ⟨F, hF, rfl⟩ := Submodule.mem_map.1 hf
  obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.1 hg
  rw [harmonicSpace_eq_map] at hF hG
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hF
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 hG
  simp only [ContinuousLinearMap.coe_coe, AlgHom.toLinearMap_apply]
  rw [ContinuousMap.inner_toLp,
    ← integral_mul_eq_zero hd hlm.symm hq (MvPolynomial.map_mem_harmonicSubmodule
      (starRingEnd ℂ) hp)]
  congr 1
  funext u
  rw [map_mul, mul_apply, evalSph_map_conj, ContinuousMap.star_apply,
    starRingEnd_apply]

/-- The spherical harmonics span a dense subspace of `L²(σ)`. -/
theorem topologicalClosure_iSup_harmonicL2 (d : ℕ) :
    (⨆ l, harmonicL2 d l).topologicalClosure = ⊤ := by
  let A : StarSubalgebra ℂ C(Sph d, ℂ) :=
    { (evalSph d).range with
      star_mem' := by
        rintro _ ⟨q, rfl⟩
        exact ⟨MvPolynomial.map (starRingEnd ℂ) q, evalSph_map_conj q⟩ }
  have hsep : A.SeparatesPoints := by
    intro u v huv
    obtain ⟨i, hi⟩ : ∃ i, (u : EuclideanSpace ℝ (Fin (d + 1))) i ≠
        (v : EuclideanSpace ℝ (Fin (d + 1))) i := by
      by_contra! h
      exact huv (Subtype.ext (PiLp.ext h))
    refine ⟨_, ⟨coord d i, ⟨.X i, ?_⟩, rfl⟩, ?_⟩
    · exact MvPolynomial.aeval_X (coord d) i
    · simpa [coord] using hi
  have hdense : Dense (A : Set C(Sph d, ℂ)) := by
    intro x
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
    trivial
  have himage := (ContinuousMap.toLp_denseRange ℂ (surface d) ℂ (p := 2)
    ENNReal.ofNat_ne_top).dense_image (ContinuousMap.toLp 2 (surface d) ℂ).continuous hdense
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  refine himage.mono ?_
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  have hq : evalSph d q ∈ ⨆ l, harmonicSpace d l := by
    have h : evalSph d q ∈ polySpace d q.totalDegree := mem_polySpace.2 ⟨q, le_rfl, rfl⟩
    rw [polySpace_eq_iSup] at h
    exact (iSup₂_le fun l _ ↦ le_iSup (harmonicSpace d) l :
      (⨆ l ≤ q.totalDegree, harmonicSpace d l) ≤ ⨆ l, harmonicSpace d l) h
  unfold harmonicL2
  rw [← Submodule.map_iSup]
  exact Submodule.mem_map_of_mem hq

instance (d l : ℕ) : FiniteDimensional ℂ (harmonicL2 d l) := by
  unfold harmonicL2; rw [harmonicSpace_eq_map]; infer_instance

/-- **Expansion in spherical harmonics**: `f = ∑ P_ℓ(f)` in `L²(σ)`. -/
theorem hasSum_starProjection_harmonicL2 (hd : 1 ≤ d) (f : Lp ℂ 2 (surface d)) :
    HasSum (fun l ↦ (harmonicL2 d l).starProjection f) f := by
  have hortho : OrthogonalFamily ℂ (fun l ↦ harmonicL2 d l)
      fun l ↦ (harmonicL2 d l).subtypeₗᵢ := fun l m hlm v w ↦
    Submodule.isOrtho_iff_inner_eq.1 (harmonicL2_isOrtho hd hlm) v v.property w w.property
  have hsum := IsHilbertSum.mkInternal (fun l ↦ harmonicL2 d l) hortho
    (topologicalClosure_iSup_harmonicL2 d).ge
  set w := hsum.linearIsometryEquiv f
  have hw : HasSum (fun l ↦ (w l : Lp ℂ 2 (surface d))) f := by
    simpa [w] using hsum.hasSum_linearIsometryEquiv_symm w
  have hP : ∀ l, (harmonicL2 d l).starProjection f = w l := by
    intro l
    refine (hw.mapL (harmonicL2 d l).starProjection).unique ?_
    have h := hasSum_single (f := fun m ↦ (harmonicL2 d l).starProjection (w m)) l fun m hm ↦
      (harmonicL2 d l).starProjection_apply_eq_zero_iff.2
        ((harmonicL2_isOrtho hd hm).le (w m).property)
    rwa [Submodule.starProjection_eq_self_iff.2 (w l).property] at h
  simpa only [hP] using hw

end ENS
