/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Harmonics
public import EquivalentNorms.Regularization
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Harmonic extension of the polynomials on the sphere (M09)

An element of `Π_L` is the restriction of a harmonic polynomial `h` of degree at most `L`, and
`∫_{|1-|x|| < r/L} |h|^p dm ≲ L⁻¹ ∫ |h|^p dσ` (J. Marzo, J. Funct. Anal. 250 (2007), Corollary 4.3).

## Implementation notes

* Monotonicity of the means: instead of splitting into real and imaginary parts, the Poisson
  representation is applied once, to `Re (c h)` with `|c| = 1` and `c h(x) = |h(x)|`.
* The radial derivatives of `s ↦ e^{(d-1)s/2} h(e^s u)` are written as finite sums over the
  homogeneous components of the polynomial (`radial`).
* Taylor's formula is used on the fixed interval `[0, 1]`:
  `H(s) + H(-s) = 2 H(0) + s² ∫₀¹ (1 - θ) (H''(sθ) + H''(-sθ)) dθ`.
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

/-- On the sphere, `evalE` is `evalSph`. -/
theorem evalE_coe (q : MvPolynomial (Fin (d + 1)) ℂ) (u : Sph d) : evalE q u = evalSph d q u :=
  (evalSph_apply q u).symm

/-! ### Smoothness and the Laplacian -/

/-- The `i`-th coordinate, as a real-linear map with complex values. -/
private def coordCLM (i : Fin (d + 1)) : (𝔼 d) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

private theorem contDiff_evalE (q : MvPolynomial (Fin (d + 1)) ℂ) {m : ℕ∞} :
    ContDiff ℝ m (evalE q) :=
  MvPolynomial.contDiff_eval_euclidean_algebraMap q

/-- The value of a polynomial is a continuous function on `ℝ^{d+1}`. -/
theorem continuous_evalE (q : MvPolynomial (Fin (d + 1)) ℂ) : Continuous (evalE q) :=
  (contDiff_evalE q (m := 0)).continuous

private theorem hasFDerivAt_evalE (q : MvPolynomial (Fin (d + 1)) ℂ) (x : 𝔼 d) :
    HasFDerivAt (evalE q) (∑ i, evalE (MvPolynomial.pderiv i q) x • coordCLM i) x := by
  refine (((MvPolynomial.hasFDerivAt_eval q _).restrictScalars ℝ).comp x
    (ContinuousLinearMap.pi coordCLM).hasFDerivAt).congr_fderiv ?_
  ext v
  simp [evalE, coordCLM]

private theorem laplacian_evalE (q : MvPolynomial (Fin (d + 1)) ℂ) (x : 𝔼 d) :
    Laplacian.laplacian (evalE q) x = evalE q.laplacian x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (evalE q)
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)]
  have h1 : fderiv ℝ (evalE q) =
      fun y ↦ ∑ i, evalE (MvPolynomial.pderiv i q) y • coordCLM i :=
    funext fun y ↦ (hasFDerivAt_evalE q y).fderiv
  have h2 : HasFDerivAt (fderiv ℝ (evalE q))
      (∑ i, (∑ j, evalE (MvPolynomial.pderiv j (MvPolynomial.pderiv i q)) x •
        coordCLM j).smulRight (coordCLM i)) x := by
    rw [h1]
    exact HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_evalE _ x).smul_const (coordCLM i)
  have h3 : evalE q.laplacian x =
      ∑ i, evalE (MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) x := by
    simp [evalE, MvPolynomial.laplacian_apply]
  rw [h3]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedFDeriv_two_apply, h2.fderiv]
  simp [coordCLM, PiLp.single_apply, apply_ite ((↑) : ℝ → ℂ)]

/-- A polynomial with zero Laplacian is a harmonic function. -/
theorem harmonicOnNhd_evalE {q : MvPolynomial (Fin (d + 1)) ℂ} (hq : q.laplacian = 0)
    (s : Set (𝔼 d)) : InnerProductSpace.HarmonicOnNhd (evalE q) s := by
  refine fun x _ ↦ ⟨(contDiff_evalE q).contDiffAt, Filter.Eventually.of_forall fun y ↦ ?_⟩
  rw [laplacian_evalE, hq]
  simp [evalE]

/-- **Harmonic extension**: every `Q ∈ Π_L` is the restriction of a harmonic polynomial of degree at
most `L`. -/
theorem exists_harmonic_extension {L : ℕ} {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d L) :
    ∃ q : MvPolynomial (Fin (d + 1)) ℂ, q.totalDegree ≤ L ∧ q.laplacian = 0 ∧ evalSph d q = Q := by
  have h : (⨆ l ≤ L, harmonicSpace d l) ≤
      (MvPolynomial.restrictTotalDegree (Fin (d + 1)) ℂ L ⊓
        LinearMap.ker MvPolynomial.laplacian).map (evalSph d).toLinearMap := by
    refine iSup₂_le fun l hl ↦ ?_
    rw [harmonicSpace_eq_map]
    refine Submodule.map_mono fun p hp ↦ ?_
    rw [MvPolynomial.mem_harmonicSubmodule_iff] at hp
    exact ⟨(MvPolynomial.mem_restrictTotalDegree _ _ _).2 (hp.1.totalDegree_le.trans hl), hp.2⟩
  rw [polySpace_eq_iSup] at hQ
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := h hQ
  exact ⟨q, (MvPolynomial.mem_restrictTotalDegree _ _ _).1 h1, h2, h3⟩

/-! ### Homogeneous components and rescaling -/

/- Copied from `TauCeti/RingTheory/MvPolynomial/Homogeneous/PDeriv.lean`
(`MvPolynomial.homogeneousComponent_pderiv`, Tau Ceti, Apache 2.0). -/
private theorem homogeneousComponent_pderiv' {σ : Type*} (n : ℕ) (i : σ)
    (φ : MvPolynomial σ ℂ) :
    MvPolynomial.homogeneousComponent n (MvPolynomial.pderiv i φ) =
      MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent (n + 1) φ) := by
  ext m
  simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_pderiv, map_add,
    Finsupp.degree_single, Nat.add_right_cancel_iff, ite_mul, zero_mul]

private theorem homogeneousComponent_mem_harmonic {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hq : q.laplacian = 0) (l : ℕ) :
    MvPolynomial.homogeneousComponent l q ∈
      MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l := by
  have hl := MvPolynomial.homogeneousComponent_isHomogeneous l q
  refine MvPolynomial.mem_harmonicSubmodule_iff.2 ⟨hl, ?_⟩
  match l, hl with
  | 0, hl => exact hl.laplacian_eq_zero_of_le_one zero_le_one
  | 1, hl => exact hl.laplacian_eq_zero_of_le_one le_rfl
  | n + 2, _ =>
    have h : (MvPolynomial.homogeneousComponent (n + 2) q).laplacian =
        MvPolynomial.homogeneousComponent n q.laplacian := by
      simp only [MvPolynomial.laplacian_apply, map_sum, homogeneousComponent_pderiv']
    rw [h, hq, map_zero]

private theorem sum_homogeneousComponent_of_le {q : MvPolynomial (Fin (d + 1)) ℂ} {L : ℕ}
    (hL : q.totalDegree ≤ L) :
    ∑ l ∈ Finset.range (L + 1), MvPolynomial.homogeneousComponent l q = q := by
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent q]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl ↦ ?_).symm
  rw [Finset.mem_range] at hl
  exact MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)

private theorem evalE_smul_of_isHomogeneous {p : MvPolynomial (Fin (d + 1)) ℂ} {l : ℕ}
    (hp : p.IsHomogeneous l) (t : ℝ) (x : 𝔼 d) :
    evalE p (t • x) = (t : ℂ) ^ l * evalE p x := by
  have h : (fun i ↦ (((t • x) i : ℝ) : ℂ)) = (t : ℂ) • fun i ↦ ((x i : ℝ) : ℂ) := by
    ext i
    simp
  rw [evalE, h]
  exact hp.eval_smul _ _

/-- The combination `∑_{l ≤ L} c_l q_l` of the homogeneous components `q_l` of `q`. -/
private def combine (c : ℕ → ℂ) (L : ℕ) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial (Fin (d + 1)) ℂ :=
  ∑ l ∈ Finset.range (L + 1), MvPolynomial.C (c l) * MvPolynomial.homogeneousComponent l q

private theorem evalE_combine (c : ℕ → ℂ) (L : ℕ) (q : MvPolynomial (Fin (d + 1)) ℂ) (x : 𝔼 d) :
    evalE (combine c L q) x =
      ∑ l ∈ Finset.range (L + 1), c l * evalE (MvPolynomial.homogeneousComponent l q) x := by
  simp [combine, evalE]

private theorem totalDegree_combine_le (c : ℕ → ℂ) (L : ℕ) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    (combine c L q).totalDegree ≤ L := by
  refine MvPolynomial.totalDegree_finsetSum_le fun l hl ↦ ?_
  rw [MvPolynomial.C_mul']
  refine (MvPolynomial.totalDegree_smul_le _ _).trans
    ((MvPolynomial.homogeneousComponent_isHomogeneous l q).totalDegree_le.trans ?_)
  rw [Finset.mem_range] at hl
  omega

private theorem laplacian_combine (c : ℕ → ℂ) (L : ℕ) {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hq : q.laplacian = 0) : (combine c L q).laplacian = 0 := by
  rw [combine, map_sum]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [MvPolynomial.C_mul', map_smul,
    (MvPolynomial.mem_harmonicSubmodule_iff.1 (homogeneousComponent_mem_harmonic hq l)).2,
    smul_zero]

/-- The polynomial `x ↦ q (t x)`. -/
private def rescale (t : ℝ) (L : ℕ) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial (Fin (d + 1)) ℂ :=
  combine (fun l ↦ (t : ℂ) ^ l) L q

private theorem evalE_rescale (t : ℝ) {L : ℕ} {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hL : q.totalDegree ≤ L) (x : 𝔼 d) : evalE (rescale t L q) x = evalE q (t • x) := by
  have h : evalE q (t • x) =
      ∑ l ∈ Finset.range (L + 1), evalE (MvPolynomial.homogeneousComponent l q) (t • x) := by
    conv_lhs => rw [← sum_homogeneousComponent_of_le hL]
    simp [evalE]
  rw [rescale, evalE_combine, h]
  exact Finset.sum_congr rfl fun l _ ↦
    (evalE_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous l q) t x).symm

/-! ### Monotonicity of the `L^p` means -/

/-- Jensen's inequality for `x ↦ x ^ p`, for a probability measure. -/
private theorem rpow_lintegral_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 ≤ p) {f : α → ℝ≥0∞} (hf : AEMeasurable f ν) :
    (∫⁻ a, f a ∂ν) ^ p ≤ ∫⁻ a, f a ^ p ∂ν := by
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le zero_lt_one hp ν hf.aestronglyMeasurable
  simp only [eLpNorm'_eq_lintegral_eNorm, eNorm_eq_self, ENNReal.rpow_one, div_one] at h
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity), ENNReal.rpow_one]

/-- The Poisson representation gives a sub-mean value inequality for `|h|`. -/
private theorem enorm_evalE_le_poisson {q : MvPolynomial (Fin (d + 1)) ℂ} (hq : q.laplacian = 0)
    {x : 𝔼 d} (hx : ‖x‖ < 1) :
    ‖evalE q x‖ₑ ≤ ∫⁻ v : Sph d, ENNReal.ofReal (TauCeti.ballPoissonKernel (d + 1) x v) *
      ‖evalE q v‖ₑ ∂(surface d) := by
  obtain ⟨c, hc, hcx⟩ := Complex.exists_norm_eq_mul_self (evalE q x)
  have hcq (y : 𝔼 d) : evalE (MvPolynomial.C c * q) y = c * evalE q y := by simp [evalE]
  have hΔ : (MvPolynomial.C c * q).laplacian = 0 := by
    rw [MvPolynomial.C_mul', map_smul, hq, smul_zero]
  have hharm : InnerProductSpace.HarmonicOnNhd
      (Complex.reCLM ∘ evalE (MvPolynomial.C c * q)) (ball 0 1) :=
    (harmonicOnNhd_evalE hΔ _).comp_CLM Complex.reCLM
  have hrep := TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (Nat.succ_ne_zero d)
    (Complex.reCLM.continuous.comp (continuous_evalE _)).continuousOn hharm
    (mem_ball_zero_iff.2 hx)
  rw [TauCeti.ballPoissonIntegral_def] at hrep
  have hK := TauCeti.continuous_ballPoissonKernel_on_sphere x
  have hcont : Continuous fun v : Sph d ↦ evalE q v :=
    (continuous_evalE q).comp continuous_subtypeVal
  have hint {g : Sph d → ℝ} (hg : Continuous g) : Integrable g (surface d) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace g)
  have hle : ‖evalE q x‖ ≤
      ∫ v : Sph d, TauCeti.ballPoissonKernel (d + 1) x v * ‖evalE q v‖ ∂(surface d) := by
    have h0 : ‖evalE q x‖ = (Complex.reCLM ∘ evalE (MvPolynomial.C c * q)) x := by
      simp [hcq, ← hcx]
    rw [h0, hrep]
    refine integral_mono (hint ?_) (hint (hK.mul hcont.norm)) fun v ↦ ?_
    · exact hK.mul (Complex.reCLM.continuous.comp
        ((continuous_evalE _).comp continuous_subtypeVal))
    refine mul_le_mul_of_nonneg_left ?_
      (TauCeti.ballPoissonKernel_pos_on_sphere x hx v).le
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [hcq, norm_mul, hc, one_mul]
  have hnn (v : Sph d) : 0 ≤ TauCeti.ballPoissonKernel (d + 1) x v :=
    (TauCeti.ballPoissonKernel_pos_on_sphere x hx v).le
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hint (g := fun v : Sph d ↦
    TauCeti.ballPoissonKernel (d + 1) x v * ‖evalE q v‖) (hK.mul hcont.norm))
    (.of_forall fun v ↦ mul_nonneg (hnn v) (norm_nonneg _))]
  refine lintegral_congr fun v ↦ ?_
  rw [ENNReal.ofReal_mul (hnn v), ofReal_norm]

private theorem lintegral_ofReal_poisson {x : 𝔼 d} (hx : ‖x‖ < 1) :
    ∫⁻ v : Sph d, ENNReal.ofReal (TauCeti.ballPoissonKernel (d + 1) x v) ∂(surface d) = 1 := by
  have hK := TauCeti.continuous_ballPoissonKernel_on_sphere x
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hK.integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall fun v ↦ (TauCeti.ballPoissonKernel_pos_on_sphere x hx v).le),
    TauCeti.integral_ballPoissonKernel (Nat.succ_ne_zero d) hx, ENNReal.ofReal_one]

private theorem ballPoissonKernel_smul_comm {s : ℝ} (u v : Sph d) :
    TauCeti.ballPoissonKernel (d + 1) (s • (u : 𝔼 d)) v =
      TauCeti.ballPoissonKernel (d + 1) (s • (v : 𝔼 d)) u := by
  have h1 : ‖s • (u : 𝔼 d)‖ = ‖s • (v : 𝔼 d)‖ := by
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v]
  have h2 : ‖s • (u : 𝔼 d) - v‖ = ‖s • (v : 𝔼 d) - u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real, h1,
      real_inner_smul_left, real_inner_smul_left, real_inner_comm (u : 𝔼 d),
      norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v]
  rw [TauCeti.ballPoissonKernel_def, TauCeti.ballPoissonKernel_def, h1, h2]

/-- Monotonicity of the means between the radius `s < 1` and the radius `1`. -/
private theorem lintegral_evalE_smul_le_one {p : ℝ} (hp : 1 ≤ p)
    {q : MvPolynomial (Fin (d + 1)) ℂ} (hq : q.laplacian = 0) {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    ∫⁻ u : Sph d, ‖evalE q (s • (u : 𝔼 d))‖ₑ ^ p ∂(surface d) ≤
      ∫⁻ u : Sph d, ‖evalE q u‖ₑ ^ p ∂(surface d) := by
  have hx (u : Sph d) : ‖s • (u : 𝔼 d)‖ < 1 := by
    rwa [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs]
  have hcont : Continuous fun v : Sph d ↦ evalE q v :=
    (continuous_evalE q).comp continuous_subtypeVal
  have hmeas : Measurable fun v : Sph d ↦ ‖evalE q v‖ₑ := hcont.eNorm.measurable
  set K : Sph d → Sph d → ℝ≥0∞ := fun u v ↦
    ENNReal.ofReal (TauCeti.ballPoissonKernel (d + 1) (s • (u : 𝔼 d)) v) with hKdef
  have hKm : Measurable (Function.uncurry K) := by
    simp only [hKdef, Function.uncurry_def, TauCeti.ballPoissonKernel_def]
    fun_prop
  have hstep (u : Sph d) : ‖evalE q (s • (u : 𝔼 d))‖ₑ ^ p ≤
      ∫⁻ v, K u v * ‖evalE q v‖ₑ ^ p ∂(surface d) := by
    have hKu : Measurable (K u) := hKm.comp measurable_prodMk_left
    have : IsProbabilityMeasure ((surface d).withDensity (K u)) :=
      ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ]
          exact lintegral_ofReal_poisson (hx u)⟩
    have h1 : ‖evalE q (s • (u : 𝔼 d))‖ₑ ≤
        ∫⁻ v, ‖evalE q v‖ₑ ∂((surface d).withDensity (K u)) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hKu hmeas]
      exact enorm_evalE_le_poisson hq (hx u)
    refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans
      ((rpow_lintegral_le hp hmeas.aemeasurable).trans_eq ?_)
    rw [lintegral_withDensity_eq_lintegral_mul _ hKu (hmeas.pow_const p)]
    rfl
  refine (lintegral_mono hstep).trans_eq ?_
  rw [lintegral_lintegral_swap ((hKm.mul ((hmeas.pow_const p).comp measurable_snd)).aemeasurable)]
  refine lintegral_congr fun v ↦ ?_
  have h1 : ∫⁻ u, K u v ∂(surface d) = 1 := by
    refine Eq.trans (lintegral_congr fun u ↦ ?_) (lintegral_ofReal_poisson (hx v))
    simp only [hKdef, ballPoissonKernel_smul_comm u v]
  rw [lintegral_mul_const _ (show Measurable fun u ↦ K u v from hKm.comp measurable_prodMk_right),
    h1, one_mul]

/-- The `L^p` means of a harmonic polynomial over spheres increase with the radius, `p ≥ 1`. -/
theorem lintegral_evalE_smul_mono {p : ℝ} (hp : 1 ≤ p) {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hq : q.laplacian = 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫⁻ u : Sph d, ‖evalE q (s • (u : 𝔼 d))‖ₑ ^ p ∂(surface d) ≤
      ∫⁻ u : Sph d, ‖evalE q (t • (u : 𝔼 d))‖ₑ ^ p ∂(surface d) := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  have ht : 0 < t := hs.trans_lt hlt
  have h := lintegral_evalE_smul_le_one (d := d) hp
    (q := rescale t q.totalDegree q) (laplacian_combine _ _ hq) (s := s / t)
    (div_nonneg hs ht.le) ((div_lt_one ht).2 hlt)
  simpa only [evalE_rescale t le_rfl, smul_smul, mul_div_cancel₀ s ht.ne'] using h

/-! ### Growth outside the sphere -/

/-- A finite quantity that is at most `a` plus half of itself is at most `2 a`. -/
theorem le_two_mul_of_le_add_inv_two_mul {a x : ℝ≥0∞} (hx : x ≠ ∞) (h : x ≤ a + 2⁻¹ * x) :
    x ≤ 2 * a := by
  have h2 : 2⁻¹ * x ≠ ∞ := ENNReal.mul_ne_top (by simp) hx
  have h1 : 2⁻¹ * x + 2⁻¹ * x = x := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h3 : 2⁻¹ * x ≤ a := ENNReal.le_of_add_le_add_right h2 (h1.le.trans h)
  rw [two_mul]
  exact h1.symm.le.trans (add_le_add h3 h3)

/-- `∂_s^k` of `s ↦ e^{as} q(e^s u)`, written with the homogeneous components of `q`;
here `a = (d - 1) / 2`. -/
private def radial (k L : ℕ) (q : MvPolynomial (Fin (d + 1)) ℂ) (s : ℝ) (x : 𝔼 d) : ℂ :=
  ∑ l ∈ Finset.range (L + 1), ((((l : ℝ) + ((d : ℝ) - 1) / 2) ^ k *
    Real.exp (((l : ℝ) + ((d : ℝ) - 1) / 2) * s) : ℝ) : ℂ) *
      evalE (MvPolynomial.homogeneousComponent l q) x

private theorem hasDerivAt_radial (k L : ℕ) (q : MvPolynomial (Fin (d + 1)) ℂ) (s : ℝ) (x : 𝔼 d) :
    HasDerivAt (fun τ ↦ radial k L q τ x) (radial (k + 1) L q s x) s := by
  unfold radial
  refine HasDerivAt.fun_sum fun l _ ↦ HasDerivAt.mul_const (HasDerivAt.ofReal_comp ?_) _
  set c : ℝ := (l : ℝ) + ((d : ℝ) - 1) / 2
  refine ((((hasDerivAt_id s).const_mul c).exp).const_mul (c ^ k)).congr_deriv ?_
  simp only [id_eq, mul_one]
  ring

private theorem continuous_radial (k L : ℕ) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    Continuous fun z : ℝ × (𝔼 d) ↦ radial k L q z.1 z.2 := by
  unfold radial
  refine continuous_finsetSum _ fun l _ ↦ Continuous.mul (by fun_prop) ?_
  exact (continuous_evalE _).comp continuous_snd

private theorem radial_zero_eq (L : ℕ) {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hL : q.totalDegree ≤ L) (s : ℝ) (x : 𝔼 d) :
    radial 0 L q s x =
      (Real.exp (((d : ℝ) - 1) / 2 * s) : ℂ) * evalE q (Real.exp s • x) := by
  have h : evalE q (Real.exp s • x) =
      ∑ l ∈ Finset.range (L + 1), (Real.exp s : ℂ) ^ l *
        evalE (MvPolynomial.homogeneousComponent l q) x := by
    rw [← evalE_rescale _ hL, rescale, evalE_combine]
  rw [h, radial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pow_zero, one_mul, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Real.exp_natCast_mul, ← Real.exp_add]
  congr 3
  ring

/-- The angular derivative as a linear map. -/
private def angLin (i j : Fin (d + 1)) :
    MvPolynomial (Fin (d + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin (d + 1)) ℂ :=
  (LinearMap.mulLeft ℂ (.X i)).comp (MvPolynomial.pderiv j).toLinearMap -
    (LinearMap.mulLeft ℂ (.X j)).comp (MvPolynomial.pderiv i).toLinearMap

private theorem angLin_apply (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    angLin i j q = angDeriv i j q := by
  simp [angLin, angDeriv]

/-- The radial equation `H'' = a² H - ½ ∑ D_{ij}² H`, as an identity of polynomials. -/
private theorem combine_radial_two (c : ℕ → ℂ) (L : ℕ) {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hq : q.laplacian = 0) :
    combine (fun l ↦ ((l : ℂ) + ((d : ℂ) - 1) / 2) ^ 2 * c l) L q =
      MvPolynomial.C ((((d : ℂ) - 1) / 2) ^ 2) * combine c L q -
        MvPolynomial.C (1 / 2) * ∑ i, ∑ j, angDeriv i j (angDeriv i j (combine c L q)) := by
  have h1 (i j : Fin (d + 1)) : angDeriv i j (angDeriv i j (combine c L q)) =
      ∑ l ∈ Finset.range (L + 1), MvPolynomial.C (c l) *
        angDeriv i j (angDeriv i j (MvPolynomial.homogeneousComponent l q)) := by
    simp only [← angLin_apply, combine, map_sum, MvPolynomial.C_mul', map_smul]
  have h2 : ∑ i, ∑ j, angDeriv i j (angDeriv i j (combine c L q)) =
      ∑ l ∈ Finset.range (L + 1), MvPolynomial.C (c l) *
        (MvPolynomial.C (-(2 * l * (l + d - 1)) : ℂ) *
          MvPolynomial.homogeneousComponent l q) := by
    simp only [h1]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← sum_angDeriv_angDeriv (homogeneousComponent_mem_harmonic hq l)]
    simp only [Finset.mul_sum]
  rw [h2]
  simp only [combine, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
  congr 2
  ring

/-- The polynomial whose restriction to the sphere is `u ↦ H(τ)(u) = e^{aτ} q(e^τ u)`, where
`a = (d - 1) / 2`. -/
private def expCombine (τ : ℝ) (L : ℕ) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial (Fin (d + 1)) ℂ :=
  combine (fun l ↦ (Real.exp (((l : ℝ) + ((d : ℝ) - 1) / 2) * τ) : ℂ)) L q

private theorem radial_zero_eq_evalE_expCombine (τ : ℝ) (L : ℕ)
    (q : MvPolynomial (Fin (d + 1)) ℂ) (x : 𝔼 d) :
    radial 0 L q τ x = evalE (expCombine τ L q) x := by
  rw [expCombine, evalE_combine, radial]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pow_zero, one_mul]

/-- The radial equation, as a pointwise bound for `H''` on the sphere. -/
private theorem enorm_radial_two_le (L : ℕ) {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hq : q.laplacian = 0) (τ : ℝ) (u : Sph d) :
    ‖radial 2 L q τ u‖ₑ ≤
      ENNReal.ofReal ((((d : ℝ) - 1) / 2) ^ 2) * ‖evalSph d (expCombine τ L q) u‖ₑ +
        ∑ z : Fin (d + 1) × Fin (d + 1),
          ‖evalSph d (angDeriv z.1 z.2 (angDeriv z.1 z.2 (expCombine τ L q))) u‖ₑ := by
  set a : ℝ := ((d : ℝ) - 1) / 2 with ha
  set R := expCombine τ L q with hR
  set D : Fin (d + 1) × Fin (d + 1) → C(Sph d, ℂ) := fun z ↦
    evalSph d (angDeriv z.1 z.2 (angDeriv z.1 z.2 R))
  have h2 : radial 2 L q τ u = evalE (combine (fun l ↦ ((l : ℂ) + ((d : ℂ) - 1) / 2) ^ 2 *
      (Real.exp (((l : ℝ) + a) * τ) : ℂ)) L q) u := by
    rw [evalE_combine, radial]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [ha]
  have h3 : radial 2 L q τ u =
      ((a ^ 2 : ℝ) : ℂ) * evalSph d R u - (1 / 2 : ℂ) * ∑ z, D z u := by
    rw [h2, combine_radial_two _ L hq, evalE_coe, hR, expCombine]
    simp only [D, hR, expCombine, ← ha, map_sub, map_mul, map_sum, MvPolynomial.C_eq_smul_one,
      map_smul, map_one, sub_apply, mul_apply, smul_apply, one_apply, sum_apply, smul_eq_mul,
      mul_one, Fintype.sum_prod_type]
    simp [ha]
  have h4 : ‖(1 / 2 : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  rw [h3]
  refine eNorm_sub_le.trans (add_le_add (le_of_eq ?_) ?_)
  · rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg a)]
  · rw [eNorm_mul]
    exact (mul_le_of_le_one_left' h4).trans (eNorm_sum_le _ _)

/-- Bernstein's inequality for the second derivative in the radial variable. -/
private theorem exists_lintegral_radial_two_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) :
    ∃ B : ℝ≥0, ∀ L : ℕ, 1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ, q.laplacian = 0 →
      ∀ τ : ℝ, ∫⁻ u : Sph d, ‖radial 2 L q τ u‖ₑ ^ p ∂(surface d) ≤
        B * (L : ℝ≥0∞) ^ (2 * p) * ∫⁻ u : Sph d, ‖radial 0 L q τ u‖ₑ ^ p ∂(surface d) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨B, hB⟩ := exists_lintegral_angDeriv_le hd hp0
  set a : ℝ := ((d : ℝ) - 1) / 2
  set P : Finset (Option (Fin (d + 1) × Fin (d + 1))) := Finset.univ
  set M : ℝ≥0∞ := (P.card : ℝ≥0∞) ^ (p - 1) *
    (ENNReal.ofReal (a ^ 2) ^ p + ∑ _z : Fin (d + 1) × Fin (d + 1), (B : ℝ≥0∞) * B) with hM
  have hMtop : M ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (ENNReal.natCast_ne_top _)) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    · exact ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    · exact ENNReal.sum_ne_top.2 fun _ _ ↦
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  refine ⟨M.toNNReal, fun L hL q hq τ ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hMtop]
  set R := expCombine τ L q with hR
  set D : Fin (d + 1) × Fin (d + 1) → C(Sph d, ℂ) := fun z ↦
    evalSph d (angDeriv z.1 z.2 (angDeriv z.1 z.2 R))
  set g : Option (Fin (d + 1) × Fin (d + 1)) → Sph d → ℝ≥0∞ := fun k u ↦
    k.elim (ENNReal.ofReal (a ^ 2) * ‖evalSph d R u‖ₑ) fun z ↦ ‖D z u‖ₑ with hg
  have hpt (u : Sph d) : ‖radial 2 L q τ u‖ₑ ≤ ∑ k ∈ P, g k u := by
    rw [Fintype.sum_option]
    exact enorm_radial_two_le L hq τ u
  have hm (k : Option (Fin (d + 1) × Fin (d + 1))) : Measurable fun u ↦ g k u ^ p := by
    refine Measurable.pow_const ?_ p
    cases k with
    | none => exact ((evalSph d R).continuous.eNorm.measurable).const_mul _
    | some z => exact (D z).continuous.eNorm.measurable
  set I := ∫⁻ u : Sph d, ‖radial 0 L q τ u‖ₑ ^ p ∂(surface d) with hI
  have hIR : ∫⁻ u : Sph d, ‖evalSph d R u‖ₑ ^ p ∂(surface d) = I := by
    simp only [hI, hR, radial_zero_eq_evalE_expCombine, evalE_coe]
  have hL1 : (1 : ℝ≥0∞) ≤ (L : ℝ≥0∞) ^ p :=
    ENNReal.one_le_rpow (by exact_mod_cast hL) hp0
  have hL2 : (L : ℝ≥0∞) ^ (2 * p) = (L : ℝ≥0∞) ^ p * (L : ℝ≥0∞) ^ p := by
    rw [two_mul, ENNReal.rpow_add_of_nonneg _ _ hp0.le hp0.le]
  have hnone : ∫⁻ u, g none u ^ p ∂(surface d) ≤
      ENNReal.ofReal (a ^ 2) ^ p * ((L : ℝ≥0∞) ^ (2 * p) * I) := by
    simp only [hg, Option.elim_none, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul _ ((evalSph d R).continuous.eNorm.measurable.pow_const p), hIR]
    refine mul_le_mul_right (le_mul_of_one_le_left' ?_) _
    exact hL2 ▸ one_le_mul hL1 hL1
  have hsome (z : Fin (d + 1) × Fin (d + 1)) : ∫⁻ u, g (some z) u ^ p ∂(surface d) ≤
      (B : ℝ≥0∞) * B * ((L : ℝ≥0∞) ^ (2 * p) * I) := by
    have hRd : R.totalDegree ≤ L := totalDegree_combine_le _ _ _
    have h3 := hB L hL (angDeriv z.1 z.2 R) ((totalDegree_angDeriv_le _ _ _).trans hRd) z.1 z.2
    have h4 := hB L hL R hRd z.1 z.2
    rw [hIR] at h4
    refine h3.trans ((mul_le_mul_right h4 _).trans_eq ?_)
    rw [hL2]
    ring
  calc ∫⁻ u : Sph d, ‖radial 2 L q τ u‖ₑ ^ p ∂(surface d)
      ≤ ∫⁻ u, (P.card : ℝ≥0∞) ^ (p - 1) * ∑ k ∈ P, g k u ^ p ∂(surface d) :=
        lintegral_mono fun u ↦ (ENNReal.rpow_le_rpow (hpt u) hp0.le).trans
          (ENNReal.rpow_sum_le_const_mul_sum_rpow P (fun k ↦ g k u) hp)
    _ = (P.card : ℝ≥0∞) ^ (p - 1) * ∑ k ∈ P, ∫⁻ u, g k u ^ p ∂(surface d) := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun k _ ↦ hm k),
          lintegral_finsetSum _ fun k _ ↦ hm k]
    _ ≤ (P.card : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal (a ^ 2) ^ p * ((L : ℝ≥0∞) ^ (2 * p) * I) +
          ∑ _z : Fin (d + 1) × Fin (d + 1), (B : ℝ≥0∞) * B * ((L : ℝ≥0∞) ^ (2 * p) * I)) := by
        refine mul_le_mul_right ?_ _
        rw [Fintype.sum_option]
        exact add_le_add hnone (Finset.sum_le_sum fun z _ ↦ hsome z)
    _ = M * (L : ℝ≥0∞) ^ (2 * p) * I := by
        rw [← Finset.sum_mul, hM]
        ring

/-- Taylor's formula with integral remainder, symmetrized. -/
private theorem add_neg_eq_taylor {f f' f'' : ℝ → ℂ} (h1 : ∀ s, HasDerivAt f (f' s) s)
    (h2 : ∀ s, HasDerivAt f' (f'' s) s) (hc : Continuous f'') (s : ℝ) :
    f s + f (-s) = 2 * f 0 +
      (s : ℂ) ^ 2 * ∫ θ in (0 : ℝ)..1, ((1 - θ : ℝ) : ℂ) * (f'' (s * θ) + f'' (-(s * θ))) := by
  have hmul (θ : ℝ) : HasDerivAt (fun τ ↦ s * τ) s θ := by
    simpa using (hasDerivAt_id θ).const_mul s
  have hneg (θ : ℝ) : HasDerivAt (fun τ ↦ -(s * τ)) (-s) θ := (hmul θ).neg
  set φ : ℝ → ℂ := fun θ ↦
    f (s * θ) + f (-(s * θ)) + ((1 - θ : ℝ) : ℂ) * ((s : ℂ) * (f' (s * θ) - f' (-(s * θ))))
    with hφ
  have hder (θ : ℝ) : HasDerivAt φ
      ((s : ℂ) ^ 2 * (((1 - θ : ℝ) : ℂ) * (f'' (s * θ) + f'' (-(s * θ))))) θ := by
    have h3 := ((h1 (s * θ)).scomp θ (hmul θ)).add ((h1 (-(s * θ))).scomp θ (hneg θ))
    have h4 := (((h2 (s * θ)).scomp θ (hmul θ)).sub
      ((h2 (-(s * θ))).scomp θ (hneg θ))).const_mul (s : ℂ)
    have h5 : HasDerivAt (fun τ : ℝ ↦ ((1 - τ : ℝ) : ℂ)) (-1) θ := by
      simpa using ((hasDerivAt_id θ).const_sub 1).ofReal_comp
    refine (h3.add (h5.mul h4)).congr_deriv ?_
    simp only [Pi.sub_apply, Function.comp_apply, Complex.real_smul, Complex.ofReal_neg]
    ring
  have hcont : Continuous fun θ : ℝ ↦
      (s : ℂ) ^ 2 * (((1 - θ : ℝ) : ℂ) * (f'' (s * θ) + f'' (-(s * θ)))) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun θ _ ↦ hder θ) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  rw [h]
  simp only [hφ, mul_one, mul_zero, neg_zero, sub_self, sub_zero, Complex.ofReal_zero,
    zero_mul, add_zero, Complex.ofReal_one]
  ring

private theorem add_three_rpow_le {p : ℝ} (hp : 1 ≤ p) (x y z : ℝ≥0∞) :
    (x + y + z) ^ p ≤ 3 ^ (p - 1) * (x ^ p + y ^ p + z ^ p) := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ ![x, y, z] hp
  simpa [Fin.sum_univ_three] using h

/-- The pointwise estimate behind the step, from Taylor's formula. -/
private theorem radial_zero_rpow_le {p : ℝ} (hp : 1 ≤ p) (L : ℕ)
    (q : MvPolynomial (Fin (d + 1)) ℂ) (t : ℝ) (u : 𝔼 d) :
    ‖radial 0 L q t u‖ₑ ^ p ≤ 3 ^ (p - 1) *
      (2 ^ p * ‖radial 0 L q 0 u‖ₑ ^ p + ‖radial 0 L q (-t) u‖ₑ ^ p +
        ENNReal.ofReal (t ^ 2) ^ p * ∫⁻ θ in Ioc (0 : ℝ) 1,
          (‖radial 2 L q (t * θ) u‖ₑ + ‖radial 2 L q (-(t * θ)) u‖ₑ) ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have htay := add_neg_eq_taylor (f := fun τ ↦ radial 0 L q τ u)
    (f' := fun τ ↦ radial 1 L q τ u) (f'' := fun τ ↦ radial 2 L q τ u)
    (fun τ ↦ hasDerivAt_radial 0 L q τ u) (fun τ ↦ hasDerivAt_radial 1 L q τ u)
    ((continuous_radial 2 L q).comp (Continuous.prodMk_left (u : 𝔼 d))) t
  set J := ∫ θ in (0 : ℝ)..1, ((1 - θ : ℝ) : ℂ) *
    (radial 2 L q (t * θ) u + radial 2 L q (-(t * θ)) u)
  have hJ : ‖J‖ₑ ≤
      ∫⁻ θ in Ioc (0 : ℝ) 1, (‖radial 2 L q (t * θ) u‖ₑ + ‖radial 2 L q (-(t * θ)) u‖ₑ) := by
    simp only [J, intervalIntegral.integral_of_le zero_le_one]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    refine (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ ?_
    rw [eNorm_mul]
    refine (mul_le_of_le_one_left' ?_).trans (eNorm_add_le _ _)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hθ.2)]
    exact ENNReal.ofReal_le_one.2 (by linarith [hθ.1])
  have h1 : radial 0 L q t u =
      2 * radial 0 L q 0 u + (t : ℂ) ^ 2 * J - radial 0 L q (-t) u :=
    eq_sub_of_add_eq htay
  have h2 : ‖radial 0 L q t u‖ₑ ≤ 2 * ‖radial 0 L q 0 u‖ₑ + ‖radial 0 L q (-t) u‖ₑ +
      ENNReal.ofReal (t ^ 2) * ∫⁻ θ in Ioc (0 : ℝ) 1,
          (‖radial 2 L q (t * θ) u‖ₑ + ‖radial 2 L q (-(t * θ)) u‖ₑ) := by
    rw [h1]
    refine eNorm_sub_le.trans ?_
    rw [add_right_comm]
    refine add_le_add ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl
    · rw [eNorm_mul, ← ofReal_norm (2 : ℂ), Complex.norm_ofNat, ENNReal.ofReal_ofNat]
    · rw [eNorm_mul, ← Complex.ofReal_pow, ← ofReal_norm ((t ^ 2 : ℝ) : ℂ),
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
      exact mul_le_mul_right hJ _
  refine (ENNReal.rpow_le_rpow h2 hp0.le).trans ((add_three_rpow_le hp _ _ _).trans ?_)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  refine mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right ?_ _)) _
  refine rpow_lintegral_le hp ?_
  have h2c : Continuous fun θ : ℝ ↦ radial 2 L q θ u :=
    (continuous_radial 2 L q).comp (Continuous.prodMk_left (u : 𝔼 d))
  exact (((h2c.comp (continuous_const_mul t)).eNorm.measurable).add
    ((h2c.comp (continuous_const_mul t).neg).eNorm.measurable)).aemeasurable

/-- The integrated form of `radial_zero_rpow_le`: if the means of `H''` at the times `±tθ`,
`0 < θ ≤ 1`, are at most `Y`, then the mean of `H(t)` is controlled by those of `H(0)`, `H(-t)`
and by `t^{2p} Y`. -/
private theorem lintegral_radial_zero_le {p : ℝ} (hp : 1 ≤ p) (L : ℕ)
    (q : MvPolynomial (Fin (d + 1)) ℂ) (t : ℝ) {Y : ℝ≥0∞}
    (hY : ∀ θ ∈ Ioc (0 : ℝ) 1,
      ∫⁻ u : Sph d, ‖radial 2 L q (t * θ) u‖ₑ ^ p ∂(surface d) ≤ Y ∧
      ∫⁻ u : Sph d, ‖radial 2 L q (-(t * θ)) u‖ₑ ^ p ∂(surface d) ≤ Y) :
    ∫⁻ u : Sph d, ‖radial 0 L q t u‖ₑ ^ p ∂(surface d) ≤ 3 ^ (p - 1) *
      (2 ^ p * ∫⁻ u : Sph d, ‖radial 0 L q 0 u‖ₑ ^ p ∂(surface d) +
        ∫⁻ u : Sph d, ‖radial 0 L q (-t) u‖ₑ ^ p ∂(surface d) +
        ENNReal.ofReal (t ^ 2) ^ p * (2 ^ (p - 1) * (2 * Y))) := by
  set ν : Measure ℝ := volume.restrict (Ioc 0 1) with hν
  have : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  have hcont (k : ℕ) : Continuous fun z : ℝ × Sph d ↦ radial k L q z.1 z.2 :=
    (continuous_radial k L q).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hcontu (k : ℕ) (τ : ℝ) : Continuous fun u : Sph d ↦ radial k L q τ u :=
    (hcont k).comp (Continuous.prodMk_right τ)
  set G : Sph d → ℝ → ℝ≥0∞ := fun u θ ↦
    ‖radial 2 L q (t * θ) u‖ₑ + ‖radial 2 L q (-(t * θ)) u‖ₑ
  have hm1 : Measurable fun z : Sph d × ℝ ↦ ‖radial 2 L q (t * z.2) z.1‖ₑ :=
    ((hcont 2).comp ((continuous_snd.const_mul t).prodMk continuous_fst)).eNorm.measurable
  have hm2 : Measurable fun z : Sph d × ℝ ↦ ‖radial 2 L q (-(t * z.2)) z.1‖ₑ :=
    ((hcont 2).comp ((continuous_snd.const_mul t).neg.prodMk continuous_fst)).eNorm.measurable
  have hGm : Measurable (Function.uncurry G) := hm1.add hm2
  have hdouble : ∫⁻ u, ∫⁻ θ, G u θ ^ p ∂ν ∂(surface d) ≤ 2 ^ (p - 1) * (2 * Y) := by
    rw [lintegral_lintegral_swap (hGm.pow_const p).aemeasurable]
    refine le_trans (lintegral_mono_ae (g := fun _ ↦ 2 ^ (p - 1) * (2 * Y)) ?_) (by simp)
    refine (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ ?_
    have hmu (τ : ℝ) : Measurable fun u : Sph d ↦ ‖radial 2 L q τ u‖ₑ ^ p :=
      (hcontu 2 τ).eNorm.measurable.pow_const p
    refine (lintegral_mono fun u ↦ ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans ?_
    rw [lintegral_const_mul _ (by exact (hmu _).add (hmu _)), lintegral_add_left (hmu _), two_mul]
    exact mul_le_mul_right (add_le_add (hY θ hθ).1 (hY θ hθ).2) _
  have hm0 (τ : ℝ) : Measurable fun u : Sph d ↦ ‖radial 0 L q τ u‖ₑ ^ p :=
    (hcontu 0 τ).eNorm.measurable.pow_const p
  refine (lintegral_mono fun u : Sph d ↦ radial_zero_rpow_le hp L q t u).trans ?_
  have hmG : Measurable fun u ↦ ∫⁻ θ, G u θ ^ p ∂ν := (hGm.pow_const p).lintegral_prod_right'
  have hm2p : Measurable fun u : Sph d ↦ 2 ^ p * ‖radial 0 L q 0 u‖ₑ ^ p := (hm0 0).const_mul _
  have hm12 : Measurable fun u : Sph d ↦
      2 ^ p * ‖radial 0 L q 0 u‖ₑ ^ p + ‖radial 0 L q (-t) u‖ₑ ^ p := hm2p.add (hm0 _)
  have hm3 : Measurable fun u ↦ ENNReal.ofReal (t ^ 2) ^ p * ∫⁻ θ, G u θ ^ p ∂ν :=
    hmG.const_mul _
  have hm123 : Measurable fun u : Sph d ↦
      2 ^ p * ‖radial 0 L q 0 u‖ₑ ^ p + ‖radial 0 L q (-t) u‖ₑ ^ p +
        ENNReal.ofReal (t ^ 2) ^ p * ∫⁻ θ, G u θ ^ p ∂ν := hm12.add hm3
  rw [lintegral_const_mul _ hm123, lintegral_add_left hm12, lintegral_add_left hm2p,
    lintegral_const_mul _ (hm0 0), lintegral_const_mul _ hmG]
  exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right hdouble _)) _

/-- The means of `H(τ)` are bounded on compact intervals. -/
private theorem biSup_lintegral_radial_zero_ne_top {p : ℝ} (hp : 0 ≤ p) (L : ℕ)
    (q : MvPolynomial (Fin (d + 1)) ℂ) (s : ℝ) :
    ⨆ τ ∈ Icc (0 : ℝ) s, ∫⁻ u : Sph d, ‖radial 0 L q τ u‖ₑ ^ p ∂(surface d) ≠ ∞ := by
  have hcpt : IsCompact (Icc (0 : ℝ) s ×ˢ (univ : Set (Sph d))) :=
    isCompact_Icc.prod isCompact_univ
  have hcont : Continuous fun z : ℝ × Sph d ↦ radial 0 L q z.1 z.2 :=
    (continuous_radial 0 L q).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hcont.continuousOn
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal M ^ p * surface d univ) (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top) (measure_ne_top _ _)) ?_
  refine iSup₂_le fun τ hτ ↦ ?_
  rw [← lintegral_const]
  refine lintegral_mono fun u ↦ ENNReal.rpow_le_rpow ?_ hp
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hM (τ, u) ⟨hτ, mem_univ u⟩)

/-- For negative times the mean of `H` is at most that of `q` on the unit sphere. -/
private theorem lintegral_radial_zero_neg_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) {L : ℕ}
    {q : MvPolynomial (Fin (d + 1)) ℂ} (hq : q.laplacian = 0) (hqL : q.totalDegree ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) : ∫⁻ u : Sph d, ‖radial 0 L q (-τ) u‖ₑ ^ p ∂(surface d) ≤
      ∫⁻ u : Sph d, ‖evalE q u‖ₑ ^ p ∂(surface d) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have ha0 : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : ∫⁻ u : Sph d, ‖radial 0 L q (-τ) u‖ₑ ^ p ∂(surface d) ≤
      ∫⁻ u : Sph d, ‖evalE q (Real.exp (-τ) • (u : 𝔼 d))‖ₑ ^ p ∂(surface d) := by
    refine lintegral_mono fun u ↦ ENNReal.rpow_le_rpow ?_ hp0.le
    rw [radial_zero_eq L hqL, eNorm_mul]
    refine mul_le_of_le_one_left' ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
    rw [mul_neg]
    exact neg_nonpos.2 (mul_nonneg ha0 hτ)
  have h2 := lintegral_evalE_smul_mono hp hq (Real.exp_pos (-τ)).le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 hτ))
  simp only [one_smul] at h2
  exact h1.trans h2

/-- A positive step `b ≤ 1` small enough to make `K b ≤ 1/2`. -/
private theorem exists_mul_ofReal_le_inv_two {K : ℝ≥0∞} (hK : K ≠ ∞) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ K * ENNReal.ofReal b ≤ 2⁻¹ := by
  refine ⟨min 1 (1 / (2 * (K.toReal + 1))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  have h1 : K.toReal * min 1 (1 / (2 * (K.toReal + 1))) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) ENNReal.toReal_nonneg).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  refine le_of_eq_of_le
    (b := ENNReal.ofReal (K.toReal * min 1 (1 / (2 * (K.toReal + 1))))) ?_
    ((ENNReal.ofReal_le_ofReal h1).trans_eq ?_)
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]
  · rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- If `0 ≤ t ≤ b / L` with `b ≤ 1` and `p ≥ 1`, then `t^{2p} L^{2p} ≤ b`. -/
private theorem ofReal_sq_rpow_mul_le {p : ℝ} (hp : 1 ≤ p) {t b : ℝ} {L : ℕ} (ht : 0 ≤ t)
    (htL : t * L ≤ b) (hb : b ≤ 1) :
    ENNReal.ofReal (t ^ 2) ^ p * (L : ℝ≥0∞) ^ (2 * p) ≤ ENNReal.ofReal b := by
  have h1 : ENNReal.ofReal (t ^ 2) ^ p * (L : ℝ≥0∞) ^ (2 * p) =
      ENNReal.ofReal (t * L) ^ (2 * p) := by
    rw [ENNReal.ofReal_mul ht, ENNReal.ofReal_natCast,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 * p),
      ENNReal.ofReal_pow ht, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat]
  rw [h1]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htL) (by positivity)).trans ?_
  exact ENNReal.rpow_le_self_of_le_one (ENNReal.ofReal_le_one.2 hb) (by linarith)

/-- One step of width `b / L` of the growth estimate outside the sphere. -/
private theorem exists_lintegral_exp_smul_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) :
    ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
      ∀ q : MvPolynomial (Fin (d + 1)) ℂ, q.laplacian = 0 → q.totalDegree ≤ L →
        ∀ s : ℝ, 0 ≤ s → s ≤ b / L →
          ∫⁻ u : Sph d, ‖evalE q (Real.exp s • (u : 𝔼 d))‖ₑ ^ p ∂(surface d) ≤
            C * ∫⁻ u : Sph d, ‖evalE q u‖ₑ ^ p ∂(surface d) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨B, hB⟩ := exists_lintegral_radial_two_le hd hp
  set K : ℝ≥0∞ := 3 ^ p * 2 ^ p * B with hK
  have hKtop : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))
    (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))) ENNReal.coe_ne_top
  obtain ⟨b, hb, hb1, hKb⟩ := exists_mul_ofReal_le_inv_two hKtop
  set C₀ : ℝ≥0∞ := 2 * (3 ^ p * (2 ^ p + 1)) with hC₀
  have hC₀top : C₀ ≠ ∞ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))
    (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp), ENNReal.one_ne_top⟩))
  have hC₀1 : 1 ≤ C₀ := one_le_mul one_le_two (one_le_mul
    (ENNReal.one_le_rpow (by norm_num) hp0) le_add_self)
  refine ⟨b, hb, C₀.toNNReal, ?_, fun L hL q hq hqL s hs hsb ↦ ?_⟩
  · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hC₀top, ENNReal.coe_one]
    exact hC₀1
  rw [ENNReal.coe_toNNReal hC₀top]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  set s₀ : ℝ := b / L
  have hs₀0 : 0 ≤ s₀ := (div_pos hb hLpos).le
  set I : ℝ → ℝ≥0∞ := fun τ ↦ ∫⁻ u : Sph d, ‖radial 0 L q τ u‖ₑ ^ p ∂(surface d) with hI
  set N := ∫⁻ u : Sph d, ‖evalE q u‖ₑ ^ p ∂(surface d) with hN
  have hI0 : I 0 = N := by simp [hI, hN, radial_zero_eq L hqL]
  set X : ℝ≥0∞ := ⨆ τ ∈ Icc (0 : ℝ) s₀, I τ
  have hIX (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) s₀) : I τ ≤ X := le_iSup₂ (f := fun τ _ ↦ I τ) τ hτ
  have hNX : N ≤ X := hI0 ▸ hIX 0 ⟨le_rfl, hs₀0⟩
  have hXtop : X ≠ ∞ := biSup_lintegral_radial_zero_ne_top hp0.le L q s₀
  have hIneg (τ : ℝ) (hτ : 0 ≤ τ) : I (-τ) ≤ N := lintegral_radial_zero_neg_le hd hp hq hqL hτ
  set A : ℝ≥0∞ := 3 ^ p * (2 ^ p + 1) * N with hA
  have hmain : X ≤ A + 2⁻¹ * X := by
    refine iSup₂_le fun t ht ↦ ?_
    have hint : I t ≤ 3 ^ (p - 1) * (2 ^ p * N + N +
        ENNReal.ofReal (t ^ 2) ^ p * (2 ^ (p - 1) * (2 * (B * (L : ℝ≥0∞) ^ (2 * p) * X)))) := by
      refine (lintegral_radial_zero_le hp L q t (Y := B * (L : ℝ≥0∞) ^ (2 * p) * X)
        fun θ hθ ↦ ?_).trans ?_
      · have htθ : t * θ ∈ Icc (0 : ℝ) s₀ :=
          ⟨mul_nonneg ht.1 hθ.1.le, (mul_le_of_le_one_right ht.1 hθ.2).trans ht.2⟩
        exact ⟨(hB L hL q hq _).trans (mul_le_mul_right (hIX _ htθ) _),
          (hB L hL q hq _).trans (mul_le_mul_right ((hIneg _ htθ.1).trans hNX) _)⟩
      exact mul_le_mul_right (add_le_add (add_le_add (le_of_eq (congrArg _ hI0))
        (hIneg t ht.1)) le_rfl) _
    have h3 : (3 : ℝ≥0∞) ^ (p - 1) ≤ 3 ^ p :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ p := by
      conv_lhs => arg 2; rw [← ENNReal.rpow_one 2]
      rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, sub_add_cancel]
    refine hint.trans ((mul_le_mul_left h3 _).trans ?_)
    have h4 : (3 : ℝ≥0∞) ^ p * (2 ^ p * N + N + ENNReal.ofReal (t ^ 2) ^ p *
          (2 ^ (p - 1) * (2 * (B * (L : ℝ≥0∞) ^ (2 * p) * X)))) =
        A + K * (ENNReal.ofReal (t ^ 2) ^ p * (L : ℝ≥0∞) ^ (2 * p)) * X := by
      rw [hA, hK, ← h2]
      ring
    have hsmall := ofReal_sq_rpow_mul_le hp ht.1 ((le_div_iff₀ hLpos).1 ht.2) hb1
    rw [h4]
    exact add_le_add le_rfl (mul_le_mul_left ((mul_le_mul_right hsmall _).trans hKb) _)
  have ha0 : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc ∫⁻ u : Sph d, ‖evalE q (Real.exp s • (u : 𝔼 d))‖ₑ ^ p ∂(surface d)
      ≤ I s := by
        refine lintegral_mono fun u ↦ ENNReal.rpow_le_rpow ?_ hp0.le
        rw [radial_zero_eq L hqL, eNorm_mul]
        refine le_mul_of_one_le_left' ?_
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg ha0 hs))
    _ ≤ X := hIX s ⟨hs, hsb⟩
    _ ≤ C₀ * N := by
        refine (le_two_mul_of_le_add_inv_two_mul hXtop hmain).trans_eq ?_
        rw [hA, hC₀]
        ring

/-- **Growth outside the sphere**: the `L^p` mean over the sphere of radius `1 + r/L` is
controlled by the mean over the unit sphere, for harmonic polynomials of degree at most `L`. -/
theorem exists_lintegral_evalE_smul_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (r : ℝ) : ∃ C : ℝ≥0,
    ∀ L : ℕ, 1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ, q.laplacian = 0 → q.totalDegree ≤ L →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 + r / L →
        ∫⁻ u : Sph d, ‖evalE q (t • (u : 𝔼 d))‖ₑ ^ p ∂(surface d) ≤
          C * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d) := by
  obtain ⟨b, hb, C, hC, hstep⟩ := exists_lintegral_exp_smul_le hd hp
  -- iterate the step
  have hiter (L : ℕ) (hL : 1 ≤ L) (k : ℕ) : ∀ q : MvPolynomial (Fin (d + 1)) ℂ, q.laplacian = 0 →
      q.totalDegree ≤ L → ∀ s : ℝ, 0 ≤ s → s ≤ k * (b / L) →
        ∫⁻ u : Sph d, ‖evalE q (Real.exp s • (u : 𝔼 d))‖ₑ ^ p ∂(surface d) ≤
          (C : ℝ≥0∞) ^ k * ∫⁻ u : Sph d, ‖evalE q u‖ₑ ^ p ∂(surface d) := by
    have hbL : 0 ≤ b / L := div_nonneg hb.le (Nat.cast_nonneg L)
    induction k with
    | zero =>
      intro q _ _ s hs hsk
      have hs0 : s = 0 := le_antisymm (by simpa using hsk) hs
      simp [hs0]
    | succ k ih =>
      intro q hq hqL s hs hsk
      rcases le_or_gt s (b / L) with h | h
      · refine (hstep L hL q hq hqL s hs h).trans (mul_le_mul_left ?_ _)
        exact le_self_pow₀ (by exact_mod_cast hC) k.succ_ne_zero
      set q' := rescale (Real.exp (b / L)) L q with hq'
      have h1 (u : Sph d) : evalE q' (Real.exp (s - b / L) • (u : 𝔼 d)) =
          evalE q (Real.exp s • (u : 𝔼 d)) := by
        rw [hq', evalE_rescale _ hqL, smul_smul, ← Real.exp_add, add_sub_cancel]
      have h2 (u : Sph d) : evalE q' u = evalE q (Real.exp (b / L) • (u : 𝔼 d)) :=
        evalE_rescale _ hqL _
      have h3 := ih q' (laplacian_combine _ _ hq) (totalDegree_combine_le _ _ _) (s - b / L)
        (sub_nonneg.2 h.le) (by push_cast at hsk; linarith)
      simp only [h1, h2] at h3
      refine h3.trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_right (hstep L hL q hq hqL _ hbL le_rfl) _
  refine ⟨C ^ ⌈r / b⌉₊, fun L hL q hq hqL t ht htr ↦ ?_⟩
  simp_rw [← evalE_coe]
  rw [ENNReal.coe_pow]
  have hC' : (1 : ℝ≥0∞) ≤ (C : ℝ≥0∞) ^ ⌈r / b⌉₊ := one_le_pow₀ (by exact_mod_cast hC)
  rcases le_or_gt t 1 with ht1 | ht1
  · have h := lintegral_evalE_smul_mono hp hq ht ht1
    simp only [one_smul] at h
    exact h.trans (le_mul_of_one_le_left' hC')
  have hlog : Real.log t ≤ ⌈r / b⌉₊ * (b / L) := by
    have h1 : Real.log t ≤ r / L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2 : r ≤ ⌈r / b⌉₊ * b := (div_le_iff₀ hb).1 (Nat.le_ceil _)
    refine h1.trans ?_
    rw [← mul_div_assoc]
    gcongr
  have h := hiter L hL _ q hq hqL (Real.log t) (Real.log_nonneg ht1.le) hlog
  rwa [Real.exp_log (by linarith)] at h

/-- **Corollary 4.3 of Marzo**: the `L^p` norm on a shell of width `r/L` around the sphere. -/
theorem exists_lintegral_shell_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (r : ℝ) :
    ∃ C : ℝ≥0, ∀ L : ℕ, 1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ, q.laplacian = 0 →
      q.totalDegree ≤ L → ∫⁻ x in {x : 𝔼 d | |1 - ‖x‖| < r / L}, ‖evalE q x‖ₑ ^ p ≤
        C * (L : ℝ≥0∞)⁻¹ * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d) := by
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨0, fun L _ q _ _ ↦ ?_⟩
    have h : {x : 𝔼 d | |1 - ‖x‖| < r / L} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      (abs_nonneg _).not_gt (hx.trans_le (div_nonpos_of_nonpos_of_nonneg hr (Nat.cast_nonneg L)))
    simp [h]
  obtain ⟨C, hC⟩ := exists_lintegral_evalE_smul_le hd hp r
  refine ⟨C * (2 * r.toNNReal * (1 + r.toNNReal) ^ d), fun L hL q hq hqL ↦ ?_⟩
  set R : ℝ := r / L with hR
  set N := ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d)
  have hRr : R ≤ r := div_le_self hr.le (by exact_mod_cast hL)
  set F : (𝔼 d) → ℝ≥0∞ := fun x ↦ ‖evalE q x‖ₑ ^ p
  have hFm : Measurable F := (continuous_evalE q).eNorm.measurable.pow_const p
  set A : Set (𝔼 d) := {x | |1 - ‖x‖| < R}
  have hA : MeasurableSet A := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  set G : Sph d → ℝ → ℝ≥0∞ := fun u t ↦
    ENNReal.ofReal (t ^ d) * A.indicator F (t • (u : 𝔼 d)) with hG
  have hGm : Measurable (Function.uncurry G) :=
    (measurable_snd.pow_const d).ennreal_ofReal.mul ((hFm.indicator hA).comp
      (measurable_snd.smul (measurable_subtypeVal.comp measurable_fst)))
  -- polar coordinates
  have hpolar : ∫⁻ x in A, F x = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u : Sph d, G u t ∂(surface d) := by
    rw [← lintegral_indicator hA,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume) (hFm.indicator hA),
      finrank_euclideanSpace_fin, Nat.add_sub_cancel]
    exact lintegral_lintegral_swap hGm.aemeasurable
  -- on each sphere of the shell the mean is controlled by the mean on the unit sphere
  have hbound : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ u : Sph d, G u t ∂(surface d) ≤
      (Ioo (1 - R) (1 + R)).indicator (fun _ ↦ ENNReal.ofReal ((1 + r) ^ d) * (C * N)) t := by
    intro t ht
    have hnorm (u : Sph d) : ‖t • (u : 𝔼 d)‖ = t := by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (le_of_lt ht)]
    by_cases htR : |1 - t| < R
    · have h1 := abs_lt.1 htR
      have htI : t ∈ Ioo (1 - R) (1 + R) := ⟨by linarith, by linarith⟩
      have hmem (u : Sph d) : t • (u : 𝔼 d) ∈ A := by
        change |1 - ‖t • (u : 𝔼 d)‖| < R
        rwa [hnorm u]
      simp only [hG, indicator_of_mem (hmem _), indicator_of_mem htI]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_of_lt ht)
        (by linarith) d)) (hC L hL q hq hqL t (le_of_lt ht) (by linarith))
    · have hmem (u : Sph d) : t • (u : 𝔼 d) ∉ A := by
        change ¬ |1 - ‖t • (u : 𝔼 d)‖| < R
        rwa [hnorm u]
      simp [hG, indicator_of_notMem (hmem _)]
  rw [hpolar]
  refine (setLIntegral_mono' measurableSet_Ioi hbound).trans
    ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo,
    show 1 + R - (1 - R) = 2 * R by ring]
  have h1 : ENNReal.ofReal ((1 + r) ^ d) = (1 + (r.toNNReal : ℝ≥0∞)) ^ d := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one hr.le,
      ENNReal.ofReal_one]
    rfl
  have h2 : ENNReal.ofReal (2 * R) = 2 * (r.toNNReal : ℝ≥0∞) * (L : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_mul zero_le_two, hR,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast hL), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat, div_eq_mul_inv, ← mul_assoc]
    rfl
  rw [h1, h2]
  refine le_of_eq ?_
  push_cast
  ring

end ENS
