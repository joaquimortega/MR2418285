/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.BlowUp
public import EquivalentNorms.HarmonicExtension

/-!
# Relatively dense sequences are Logvinenko–Sereda (M12): Proposition 2.2

## Implementation notes

* Neither `E` nor `lueckingSet` is assumed measurable: the integrals over them are bounded by
  integrals of measurable majorants, and `∫⁻_{E ∩ B}` is written as `∫⁻_B` against `μ.restrict E`.
* The sizes of the balls of radii `r / L` and `1 / L` are compared by the doubling property of `σ`
  (`exists_mDoubling_surface`), which needs no restriction on the radius.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- The set `A` of D. H. Luecking: the points `z` where `|h|^p` is at least `ε` times its mean
over the ball of radius `s` of `ℝ^{d+1}`. -/
def lueckingSet (p : ℝ) (ε : ℝ≥0) (s : ℝ) (h : (𝔼 d) → ℂ) : Set (Sph d) :=
  {z | ε * ⨍⁻ x in ball (z : 𝔼 d) s, ‖h x‖ₑ ^ p ≤ ‖h z‖ₑ ^ p}

/-- Weighted Tonelli over a measurable relation `S`: the integral of `w x` times the integral of
`F` over the section of `S` at `x`. -/
private theorem lintegral_mul_setLIntegral_section {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {S : Set (X × Y)} (hS : MeasurableSet S) {w : X → ℝ≥0∞} {F : Y → ℝ≥0∞} (hw : Measurable w)
    (hF : Measurable F) :
    ∫⁻ x, w x * ∫⁻ y in Prod.mk x ⁻¹' S, F y ∂ν ∂μ =
      ∫⁻ y, F y * ∫⁻ x in (fun x ↦ (x, y)) ⁻¹' S, w x ∂μ ∂ν := by
  set G : X → Y → ℝ≥0∞ := fun x y ↦ S.indicator (fun z ↦ w z.1 * F z.2) (x, y) with hG
  have hGm : Measurable (Function.uncurry G) :=
    ((hw.comp measurable_fst).mul (hF.comp measurable_snd)).indicator hS
  have h1 : ∀ x, w x * ∫⁻ y in Prod.mk x ⁻¹' S, F y ∂ν = ∫⁻ y, G x y ∂ν := by
    intro x
    have hx : MeasurableSet (Prod.mk x ⁻¹' S) := measurable_prodMk_left hS
    rw [← lintegral_const_mul _ hF, ← lintegral_indicator hx]
    rfl
  have h2 : ∀ y, F y * ∫⁻ x in (fun x ↦ (x, y)) ⁻¹' S, w x ∂μ = ∫⁻ x, G x y ∂μ := by
    intro y
    have hy : MeasurableSet ((fun x ↦ (x, y)) ⁻¹' S) := measurable_prodMk_right hS
    rw [← lintegral_const_mul _ hw, ← lintegral_indicator hy]
    refine lintegral_congr fun x ↦ ?_
    by_cases h : (x, y) ∈ S <;> simp [hG, h, mul_comm]
  simp only [h1, h2]
  exact lintegral_lintegral_swap hGm.aemeasurable

/-- The integral over a section of a measurable relation is measurable in the parameter. -/
private theorem measurable_setLIntegral_section {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {S : Set (X × Y)} (hS : MeasurableSet S)
    {F : Y → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun x ↦ ∫⁻ y in Prod.mk x ⁻¹' S, F y ∂ν := by
  have h : Measurable fun z : X × Y ↦ S.indicator (fun z ↦ F z.2) z :=
    (hF.comp measurable_snd).indicator hS
  have h' : Measurable fun x ↦ ∫⁻ y, S.indicator (fun z ↦ F z.2) (x, y) ∂ν :=
    Measurable.lintegral_prod_right' h
  have e : (fun x ↦ ∫⁻ y in Prod.mk x ⁻¹' S, F y ∂ν) =
      fun x ↦ ∫⁻ y, S.indicator (fun z ↦ F z.2) (x, y) ∂ν := by
    funext x
    have hx : MeasurableSet (Prod.mk x ⁻¹' S) := measurable_prodMk_left hS
    rw [← lintegral_indicator hx]
    rfl
  rw [e]
  exact h'

private theorem measurableSet_dist_coe_lt (s : ℝ) :
    MeasurableSet {z : Sph d × (𝔼 d) | dist z.2 (z.1 : 𝔼 d) < s} :=
  (isOpen_lt (continuous_snd.dist (continuous_subtypeVal.comp continuous_fst))
    continuous_const).measurableSet

/-- The size of the balls of the sphere, without restriction on the radius. -/
private theorem exists_surface_ball_le (hd : 1 ≤ d) : ∃ K : ℝ≥0, ∀ (u : Sph d) (δ : ℝ), 0 < δ →
    surface d (ball u δ) ≤ K * ENNReal.ofReal (δ ^ d) := by
  obtain ⟨c, C, -, h⟩ := exists_surface_ball_bounds hd
  refine ⟨max C (surface d univ).toNNReal, fun u δ hδ ↦ ?_⟩
  rcases le_or_gt δ 2 with h2 | h2
  · exact (h u δ hδ h2).2.trans (by gcongr; exact le_max_left _ _)
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (δ ^ d) :=
      ENNReal.one_le_ofReal.2 (one_le_pow₀ (by linarith))
    calc surface d (ball u δ) ≤ surface d univ := measure_mono (subset_univ _)
      _ = ((surface d univ).toNNReal : ℝ≥0∞) * 1 := by
        rw [ENNReal.coe_toNNReal (measure_ne_top _ _), mul_one]
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **First Tonelli step**: the integrals over the balls of `ℝ^{d+1}` centred at the points of the
sphere are controlled by the integral over a shell. -/
private theorem lintegral_surface_setLIntegral_ball_le {K : ℝ≥0}
    (hK : ∀ (u : Sph d) (δ : ℝ), 0 < δ → surface d (ball u δ) ≤ K * ENNReal.ofReal (δ ^ d))
    {s : ℝ} (hs : 0 < s) {F : (𝔼 d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : Sph d, (∫⁻ x in ball (z : 𝔼 d) s, F x) ∂(surface d) ≤
      K * ENNReal.ofReal ((2 * s) ^ d) * ∫⁻ x in {x : 𝔼 d | |1 - ‖x‖| < s}, F x := by
  have h := lintegral_mul_setLIntegral_section (μ := surface d) (ν := volume)
    (measurableSet_dist_coe_lt (d := d) s) (w := fun _ ↦ 1) measurable_const hF
  simp only [one_mul, setLIntegral_const] at h
  have hshell : MeasurableSet {x : 𝔼 d | |1 - ‖x‖| < s} :=
    (isOpen_lt (continuous_const.sub continuous_norm).abs continuous_const).measurableSet
  refine h.le.trans ?_
  rw [← lintegral_const_mul _ hF, ← lintegral_indicator hshell]
  refine lintegral_mono fun x ↦ ?_
  change F x * surface d {z : Sph d | dist x (z : 𝔼 d) < s} ≤ _
  rcases eq_empty_or_nonempty {z : Sph d | dist x (z : 𝔼 d) < s} with he | ⟨z₀, hz₀⟩
  · simp [he]
  have hx : x ∈ {x : 𝔼 d | |1 - ‖x‖| < s} := by
    have h1 := abs_norm_sub_norm_le (z₀ : 𝔼 d) x
    rw [norm_eq_of_mem_sphere z₀, ← dist_eq_norm, dist_comm] at h1
    exact h1.trans_lt hz₀
  rw [indicator_of_mem hx, mul_comm]
  gcongr
  refine (measure_mono fun z hz ↦ ?_).trans (hK z₀ (2 * s) (by positivity))
  change dist (z : 𝔼 d) (z₀ : 𝔼 d) < 2 * s
  linarith [dist_triangle_left (z : 𝔼 d) (z₀ : 𝔼 d) x, show dist x (z : 𝔼 d) < s from hz,
    show dist x (z₀ : 𝔼 d) < s from hz₀]

private theorem measurableSet_dist_lt (s : ℝ) :
    MeasurableSet {z : Sph d × Sph d | dist z.2 z.1 < s} :=
  (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet

/-- **Second Tonelli step**: exchange the centre of the ball and the point of the ball. -/
private theorem lintegral_inv_measure_ball_mul_swap (μ ν : Measure (Sph d)) [SFinite μ]
    [SFinite ν] (s : ℝ) {f : Sph d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, (μ (ball z s))⁻¹ * ∫⁻ v in ball z s, f v ∂ν ∂(surface d) =
      ∫⁻ v, f v * ∫⁻ z in ball v s, (μ (ball z s))⁻¹ ∂(surface d) ∂ν := by
  refine (lintegral_mul_setLIntegral_section (μ := surface d) (ν := ν)
    (measurableSet_dist_lt (d := d) s) (w := fun z ↦ (μ (ball z s))⁻¹)
    (measurable_measure_ball s).inv hf).trans (lintegral_congr fun v ↦ ?_)
  have h : (fun z ↦ (z, v)) ⁻¹' {z : Sph d × Sph d | dist z.2 z.1 < s} = ball v s := by
    ext z
    simp [dist_comm]
  rw [h]

private theorem inv_le_div_of_le_mul {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (h : a ≤ c * b) :
    b⁻¹ ≤ c / a := by
  calc b⁻¹ = c * 1 / (c * b) := by rw [ENNReal.mul_div_mul_left _ _ hc0 hc, one_div]
    _ ≤ c / a := by rw [mul_one]; exact ENNReal.div_le_div_left h _

/-- The inner integral of the second Tonelli step is at most `C / μ_L(v)`. -/
private theorem exists_lintegral_inv_measure_ball_le (hd : 1 ≤ d) (D : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], MDoubling D μ → μ ≠ 0 →
      ∀ L : ℕ, 1 ≤ L → ∀ v : Sph d,
        ∫⁻ z in ball v (r / L), (μ (ball z (r / L)))⁻¹ ∂(surface d) ≤
          K * (regDensity μ L v)⁻¹ := by
  obtain ⟨Dσ, hσ⟩ := exists_mDoubling_surface hd
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r one_lt_two
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / r) one_lt_two
  refine ⟨D * D ^ j * Dσ ^ k, fun μ _ h hμ L hL v ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set s : ℝ := r / L with hs_def
  have hs : 0 < s := div_pos hr hL0
  have hD1 : 1 ≤ D := h.one_le hμ
  have hD0 : (D : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le hD1).ne'
  have h1L : (0 : ℝ) < 1 / L := by positivity
  have hM0 : μ (ball v (1 / L)) ≠ 0 := (h.measure_ball_pos hμ v h1L).ne'
  have hpt : ∀ z ∈ ball v s, (μ (ball z s))⁻¹ ≤ D / μ (ball v s) := by
    intro z hz
    refine inv_le_div_of_le_mul hD0 ENNReal.coe_ne_top ?_
    refine (measure_mono (ball_subset_ball' ?_)).trans (h z s hs)
    rw [dist_comm]
    linarith [mem_ball.1 hz]
  have hσle : surface d (ball v s) ≤ (Dσ : ℝ≥0∞) ^ k * surface d (ball v (1 / L)) := by
    refine hσ.measure_ball_le v k ?_
    rw [hs_def, mul_one_div]
    gcongr
  have hμle : μ (ball v (1 / L)) ≤ (D : ℝ≥0∞) ^ j * μ (ball v s) := by
    refine h.measure_ball_le v j ?_
    rw [hs_def, ← mul_div_assoc]
    gcongr
    exact ((div_lt_iff₀ hr).1 hj).le
  have hinv : (μ (ball v s))⁻¹ ≤ (D : ℝ≥0∞) ^ j / μ (ball v (1 / L)) :=
    inv_le_div_of_le_mul (pow_ne_zero _ hD0) (ENNReal.pow_ne_top ENNReal.coe_ne_top) hμle
  have hreg : (regDensity μ L v)⁻¹ = surface d (ball v (1 / L)) / μ (ball v (1 / L)) :=
    ENNReal.inv_div (Or.inr (measure_ne_top _ _)) (Or.inr hM0)
  calc ∫⁻ z in ball v s, (μ (ball z s))⁻¹ ∂(surface d)
      ≤ ∫⁻ _ in ball v s, D / μ (ball v s) ∂(surface d) :=
        setLIntegral_mono measurable_const hpt
    _ = D * (μ (ball v s))⁻¹ * surface d (ball v s) := by
        rw [setLIntegral_const, div_eq_mul_inv]
    _ ≤ D * ((D : ℝ≥0∞) ^ j / μ (ball v (1 / L))) *
        ((Dσ : ℝ≥0∞) ^ k * surface d (ball v (1 / L))) := by gcongr
    _ = ((D * D ^ j * Dσ ^ k : ℝ≥0) : ℝ≥0∞) * (regDensity μ L v)⁻¹ := by
        rw [hreg]
        simp only [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_pow]
        ring

private theorem continuous_evalE' (q : MvPolynomial (Fin (d + 1)) ℂ) : Continuous (evalE q) :=
  (MvPolynomial.continuous_eval q).comp <| continuous_pi fun i ↦
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)

/-- **Most of the norm is concentrated on `A`.** -/
theorem exists_lintegral_compl_lueckingSet_le (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) {r : ℝ}
    (hr : 0 < r) : ∃ C : ℝ≥0, ∀ L : ℕ, 1 ≤ L → ∀ q : MvPolynomial (Fin (d + 1)) ℂ,
      q.laplacian = 0 → q.totalDegree ≤ L → ∀ ε : ℝ≥0,
        ∫⁻ u in (lueckingSet p ε (r / L) (evalE q))ᶜ, ‖evalSph d q u‖ₑ ^ p ∂(surface d) ≤
          C * ε * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d) := by
  obtain ⟨K, hK⟩ := exists_surface_ball_le (d := d) hd
  obtain ⟨C', hC'⟩ := exists_lintegral_shell_le hd hp hr
  set vB : ℝ≥0∞ := volume (ball (0 : 𝔼 d) 1)
  have hvB0 : vB ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  set C : ℝ≥0∞ := K * vB⁻¹ * C' * ENNReal.ofReal (2 ^ d / r) with hC
  have hCtop : C ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.inv_ne_top.2 hvB0)) ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  refine ⟨C.toNNReal, fun L hL q hq hdeg ε ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hCtop]
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set s : ℝ := r / L
  have hs : 0 < s := div_pos hr hL0
  set F : (𝔼 d) → ℝ≥0∞ := fun x ↦ ‖evalE q x‖ₑ ^ p
  have hF : Measurable F := (continuous_evalE' q).measurable.eNorm.pow_const p
  set c : ℝ≥0∞ := ENNReal.ofReal (s ^ (d + 1)) * vB
  have hvol : ∀ z : 𝔼 d, volume (ball z s) = c := by
    intro z
    rw [Measure.addHaar_ball volume z hs.le, finrank_euclideanSpace_fin]
  set g : Sph d → ℝ≥0∞ := fun z ↦ ε * ((∫⁻ x in ball (z : 𝔼 d) s, F x) * c⁻¹)
  have hm : Measurable fun z : Sph d ↦ ∫⁻ x in ball (z : 𝔼 d) s, F x :=
    measurable_setLIntegral_section (measurableSet_dist_coe_lt (d := d) s) hF
  have hgm : Measurable g := (hm.mul_const _).const_mul _
  have hoff : ∀ z ∈ (lueckingSet p ε s (evalE q))ᶜ, ‖evalSph d q z‖ₑ ^ p ≤ g z := by
    intro z hz
    have h : ¬ ε * ⨍⁻ x in ball (z : 𝔼 d) s, F x ≤ ‖evalE q z‖ₑ ^ p := hz
    replace h := (not_le.1 h).le
    rw [setLAverage_eq, hvol, evalE_coe, div_eq_mul_inv] at h
    exact h
  have hconst : ENNReal.ofReal ((2 * s) ^ d) * (ENNReal.ofReal (s ^ (d + 1)))⁻¹ *
      (L : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 ^ d / r) := by
    have e : (2 * s) ^ d * (s ^ (d + 1))⁻¹ * (L : ℝ)⁻¹ = 2 ^ d / r := by
      have hsL : s * L = r := div_mul_cancel₀ r hL0.ne'
      rw [mul_pow, pow_succ, ← hsL]
      field_simp
    rw [← e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (pow_pos hs _), ENNReal.ofReal_inv_of_pos hL0,
      ENNReal.ofReal_natCast]
  have hcinv : c⁻¹ = (ENNReal.ofReal (s ^ (d + 1)))⁻¹ * vB⁻¹ :=
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (pow_pos hs _)).ne')
      (Or.inl ENNReal.ofReal_ne_top)
  calc ∫⁻ u in (lueckingSet p ε s (evalE q))ᶜ, ‖evalSph d q u‖ₑ ^ p ∂(surface d)
      ≤ ∫⁻ u in (lueckingSet p ε s (evalE q))ᶜ, g u ∂(surface d) := setLIntegral_mono hgm hoff
    _ ≤ ∫⁻ u, g u ∂(surface d) := setLIntegral_le_lintegral _ _
    _ = ε * ((∫⁻ z : Sph d, (∫⁻ x in ball (z : 𝔼 d) s, F x) ∂(surface d)) * c⁻¹) := by
        rw [lintegral_const_mul _ (hm.mul_const _), lintegral_mul_const _ hm]
    _ ≤ ε * ((K * ENNReal.ofReal ((2 * s) ^ d) *
        (C' * (L : ℝ≥0∞)⁻¹ * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d))) * c⁻¹) := by
        gcongr
        exact (lintegral_surface_setLIntegral_ball_le hK hs hF).trans
          (by gcongr; exact hC' L hL q hq hdeg)
    _ = C * ε * ∫⁻ u, ‖evalSph d q u‖ₑ ^ p ∂(surface d) := by
        rw [hC, ← hconst, hcinv]
        ring

/-- **Proposition 2.2** for one set and one degree, in chordal balls. -/
theorem exists_lsBound_of_dense_ball (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (D : ℝ≥0) {r : ℝ}
    (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) : ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      MDoubling D μ → ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d),
        (∀ u : Sph d, ρ * μ (ball u (r / L)) ≤ μ (E ∩ ball u (r / L))) → LSBound p μ C L E := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₁, h₁⟩ := exists_lintegral_regDensity_equiv hd hp0 D
  obtain ⟨C₂, h₂⟩ := exists_polynomial_equiv_regDensity hd hp0 D
  obtain ⟨C₃, h₃⟩ := exists_lintegral_compl_lueckingSet_le hd hp (r := 4 * r) (by positivity)
  set ε : ℝ≥0 := (2 * (C₃ + 1))⁻¹ with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨C₄, h₄⟩ := exists_key_estimate hd hp D (r := r) hρ hε
  obtain ⟨K, hK⟩ := exists_lintegral_inv_measure_ball_le hd D hr
  refine ⟨C₁ * C₂ * 2 * C₄ * C₂ * K, fun μ _ h L hL E hE Q hQ ↦ ?_⟩
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨R, hR, hR'⟩ := h₂ μ h L hL
  have hM : Q * R ∈ polySpace d (2 * L) := by
    rw [two_mul]
    exact mul_mem_polySpace hQ hR
  obtain ⟨q, hdeg, hlap, hqM⟩ := exists_harmonic_extension hM
  set s : ℝ := r / L with hs_def
  have hs : 0 < s := div_pos hr hL0
  have hsr : s ≤ r := div_le_self hr.le (by exact_mod_cast hL)
  set F : Sph d → ℝ≥0∞ := fun u ↦ ‖(Q * R) u‖ₑ ^ p with hF_def
  have hF : Measurable F := (Q * R).continuous.measurable.eNorm.pow_const p
  have hFQR : ∀ u, F u = ‖Q u‖ₑ ^ p * ‖R u‖ₑ ^ p := by
    intro u
    simp only [hF_def, mul_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  have hval : ∀ u : Sph d, evalE q u = (Q * R) u := by
    intro u
    rw [evalE_coe, hqM]
  -- step 1: pass to the surface measure
  have step1 : ∫⁻ u, ‖Q u‖ₑ ^ p ∂μ ≤ C₁ * (C₂ * ∫⁻ u, F u ∂(surface d)) := by
    refine (h₁ μ h L hL Q hQ).1.trans ?_
    gcongr
    rw [← lintegral_const_mul _ hF]
    refine lintegral_mono fun u ↦ ?_
    rw [hFQR, mul_left_comm]
    gcongr
    exact (hR' u).2.2.1
  -- step 2: keep only Luecking's set
  set A : Set (Sph d) := lueckingSet p ε (2 * s) (evalE q)
  have hfin : ∫⁻ u, F u ∂(surface d) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ‖Q * R‖ₑ ^ p ∂(surface d)) ?_
      (lintegral_mono fun u ↦ ?_)
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top)
        (measure_ne_top _ _)
    · refine ENNReal.rpow_le_rpow ?_ hp0.le
      rw [eNorm_le_iff_norm_le]
      exact (Q * R).norm_coe_le_norm u
  have step2 : ∫⁻ u, F u ∂(surface d) ≤ 2 * ∫⁻ u in A, F u ∂(surface d) := by
    have hrad : 4 * r / ((2 * L : ℕ) : ℝ) = 2 * s := by
      rw [hs_def, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
    have hoff := h₃ (2 * L) (by lia) q hlap hdeg ε
    rw [hrad, hqM] at hoff
    have hhalf : (C₃ : ℝ≥0∞) * ε ≤ 2⁻¹ := by
      have : C₃ * ε ≤ 2⁻¹ := by
        rw [hε_def, mul_inv, mul_left_comm]
        exact mul_le_of_le_one_right' (by
          rw [← div_eq_mul_inv]
          exact div_le_one_of_le₀ le_self_add zero_le)
      rw [← ENNReal.coe_ofNat, ← ENNReal.coe_inv two_ne_zero, ← ENNReal.coe_mul]
      exact_mod_cast this
    set I := ∫⁻ u, F u ∂(surface d)
    set J := ∫⁻ u in A, F u ∂(surface d)
    have hsplit : I ≤ J + I / 2 := by
      have hu : I ≤ J + ∫⁻ u in Aᶜ, F u ∂(surface d) := by
        have := lintegral_union_le (μ := surface d) F A Aᶜ
        rwa [union_compl_self, setLIntegral_univ] at this
      refine hu.trans (add_le_add le_rfl (hoff.trans ?_))
      rw [ENNReal.div_eq_inv_mul]
      exact mul_le_mul' hhalf le_rfl
    have hhalfI : I / 2 ≤ J := by
      refine (ENNReal.add_le_add_iff_right (a := I / 2)
        (ENNReal.div_ne_top hfin two_ne_zero)).1 ?_
      rwa [ENNReal.add_halves]
    calc I = I / 2 + I / 2 := (ENNReal.add_halves I).symm
      _ ≤ J + J := add_le_add hhalfI hhalfI
      _ = 2 * J := (two_mul J).symm
  -- steps 3 and 4: the key estimate on Luecking's set, then Tonelli
  set G : Sph d → ℝ≥0∞ := fun z ↦
    (μ (ball z s))⁻¹ * ∫⁻ v in ball z s, F v ∂(μ.restrict E) with hG
  have hGm : Measurable G :=
    (measurable_measure_ball s).inv.mul
      (measurable_setLIntegral_section (measurableSet_dist_lt (d := d) s) hF)
  have hpt : ∀ z ∈ A, F z ≤ C₄ * G z := by
    intro z hz
    have hkey := h₄ μ h s hs hsr E z (hE z) (evalE q) (harmonicOnNhd_evalE hlap _) hz
    simp only [hval] at hkey
    rw [inter_comm, ← Measure.restrict_restrict measurableSet_ball] at hkey
    have hB0 : μ (ball z s) ≠ 0 := (h.measure_ball_pos hμ z hs).ne'
    calc F z = (μ (ball z s))⁻¹ * (μ (ball z s) * F z) :=
          (ENNReal.inv_mul_cancel_left' (fun h0 ↦ absurd h0 hB0)
            (fun ht ↦ absurd ht (measure_ne_top _ _))).symm
      _ ≤ (μ (ball z s))⁻¹ * (C₄ * ∫⁻ v in ball z s, F v ∂(μ.restrict E)) := by
          rw [mul_comm (μ (ball z s)) (F z)]
          exact mul_le_mul' le_rfl hkey
      _ = C₄ * G z := mul_left_comm _ _ _
  have step3 : ∫⁻ u in A, F u ∂(surface d) ≤
      C₄ * (C₂ * K * ∫⁻ u in E, ‖Q u‖ₑ ^ p ∂μ) := by
    refine (setLIntegral_mono (hGm.const_mul _) hpt).trans
      ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_const_mul _ hGm]
    gcongr
    rw [hG, lintegral_inv_measure_ball_mul_swap μ (μ.restrict E) s hF,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)]
    refine lintegral_mono fun v ↦ ?_
    calc F v * ∫⁻ z in ball v s, (μ (ball z s))⁻¹ ∂(surface d)
        ≤ (‖Q v‖ₑ ^ p * (C₂ * regDensity μ L v)) * (K * (regDensity μ L v)⁻¹) := by
          rw [hFQR]
          gcongr
          · exact (hR' v).2.2.2
          · exact hK μ h hμ L hL v
      _ = C₂ * K * ‖Q v‖ₑ ^ p * (regDensity μ L v * (regDensity μ L v)⁻¹) := by ring
      _ ≤ C₂ * K * ‖Q v‖ₑ ^ p := mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _)
  calc ∫⁻ u, ‖Q u‖ₑ ^ p ∂μ
      ≤ C₁ * (C₂ * (2 * (C₄ * (C₂ * K * ∫⁻ u in E, ‖Q u‖ₑ ^ p ∂μ)))) :=
        step1.trans (by gcongr; exact step2.trans (by gcongr))
    _ = ((C₁ * C₂ * 2 * C₄ * C₂ * K : ℝ≥0) : ℝ≥0∞) * ∫⁻ u in E, ‖Q u‖ₑ ^ p ∂μ := by
        simp only [ENNReal.coe_mul, ENNReal.coe_ofNat]
        ring

/-- **Proposition 2.2**, quantitative: if `μ(E ∩ B(u, r/L)) ≥ ρ μ(B(u, r/L))` for all `u`, then `∫
|Q|^p dμ ≤ C ∫_E |Q|^p dμ` for all `Q ∈ Π_L`, where `C` depends only on `d`, `p`, `r`, `ρ` and the
doubling constant. -/
theorem proposition2_2 (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (D : ℝ≥0) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0}
    (hρ : 0 < ρ) : ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ], IsDoubling D μ →
      ∀ (L : ℕ) (E : Set (Sph d)), DenseBound μ r ρ L E → LSBound p μ C L E := by
  set D' : ℝ≥0 := max D 1
  have hD'0 : 0 < D' := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨C, hC⟩ := exists_lsBound_of_dense_ball hd hp (D ^ 2) hr (ρ := ρ / D') (div_pos hρ hD'0)
  refine ⟨max C ρ⁻¹, fun μ _ hμ L E hE Q hQ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain ⟨c, hc⟩ := exists_eq_const_of_mem_polySpace_zero hQ
    have : Nonempty (Sph d) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    obtain ⟨u⟩ := this
    have h := hE u
    rw [scaledCap_zero u hr, inter_univ] at h
    have h' : μ univ ≤ (ρ⁻¹ : ℝ≥0) * μ E := by
      rw [ENNReal.coe_inv hρ.ne', mul_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hρ.ne'))
          (Or.inl ENNReal.coe_ne_top), mul_comm]
      exact h
    simp only [hc]
    rw [lintegral_const, setLIntegral_const]
    rw [mul_left_comm]
    gcongr
    exact h'.trans (by gcongr; exact le_max_right _ _)
  · have hdense : ∀ u : Sph d,
        (ρ / D' : ℝ≥0) * μ (ball u (r / L)) ≤ μ (E ∩ ball u (r / L)) := by
      intro u
      have h1 : (ρ : ℝ≥0∞) * μ (ball u (r / L)) ≤ D' * μ (E ∩ ball u (r / L)) :=
        (hE.ball hμ hr hL u).trans (by gcongr; exact le_max_left _ _)
      rw [ENNReal.coe_div hD'0.ne', ENNReal.mul_comm_div, ← mul_div_assoc]
      refine ENNReal.div_le_of_le_mul ?_
      rw [mul_comm (μ (E ∩ ball u (r / L)))]
      exact h1
    refine (hC μ hμ.mDoubling L hL E hdense Q hQ).trans ?_
    gcongr
    exact le_max_left _ _

end ENS
