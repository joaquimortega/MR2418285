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

The main result is `exists_key_estimate`: for a doubling measure `μ` on the sphere, if `|h(z)|^p`
is comparable to the mean of `|h|^p` over the ball of radius `2s` and `E` has density at least `ρ`
in the ball `B(z, s)`, then `|h(z)|^p μ(B(z, s))` is bounded by a constant times
`∫_{E ∩ B(z, s)} |h|^p dμ`, for `h` harmonic. This is inequality (9) of the paper.

The proof is by contradiction and compactness. The failing data are rescaled (`blowUp`, `rescaled`)
so that the balls have size `1`. The rescaled harmonic functions converge uniformly on a
subsequence (`exists_subseq_tendstoUniformlyOn`), and so do the rescaled measures, to measures on a
sphere or a plane through `0` (`exists_limit_measures`): the limit of the measures is doubling and
the limit of their restrictions to the sets `E` is nonzero and carried by the zeros of the limit
function, which are null by `measure_zeroSet_eq_zero`.

## Implementation notes

* The doubling inequality for the limit measure (`WeakLim.measure_ball_le`) is obtained from
  continuous cutoff functions between the indicators of balls, without the portmanteau theorem.
* SIMPLIFICATION: in `exists_tendsto_blowUp`, when the limit curvature is `0` the approximating
  points are `T ((1 - a) N + s y) / (1 + a)` with `a = s² ‖y‖² / 4`, which have norm `1` without
  any square root.
* In `exists_subseq_tendstoUniformlyOn` the Arzelà–Ascoli theorem is applied on the closed ball of
  radius `3/2`.
* In `exists_key_estimate` the rescaled functions are normalized by their value at the centre
  (`f n 0 = 1`), and the paper's normalization of the `L^p` norm is replaced by an upper bound.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- Harmonic functions on the ball of radius `2` with a bound for their `L^p` norm are uniformly
bounded on the ball of radius `7/4`. -/
private lemma exists_norm_le_of_lintegral_rpow_le {p : ℝ} (hp : 1 ≤ p) (C : ℝ≥0) :
    ∃ M : ℝ, ∀ f : (𝔼 d) → ℂ, InnerProductSpace.HarmonicOnNhd f (ball 0 2) →
      ∫⁻ x in ball (0 : 𝔼 d) 2, ‖f x‖ₑ ^ p ≤ C → ∀ x : 𝔼 d, ‖x‖ < 7 / 4 → ‖f x‖ ≤ M := by
  set I : ℝ≥0∞ := volume (ball (0 : 𝔼 d) 2) + C
  have hItop : I ≠ ∞ := ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, ENNReal.coe_ne_top⟩
  refine ⟨(volume.real (ball (0 : 𝔼 d) (1 / 8)))⁻¹ * I.toReal, fun f hf hC x hx ↦ ?_⟩
  have hint : ∫⁻ x in ball (0 : 𝔼 d) 2, ‖f x‖ₑ ≤ I := by
    calc ∫⁻ x in ball (0 : 𝔼 d) 2, ‖f x‖ₑ
        ≤ ∫⁻ x in ball (0 : 𝔼 d) 2, (1 + ‖f x‖ₑ ^ p) := by
          refine lintegral_mono fun x ↦ ?_
          rcases le_total ‖f x‖ₑ 1 with h | h
          · exact h.trans le_self_add
          · exact (ENNReal.le_rpow_self_of_one_le h hp).trans le_add_self
      _ ≤ I := by
        rw [lintegral_add_left measurable_const, setLIntegral_one]
        exact add_le_add le_rfl hC
  have haes : AEStronglyMeasurable f (volume.restrict (ball (0 : 𝔼 d) 2)) :=
    hf.continuousOn.aestronglyMeasurable measurableSet_ball
  have h1 : closedBall x (1 / 8) ⊆ ball (0 : 𝔼 d) 2 :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
  refine (hf.norm_le_inv_measureReal_mul_integral_norm ⟨haes, hint.trans_lt hItop.lt_top⟩
    (by norm_num) h1).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 measureReal_nonneg)
  rw [integral_norm_eq_lintegral_eNorm haes]
  exact ENNReal.toReal_mono hItop hint

/-- Harmonic functions on the ball of radius `2` that are uniformly bounded on the ball of radius
`7/4` are uniformly Lipschitz on the closed ball of radius `3/2`. -/
private lemma exists_lipschitzOnWith_of_norm_le (M : ℝ) :
    ∃ L : ℝ≥0, ∀ f : (𝔼 d) → ℂ, InnerProductSpace.HarmonicOnNhd f (ball 0 2) →
      (∀ x : 𝔼 d, ‖x‖ < 7 / 4 → ‖f x‖ ≤ M) → LipschitzOnWith L f (closedBall 0 (3 / 2)) := by
  set L : ℝ := 2 ^ Module.finrank ℝ (𝔼 d) * Module.finrank ℝ (𝔼 d) * M / (1 / 8) with hL
  refine ⟨L.toNNReal, fun f hf hbound ↦ LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx hy
  have hsub : ∀ w : 𝔼 d, ‖w‖ ≤ 3 / 2 → closedBall w (1 / 8) ⊆ ball (0 : 𝔼 d) 2 := fun w hw ↦
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
  have hbd : ∀ w ∈ ball x (1 / 8) ∪ ball y (1 / 8), ‖f w‖ ≤ M := by
    intro w hw
    refine hbound w ?_
    have key : ∀ a : 𝔼 d, ‖a‖ ≤ 3 / 2 → w ∈ ball a (1 / 8) → ‖w‖ < 7 / 4 := fun a ha h ↦ by
      rw [mem_ball, dist_eq_norm] at h
      have := norm_le_norm_add_norm_sub' w a
      linarith
    exact hw.elim (key x hx) (key y hy)
  have := (hf.mono (hsub x hx)).norm_sub_le_of_norm_le (hf.mono (hsub y hy)) hbd (by norm_num)
  rw [dist_eq_norm (f x)]
  refine this.trans_eq ?_
  rw [hL]
  ring

/-- **Compactness for harmonic functions** (normal families): a sequence of harmonic functions on
the ball of radius `2` with bounded `L^p` norm has a subsequence that converges uniformly on the
ball of radius `3/2` to a harmonic function. -/
theorem exists_subseq_tendstoUniformlyOn {p : ℝ} (hp : 1 ≤ p) {f : ℕ → (𝔼 d) → ℂ}
    (hf : ∀ n, InnerProductSpace.HarmonicOnNhd (f n) (ball 0 2)) {C : ℝ≥0}
    (hC : ∀ n, ∫⁻ x in ball (0 : 𝔼 d) 2, ‖f n x‖ₑ ^ p ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : (𝔼 d) → ℂ), StrictMono φ ∧
      InnerProductSpace.HarmonicOnNhd g (ball 0 (3 / 2)) ∧
      TendstoUniformlyOn (fun n ↦ f (φ n)) g Filter.atTop (ball 0 (3 / 2)) := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_lintegral_rpow_le (d := d) hp C
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_norm_le (d := d) M
  have hbound : ∀ n, ∀ x : 𝔼 d, ‖x‖ < 7 / 4 → ‖f n x‖ ≤ M := fun n ↦ hM _ (hf n) (hC n)
  set K : Set (𝔼 d) := closedBall 0 (3 / 2)
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hlip : ∀ n, LipschitzWith L (K.domRestrict (f n)) := fun n ↦
    (hL _ (hf n) (hbound n)).to_restrict
  set F : ℕ → BoundedContinuousFunction K ℂ := fun n ↦
    BoundedContinuousFunction.mkOfCompact ⟨_, (hlip n).continuous⟩
  have hcpt : IsCompact (closure (range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) M)
      (isCompact_closedBall _ _) (range F) ?_ ?_
    · rintro _ x ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact hbound n x ((mem_closedBall_zero_iff.1 x.property).trans_lt (by norm_num))
    · have h1 : ∀ G : range F, LipschitzWith L ((G : BoundedContinuousFunction K ℂ)) := by
        rintro ⟨_, n, rfl⟩
        exact hlip n
      exact (LipschitzWith.uniformEquicontinuous _ _ h1).equicontinuous
  obtain ⟨G, -, φ, hφ, hG⟩ := hcpt.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  have hunif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hG
  classical
  set g : (𝔼 d) → ℂ := fun x ↦ if h : x ∈ K then G ⟨x, h⟩ else 0 with hg
  have hconv : TendstoUniformlyOn (fun n ↦ f (φ n)) g Filter.atTop (ball 0 (3 / 2)) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun e he ↦ ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 hunif e he] with n hn x hx
    have hxK : x ∈ K := ball_subset_closedBall hx
    simp only [hg, dite_eq_left hxK]
    exact hn ⟨x, hxK⟩
  refine ⟨φ, g, hφ, ?_, hconv⟩
  exact TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
    (Filter.Eventually.of_forall fun n ↦ (hf (φ n)).mono (ball_subset_ball (by norm_num)))
    hconv.tendstoLocallyUniformlyOn

/-- The change of variables of the blow-up at `z`: `v ↦ s⁻¹ T⁻¹ (v - z)`, where the isometry `T`
takes the unit vector `N` to `z`. It sends the sphere into the quadric of curvature `s`. -/
def blowUp (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) (s : ℝ) (v : Sph d) : 𝔼 d :=
  s⁻¹ • T.symm ((v : 𝔼 d) - z)

/-- The blow-up at `z` with scale `s` sends the unit sphere into the quadric of curvature `s`. -/
theorem blowUp_mem_quadric {T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)} {z : Sph d} {N : 𝔼 d} (hT : T N = z) {s : ℝ}
    (hs : 0 < s) (v : Sph d) : blowUp T z s v ∈ quadric N s := by
  set y := blowUp T z s v with hy
  have hv : (v : 𝔼 d) = T (N + s • y) := by
    rw [hy, blowUp, smul_inv_smul₀ hs.ne', map_add, T.apply_symm_apply, hT]
    abel
  have h1 : ‖N + s • y‖ = 1 := by
    rw [← T.norm_map, ← hv]
    exact mem_sphere_zero_iff_norm.1 v.property
  have h2 : ‖N‖ = 1 := by
    rw [← T.norm_map, hT]
    exact mem_sphere_zero_iff_norm.1 z.property
  have h3 := norm_add_sq_real N (s • y)
  rw [h1, h2, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs.le,
    real_inner_comm] at h3
  have h4 : s * (2 * inner ℝ y N + s * ‖y‖ ^ 2) = 0 := by linear_combination -h3
  exact (mul_eq_zero.1 h4).resolve_left hs.ne'

/-- The blow-up with scale `s` divides distances by `s`. -/
theorem dist_blowUp (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) {s : ℝ} (hs : 0 < s) (v w : Sph d) :
    dist (blowUp T z s v) (blowUp T z s w) = dist v w / s := by
  rw [blowUp, blowUp, dist_smul₀, T.symm.dist_map, dist_sub_right, Subtype.dist_eq,
    Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_eq_div]

/-- Weak convergence of measures, tested on bounded continuous functions. -/
def WeakLim (m : ℕ → Measure (𝔼 d)) (m' : Measure (𝔼 d)) : Prop :=
  ∀ g : BoundedContinuousFunction (𝔼 d) ℝ,
    Filter.Tendsto (fun n ↦ ∫ y, g y ∂(m n)) Filter.atTop (nhds (∫ y, g y ∂m'))

private theorem continuous_blowUp (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) (s : ℝ) :
    Continuous (blowUp T z s) := by
  unfold blowUp
  fun_prop

private theorem blowUp_self (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) (s : ℝ) :
    blowUp T z s z = 0 := by
  simp [blowUp]

private theorem norm_blowUp (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) {s : ℝ} (hs : 0 < s)
    (v : Sph d) : ‖blowUp T z s v‖ = dist v z / s := by
  simpa [blowUp_self] using dist_blowUp T z hs v z

private theorem preimage_blowUp_ball (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) {s : ℝ} (hs : 0 < s)
    (v : Sph d) (t : ℝ) : blowUp T z s ⁻¹' ball (blowUp T z s v) t = ball v (t * s) := by
  ext w
  rw [mem_preimage, mem_ball, mem_ball, dist_blowUp T z hs, div_lt_iff₀ hs]

/-- Measures carried by a ball, with masses in a compact subset of `(0, ∞)`, have a weakly
convergent subsequence. -/
theorem exists_subseq_weakLim {R : ℝ} {a b : ℝ≥0} (ha : 0 < a) {m : ℕ → Measure (𝔼 d)}
    (hm : ∀ n, a ≤ m n univ ∧ m n univ ≤ b) (hR : ∀ n, m n (closedBall 0 R)ᶜ = 0) :
    ∃ (φ : ℕ → ℕ) (m' : Measure (𝔼 d)), StrictMono φ ∧ a ≤ m' univ ∧ m' univ ≤ b ∧
      m' (closedBall 0 R)ᶜ = 0 ∧ WeakLim (fun n ↦ m (φ n)) m' := by
  set K : Set (𝔼 d) := closedBall 0 R
  have hKm : MeasurableSet K := measurableSet_closedBall
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : Nonempty K := by
    rcases K.eq_empty_or_nonempty with h | h
    · have h1 := hR 0
      rw [h, compl_empty] at h1
      have h2 := (hm 0).1
      rw [h1, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at h2
      exact absurd h2 ha.ne'
    · exact h.to_subtype
  have htop : ∀ n, m n univ ≠ ∞ := fun n ↦ ((hm n).2.trans_lt ENNReal.coe_lt_top).ne
  set c : ℕ → ℝ≥0 := fun n ↦ (m n univ).toNNReal
  have hcm : ∀ n, (c n : ℝ≥0∞) = m n univ := fun n ↦ ENNReal.coe_toNNReal (htop n)
  have hcI : ∀ n, c n ∈ Icc a b := by
    intro n
    have h := hm n
    rw [← hcm n] at h
    exact_mod_cast h
  have hc0 : ∀ n, (c n : ℝ≥0∞) ≠ 0 := fun n ↦
    ENNReal.coe_ne_zero.2 (ha.trans_le (hcI n).1).ne'
  set μ : ℕ → Measure K := fun n ↦ (m n).comap Subtype.val with hμ
  have hmap : ∀ n, (μ n).map Subtype.val = m n := fun n ↦ by
    rw [hμ, map_comap_subtypeVal hKm]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (hR n))
  have hμu : ∀ n, μ n univ = c n := fun n ↦ by
    rw [hcm n]
    conv_rhs => rw [← hmap n]
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ]
  have hP : ∀ n, IsProbabilityMeasure ((c n : ℝ≥0∞)⁻¹ • μ n) := fun n ↦ ⟨by
    rw [smul_apply, hμu n, smul_eq_mul, ENNReal.inv_mul_cancel (hc0 n) ENNReal.coe_ne_top]⟩
  set P : ℕ → ProbabilityMeasure K := fun n ↦ ⟨_, hP n⟩
  have : SeqCompactSpace (ProbabilityMeasure K) := inferInstance
  obtain ⟨Q, φ₁, hφ₁, hQ⟩ := SeqCompactSpace.tendsto_subseq P
  obtain ⟨c', hc', φ₂, hφ₂, hcl⟩ :=
    (isCompact_Icc (a := a) (b := b)).tendsto_subseq (fun n ↦ hcI (φ₁ n))
  set φ : ℕ → ℕ := φ₁ ∘ φ₂
  set m' : Measure (𝔼 d) := (c' : ℝ≥0∞) • (Q : Measure K).map Subtype.val with hm'
  have hmu : m' univ = c' := by
    rw [hm', smul_apply, Measure.map_apply measurable_subtypeVal MeasurableSet.univ,
      preimage_univ, measure_univ, smul_eq_mul, mul_one]
  refine ⟨φ, m', hφ₁.comp hφ₂, ?_, ?_, ?_, ?_⟩
  · rw [hmu]
    exact_mod_cast hc'.1
  · rw [hmu]
    exact_mod_cast hc'.2
  · rw [hm', smul_apply, Measure.map_apply measurable_subtypeVal hKm.compl]
    have : (Subtype.val : K → 𝔼 d) ⁻¹' Kᶜ = ∅ := by
      ext x
      simp
    rw [this, measure_empty, smul_zero]
  · intro g
    have key : ∀ (ν : Measure K) (e : ℝ≥0),
        ∫ y, g y ∂((e : ℝ≥0∞) • ν.map Subtype.val) = (e : ℝ) * ∫ x : K, g x ∂ν := by
      intro ν e
      rw [integral_smul_measure, integral_map measurable_subtypeVal.aemeasurable
        g.continuous.aestronglyMeasurable, ENNReal.coe_toReal, smul_eq_mul]
    have hrep : ∀ n, m n = (c n : ℝ≥0∞) • (P n : Measure K).map Subtype.val := fun n ↦ by
      change m n = (c n : ℝ≥0∞) • ((c n : ℝ≥0∞)⁻¹ • μ n).map Subtype.val
      rw [Measure.map_smul, smul_smul, ENNReal.mul_inv_cancel (hc0 n) ENNReal.coe_ne_top,
        one_smul, hmap n]
      exact measurable_subtypeVal.aemeasurable
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (hQ.comp hφ₂.tendsto_atTop)) (g.compContinuous ⟨Subtype.val, continuous_subtypeVal⟩)
    have h2 := (NNReal.tendsto_coe.2 hcl).mul h1
    rw [hm', key]
    refine h2.congr fun n ↦ ?_
    beta_reduce
    conv_rhs => rw [hrep (φ n), key]
    rfl

/-- The limit measure is carried by the limit quadric. -/
theorem WeakLim.compl_quadric {m : ℕ → Measure (𝔼 d)} {m' : Measure (𝔼 d)}
    [∀ n, IsFiniteMeasure (m n)] [IsFiniteMeasure m'] (h : WeakLim m m') {R : ℝ}
    (hR : ∀ n, m n (closedBall 0 R)ᶜ = 0) {N : 𝔼 d} {s : ℕ → ℝ} {κ : ℝ}
    (hs : Filter.Tendsto s Filter.atTop (nhds κ)) (hq : ∀ n, m n (quadric N (s n))ᶜ = 0) :
    m' (quadric N κ)ᶜ = 0 := by
  set f : (𝔼 d) → ℝ := fun y ↦ min 1 |2 * inner ℝ y N + κ * ‖y‖ ^ 2|
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ le_min zero_le_one (abs_nonneg _)
  set g : BoundedContinuousFunction (𝔼 d) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f (by fun_prop) 1
      (fun x ↦ by rw [Real.norm_of_nonneg (hf0 x)]; exact min_le_left _ _)
  have hle : ∀ n, ∫ y, g y ∂(m n) ≤ (m n).real univ * (R ^ 2 * |s n - κ|) := by
    intro n
    have hae : ∀ᵐ y ∂(m n), g y ≤ R ^ 2 * |s n - κ| := by
      have h1 : ∀ᵐ y ∂(m n), y ∈ closedBall 0 R := mem_ae_iff.2 (hR n)
      have h2 : ∀ᵐ y ∂(m n), y ∈ quadric N (s n) := mem_ae_iff.2 (hq n)
      filter_upwards [h1, h2] with y hy1 hy2
      change 2 * inner ℝ y N + s n * ‖y‖ ^ 2 = 0 at hy2
      rw [mem_closedBall_zero_iff] at hy1
      have : 2 * inner ℝ y N + κ * ‖y‖ ^ 2 = (κ - s n) * ‖y‖ ^ 2 := by
        linear_combination hy2
      refine (min_le_right _ _).trans ?_
      rw [this, abs_mul, abs_sub_comm, abs_of_nonneg (sq_nonneg ‖y‖), mul_comm]
      gcongr
    have := integral_mono_ae (g.integrable (m n)) (integrable_const _) hae
    rwa [integral_const, smul_eq_mul] at this
  have hmass : Filter.Tendsto (fun n ↦ (m n).real univ) Filter.atTop (nhds (m'.real univ)) := by
    simpa using h (BoundedContinuousFunction.const _ 1)
  have hsk : Filter.Tendsto (fun n ↦ R ^ 2 * |s n - κ|) Filter.atTop (nhds 0) := by
    simpa using ((hs.sub_const κ).abs).const_mul (R ^ 2)
  have h0 : ∫ y, g y ∂m' ≤ 0 := by
    have := le_of_tendsto_of_tendsto' (h g) (hmass.mul hsk) hle
    rwa [mul_zero] at this
  have h1 : ∫ y, g y ∂m' = 0 := le_antisymm h0 (integral_nonneg hf0)
  have h2 := (integral_eq_zero_iff_of_nonneg hf0 (g.integrable m')).1 h1
  refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 h2)
  intro h3
  change min 1 |2 * inner ℝ y N + κ * ‖y‖ ^ 2| = 0 at h3
  have h4 : 0 < |2 * inner ℝ y N + κ * ‖y‖ ^ 2| := abs_pos.2 hy
  exact (lt_min zero_lt_one h4).ne' h3

/-- The order of weak limits, tested on nonnegative bounded continuous functions. -/
private lemma WeakLim.lintegral_mono {m τ : ℕ → Measure (𝔼 d)} {m' τ' : Measure (𝔼 d)}
    [∀ n, IsFiniteMeasure (m n)] [IsFiniteMeasure m'] [IsFiniteMeasure τ'] (hm : WeakLim m m')
    (hτ : WeakLim τ τ') (h : ∀ n, τ n ≤ m n) (g : BoundedContinuousFunction (𝔼 d) ℝ≥0) :
    ∫⁻ x, g x ∂τ' ≤ ∫⁻ x, g x ∂m' := by
  have : ∀ n, IsFiniteMeasure (τ n) := fun n ↦ isFiniteMeasure_of_le (m n) (h n)
  set G : BoundedContinuousFunction (𝔼 d) ℝ :=
    g.comp NNReal.toReal NNReal.isometry_coe.lipschitzWith
  have hconv : ∀ ν : Measure (𝔼 d), [IsFiniteMeasure ν] →
      ∫⁻ x, g x ∂ν = ENNReal.ofReal (∫ x, G x ∂ν) := fun ν _ ↦
    lintegral_coe_eq_integral _ (G.integrable ν)
  rw [hconv τ', hconv m']
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto_of_tendsto' (hτ G) (hm G) fun n ↦ ?_)
  exact integral_mono_measure (h n) (Filter.Eventually.of_forall fun x ↦ (g x).coe_nonneg)
    (G.integrable _)

/-- Weak limits preserve the order. -/
theorem WeakLim.le {m τ : ℕ → Measure (𝔼 d)} {m' τ' : Measure (𝔼 d)}
    [∀ n, IsFiniteMeasure (m n)] [IsFiniteMeasure m'] [IsFiniteMeasure τ'] (hm : WeakLim m m')
    (hτ : WeakLim τ τ') (h : ∀ n, τ n ≤ m n) : τ' ≤ m' := by
  have hclosed : ∀ F : Set (𝔼 d), IsClosed F → τ' F ≤ m' F := fun F hF ↦
    ge_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF m') fun k ↦
      (HasOuterApproxClosed.measure_le_lintegral hF τ' k).trans
        (hm.lintegral_mono hτ h (hF.apprSeq k))
  refine Measure.le_iff.2 fun A hA ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨F, hFA, hF, hlt⟩ := hA.exists_isClosed_lt_add (measure_ne_top τ' A)
    (ENNReal.coe_ne_zero.2 hε.ne')
  refine hlt.le.trans ?_
  exact add_le_add ((hclosed F hF).trans (measure_mono hFA)) le_rfl

/-- The points of the limit quadric are limits of points of the rescaled spheres. -/
theorem exists_tendsto_blowUp {N : 𝔼 d} (hN : ‖N‖ = 1) {T : ℕ → (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)}
    {z : ℕ → Sph d} (hT : ∀ n, T n N = z n) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {κ : ℝ}
    (hκ : Filter.Tendsto s Filter.atTop (nhds κ)) {y : 𝔼 d} (hy : y ∈ quadric N κ) :
    ∃ v : ℕ → Sph d,
      Filter.Tendsto (fun n ↦ blowUp (T n) (z n) (s n) (v n)) Filter.atTop (nhds y) := by
  have hκ0 : 0 ≤ κ := ge_of_tendsto' hκ fun n ↦ (hs n).le
  change 2 * inner ℝ y N + κ * ‖y‖ ^ 2 = 0 at hy
  have hmem : ∀ (n : ℕ) (w : 𝔼 d), ‖w‖ = 1 → T n w ∈ sphere (0 : 𝔼 d) 1 := fun n w hw ↦ by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hw]
  have hbl : ∀ (n : ℕ) (w : 𝔼 d) (hw : ‖w‖ = 1),
      blowUp (T n) (z n) (s n) ⟨T n w, hmem n w hw⟩ = (s n)⁻¹ • (w - N) := fun n w hw ↦ by
    rw [blowUp, ← hT n, ← map_sub, LinearIsometryEquiv.symm_apply_apply]
  rcases hκ0.eq_or_lt with h0 | h0
  · subst h0
    have hyN : inner ℝ y N = (0 : ℝ) := by linarith
    set a : ℕ → ℝ := fun n ↦ s n ^ 2 * ‖y‖ ^ 2 / 4 with ha
    have ha0 : ∀ n, 0 < 1 + a n := fun n ↦ by
      have : 0 ≤ a n := by positivity
      linarith
    set w : ℕ → 𝔼 d := fun n ↦ (1 + a n)⁻¹ • ((1 - a n) • N + s n • y) with hw
    have hw1 : ∀ n, ‖w n‖ = 1 := fun n ↦ by
      have h1 : ‖(1 - a n) • N + s n • y‖ ^ 2 = (1 + a n) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm, hyN, hN, mul_pow, mul_pow,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ha]
        ring
      have h2 := (sq_eq_sq₀ (norm_nonneg _) (ha0 n).le).1 h1
      rw [hw]
      simp only
      rw [norm_smul, h2, Real.norm_of_nonneg (inv_nonneg.2 (ha0 n).le),
        inv_mul_cancel₀ (ha0 n).ne']
    refine ⟨fun n ↦ ⟨T n (w n), hmem n _ (hw1 n)⟩, ?_⟩
    have heq : ∀ n, blowUp (T n) (z n) (s n) ⟨T n (w n), hmem n _ (hw1 n)⟩
        = (1 + a n)⁻¹ • (y - (s n * ‖y‖ ^ 2 / 2) • N) := fun n ↦ by
      have hA := (ha0 n).ne'
      have hS := (hs n).ne'
      have h1 : w n - N = (1 + a n)⁻¹ • (s n • y - (2 * a n) • N) := by
        have : N = (1 + a n)⁻¹ • ((1 + a n) • N) := (inv_smul_smul₀ hA N).symm
        conv_lhs => arg 2; rw [this]
        rw [hw]
        simp only
        rw [← smul_sub]
        congr 1
        module
      have h2 : s n • y - (2 * a n) • N = s n • (y - (s n * ‖y‖ ^ 2 / 2) • N) := by
        rw [smul_sub, smul_smul]
        congr 2
        rw [ha]
        ring
      rw [hbl n _ (hw1 n), h1, h2, smul_comm (1 + a n)⁻¹, inv_smul_smul₀ hS]
    simp only [heq]
    have hat : Filter.Tendsto a Filter.atTop (nhds 0) := by
      simpa [ha] using ((hκ.pow 2).mul_const (‖y‖ ^ 2)).div_const 4
    have h1 : Filter.Tendsto (fun n ↦ (1 + a n)⁻¹) Filter.atTop (nhds 1) := by
      simpa using (hat.const_add 1).inv₀ (by norm_num)
    have h2 : Filter.Tendsto (fun n ↦ y - (s n * ‖y‖ ^ 2 / 2) • N) Filter.atTop (nhds y) := by
      simpa using (((hκ.mul_const (‖y‖ ^ 2)).div_const 2).smul_const N).const_sub y
    simpa using h1.smul h2
  · have hw1 : ‖N + κ • y‖ = 1 := by
      have h1 : ‖N + κ • y‖ ^ 2 = 1 ^ 2 := by
        rw [norm_add_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, hN, mul_pow,
          Real.norm_eq_abs, sq_abs]
        linear_combination κ * hy
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h1
    refine ⟨fun n ↦ ⟨T n (N + κ • y), hmem n _ hw1⟩, ?_⟩
    have heq : ∀ n, blowUp (T n) (z n) (s n) ⟨T n (N + κ • y), hmem n _ hw1⟩
        = ((s n)⁻¹ * κ) • y := fun n ↦ by
      rw [hbl n _ hw1, add_sub_cancel_left, smul_smul]
    simp only [heq]
    have h1 := ((hκ.inv₀ h0.ne').mul_const κ).smul_const y
    rwa [inv_mul_cancel₀ h0.ne', one_smul] at h1

/-- The restriction of `μ` to `F`, divided by `μ(B(z, s))` and rescaled. -/
def rescaled (μ : Measure (Sph d)) (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) (s : ℝ)
    (F : Set (Sph d)) : Measure (𝔼 d) :=
  (μ (ball z s))⁻¹ • (μ.restrict F).map (blowUp T z s)

private lemma rescaled_apply (μ : Measure (Sph d)) (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d)
    (s : ℝ) (F : Set (Sph d)) {A : Set (𝔼 d)} (hA : MeasurableSet A) :
    rescaled μ T z s F A = (μ (ball z s))⁻¹ * μ (blowUp T z s ⁻¹' A ∩ F) := by
  have hΦ := (continuous_blowUp T z s).measurable
  rw [rescaled, smul_apply, Measure.map_apply hΦ hA, Measure.restrict_apply (hΦ hA), smul_eq_mul]

private lemma rescaled_univ (μ : Measure (Sph d)) (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) (s : ℝ)
    (F : Set (Sph d)) : rescaled μ T z s F univ = (μ (ball z s))⁻¹ * μ F := by
  rw [rescaled_apply μ T z s F MeasurableSet.univ, preimage_univ, univ_inter]

private lemma rescaled_mono (μ : Measure (Sph d)) (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) (s : ℝ)
    {F G : Set (Sph d)} (h : F ⊆ G) : rescaled μ T z s F ≤ rescaled μ T z s G := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [rescaled_apply _ _ _ _ _ hA, rescaled_apply _ _ _ _ _ hA]
  exact mul_le_mul_right (measure_mono (inter_subset_inter_right _ h)) _

private lemma rescaled_compl_eq_zero (μ : Measure (Sph d)) (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d)
    (s : ℝ) {F : Set (Sph d)} {A : Set (𝔼 d)} (hA : MeasurableSet A)
    (h : ∀ v ∈ F, blowUp T z s v ∈ A) : rescaled μ T z s F Aᶜ = 0 := by
  have : blowUp T z s ⁻¹' Aᶜ ∩ F = ∅ := eq_empty_of_forall_notMem fun v hv ↦ hv.1 (h v hv.2)
  rw [rescaled_apply _ _ _ _ _ hA.compl, this, measure_empty, mul_zero]

private lemma rescaled_compl_closedBall (μ : Measure (Sph d)) (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d))
    (z : Sph d) {s : ℝ} (hs : 0 < s) {F : Set (Sph d)} {R : ℝ} (h : F ⊆ closedBall z (R * s)) :
    rescaled μ T z s F (closedBall 0 R)ᶜ = 0 :=
  rescaled_compl_eq_zero μ T z s measurableSet_closedBall fun v hv ↦ by
    rw [mem_closedBall_zero_iff, norm_blowUp _ _ hs, div_le_iff₀ hs]
    exact mem_closedBall.1 (h hv)

private lemma lintegral_rescaled_le (μ : Measure (Sph d)) (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d)
    (s : ℝ) (F : Set (Sph d)) (g : (𝔼 d) → ℝ≥0∞) :
    ∫⁻ y, g y ∂(rescaled μ T z s F)
      ≤ (μ (ball z s))⁻¹ * ∫⁻ v in F, g (blowUp T z s v) ∂μ := by
  rw [rescaled, lintegral_smul_measure, smul_eq_mul]
  exact mul_le_mul_right (lintegral_map_le _ (continuous_blowUp T z s).measurable.aemeasurable) _

/-- The total mass of the rescaled restriction of a doubling measure to the ball of radius `4s`
is between `1` and `D³`. -/
private lemma rescaled_closedBall_univ_mem {D : ℝ≥0} {μ : Measure (Sph d)} [IsFiniteMeasure μ]
    (h0 : μ ≠ 0) (hμ : MDoubling D μ) (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) {s : ℝ}
    (hs : 0 < s) :
    ((1 : ℝ≥0) : ℝ≥0∞) ≤ rescaled μ T z s (closedBall z (4 * s)) univ ∧
      rescaled μ T z s (closedBall z (4 * s)) univ ≤ ((D ^ 3 : ℝ≥0) : ℝ≥0∞) := by
  have hb0 : μ (ball z s) ≠ 0 := (hμ.measure_ball_pos h0 z hs).ne'
  have hbt : μ (ball z s) ≠ ∞ := measure_ne_top _ _
  rw [rescaled_univ, ENNReal.coe_one, ENNReal.coe_pow]
  constructor
  · rw [← ENNReal.inv_mul_cancel hb0 hbt]
    exact mul_le_mul_right
      (measure_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))) _
  · have h1 : μ (closedBall z (4 * s)) ≤ (D : ℝ≥0∞) ^ 3 * μ (ball z s) :=
      (measure_mono (closedBall_subset_ball (by linarith))).trans
        (hμ.measure_ball_le z (s := 8 * s) 3 (by norm_num))
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [mul_left_comm, ENNReal.inv_mul_cancel hb0 hbt, mul_one]

/-- The total mass of the rescaled restriction to a set of density at least `ρ` in the ball of
radius `s` is between `ρ` and `1`. -/
private lemma rescaled_inter_univ_mem {D : ℝ≥0} {μ : Measure (Sph d)} [IsFiniteMeasure μ]
    (h0 : μ ≠ 0) (hμ : MDoubling D μ) (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) {s : ℝ}
    (hs : 0 < s) {ρ : ℝ≥0} {E : Set (Sph d)} (hdense : ρ * μ (ball z s) ≤ μ (E ∩ ball z s)) :
    (ρ : ℝ≥0∞) ≤ rescaled μ T z s (E ∩ ball z s) univ ∧
      rescaled μ T z s (E ∩ ball z s) univ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
  have hb0 : μ (ball z s) ≠ 0 := (hμ.measure_ball_pos h0 z hs).ne'
  have hbt : μ (ball z s) ≠ ∞ := measure_ne_top _ _
  rw [rescaled_univ, ENNReal.coe_one]
  constructor
  · have := mul_le_mul_right hdense (μ (ball z s))⁻¹
    rwa [mul_left_comm, ENNReal.inv_mul_cancel hb0 hbt, mul_one] at this
  · rw [← ENNReal.inv_mul_cancel hb0 hbt]
    exact mul_le_mul_right (measure_mono inter_subset_right) _

/-- The doubling inequality of the rescaled measure at a point `y` close to the image of `v`. -/
private lemma rescaled_ball_le {D : ℝ≥0} {μ : Measure (Sph d)} (hμ : MDoubling D μ)
    (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) {s : ℝ} (hs : 0 < s) {y : 𝔼 d} (hy1 : ‖y‖ ≤ 5 / 4)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) {v : Sph d} (hv : dist (blowUp T z s v) y < t / 4) :
    rescaled μ T z s (closedBall z (4 * s)) (ball y (5 * t / 2))
      ≤ (D : ℝ≥0∞) ^ 3 * rescaled μ T z s (closedBall z (4 * s)) (closedBall y (3 * t / 4)) := by
  set Φ := blowUp T z s with hΦ
  have hsub : ball v (t / 2 * s) ⊆ closedBall z (4 * s) := by
    intro w hw
    have h1 : dist v z = ‖Φ v‖ * s := by
      rw [hΦ, norm_blowUp _ _ hs, div_mul_cancel₀ _ hs.ne']
    have h2 : ‖Φ v‖ ≤ 3 / 2 := by
      have := norm_le_norm_add_norm_sub' (Φ v) y
      rw [← dist_eq_norm] at this
      linarith
    rw [mem_ball] at hw
    rw [mem_closedBall]
    have h3 := dist_triangle w v z
    have h4 := mul_le_mul_of_nonneg_right h2 hs.le
    have h5 : t / 2 * s ≤ 1 / 4 * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
    linarith
  have key : rescaled μ T z s (closedBall z (4 * s)) (ball (Φ v) (3 * t))
      ≤ (D : ℝ≥0∞) ^ 3 * rescaled μ T z s (closedBall z (4 * s)) (ball (Φ v) (t / 2)) := by
    rw [rescaled_apply _ _ _ _ _ measurableSet_ball, rescaled_apply _ _ _ _ _ measurableSet_ball,
      hΦ, preimage_blowUp_ball _ _ hs, preimage_blowUp_ball _ _ hs, inter_eq_left.2 hsub,
      mul_left_comm]
    refine mul_le_mul_right ?_ _
    refine (measure_mono inter_subset_left).trans (hμ.measure_ball_le v 3 ?_)
    have := mul_pos ht hs
    linarith
  have s1 : ball y (5 * t / 2) ⊆ ball (Φ v) (3 * t) := by
    refine ball_subset_ball' ?_
    rw [dist_comm]
    linarith
  have s2 : ball (Φ v) (t / 2) ⊆ closedBall y (3 * t / 4) := by
    refine ball_subset_closedBall.trans (closedBall_subset_closedBall' ?_)
    linarith
  exact (measure_mono s1).trans (key.trans (mul_le_mul_right (measure_mono s2) _))

/-- The limit of the rescaled measures is doubling. -/
theorem WeakLim.measure_ball_le {D : ℝ≥0} {N : 𝔼 d} (hN : ‖N‖ = 1) {μ : ℕ → Measure (Sph d)}
    [∀ n, IsFiniteMeasure (μ n)] (h0 : ∀ n, μ n ≠ 0) (hμ : ∀ n, MDoubling D (μ n))
    {T : ℕ → (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)} {z : ℕ → Sph d} (hT : ∀ n, T n N = z n) {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) {κ : ℝ} (hκ : Filter.Tendsto s Filter.atTop (nhds κ))
    {m' : Measure (𝔼 d)} [IsFiniteMeasure m']
    (h : WeakLim (fun n ↦ rescaled (μ n) (T n) (z n) (s n) (closedBall (z n) (4 * s n))) m')
    {y : 𝔼 d} (hy : y ∈ quadric N κ) (hy1 : ‖y‖ ≤ 5 / 4) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) :
    m' (ball y (2 * t)) ≤ D ^ 3 * m' (closedBall y t) := by
  obtain ⟨v, hv⟩ := exists_tendsto_blowUp hN hT hs hκ hy
  set m : ℕ → Measure (𝔼 d) := fun n ↦
    rescaled (μ n) (T n) (z n) (s n) (closedBall (z n) (4 * s n))
  have : ∀ n, IsFiniteMeasure (m n) := fun n ↦
    ⟨(rescaled_closedBall_univ_mem (h0 n) (hμ n) (T n) (z n) (hs n)).2.trans_lt
      ENNReal.coe_lt_top⟩
  -- continuous cutoffs between the indicators of balls
  obtain ⟨g₁, g₁out, g₁in, g₁I⟩ := exists_bounded_zero_one_of_closed
    (isOpen_ball (x := y) (ε := 5 * t / 2)).isClosed_compl
    (isClosed_closedBall (x := y) (ε := 2 * t))
    (disjoint_compl_left_iff_subset.2 (closedBall_subset_ball (by linarith)))
  obtain ⟨g₂, g₂out, g₂in, g₂I⟩ := exists_bounded_zero_one_of_closed
    (isOpen_ball (x := y) (ε := t)).isClosed_compl
    (isClosed_closedBall (x := y) (ε := 3 * t / 4))
    (disjoint_compl_left_iff_subset.2 (closedBall_subset_ball (by linarith)))
  have lower : ∀ (ν : Measure (𝔼 d)) [IsFiniteMeasure ν] (g : BoundedContinuousFunction (𝔼 d) ℝ),
      (∀ x, g x ∈ Icc (0 : ℝ) 1) → ∀ A : Set (𝔼 d), EqOn g 1 A →
        ν A ≤ ENNReal.ofReal (∫ x, g x ∂ν) := by
    intro ν _ g hg A hA
    have h1 := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x ↦ (hg x).1)
      (g.integrable ν) 1
    rw [one_mul] at h1
    calc ν A ≤ ν {x | 1 ≤ g x} := measure_mono fun x hx ↦ (hA hx).ge
      _ = ENNReal.ofReal (ν.real {x | 1 ≤ g x}) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h1
  have upper : ∀ (ν : Measure (𝔼 d)) (g : BoundedContinuousFunction (𝔼 d) ℝ),
      (∀ x, g x ∈ Icc (0 : ℝ) 1) → ∀ U : Set (𝔼 d), EqOn g 0 Uᶜ →
        ENNReal.ofReal (∫ x, g x ∂ν) ≤ ν U :=
    fun ν g hg U hU ↦ integral_le_measure (fun x _ ↦ (hg x).2) fun x hx ↦ (hU hx).le
  have hev : ∀ᶠ n in Filter.atTop,
      ∫ x, g₁ x ∂(m n) ≤ (D : ℝ) ^ 3 * ∫ x, g₂ x ∂(m n) := by
    filter_upwards [Metric.tendsto_nhds.1 hv (t / 4) (by linarith)] with n hn
    have h := (upper (m n) g₁ g₁I _ g₁out).trans
      ((rescaled_ball_le (hμ n) (T n) (z n) (hs n) hy1 ht ht1 hn).trans
        (mul_le_mul_right (lower (m n) g₂ g₂I _ g₂in) _))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow D.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (integral_nonneg fun x ↦ (g₂I x).1))).1 h
  have hlim := le_of_tendsto_of_tendsto (h g₁) ((h g₂).const_mul ((D : ℝ) ^ 3)) hev
  refine (lower m' g₁ g₁I _ (g₁in.mono ball_subset_closedBall)).trans
    ((ENNReal.ofReal_le_ofReal hlim).trans ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow D.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_right (upper m' g₂ g₂I _ fun x hx ↦ g₂out fun h ↦
    hx (ball_subset_closedBall h)) _

/-- Integrals of uniformly convergent functions against weakly convergent measures. -/
theorem WeakLim.lintegral_eq_zero {τ : ℕ → Measure (𝔼 d)} {τ' : Measure (𝔼 d)}
    [∀ n, IsFiniteMeasure (τ n)] [IsFiniteMeasure τ'] (h : WeakLim τ τ')
    (hτ : ∀ n, τ n (closedBall 0 1)ᶜ = 0) (hτ' : τ' (closedBall 0 1)ᶜ = 0) {g : ℕ → (𝔼 d) → ℝ}
    {g' : (𝔼 d) → ℝ} (hg' : ContinuousOn g' (closedBall 0 1))
    (hg : TendstoUniformlyOn g g' Filter.atTop (closedBall 0 1))
    (hlim : Filter.liminf (fun n ↦ ∫⁻ y, ENNReal.ofReal (g n y) ∂(τ n)) Filter.atTop = 0) :
    ∫⁻ y, ENNReal.ofReal (g' y) ∂τ' = 0 := by
  set K : Set (𝔼 d) := closedBall 0 1
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨G, -, hG⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (BoundedContinuousFunction.mkOfCompact ⟨K.domRestrict g', hg'.domRestrict⟩) isClosed_closedBall
  have hGK : ∀ x ∈ K, G x = g' x := fun x hx ↦ DFunLike.congr_fun hG ⟨x, hx⟩
  set H : BoundedContinuousFunction (𝔼 d) ℝ := G ⊔ 0
  have hH0 : ∀ x, 0 ≤ H x := fun x ↦ le_max_right (G x) 0
  have hHof : ∀ x ∈ K, ENNReal.ofReal (H x) = ENNReal.ofReal (g' x) := fun x hx ↦ by
    change ENNReal.ofReal (max (G x) 0) = _
    rw [hGK x hx, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  have hconv : ∀ ν : Measure (𝔼 d), [IsFiniteMeasure ν] →
      ∫⁻ x, ENNReal.ofReal (H x) ∂ν = ENNReal.ofReal (∫ x, H x ∂ν) := fun ν _ ↦
    (ofReal_integral_eq_lintegral_ofReal (H.integrable ν) (Filter.Eventually.of_forall hH0)).symm
  have hae : ∀ ν : Measure (𝔼 d), ν Kᶜ = 0 → ∀ᵐ x ∂ν, x ∈ K := fun ν hν ↦ mem_ae_iff.2 hν
  have h1 : ∫⁻ y, ENNReal.ofReal (g' y) ∂τ' = ENNReal.ofReal (∫ x, H x ∂τ') := by
    rw [← hconv τ']
    refine lintegral_congr_ae ?_
    filter_upwards [hae τ' hτ'] with x hx using (hHof x hx).symm
  rw [h1, ENNReal.ofReal_eq_zero]
  by_contra! hL
  set L := ∫ x, H x ∂τ' with hLdef
  set M : ℝ := τ'.real univ + 1 with hM
  have hM0 : 0 < M := by positivity
  set η : ℝ := L / (4 * M) with hη
  have hη0 : 0 < η := by positivity
  have hmass : Filter.Tendsto (fun n ↦ (τ n).real univ) Filter.atTop (nhds (τ'.real univ)) := by
    simpa using h (BoundedContinuousFunction.const _ 1)
  have e1 : ∀ᶠ n in Filter.atTop, L / 2 < ∫ x, H x ∂(τ n) :=
    (h H).eventually_const_lt (by rw [← hLdef]; linarith)
  have e2 : ∀ᶠ n in Filter.atTop, (τ n).real univ < M :=
    hmass.eventually_lt_const (by rw [hM]; linarith)
  have e3 := Metric.tendstoUniformlyOn_iff.1 hg η hη0
  have f4 : ∃ᶠ n in Filter.atTop,
      ∫⁻ y, ENNReal.ofReal (g n y) ∂(τ n) < ENNReal.ofReal (L / 4) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
      (by rw [hlim]; exact ENNReal.ofReal_pos.2 (by linarith))
  obtain ⟨n, hn4, hn1, hn2, hn3⟩ := (f4.and_eventually (e1.and (e2.and e3))).exists
  have h2 : ∫⁻ x, ENNReal.ofReal (H x) ∂(τ n)
      ≤ (∫⁻ x, ENNReal.ofReal (g n x) ∂(τ n)) + ENNReal.ofReal η * τ n univ := by
    rw [← lintegral_const, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono_ae ?_
    filter_upwards [hae (τ n) (hτ n)] with x hx
    rw [hHof x hx]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    have := hn3 x hx
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  have h3 : ENNReal.ofReal η * τ n univ ≤ ENNReal.ofReal (L / 4) := by
    rw [← ofReal_measureReal (μ := τ n) (s := univ), ← ENNReal.ofReal_mul hη0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : η * M = L / 4 := by
      rw [hη]
      field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left hn2.le hη0.le
  have h4 := h2.trans_lt (ENNReal.add_lt_add_of_lt_of_le
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3) hn4 h3)
  rw [hconv (τ n), ← ENNReal.ofReal_add (by linarith) (by linarith),
    ENNReal.ofReal_lt_ofReal_iff (by linarith)] at h4
  linarith

/-- **Weak limits of the rescaled measures**: the limit `m` of the measures and the limit `τ ≤ m` of
their restrictions to the sets `E_n`. -/
theorem exists_limit_measures (D : ℝ≥0) {r : ℝ} {ρ : ℝ≥0} (hρ : 0 < ρ) {N : 𝔼 d}
    (hN : ‖N‖ = 1) {μ : ℕ → Measure (Sph d)} [∀ n, IsFiniteMeasure (μ n)] (h0 : ∀ n, μ n ≠ 0)
    (hμ : ∀ n, MDoubling D (μ n)) {T : ℕ → (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)} {z : ℕ → Sph d}
    (hT : ∀ n, T n N = z n) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hsr : ∀ n, s n ≤ r)
    {E : ℕ → Set (Sph d)}
    (hdense : ∀ n, ρ * μ n (ball (z n) (s n)) ≤ μ n (E n ∩ ball (z n) (s n))) :
    ∃ (φ : ℕ → ℕ) (κ : ℝ) (m τ : Measure (𝔼 d)) (A : ℝ≥0), StrictMono φ ∧ 0 ≤ κ ∧
      IsFiniteMeasure m ∧ m (quadric N κ)ᶜ = 0 ∧
      (∀ y ∈ quadric N κ, ‖y‖ ≤ 5 / 4 → ∀ t, 0 < t → t ≤ 1 / 2 →
        m (ball y (2 * t)) ≤ A * m (closedBall y t)) ∧
      τ ≤ m ∧ τ (closedBall 0 1)ᶜ = 0 ∧ τ ≠ 0 ∧
      ∀ (g : ℕ → (𝔼 d) → ℝ) (g' : (𝔼 d) → ℝ), ContinuousOn g' (closedBall 0 1) →
        TendstoUniformlyOn g g' Filter.atTop (closedBall 0 1) →
        Filter.liminf (fun n ↦ (μ (φ n) (ball (z (φ n)) (s (φ n))))⁻¹ *
          ∫⁻ v in E (φ n) ∩ ball (z (φ n)) (s (φ n)),
            ENNReal.ofReal (g n (blowUp (T (φ n)) (z (φ n)) (s (φ n)) v)) ∂(μ (φ n)))
              Filter.atTop = 0 →
          ∫⁻ y, ENNReal.ofReal (g' y) ∂τ = 0 := by
  set m : ℕ → Measure (𝔼 d) := fun n ↦
    rescaled (μ n) (T n) (z n) (s n) (closedBall (z n) (4 * s n))
  set τ : ℕ → Measure (𝔼 d) := fun n ↦
    rescaled (μ n) (T n) (z n) (s n) (E n ∩ ball (z n) (s n))
  have hmI := fun n ↦ rescaled_closedBall_univ_mem (h0 n) (hμ n) (T n) (z n) (hs n)
  have hτI := fun n ↦ rescaled_inter_univ_mem (h0 n) (hμ n) (T n) (z n) (hs n) (hdense n)
  have hτm : ∀ n, τ n ≤ m n := fun n ↦ rescaled_mono _ _ _ _ <| inter_subset_right.trans <|
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hs n]))
  have hmfin : ∀ n, IsFiniteMeasure (m n) := fun n ↦
    ⟨(hmI n).2.trans_lt ENNReal.coe_lt_top⟩
  have hτfin : ∀ n, IsFiniteMeasure (τ n) := fun n ↦
    ⟨(hτI n).2.trans_lt ENNReal.coe_lt_top⟩
  have hm4 : ∀ n, m n (closedBall 0 4)ᶜ = 0 := fun n ↦
    rescaled_compl_closedBall _ _ _ (hs n) Subset.rfl
  have hτ1 : ∀ n, τ n (closedBall 0 1)ᶜ = 0 := fun n ↦
    rescaled_compl_closedBall _ _ _ (hs n) <| by
      rw [one_mul]
      exact inter_subset_right.trans ball_subset_closedBall
  have hmq : ∀ n, m n (quadric N (s n))ᶜ = 0 := fun n ↦
    rescaled_compl_eq_zero _ _ _ _ (isClosed_eq (by fun_prop) continuous_const).measurableSet
      fun v _ ↦ blowUp_mem_quadric (hT n) (hs n) v
  -- three subsequences: for the measures, for their restrictions and for the radii
  obtain ⟨φ₁, m', hφ₁, -, hm'b, -, hm'lim⟩ := exists_subseq_weakLim zero_lt_one hmI hm4
  obtain ⟨φ₂, τ', hφ₂, hτ'a, hτ'b, hτ'1, hτ'lim⟩ :=
    exists_subseq_weakLim hρ (m := fun n ↦ τ (φ₁ n)) (fun n ↦ hτI (φ₁ n)) (fun n ↦ hτ1 (φ₁ n))
  obtain ⟨κ, hκ, φ₃, hφ₃, hκlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r)).tendsto_subseq
    (x := fun n ↦ s (φ₁ (φ₂ n))) fun n ↦ ⟨(hs _).le, hsr _⟩
  set φ : ℕ → ℕ := fun n ↦ φ₁ (φ₂ (φ₃ n))
  have hφm : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  have hmlim : WeakLim (fun n ↦ m (φ n)) m' := fun g ↦
    (hm'lim g).comp (hφ₂.comp hφ₃).tendsto_atTop
  have hτlim : WeakLim (fun n ↦ τ (φ n)) τ' := fun g ↦ (hτ'lim g).comp hφ₃.tendsto_atTop
  have : IsFiniteMeasure m' := ⟨hm'b.trans_lt ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure τ' := ⟨hτ'b.trans_lt ENNReal.coe_lt_top⟩
  have : ∀ n, IsFiniteMeasure (m (φ n)) := fun n ↦ hmfin _
  have : ∀ n, IsFiniteMeasure (τ (φ n)) := fun n ↦ hτfin _
  refine ⟨φ, κ, m', τ', D ^ 3, hφm, hκ.1, inferInstance, ?_, ?_, ?_, hτ'1, ?_, ?_⟩
  · exact hmlim.compl_quadric (fun n ↦ hm4 (φ n)) hκlim fun n ↦ hmq (φ n)
  · intro y hy hy1 t ht ht1
    rw [ENNReal.coe_pow]
    exact WeakLim.measure_ball_le hN (μ := fun n ↦ μ (φ n)) (T := fun n ↦ T (φ n))
      (z := fun n ↦ z (φ n)) (fun n ↦ h0 _) (fun n ↦ hμ _) (fun n ↦ hT _) (fun n ↦ hs _) hκlim
      hmlim hy hy1 ht ht1
  · exact hmlim.le hτlim fun n ↦ hτm _
  · intro h
    rw [h] at hτ'a
    exact hρ.ne' (ENNReal.coe_eq_zero.1 (nonpos_iff_eq_zero.1 hτ'a))
  · intro g g' hg' hg hlim
    refine hτlim.lintegral_eq_zero (fun n ↦ hτ1 _) hτ'1 hg' hg (le_antisymm ?_ zero_le)
    exact (Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n ↦
      lintegral_rescaled_le _ _ _ _ _ _)).trans_eq hlim

/-- The change of variables `y ↦ z + s T y`, from the ball of radius `2` to the ball of centre `z`
and radius `2s`. -/
private lemma exists_setLIntegral_ball_rescale (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : 𝔼 d) {s : ℝ}
    (hs : 0 < s) : ∃ k : ℝ≥0∞, ∀ F : (𝔼 d) → ℝ≥0∞,
      ∫⁻ y in ball (0 : 𝔼 d) 2, F (z + s • T y) = k * ∫⁻ x in ball z (2 * s), F x := by
  set e : (𝔼 d) ≃ᵐ (𝔼 d) := ((T.toHomeomorph.trans (Homeomorph.smulOfNeZero s hs.ne')).trans
    (Homeomorph.addLeft z)).toMeasurableEquiv
  have heap : ∀ y, e y = z + s • T y := fun y ↦ rfl
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0∞, volume.map e = k • volume := by
    refine ⟨ENNReal.ofReal |(s ^ Module.finrank ℝ (𝔼 d))⁻¹|, ?_⟩
    have h1 : (e : (𝔼 d) → 𝔼 d) = (fun x ↦ z + x) ∘ (fun x ↦ s • x) ∘ T := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) T.continuous.measurable, T.measurePreserving.map_eq,
      Measure.map_addHaar_smul volume hs.ne', Measure.map_smul _ (by fun_prop),
      map_add_left_eq_self]
  have hpre : e ⁻¹' ball z (2 * s) = ball 0 2 := by
    ext y
    rw [mem_preimage, heap, mem_ball, dist_self_add_left, norm_smul,
      LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hs.le, mul_comm 2, mem_ball_zero_iff,
      mul_lt_mul_iff_right₀ hs]
  refine ⟨k, fun F ↦ ?_⟩
  simp only [← heap]
  rw [← hpre, ← lintegral_map_equiv F e, ← e.restrict_map, hk, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul]

/-- Rescaling a harmonic function on the ball of radius `2s` gives one on the ball of radius `2`. -/
private lemma harmonicOnNhd_rescale (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) {z : 𝔼 d} {s : ℝ} (hs : 0 < s)
    {h : (𝔼 d) → ℂ} (hh : InnerProductSpace.HarmonicOnNhd h (ball z (2 * s))) (c : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun y ↦ c * h (z + s • T y)) (ball 0 2) := by
  have h1 := (TauCeti.harmonicOnNhd_comp_const_add_smul_iff z hs.ne').2 hh
  have h2 := (TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff T).2 h1
  refine (h2.mono fun y hy ↦ ?_).comp_CLM (ContinuousLinearMap.mul ℝ ℂ c)
  rw [mem_ball_zero_iff] at hy
  rw [mem_preimage, mem_preimage, mem_ball, dist_self_add_left, norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hs.le, mul_comm 2]
  exact mul_lt_mul_of_pos_left hy hs

/-- The `L^p` norm of the rescaled function normalized by its value at the centre is bounded if
`|h(z)|^p` is comparable to the mean of `|h|^p`. -/
private lemma lintegral_rescale_le (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) {z : 𝔼 d} {s : ℝ} (hs : 0 < s)
    {p : ℝ} (hp : 0 < p) {ε : ℝ≥0} (hε : 0 < ε) {h : (𝔼 d) → ℂ} (hz : h z ≠ 0)
    (hmean : ε * ⨍⁻ x in ball z (2 * s), ‖h x‖ₑ ^ p ≤ ‖h z‖ₑ ^ p) :
    ∫⁻ y in ball (0 : 𝔼 d) 2, ‖(h z)⁻¹ * h (z + s • T y)‖ₑ ^ p
      ≤ ((volume (ball (0 : 𝔼 d) 2)).toNNReal / ε : ℝ≥0) := by
  obtain ⟨k, hk⟩ := exists_setLIntegral_ball_rescale T z hs
  set H := ‖h z‖ₑ ^ p
  have hH0 : H ≠ 0 := (ENNReal.rpow_pos (eNorm_pos.2 hz) eNorm_ne_top).ne'
  have hHt : H ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top
  have hvol : volume (ball (0 : 𝔼 d) 2) = k * volume (ball z (2 * s)) := by
    simpa using hk fun _ ↦ 1
  have hV0 : volume (ball z (2 * s)) ≠ 0 := (measure_ball_pos _ _ (mul_pos two_pos hs)).ne'
  have hVt : volume (ball z (2 * s)) ≠ ∞ := measure_ball_lt_top.ne
  have hI : ∫⁻ x in ball z (2 * s), ‖h x‖ₑ ^ p ≤ H * volume (ball z (2 * s)) / ε := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hε.ne'))
      (Or.inl ENNReal.coe_ne_top), mul_comm,
      ← ENNReal.div_le_iff_le_mul (Or.inl hV0) (Or.inl hVt), mul_div_assoc, ← setLAverage_eq]
    exact hmean
  calc ∫⁻ y in ball (0 : 𝔼 d) 2, ‖(h z)⁻¹ * h (z + s • T y)‖ₑ ^ p
      = H⁻¹ * ∫⁻ y in ball (0 : 𝔼 d) 2, ‖h (z + s • T y)‖ₑ ^ p := by
        rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hH0)]
        refine lintegral_congr fun y ↦ ?_
        rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le, eNorm_inv hz, ENNReal.inv_rpow]
    _ ≤ H⁻¹ * (k * (H * volume (ball z (2 * s)) / ε)) := by
        rw [hk fun x ↦ ‖h x‖ₑ ^ p]
        exact mul_le_mul_right (mul_le_mul_right hI _) _
    _ = _ := by
        rw [ENNReal.coe_div hε.ne', ENNReal.coe_toNNReal measure_ball_lt_top.ne, hvol]
        simp only [div_eq_mul_inv]
        calc _ = (H⁻¹ * H) * (k * volume (ball z (2 * s)) * (ε : ℝ≥0∞)⁻¹) := by ring
          _ = _ := by rw [ENNReal.inv_mul_cancel hH0 hHt, one_mul]

/-- The integral of the normalized rescaled function on the blow-up is the integral of `h`
divided by its value at the centre. -/
private lemma setLIntegral_rescale_blowUp (μ : Measure (Sph d)) (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d))
    (z : Sph d) {s : ℝ} (hs : 0 < s) {p : ℝ} (hp : 0 ≤ p) {h : (𝔼 d) → ℂ} (hz : h z ≠ 0)
    (S : Set (Sph d)) :
    ∫⁻ v in S, ENNReal.ofReal
        (‖(h z)⁻¹ * h ((z : 𝔼 d) + s • T (blowUp T z s v))‖ ^ p) ∂μ
      = (‖h z‖ₑ ^ p)⁻¹ * ∫⁻ v in S, ‖h v‖ₑ ^ p ∂μ := by
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2
    (ENNReal.rpow_pos (eNorm_pos.2 hz) eNorm_ne_top).ne')]
  refine lintegral_congr fun v ↦ ?_
  have h1 : (z : 𝔼 d) + s • T (blowUp T z s v) = v := by
    rw [blowUp, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hs.ne',
      add_sub_cancel]
  rw [h1, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, ofReal_norm, eNorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hp, eNorm_inv hz, ENNReal.inv_rpow]

/-- If the inequality of `exists_key_estimate` fails with the constant `c`, the normalized
integral is at most `c⁻¹`. -/
private lemma inv_mul_inv_mul_le_inv {b H I c : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ∞) (hH0 : H ≠ 0)
    (hHt : H ≠ ∞) (h : c * I ≤ H * b) : b⁻¹ * (H⁻¹ * I) ≤ c⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le]
  calc b⁻¹ * (H⁻¹ * I) * c = (b⁻¹ * H⁻¹) * (c * I) := by ring
    _ ≤ (b⁻¹ * H⁻¹) * (H * b) := mul_le_mul_right h _
    _ = (b⁻¹ * b) * (H⁻¹ * H) := by ring
    _ = 1 := by
      rw [ENNReal.inv_mul_cancel hb0 hbt, ENNReal.inv_mul_cancel hH0 hHt, one_mul]

/-- Composition with `t ↦ t ^ p` keeps the uniform convergence of norms on a compact set if the
limit is continuous. -/
private lemma tendstoUniformlyOn_norm_rpow {ι X : Type*} [TopologicalSpace X] {l : Filter ι}
    {F : ι → X → ℂ} {g : X → ℂ} {K : Set X} (hK : IsCompact K) (hg : ContinuousOn g K)
    (h : TendstoUniformlyOn F g l K) {p : ℝ} (hp : 0 ≤ p) :
    TendstoUniformlyOn (fun i x ↦ ‖F i x‖ ^ p) (fun x ↦ ‖g x‖ ^ p) l K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg
  have hn : TendstoUniformlyOn (fun i x ↦ ‖F i x‖) (fun x ↦ ‖g x‖) l K :=
    uniformContinuous_norm.comp_tendstoUniformlyOn h
  refine UniformContinuousOn.comp_tendstoUniformlyOn_eventually (s := Icc 0 (M + 1))
    (g := fun t : ℝ ↦ t ^ p) ?_ (fun x hx ↦ ⟨norm_nonneg _, by linarith [hM x hx]⟩)
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuous_rpow_const hp).continuousOn) hn
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hn 1 one_pos] with i hi x hx
  have h1 := (abs_lt.1 (hi x hx)).1
  exact ⟨norm_nonneg _, by linarith [hM x hx]⟩

/-- A measure `τ ≤ m` carried by `K` and by the zeros of `g` vanishes if `m` does not charge the
zeros of `g` in `K`. -/
private lemma eq_zero_of_lintegral_norm_rpow_eq_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {m τ : Measure X} (hτm : τ ≤ m) {K : Set X}
    (hK : MeasurableSet K) (hτK : τ Kᶜ = 0) {g : X → ℂ} (hg : ContinuousOn g K) {p : ℝ}
    (hp : 0 < p) (hτg : ∫⁻ y, ENNReal.ofReal (‖g y‖ ^ p) ∂τ = 0)
    (hZ : m {y ∈ K | g y = 0} = 0) : τ = 0 := by
  have hτK' : ∀ᵐ y ∂τ, y ∈ K := mem_ae_iff.2 hτK
  have hae : ∀ᵐ y ∂τ, ENNReal.ofReal (‖g y‖ ^ p) = 0 := by
    refine (lintegral_eq_zero_iff' ?_).1 hτg
    have := ((hg.norm.rpow_const fun _ _ ↦ Or.inr hp.le).aemeasurable (μ := τ) hK).ennreal_ofReal
    rwa [Measure.restrict_eq_self_of_ae_mem hτK'] at this
  refine Measure.measure_univ_eq_zero.1 ?_
  have : ∀ᵐ y ∂τ, y ∈ {y ∈ K | g y = 0} := by
    filter_upwards [hτK', hae] with y hy hy0
    refine ⟨hy, ?_⟩
    rw [ENNReal.ofReal_eq_zero] at hy0
    have h1 : ‖g y‖ ^ p = 0 := le_antisymm hy0 (by positivity)
    exact norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) hp.ne').1 h1)
  have h2 := measure_congr (Filter.eventuallyEqSet_univ.2 this)
  exact h2.symm.trans (nonpos_iff_eq_zero.1 ((hτm _).trans hZ.le))

/-- **Inequality (9)**, in terms of the harmonic function: if `|h(z)|^p` is comparable to the mean
of `|h|^p` over the ball of radius `2s`, and `E` has density at least `ρ` in the ball `B(z, s)` of
the sphere, then `|h(z)|^p` is controlled by the mean over `E ∩ B(z, s)`. The constant does not
depend on the measure, the radius `s ≤ r`, the set, the point and the function. -/
theorem exists_key_estimate (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (D : ℝ≥0) {r : ℝ}
    {ρ ε : ℝ≥0} (hρ : 0 < ρ) (hε : 0 < ε) : ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      MDoubling D μ → ∀ s : ℝ, 0 < s → s ≤ r → ∀ (E : Set (Sph d)) (z : Sph d),
        ρ * μ (ball z s) ≤ μ (E ∩ ball z s) → ∀ h : (𝔼 d) → ℂ,
          InnerProductSpace.HarmonicOnNhd h (ball (z : 𝔼 d) (2 * s)) →
          ε * ⨍⁻ x in ball (z : 𝔼 d) (2 * s), ‖h x‖ₑ ^ p ≤ ‖h z‖ₑ ^ p →
            ‖h z‖ₑ ^ p * μ (ball z s) ≤ C * ∫⁻ v in E ∩ ball z s, ‖h v‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_contra! hcon
  choose μ hfin hμ s hs hsr E z hdense h hh hmean hfail using fun n : ℕ ↦ hcon (n + 1)
  have h0 : ∀ n, μ n ≠ 0 := fun n hn ↦ by
    have := hfail n
    simp [hn] at this
  have hhz : ∀ n, h n (z n) ≠ 0 := fun n hn ↦ by
    have := hfail n
    simp [hn, ENNReal.zero_rpow_of_pos hp0] at this
  set N : 𝔼 d := EuclideanSpace.single 0 1 with hNd
  have hN : ‖N‖ = 1 := by simp [hNd]
  have hrefl : ∀ n, ∃ T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d), T N = z n := fun n ↦
    ⟨_, Submodule.reflection_sub
      (hN.trans (mem_sphere_zero_iff_norm.1 (z n).property).symm)⟩
  choose T hT using hrefl
  -- the rescaled functions converge on a subsequence
  set f : ℕ → (𝔼 d) → ℂ := fun n y ↦ (h n (z n))⁻¹ * h n ((z n : 𝔼 d) + s n • T n y) with hf
  have hfh : ∀ n, InnerProductSpace.HarmonicOnNhd (f n) (ball 0 2) := fun n ↦
    harmonicOnNhd_rescale (T n) (hs n) (hh n) _
  obtain ⟨ψ, g, hψ, hg, hgf⟩ := exists_subseq_tendstoUniformlyOn hp hfh
    (C := (volume (ball (0 : 𝔼 d) 2)).toNNReal / ε) fun n ↦
      lintegral_rescale_le (T n) (hs n) hp0 hε (hhz n) (hmean n)
  have hg0 : g 0 = 1 := by
    have hf0 : ∀ n, f n 0 = 1 := fun n ↦ by
      simp [hf, inv_mul_cancel₀ (hhz n)]
    have h1 := hgf.tendsto_at (mem_ball_self (x := (0 : 𝔼 d)) (show (0 : ℝ) < 3 / 2 by norm_num))
    simp only [hf0] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- and so do the rescaled measures
  obtain ⟨φ, κ, m, τ, A, hφ, hκ, hmfin, hmq, hdoub, hτm, hτ1, hτ0, hlim⟩ :=
    exists_limit_measures D hρ hN (μ := fun n ↦ μ (ψ n)) (T := fun n ↦ T (ψ n))
      (z := fun n ↦ z (ψ n)) (s := fun n ↦ s (ψ n)) (E := fun n ↦ E (ψ n)) (fun n ↦ h0 _)
      (fun n ↦ hμ _) (fun n ↦ hT _) (fun n ↦ hs _) (fun n ↦ hsr _) fun n ↦ hdense _
  set K : Set (𝔼 d) := closedBall 0 1
  have hKb : K ⊆ ball 0 (3 / 2) := closedBall_subset_ball (by norm_num)
  have hgK : ContinuousOn g K := hg.continuousOn.mono hKb
  have hGg := tendstoUniformlyOn_norm_rpow (isCompact_closedBall (0 : 𝔼 d) 1) hgK
    (F := fun n ↦ f (ψ (φ n)))
    (fun u hu ↦ hφ.tendsto_atTop.eventually ((hgf.mono hKb) u hu)) hp0.le
  -- the limit of the restrictions is carried by the zeros of `g`
  have hτg : ∫⁻ y, ENNReal.ofReal (‖g y‖ ^ p) ∂τ = 0 := by
    refine hlim _ _ (hgK.norm.rpow_const fun _ _ ↦ Or.inr hp0.le) hGg ?_
    refine Filter.Tendsto.liminf_eq ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun n ↦ ?_
    set k := ψ (φ n)
    have hnk : n ≤ k := (hψ.comp hφ).id_le n
    change (μ k (ball (z k) (s k)))⁻¹ * ∫⁻ v in E k ∩ ball (z k) (s k),
      ENNReal.ofReal (‖(h k (z k))⁻¹ *
        h k ((z k : 𝔼 d) + s k • T k (blowUp (T k) (z k) (s k) v))‖ ^ p) ∂(μ k) ≤ (n : ℝ≥0∞)⁻¹
    rw [setLIntegral_rescale_blowUp _ _ _ (hs k) hp0.le (hhz k)]
    refine inv_mul_inv_mul_le_inv ((hμ k).measure_ball_pos (h0 k) (z k) (hs k)).ne'
      (measure_ne_top _ _) (ENNReal.rpow_pos (eNorm_pos.2 (hhz k)) eNorm_ne_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top) ?_
    refine le_trans (mul_le_mul_left ?_ _) (hfail k).le
    exact_mod_cast hnk.trans (Nat.le_succ k)
  refine hτ0 (eq_zero_of_lintegral_norm_rpow_eq_zero hτm measurableSet_closedBall hτ1 hgK hp0 hτg
    (measure_zeroSet_eq_zero hd hN hκ (by norm_num : (1 : ℝ) < 3 / 2) hg
      (by rw [hg0]; exact one_ne_zero) m hmq (s₁ := 1 / 2) (by norm_num) hdoub))

end ENS
