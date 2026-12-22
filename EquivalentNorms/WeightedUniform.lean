/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Regularization
public import EquivalentNorms.Uniform
public import EquivalentNorms.Weights

/-!
# The weighted uniform norm (M21): Corollary 3.3

J. Marzo, J. Ortega-Cerdà, *Equivalent norms for polynomials on the sphere*, Corollary 3.3. The
constants are chosen in this order: the density `δ` of the good caps from `ρ`, then the constant
`C₁` of Theorem 3.1 for the regularized sets `E*_L`, then their scale `ε`.

## Implementation notes

* NOTEBOOK (item 11): the density of `E*_L` is not proved as in the paper, by separating the good
  and the bad caps of a covering. A maximal `ε / L`-separated subset of `(E ∩ B) \ E*_L` is taken;
  its points are centres of bad caps, and the caps of half the radius are disjoint. This bounds
  `σ((E ∩ B) \ E*_L)` by `ρ σ(B) / 2`.
* Step 3 of the core estimate is stated without quotients: `ω_L(v) σ(B) ≤ D ^ k ω(B)` on the good
  cap `B` follows from monotonicity of `σ` and doubling of `ω dσ` from scale `1 / L` to
  `ε / (2 L)`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

variable {w : Sph d → ℝ≥0}

/-- **The regularized set `E*_L`**: the union of the caps `B(v, ε/L)` in which `E` has density at
least `δ`. If `E` is relatively dense, so is `E*`, with constants that do not depend on `ε`. -/
def goodCaps (E : Set (Sph d)) (ε : ℝ) (δ : ℝ≥0) (L : ℕ) : Set (Sph d) :=
  ⋃ v ∈ {v : Sph d | δ * surface d (cap v (ε / L)) ≤ surface d (E ∩ cap v (ε / L))}, cap v (ε / L)

private lemma ofReal_one_add_pow_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    ENNReal.ofReal ((1 + t) ^ m) ≤ 2 ^ m := by
  rw [ENNReal.ofReal_pow (by positivity)]
  gcongr
  exact ENNReal.ofReal_le_ofNat.2 (by linarith)

private lemma isOpen_goodCaps (E : Set (Sph d)) (ε : ℝ) (δ : ℝ≥0) (L : ℕ) :
    IsOpen (goodCaps E ε δ L) :=
  isOpen_biUnion fun _ _ ↦ isOpen_cap _ _

/-- A maximal subset of `A` whose points are at mutual geodesic distances at least `s`. -/
private lemma exists_maximal_separated (A : Set (Sph d)) {s : ℝ} (hs : 0 < s) :
    ∃ N ⊆ A, N.Pairwise (fun x y ↦ s ≤ geoDist x y) ∧ ∀ z ∈ A, ∃ x ∈ N, z ∈ cap x s := by
  obtain ⟨N, hN⟩ := zorn_subset
      {N : Set (Sph d) | N ⊆ A ∧ N.Pairwise fun x y ↦ s ≤ geoDist x y} fun c hc hchain ↦
    ⟨⋃₀ c, ⟨sUnion_subset fun t ht ↦ (hc ht).1,
      (pairwise_sUnion hchain.directedOn).2 fun t ht ↦ (hc ht).2⟩,
      fun _ ht ↦ subset_sUnion_of_mem ht⟩
  refine ⟨N, hN.prop.1, hN.prop.2, fun z hz ↦ ?_⟩
  by_contra! hcon
  have hzN : z ∉ N := fun h ↦ hcon z h (by simpa [cap, geoDist_self] using hs)
  refine hzN (hN.mem_of_prop_insert ⟨insert_subset hz hN.prop.1, ?_⟩)
  refine hN.prop.2.insert fun x hx _ ↦ ?_
  have h : s ≤ geoDist x z := not_lt.1 (hcon x hx)
  exact ⟨by rwa [geoDist_comm], h⟩

/-- The part of `E` in a cap that is not covered by the good caps has small measure. -/
private lemma surface_diff_goodCaps_le {D δ : ℝ≥0} (hD : IsDoubling D (surface d))
    {r ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) {L : ℕ} (hL : 1 ≤ L) (E : Set (Sph d)) (u : Sph d) :
    surface d ((E ∩ cap u (r / L)) \ goodCaps E ε δ L) ≤
      δ * D * D * surface d (cap u (r / L)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : 0 < ε / L := div_pos hε hL0
  obtain ⟨N, hNA, hNsep, hNcov⟩ :=
    exists_maximal_separated ((E ∩ cap u (r / L)) \ goodCaps E ε δ L) hs
  have hdisj : N.PairwiseDisjoint fun x ↦ cap x (ε / L / 2) := by
    intro x hx y hy hxy
    refine disjoint_left.2 fun z hzx hzy ↦ ?_
    have h1 := geoDist_triangle x z y
    rw [geoDist_comm z y] at h1
    have h2 : ε / L ≤ geoDist x y := hNsep hx hy hxy
    simp only [cap, mem_ofPred_eq] at hzx hzy
    linarith
  have hNc : N.Countable := by
    refine hdisj.countable_of_isOpen (fun x _ ↦ isOpen_cap _ _) fun x _ ↦ ⟨x, ?_⟩
    simpa [cap, geoDist_self] using half_pos hs
  have hbad : ∀ x ∈ N, surface d (E ∩ cap x (ε / L)) ≤
      δ * D * surface d (cap x (ε / L / 2)) := by
    intro x hx
    have hx' : ¬ δ * surface d (cap x (ε / L)) ≤ surface d (E ∩ cap x (ε / L)) := by
      intro h
      refine (hNA hx).2 (mem_biUnion (x := x) h ?_)
      simpa [cap, geoDist_self] using hs
    have h2 : surface d (cap x (ε / L)) ≤ D * surface d (cap x (ε / L / 2)) := by
      have := hD x (ε / L / 2) (half_pos hs)
      rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this
    calc surface d (E ∩ cap x (ε / L)) ≤ δ * surface d (cap x (ε / L)) := (not_le.1 hx').le
      _ ≤ δ * (D * surface d (cap x (ε / L / 2))) := by gcongr
      _ = δ * D * surface d (cap x (ε / L / 2)) := by rw [mul_assoc]
  have hsub : (⋃ x ∈ N, cap x (ε / L / 2)) ⊆ cap u (2 * (r / L)) := by
    refine iUnion₂_subset fun x hx z hz ↦ ?_
    have h1 : geoDist u x < r / L := (hNA hx).1.2
    have h2 : geoDist x z < ε / L / 2 := hz
    have h3 := geoDist_triangle u x z
    have h4 : ε / L ≤ r / L := by gcongr
    change geoDist u z < 2 * (r / L)
    linarith
  calc surface d ((E ∩ cap u (r / L)) \ goodCaps E ε δ L)
      ≤ surface d (⋃ x ∈ N, E ∩ cap x (ε / L)) := by
        refine measure_mono fun z hz ↦ ?_
        obtain ⟨x, hx, hzx⟩ := hNcov z hz
        exact mem_biUnion hx ⟨hz.1.1, hzx⟩
    _ ≤ ∑' x : N, surface d (E ∩ cap (x : Sph d) (ε / L)) := measure_biUnion_le _ hNc _
    _ ≤ ∑' x : N, δ * D * surface d (cap (x : Sph d) (ε / L / 2)) :=
        tsum_le_tsum fun x ↦ hbad x x.property
    _ = δ * D * surface d (⋃ x ∈ N, cap x (ε / L / 2)) := by
        rw [ENNReal.tsum_mul_left,
          measure_biUnion hNc hdisj fun x _ ↦ (isOpen_cap _ _).measurableSet]
    _ ≤ δ * D * (D * surface d (cap u (r / L))) := by
        gcongr
        exact (measure_mono hsub).trans (hD u _ (div_pos (hε.trans_le hεr) hL0))
    _ = δ * D * D * surface d (cap u (r / L)) := by simp only [mul_assoc]

theorem exists_denseBound_goodCaps (hd : 1 ≤ d) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ δ ρ' : ℝ≥0, 0 < δ ∧ 0 < ρ' ∧ ∀ r ε : ℝ, 0 < ε → ε ≤ r → ∀ L : ℕ, 1 ≤ L →
      ∀ E : Set (Sph d), DenseBound (surface d) r ρ L E →
        DenseBound (surface d) (2 * r) ρ' L (goodCaps E ε δ L) := by
  obtain ⟨D₀, hD₀⟩ := exists_isDoubling_surface hd
  set D : ℝ≥0 := max D₀ 1
  have hD : IsDoubling D (surface d) := fun u δ hδ ↦
    (hD₀ u δ hδ).trans (by gcongr; exact le_max_left _ _)
  have hD0 : D ≠ 0 := (lt_of_lt_of_le one_pos (le_max_right D₀ 1)).ne'
  refine ⟨ρ / (2 * D * D), ρ / (2 * D), by positivity, by positivity,
    fun r ε hε hεr L hL E hE u ↦ ?_⟩
  have hr : 0 < r := hε.trans_le hεr
  have h2 : (2 * r) / L = 2 * (r / L) := mul_div_assoc _ _ _
  rw [scaledCap_eq_cap u _ hL, h2]
  set B := cap u (r / L)
  set G := goodCaps E ε (ρ / (2 * D * D)) L
  have hBB : B ⊆ cap u (2 * (r / L)) := by
    intro z hz
    have : 0 < r / L := div_pos hr (by exact_mod_cast hL)
    exact lt_trans (b := r / L) hz (by linarith)
  have hρB : ρ * surface d B ≤ surface d (E ∩ B) := by
    have := hE u
    rwa [scaledCap_eq_cap u _ hL] at this
  have hsmall : surface d ((E ∩ B) \ G) ≤ (ρ / 2 : ℝ≥0) * surface d B := by
    refine (surface_diff_goodCaps_le hD hε hεr hL E u).trans_eq ?_
    have hc : ρ / (2 * D * D) * D * D = ρ / 2 := by field_simp
    rw [← hc]
    push_cast
    rfl
  have hhalf : ((ρ / 2 : ℝ≥0) : ℝ≥0∞) * surface d B ≤ surface d (G ∩ cap u (2 * (r / L))) := by
    refine ENNReal.le_of_add_le_add_left
      (a := ((ρ / 2 : ℝ≥0) : ℝ≥0∞) * surface d B)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) ?_
    rw [← add_mul, ← ENNReal.coe_add, add_halves]
    refine hρB.trans ((measure_le_inter_add_sdiff (surface d) (E ∩ B) G).trans ?_)
    rw [add_comm]
    exact add_le_add hsmall (measure_mono fun z hz ↦ ⟨hz.2, hBB hz.1.2⟩)
  refine le_trans ?_ hhalf
  have hc : ρ / (2 * D) * D = ρ / 2 := by field_simp
  calc ((ρ / (2 * D) : ℝ≥0) : ℝ≥0∞) * surface d (cap u (2 * (r / L)))
      ≤ ((ρ / (2 * D) : ℝ≥0) : ℝ≥0∞) * (D * surface d B) := by
        gcongr
        exact hD u _ (div_pos hr (by exact_mod_cast hL))
    _ = ((ρ / 2 : ℝ≥0) : ℝ≥0∞) * surface d B := by
        rw [← mul_assoc, ← ENNReal.coe_mul, hc]

/-- Step 1: a point of `F` where `|M|` is comparable to its maximum. -/
private lemma exists_le_norm_of_iSup_le {M : C(Sph d, ℂ)} (hM : M ≠ 0) {C : ℝ≥0} (hC : 1 ≤ C)
    {F : Set (Sph d)} (h : ⨆ u, ‖M u‖ₑ ≤ C * ⨆ u ∈ F, ‖M u‖ₑ) :
    ∃ y ∈ F, ‖M‖ / (2 * C) ≤ ‖M y‖ := by
  by_contra! hcon
  have : (0 : ℝ) < C := lt_of_lt_of_le one_pos (by exact_mod_cast hC)
  have hM0 : 0 < ‖M‖ := norm_pos_iff.2 hM
  have h1 : ⨆ u ∈ F, ‖M u‖ₑ ≤ ENNReal.ofReal (‖M‖ / (2 * C)) := by
    refine iSup₂_le fun y hy ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hcon y hy).le
  obtain ⟨u, hu⟩ := exists_norm_eq M
  have h2 : ENNReal.ofReal ‖M‖ ≤ C * ENNReal.ofReal (‖M‖ / (2 * C)) := by
    rw [← hu, ofReal_norm, hu]
    exact (le_iSup (fun u ↦ ‖M u‖ₑ) u).trans (h.trans (by gcongr))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : (C : ℝ) * (‖M‖ / (2 * C)) = ‖M‖ / 2 := by field_simp
  linarith

/-- Step 2: by Bernstein's inequality, `|M|` stays large on a small cap around such a point. -/
private lemma le_norm_of_mem_cap (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L) {M : C(Sph d, ℂ)}
    (hM : M ∈ polySpace d (L + L)) {C : ℝ≥0} (hC : 1 ≤ C) {ε : ℝ} (hε : ε ≤ 1 / (288 * C))
    {v y z : Sph d} (hy : y ∈ cap v (ε / L)) (hz : z ∈ cap v (ε / L))
    (hyM : ‖M‖ / (2 * C) ≤ ‖M y‖) : ‖M‖ / (4 * C) ≤ ‖M z‖ := by
  have : (0 : ℝ) < C := lt_of_lt_of_le one_pos (by exact_mod_cast hC)
  have : (0 : ℝ) < L := by exact_mod_cast hL
  have hdist : dist y z ≤ 2 * (ε / L) := by
    have h1 := geoDist_triangle y v z
    rw [geoDist_comm y v] at h1
    have hy' : geoDist v y < ε / L := hy
    have hz' : geoDist v z < ε / L := hz
    exact (dist_le_geoDist y z).trans (by linarith)
  have h1 : ‖M y - M z‖ ≤ ‖M‖ / (4 * C) := by
    refine (norm_sub_le_of_mem_polySpace hd hM y z).trans ?_
    calc 18 * ((L + L : ℕ) : ℝ) * ‖M‖ * dist y z
        ≤ 18 * ((L + L : ℕ) : ℝ) * ‖M‖ * (2 * (ε / L)) := by gcongr
      _ = 72 * ε * ‖M‖ := by
          push_cast
          field_simp
          ring
      _ ≤ 72 * (1 / (288 * C)) * ‖M‖ := by gcongr
      _ = ‖M‖ / (4 * C) := by
          field_simp
          ring
  have h2 := norm_sub_norm_le (M y) (M z)
  have h3 : ‖M‖ / (2 * C) = ‖M‖ / (4 * C) + ‖M‖ / (4 * C) := by
    field_simp
    ring
  linarith

/-- Step 3: the maximum of `M` is controlled by the essential supremum of `|Q| ω` on `E`, thanks
to the `A_∞` condition on a good cap `B`. Here `a` stands for `ω_L(v)`. -/
private lemma enorm_le_of_good {E B : Set (Sph d)} (hE : MeasurableSet E)
    (hBm : MeasurableSet B) (hw : IsWeight w) {M Q : C(Sph d, ℂ)} {a : ℝ≥0∞} (ha0 : a ≠ 0)
    (ha : a ≠ ∞) {δ B₀ K D : ℝ≥0} (hδ : 0 < δ) {β : ℝ} (hβ : 0 < β)
    (hB0 : surface d B ≠ 0)
    (hgood : δ * surface d B ≤ surface d (E ∩ B))
    (hAinf : surface d (E ∩ B) ^ β * weightMeasure w B ≤
      B₀ * surface d B ^ β * weightMeasure w (E ∩ B))
    (hdoub : a * surface d B ≤ D * weightMeasure w B)
    (hlow : ∀ z ∈ B, ‖M‖ₑ ≤ K * ‖Q z‖ₑ * a) :
    ‖M‖ₑ ≤ ((δ ^ β)⁻¹ * D * B₀ * K : ℝ≥0) *
      essSup (fun v ↦ ‖Q v‖ₑ * w v) ((surface d).restrict E) := by
  set S := essSup (fun v ↦ ‖Q v‖ₑ * w v) ((surface d).restrict E)
  have hBtop : surface d B ≠ ∞ := measure_ne_top _ _
  have hνEB : weightMeasure w (E ∩ B) = ∫⁻ z in E ∩ B, (w z : ℝ≥0∞) ∂(surface d) :=
    withDensity_apply _ (hE.inter hBm)
  have hint : ‖M‖ₑ * weightMeasure w (E ∩ B) ≤ K * a * S * surface d B := by
    have hae : ∀ᵐ z ∂(surface d).restrict (E ∩ B), ‖M‖ₑ * w z ≤ K * a * S := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
        (ENNReal.ae_le_essSup (μ := (surface d).restrict E) fun v ↦ ‖Q v‖ₑ * w v),
        ae_restrict_mem (hE.inter hBm)] with z hz hzm
      calc ‖M‖ₑ * w z ≤ K * ‖Q z‖ₑ * a * w z := by
            gcongr
            exact hlow z hzm.2
        _ = K * a * (‖Q z‖ₑ * w z) := by ring
        _ ≤ K * a * S := by gcongr
    calc ‖M‖ₑ * weightMeasure w (E ∩ B)
        = ∫⁻ z in E ∩ B, ‖M‖ₑ * w z ∂(surface d) := by
          rw [hνEB, lintegral_const_mul _ hw.measurable.coe_nnreal_ennreal]
      _ ≤ ∫⁻ _ in E ∩ B, K * a * S ∂(surface d) := lintegral_mono_ae hae
      _ = K * a * S * surface d (E ∩ B) := setLIntegral_const _ _
      _ ≤ K * a * S * surface d B := by
          gcongr
          exact inter_subset_right
  have hA : (δ : ℝ≥0∞) ^ β * weightMeasure w B ≤ B₀ * weightMeasure w (E ∩ B) := by
    have h0 : surface d B ^ β ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hB0, hBtop]
    have htop : surface d B ^ β ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hβ.le hBtop
    refine (ENNReal.mul_le_mul_iff_right h0 htop).1 ?_
    calc surface d B ^ β * ((δ : ℝ≥0∞) ^ β * weightMeasure w B)
        = (δ * surface d B) ^ β * weightMeasure w B := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hβ.le]
          ring
      _ ≤ surface d (E ∩ B) ^ β * weightMeasure w B := by gcongr
      _ ≤ B₀ * surface d B ^ β * weightMeasure w (E ∩ B) := hAinf
      _ = surface d B ^ β * (B₀ * weightMeasure w (E ∩ B)) := by ring
  have hmain : (δ : ℝ≥0∞) ^ β * ‖M‖ₑ ≤ D * B₀ * K * S := by
    refine (ENNReal.mul_le_mul_iff_right (mul_ne_zero ha0 hB0)
      (ENNReal.mul_ne_top ha hBtop)).1 ?_
    calc a * surface d B * ((δ : ℝ≥0∞) ^ β * ‖M‖ₑ)
        ≤ D * weightMeasure w B * ((δ : ℝ≥0∞) ^ β * ‖M‖ₑ) := by gcongr
      _ = D * ‖M‖ₑ * ((δ : ℝ≥0∞) ^ β * weightMeasure w B) := by ring
      _ ≤ D * ‖M‖ₑ * (B₀ * weightMeasure w (E ∩ B)) := by gcongr
      _ = D * B₀ * (‖M‖ₑ * weightMeasure w (E ∩ B)) := by ring
      _ ≤ D * B₀ * (K * a * S * surface d B) := by gcongr
      _ = a * surface d B * (D * B₀ * K * S) := by ring
  have hδβ : δ ^ β ≠ 0 := (NNReal.rpow_pos hδ).ne'
  have hcoe : ((δ ^ β : ℝ≥0) : ℝ≥0∞) = (δ : ℝ≥0∞) ^ β := ENNReal.coe_rpow_of_nonneg _ hβ.le
  calc ‖M‖ₑ = ((δ ^ β)⁻¹ : ℝ≥0) * ((δ : ℝ≥0∞) ^ β * ‖M‖ₑ) := by
        rw [← hcoe, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hδβ, ENNReal.coe_one,
          one_mul]
    _ ≤ ((δ ^ β)⁻¹ : ℝ≥0) * (D * B₀ * K * S) := by gcongr
    _ = ((δ ^ β)⁻¹ * D * B₀ * K : ℝ≥0) * S := by
        simp only [ENNReal.coe_mul, mul_assoc]

/-- Step 4: `|Q| ω_L ≤ C |Q R|` for a polynomial `R` comparable to `ω_L`. -/
private lemma enorm_mul_le_enorm_mul {Q R : C(Sph d, ℂ)} {u : Sph d} {a : ℝ≥0∞} {C : ℝ≥0}
    (h : a ≤ C * ‖R u‖ₑ ^ (1 : ℝ)) : ‖Q u‖ₑ * a ≤ C * ‖Q * R‖ₑ := by
  rw [ENNReal.rpow_one] at h
  have h1 : ‖(Q * R) u‖ₑ ≤ ‖Q * R‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((Q * R).norm_coe_le_norm u)
  calc ‖Q u‖ₑ * a ≤ ‖Q u‖ₑ * (C * ‖R u‖ₑ) := by gcongr
    _ = C * ‖(Q * R) u‖ₑ := by
        rw [mul_apply, eNorm_mul]
        ring
    _ ≤ C * ‖Q * R‖ₑ := by gcongr

/-- The core of Corollary 3.3: the average of `ω` at the scale `1/L` in place of `ω`. -/
theorem exists_enorm_mul_average_le (hd : 1 ≤ d) (hw : IsWeight w) (h : IsRHInfty w) {r : ℝ}
    (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) : ∃ C : ℝ≥0, ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d),
      MeasurableSet E → DenseBound (surface d) r ρ L E → ∀ Q ∈ polySpace d L, ∀ u : Sph d,
        ‖Q u‖ₑ * regDensity (weightMeasure w) L u ≤
          C * essSup (fun v ↦ ‖Q v‖ₑ * w v) ((surface d).restrict E) := by
  have := hw.isFiniteMeasure
  by_cases hν : weightMeasure w = 0
  · refine ⟨0, fun L _ E _ _ Q _ u ↦ ?_⟩
    simp [regDensity, hν]
  have hA := h.isAInfty hd hw
  obtain ⟨D₀, hD₀⟩ := hA.exists_isDoubling hd
  have hD := hD₀.mDoubling
  set D : ℝ≥0 := D₀ ^ 2 with hDdef
  obtain ⟨B₀, β, hβ, hAinf⟩ := hA
  obtain ⟨m, A, hslow⟩ := exists_regDensity_le hd D
  obtain ⟨CR, hR⟩ := exists_polynomial_equiv_regDensity hd one_pos D
  -- the constants, in this order: `δ`, then `C₁`, then `ε`
  obtain ⟨δ, ρ', hδ, hρ', hgoodCaps⟩ := exists_denseBound_goodCaps hd hρ
  have h4r : 0 < 2 * (2 * r) := by positivity
  obtain ⟨C₀, hC₀⟩ := exists_iSup_le_of_denseBound hd h4r hρ'
  set C₁ : ℝ≥0 := max C₀ 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  have : (0 : ℝ) < C₁ := lt_of_lt_of_le one_pos (by exact_mod_cast hC₁)
  set ε : ℝ := min r (min 1 (1 / (288 * C₁)))
  have hε : 0 < ε := lt_min hr (lt_min one_pos (by positivity))
  have hεr : ε ≤ r := min_le_left _ _
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεC : ε ≤ 1 / (288 * C₁) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / ε) (one_lt_two (α := ℝ))
  set K : ℝ≥0 := 4 * C₁ * CR * A * 2 ^ m with hKdef
  refine ⟨CR * ((δ ^ β)⁻¹ * D ^ k * B₀ * K), fun L hL E hE hdense Q hQ u ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨R, hRmem, hReq⟩ := hR (weightMeasure w) hD L hL
  set M : C(Sph d, ℂ) := Q * R
  have hMmem : M ∈ polySpace d (L + L) := mul_mem_polySpace hQ hRmem
  set S := essSup (fun v ↦ ‖Q v‖ₑ * w v) ((surface d).restrict E)
  suffices hM : ‖M‖ₑ ≤ ((δ ^ β)⁻¹ * D ^ k * B₀ * K : ℝ≥0) * S by
    refine (enorm_mul_le_enorm_mul (hReq u).2.2.1).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
  rcases eq_or_ne M 0 with hM0 | hM0
  · rw [hM0, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
    exact zero_le
  have hdense' : DenseBound (surface d) (2 * (2 * r)) ρ' (L + L) (goodCaps E ε δ L) := by
    rw [← two_mul L]
    exact (hgoodCaps r ε hε hεr L hL E hdense).two_mul
  have hsup : ⨆ x, ‖M x‖ₑ ≤ C₁ * ⨆ x ∈ goodCaps E ε δ L, ‖M x‖ₑ :=
    (hC₀ _ _ (isOpen_goodCaps _ _ _ _).measurableSet hdense' M hMmem).trans
      (by gcongr; exact le_max_left _ _)
  obtain ⟨y, hy, hyM⟩ := exists_le_norm_of_iSup_le hM0 hC₁ hsup
  obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
  have hs : 0 < ε / L := div_pos hε hL0
  set B := cap v (ε / L)
  have hBsub : B ⊆ ball v (1 / L) :=
    (cap_subset_ball _ _).trans (ball_subset_ball (by gcongr))
  have hσ0 : surface d B ≠ 0 := by
    refine ((isOpen_cap v _).measure_pos (surface d) ⟨v, ?_⟩).ne'
    simpa [cap, geoDist_self] using hs
  have hσ1 : surface d (ball v (1 / L)) ≠ 0 :=
    fun h0 ↦ hσ0 (measure_mono_null hBsub h0)
  have hσtop : surface d (ball v (1 / L)) ≠ ∞ := measure_ne_top _ _
  set a := regDensity (weightMeasure w) L v
  have ha0 : a ≠ 0 := ENNReal.div_ne_zero.2
    ⟨(hD.measure_ball_pos hν v (by positivity)).ne', hσtop⟩
  have hatop : a ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) hσ1
  have hdoub : a * surface d B ≤ (D ^ k : ℝ≥0) * weightMeasure w B := by
    have h1 : ball v (ε / L / 2) ⊆ B := by
      refine (ball_subset_cap _ _).trans_eq ?_
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    have h2 : (1 : ℝ) / L ≤ 2 ^ k * (ε / L / 2) := by
      have h3 : 2 < 2 ^ k * ε := (div_lt_iff₀ hε).1 hk
      calc (1 : ℝ) / L = 2 / L / 2 := by ring
        _ ≤ 2 ^ k * ε / L / 2 := by gcongr
        _ = 2 ^ k * (ε / L / 2) := by ring
    calc a * surface d B ≤ a * surface d (ball v (1 / L)) := by gcongr
      _ = weightMeasure w (ball v (1 / L)) := ENNReal.div_mul_cancel hσ1 hσtop
      _ ≤ (D : ℝ≥0∞) ^ k * weightMeasure w (ball v (ε / L / 2)) := hD.measure_ball_le v k h2
      _ = (D ^ k : ℝ≥0) * weightMeasure w (ball v (ε / L / 2)) := by
          simp only [hDdef, ENNReal.coe_pow]
      _ ≤ (D ^ k : ℝ≥0) * weightMeasure w B := by gcongr
  have hlow : ∀ z ∈ B, ‖M‖ₑ ≤ K * ‖Q z‖ₑ * a := by
    intro z hz
    have h1 := le_norm_of_mem_cap hd hL hMmem hC₁ hεC hyv hz hyM
    have h2 : ‖M‖ₑ ≤ (4 * C₁ : ℝ≥0) * ‖M z‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (by positivity)] at h1
      push_cast
      linarith
    have h3 : ‖R z‖ₑ ≤ CR * regDensity (weightMeasure w) L z := by
      simpa using (hReq z).2.2.2
    have h4 : regDensity (weightMeasure w) L z ≤ A * 2 ^ m * a := by
      refine (hslow (weightMeasure w) hD L hL z v).trans ?_
      gcongr
      have h5 : L * dist z v ≤ 1 := by
        have h6 : dist z v ≤ ε / L := by
          rw [dist_comm]
          exact (dist_le_geoDist v z).trans (le_of_lt hz)
        calc L * dist z v ≤ L * (ε / L) := by gcongr
          _ = ε := by field_simp
          _ ≤ 1 := hε1
      exact ofReal_one_add_pow_le (by positivity) h5 m
    have h2' : ‖M‖ₑ ≤ (4 * C₁ : ℝ≥0) * (‖Q z‖ₑ * ‖R z‖ₑ) := by
      rwa [show M z = Q z * R z from rfl, eNorm_mul (Q z)] at h2
    calc ‖M‖ₑ ≤ (4 * C₁ : ℝ≥0) * (‖Q z‖ₑ * ‖R z‖ₑ) := h2'
      _ ≤ (4 * C₁ : ℝ≥0) * (‖Q z‖ₑ * (CR * (A * 2 ^ m * a))) := by
          gcongr
          exact h3.trans (by gcongr)
      _ = K * ‖Q z‖ₑ * a := by
          simp only [hKdef, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
          ring
  exact enorm_le_of_good hE (isOpen_cap v _).measurableSet hw ha0 hatop hδ hβ hσ0 hv
    (hAinf v _ hs _ inter_subset_right (hE.inter (isOpen_cap v _).measurableSet)) hdoub hlow

/-- The core of Corollary 3.3 for all degrees; for `L = 0` the average is taken at the scale
`1`. -/
private lemma exists_enorm_mul_average_max_le (hd : 1 ≤ d) (hw : IsWeight w) (h : IsRHInfty w)
    {E : ℕ → Set (Sph d)} (hE : ∀ L, MeasurableSet (E L)) (hdense : IsRelDense (surface d) E) :
    ∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L, ∀ u : Sph d,
      ‖Q u‖ₑ * regDensity (weightMeasure w) (max L 1) u ≤
        C * essSup (fun v ↦ ‖Q v‖ₑ * w v) ((surface d).restrict (E L)) := by
  obtain ⟨r, hr, ρ, hρ, hdense⟩ := hdense
  obtain ⟨C, hC⟩ := exists_enorm_mul_average_le hd hw h hr hρ
  obtain ⟨C₀, hC₀⟩ := exists_enorm_mul_average_le hd hw h (r := 4) four_pos hρ
  refine ⟨max C C₀, fun L Q hQ u ↦ ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine (hC₀ 1 le_rfl _ (hE 0) ((hdense 0).one_of_zero hr) Q
      (polySpace_mono zero_le_one hQ) u).trans ?_
    gcongr
    exact le_max_right _ _
  · rw [max_eq_left (Nat.one_le_iff_ne_zero.2 hL.ne')]
    refine (hC L hL _ (hE L) (hdense L) Q hQ u).trans ?_
    gcongr
    exact le_max_left _ _

/-- Where inequality (13) holds on a cap of radius `1/L`, the weight is bounded by its average at
the scale `1/L`, with a constant independent of the cap. -/
private lemma exists_le_regDensity (hd : 1 ≤ d) (hw : IsWeight w) (h : IsRHInfty w) (C : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ L : ℕ, 1 ≤ L → ∀ x v : Sph d, v ∈ cap x (1 / L) →
      surface d (cap x (1 / L)) * w v ≤ C * weightMeasure w (cap x (1 / L)) →
        (w v : ℝ≥0∞) ≤ K * regDensity (weightMeasure w) L v := by
  have := hw.isFiniteMeasure
  obtain ⟨D₀, hD₀⟩ := (h.isAInfty hd hw).exists_isDoubling hd
  obtain ⟨Dσ, hDσ⟩ := exists_isDoubling_surface hd
  obtain ⟨m, A, hslow⟩ := exists_regDensity_le hd (D₀ ^ 2)
  refine ⟨C * Dσ * A * 2 ^ m, fun L hL x v hv hle ↦ ?_⟩
  have : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : (0 : ℝ) < 1 / L := by positivity
  have hσ0 : surface d (cap x (1 / L)) ≠ 0 := by
    refine ((isOpen_cap x _).measure_pos (surface d) ⟨x, ?_⟩).ne'
    simpa [cap, geoDist_self] using hs
  have hσ1 : surface d (ball x (1 / L)) ≠ 0 :=
    fun h0 ↦ hσ0 (measure_mono_null (cap_subset_ball _ _) h0)
  have hσtop : surface d (ball x (1 / L)) ≠ ∞ := measure_ne_top _ _
  set a := regDensity (weightMeasure w) L x with ha
  have h1 : (w v : ℝ≥0∞) ≤ C * Dσ * a := by
    refine (ENNReal.mul_le_mul_iff_right hσ0 (measure_ne_top _ _)).1 (hle.trans ?_)
    calc (C : ℝ≥0∞) * weightMeasure w (cap x (1 / L))
        ≤ C * weightMeasure w (ball x (1 / L)) := by
          gcongr
          exact cap_subset_ball _ _
      _ = C * (a * surface d (ball x (1 / L))) := by
          rw [ha, regDensity, ENNReal.div_mul_cancel hσ1 hσtop]
      _ ≤ C * (a * (Dσ * surface d (cap x (1 / L)))) := by
          gcongr
          exact (measure_mono (ball_subset_cap _ _)).trans (hDσ x _ hs)
      _ = surface d (cap x (1 / L)) * (C * Dσ * a) := by ring
  have h2 : a ≤ A * 2 ^ m * regDensity (weightMeasure w) L v := by
    refine (hslow (weightMeasure w) hD₀.mDoubling L hL x v).trans ?_
    gcongr
    have h3 : L * dist x v ≤ 1 := by
      calc L * dist x v ≤ L * (1 / L) := by
            gcongr
            exact (dist_le_geoDist x v).trans (le_of_lt hv)
        _ = 1 := by field_simp
    exact ofReal_one_add_pow_le (by positivity) h3 m
  calc (w v : ℝ≥0∞) ≤ C * Dσ * a := h1
    _ ≤ C * Dσ * (A * 2 ^ m * regDensity (weightMeasure w) L v) := by gcongr
    _ = (C * Dσ * A * 2 ^ m : ℝ≥0) * regDensity (weightMeasure w) L v := by
        simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
        ring

/-- **Corollary 3.3**, with essential suprema: for a relatively dense sequence and `ω ∈ RH_∞`,
`ess sup |Q| ω ≤ C ess sup_{E_L} |Q| ω` for all `Q ∈ Π_L`. -/
theorem corollary3_3 (hd : 1 ≤ d) (hw : IsWeight w) (h : IsRHInfty w) {E : ℕ → Set (Sph d)}
    (hE : ∀ L, MeasurableSet (E L)) (hdense : IsRelDense (surface d) E) :
    ∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L, essSup (fun u ↦ ‖Q u‖ₑ * w u) (surface d) ≤
      C * essSup (fun u ↦ ‖Q u‖ₑ * w u) ((surface d).restrict (E L)) := by
  obtain ⟨C₁, hC₁⟩ := exists_enorm_mul_average_max_le hd hw h hE hdense
  obtain ⟨C₂, hC₂⟩ := h
  obtain ⟨K, hK⟩ := exists_le_regDensity hd hw ⟨C₂, hC₂⟩ C₂
  refine ⟨K * C₁, fun L Q hQ ↦ essSup_le_of_ae_le _ ?_⟩
  set M := max L 1
  have hM : 1 ≤ M := le_max_right _ _
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : (0 : ℝ) < 1 / M := by positivity
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : Sph d ↦ cap x (1 / M))
    (fun x ↦ isOpen_cap _ _) fun x _ ↦
      mem_iUnion.2 ⟨x, by simpa [cap, geoDist_self] using hM0⟩
  have hae : ∀ᵐ v ∂(surface d), ∀ x ∈ t, v ∈ cap x (1 / M) →
      surface d (cap x (1 / M)) * w v ≤ C₂ * weightMeasure w (cap x (1 / M)) :=
    (Filter.eventually_all_finset t).2 fun x _ ↦
      (ae_restrict_iff' (isOpen_cap _ _).measurableSet).1 (hC₂ x _ hs)
  filter_upwards [hae] with v hv
  obtain ⟨x, hx, hvx⟩ := mem_iUnion₂.1 (ht (mem_univ v))
  calc ‖Q v‖ₑ * w v ≤ ‖Q v‖ₑ * (K * regDensity (weightMeasure w) M v) := by
        gcongr
        exact hK M hM x v hvx (hv x hx hvx)
    _ = K * (‖Q v‖ₑ * regDensity (weightMeasure w) M v) := by ring
    _ ≤ K * (C₁ * essSup (fun u ↦ ‖Q u‖ₑ * w u) ((surface d).restrict (E L))) :=
        mul_le_mul' le_rfl (hC₁ L Q hQ v)
    _ = (K * C₁ : ℝ≥0) * essSup (fun u ↦ ‖Q u‖ₑ * w u) ((surface d).restrict (E L)) := by
        rw [ENNReal.coe_mul, mul_assoc]

/-- **Corollary 3.3**, with suprema: if inequality (13) holds at every point, then
`sup |Q| ω ≤ C sup_{E_L} |Q| ω` for all `Q ∈ Π_L`. -/
theorem corollary3_3_sup (hd : 1 ≤ d) (hw : IsWeight w)
    (h : ∃ C : ℝ≥0, ∀ (u : Sph d) (δ : ℝ), 0 < δ → ∀ v ∈ cap u δ,
      surface d (cap u δ) * w v ≤ C * weightMeasure w (cap u δ))
    {E : ℕ → Set (Sph d)} (hE : ∀ L, MeasurableSet (E L)) (hdense : IsRelDense (surface d) E) :
    ∃ C : ℝ≥0, ∀ L, ∀ Q ∈ polySpace d L,
      ⨆ u, ‖Q u‖ₑ * w u ≤ C * ⨆ u ∈ E L, ‖Q u‖ₑ * w u := by
  obtain ⟨C₂, hC₂⟩ := h
  have hRH : IsRHInfty w := ⟨C₂, fun u δ hδ ↦ by
    filter_upwards [ae_restrict_mem (isOpen_cap u δ).measurableSet] with v hv
    exact hC₂ u δ hδ v hv⟩
  obtain ⟨C₁, hC₁⟩ := exists_enorm_mul_average_max_le hd hw hRH hE hdense
  obtain ⟨K, hK⟩ := exists_le_regDensity hd hw hRH C₂
  refine ⟨K * C₁, fun L Q hQ ↦ iSup_le fun v ↦ ?_⟩
  set M := max L 1
  have hM : 1 ≤ M := le_max_right _ _
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : (0 : ℝ) < 1 / M := by positivity
  have hv : v ∈ cap v (1 / M) := by simpa [cap, geoDist_self] using hM0
  have hsup : essSup (fun u ↦ ‖Q u‖ₑ * w u) ((surface d).restrict (E L)) ≤
      ⨆ u ∈ E L, ‖Q u‖ₑ * w u := by
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem (hE L)] with u hu
    exact le_iSup₂ (f := fun u (_ : u ∈ E L) ↦ ‖Q u‖ₑ * w u) u hu
  calc ‖Q v‖ₑ * w v ≤ ‖Q v‖ₑ * (K * regDensity (weightMeasure w) M v) := by
        gcongr
        exact hK M hM v v hv (hC₂ v _ hs v hv)
    _ = K * (‖Q v‖ₑ * regDensity (weightMeasure w) M v) := by ring
    _ ≤ K * (C₁ * ⨆ u ∈ E L, ‖Q u‖ₑ * w u) :=
        mul_le_mul' le_rfl ((hC₁ L Q hQ v).trans (mul_le_mul' le_rfl hsup))
    _ = (K * C₁ : ℝ≥0) * ⨆ u ∈ E L, ‖Q u‖ₑ * w u := by
        rw [ENNReal.coe_mul, mul_assoc]

end ENS
