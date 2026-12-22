# M18 Uncertainty — `EquivalentNorms/Uncertainty.lean`
Depends on: M12, M16, M17. Paper: Corollary 1.1 (argument of Havin–Jöricke).


### `exists_lintegral_le_add_tsum`
```lean
/-- **Corollary 1.1**, for relatively dense sets. The function `P ℓ` is the projection of `f` on the
spherical harmonics of degree `ℓ`. -/
theorem exists_lintegral_le_add_tsum (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0, ∀ (L : ℕ) (E : Set (Sph d)), DenseBound (surface d) r ρ L E →
      ∀ f : Lp ℂ 2 (surface d), ∫⁻ u, ‖f u‖ₑ ^ 2 ∂(surface d) ≤
        C * (∫⁻ u in E, ‖f u‖ₑ ^ 2 ∂(surface d) +
          ∑' l : {l : ℕ // L < l}, ‖(harmonicL2 d l).starProjection f‖ₑ ^ 2)
```

`Q = ∑_{l≤L}P_l f ∈ Π_L` (as an element of `L²`; `polySpace_eq_iSup`), `g = f-Q`. By orthogonality and `hasSum_starProjection_harmonicL2`, `‖f‖² = ‖Q‖²+‖g‖²`, `‖g‖² = ∑_{l>L}‖P_lf‖²`. `proposition2_2` with `p = 2`, `μ = σ`: `‖Q‖² ≤ C∫_E|Q|² ≤ 2C∫_E|f|²+2C‖g‖²`. Constant `2C+1`. (`‖·‖ₑ^p` with real `p = 2` against the natural power: `ENNReal.rpow_natCast`.)

### `corollary1_1`
```lean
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
              C * (∫⁻ u in E, ‖f u‖ₑ ^ 2 ∂(surface d) + ∑' l : {l : ℕ // L < l}, ‖P l‖ₑ ^ 2)
```

`exists_denseBound_of_le_harmonicMeasure`; `P l = (harmonicL2 d l).starProjection f` by uniqueness (`Submodule.eq_starProjection_of_mem_of_inner_eq_zero` or similar).

## Implementation notes
* Only `‖g‖² ≤ ∑_{l>L} ‖P_l f‖²` and `‖f‖² ≤ ‖Q‖² + ∑_{l>L} ‖P_l f‖²` are proved
  (`enorm_sq_tail_le`), by passing to the limit in finite Pythagorean identities.
* `P l = (harmonicL2 d l).starProjection f` is `Submodule.eq_starProjection_of_mem_orthogonal`.
