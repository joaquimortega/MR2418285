# M13a Surface — `EquivalentNorms/Surface.lean`
Depends on: M01, M04. Paper: used without comment.


### `exists_surface_ball_bounds`
```lean
/-- **Size of the balls**: `σ(B(u, δ))` is comparable to `δ^d`. -/
theorem exists_surface_ball_bounds (hd : 1 ≤ d) : ∃ c C : ℝ≥0, 0 < c ∧ ∀ (u : Sph d) (δ : ℝ),
    0 < δ → δ ≤ 2 → c * ENNReal.ofReal (δ ^ d) ≤ surface d (ball u δ) ∧
      surface d (ball u δ) ≤ C * ENNReal.ofReal (δ ^ d)
```

`toSphere_apply'`: `σ(A) = (d+1) vol((0,1)·A)`. A linear isometry `T` with `Te₀ = u` preserves `vol` and maps `(0,1)·B(e₀,δ)` to `(0,1)·B(u,δ)`: let `u = e₀` (`T` a reflection: `Submodule.reflection_sub`). (Do not use `toSphereBallBound…`: it only gives `δ^{d+1}`.)
Upper bound: if `x = tv`, `‖v-e₀‖ < δ`, then `|x_i| < δ` for `i ≥ 1` and `|x_0| < 1`: a box of volume `2(2δ)^d`.
Lower bound: let `1/4 < x_0 < 1/2`, `|x_i| < δ/(16 d)` for `i ≥ 1`. Let `w = x - x_0e₀`, `‖w‖ ≤ δ/16`. `‖x‖ < 1`, and `v = x/‖x‖` has `‖v - e₀‖ ≤ 2‖x/x_0 - e₀‖ = 2‖w‖/x_0 ≤ δ/2 < δ`. The box has volume `¼(δ/(8d))^d`. (`EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp` or `PiLp.volume_preserving_ofLp`, `Real.volume_pi_Ioo`.)

### `surface_ne_zero`
```lean
theorem surface_ne_zero (d : ℕ) : surface d ≠ 0
```
 `Measure.toSphere_ne_zero` or the lower bound; also `d = 0`.

### `exists_mDoubling_surface`
```lean
theorem exists_mDoubling_surface (hd : 1 ≤ d) : ∃ D : ℝ≥0, MDoubling D (surface d)
```

`r ≤ 1`: `σ(B(u,2r)) ≤ C2^dr^d ≤ (C2^d/c)σ(B(u,r))`. `r > 1`: `σ(univ) ≤ (σ(univ)/c)σ(B(u,1))`.

### `exists_isDoubling_surface`
```lean
/-- The surface measure is doubling. -/
theorem exists_isDoubling_surface (hd : 1 ≤ d) : ∃ D : ℝ≥0, IsDoubling D (surface d)
```
 `MDoubling.isDoubling`.

### `measurePreserving_rot`
```lean
/-- The surface measure is invariant under rotations. -/
theorem measurePreserving_rot {a b : EuclideanSpace ℝ (Fin (d + 1))} (h : IsONPair a b) (t : ℝ) :
    MeasurePreserving (rot h t) (surface d) (surface d)
```

`rot` is the restriction of a linear isometry `T` of `E` (`norm_rotVec`, linearity); `(0,1)·T(A) = T((0,1)·A)`, and `T` preserves `vol` (`LinearIsometryEquiv.measurePreserving`).

### `surface_singleton`
```lean
/-- The surface measure has no atoms. -/
theorem surface_singleton (hd : 1 ≤ d) (u : Sph d) : surface d {u} = 0
```
 `σ{u} ≤ σ(B(u,δ)) ≤ Cδ^d → 0`.

## Implementation notes

* A linear isometry preserves `σ` by `LinearIsometryEquiv.map_toSphere` of Tau Ceti. This gives
  both `measurePreserving_rot` and the independence of `σ(B(u, δ))` of the centre.
* `surface_singleton` is `MeasureTheory.Measure.toSphere_singleton` of Tau Ceti; the limit `δ → 0`
  is not used.
* The lower bound for the cone is split into `norm_sub_smul_single_le` (the box is close to the
  axis), `norm_inv_norm_smul_sub_le` (normalisation, from
  `NormedSpace.dist_normalize_le_two_mul_dist` of Tau Ceti) and `box_subset_cone`.
* Mathlib's `Measure.toSphereBallBound` is not used: its exponent is `d + 1` instead of `d`.
