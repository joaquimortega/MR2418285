# M01 Geodesic — `EquivalentNorms/Geodesic.lean`
Depends on: `Defs`, `Doubling` (only the definition `MDoubling` and `measure_ball_le`). Paper: §1.1, Definitions 1.2, 1.4.

Write `θ = geoDist u v = arccos ⟨u,v⟩`. Since `‖u‖ = ‖v‖ = 1`, `geoDist u v = InnerProductGeometry.angle u v` (unfold `angle`; divide by `1*1`).


## Definitions
```lean
/-- An orthonormal pair of vectors of `ℝ^{d+1}`: an oriented great circle. -/
structure IsONPair (a b : 𝔼 d) : Prop where
  norm_left : ‖a‖ = 1
  norm_right : ‖b‖ = 1
  inner_eq_zero : inner ℝ a b = 0
```

## Statements and proofs

### `geoDist_nonneg`
```lean
theorem geoDist_nonneg (u v : Sph d) : 0 ≤ geoDist u v
```

### `geoDist_le_pi`
```lean
theorem geoDist_le_pi (u v : Sph d) : geoDist u v ≤ Real.pi
```

### `geoDist_comm`
```lean
theorem geoDist_comm (u v : Sph d) : geoDist u v = geoDist v u
```

### `geoDist_self`
```lean
theorem geoDist_self (u : Sph d) : geoDist u u = 0
```

`Real.arccos_nonneg`, `Real.arccos_le_pi`, `real_inner_comm`, `inner_self = 1`, `arccos 1 = 0`.

### `geoDist_triangle`
```lean
theorem geoDist_triangle (u v w : Sph d) : geoDist u w ≤ geoDist u v + geoDist v w
```

`InnerProductGeometry.angle_le_angle_add_angle` (Mathlib, `Geometry/Euclidean/Angle/Unoriented/TriangleInequality`).

### `continuous_geoDist`
```lean
theorem continuous_geoDist (u : Sph d) : Continuous (geoDist u)
```

Composition of `Real.continuous_arccos` with a continuous inner product. `isOpen_cap` follows (`isOpen_lt`).

### `inner_eq_one_sub`
```lean
theorem inner_eq_one_sub (u v : Sph d) :
    inner ℝ (u : 𝔼 d) (v : 𝔼 d) = 1 - dist u v ^ 2 / 2
```

`‖u-v‖² = 2 - 2⟨u,v⟩` (`norm_sub_sq_real`), `dist u v = ‖(u:E) - v‖` (`Subtype.dist_eq`, `dist_eq_norm`).

### `dist_eq_two_mul_sin`
```lean
/-- The chord of an arc. -/
theorem dist_eq_two_mul_sin (u v : Sph d) : dist u v = 2 * Real.sin (geoDist u v / 2)
```

`⟨u,v⟩ = cos θ` (`Real.cos_arccos`, |⟨u,v⟩| ≤ 1), so `dist² = 2 - 2 cos θ = 4 sin²(θ/2)`; both sides are nonnegative as `θ/2 ∈ [0, π/2]`.

### `dist_le_geoDist`
```lean
theorem dist_le_geoDist (u v : Sph d) : dist u v ≤ geoDist u v
```
 `sin x ≤ x` for `x ≥ 0` (`Real.sin_le`).

### `geoDist_le_two_mul_dist`
```lean
theorem geoDist_le_two_mul_dist (u v : Sph d) : geoDist u v ≤ 2 * dist u v
```

Jordan: `sin x ≥ (2/π) x` on `[0, π/2]` (`Real.mul_le_sin`), so `dist ≥ (2/π) θ ≥ θ/2`.

### `dist_le_two`
```lean
theorem dist_le_two (u v : Sph d) : dist u v ≤ 2
```
 From `sin ≤ 1`.

### `cap_subset_ball`
```lean
theorem cap_subset_ball (u : Sph d) (δ : ℝ) : cap u δ ⊆ ball u δ
```

### `ball_subset_cap`
```lean
theorem ball_subset_cap (u : Sph d) (δ : ℝ) : ball u δ ⊆ cap u (2 * δ)
```
 From the two inequalities.

### `exists_ball_eq_cap`
```lean
/-- Every ball of the chordal metric is a geodesic ball. -/
theorem exists_ball_eq_cap {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ', 0 < δ' ∧ ∀ u : Sph d, ball u δ = cap u δ'
```

If `δ > 2`, both are `univ`: take `δ' = 4 > π`. If `δ ≤ 2`, take `δ' = 2 arcsin(δ/2) ∈ (0, π]`: for `θ ∈ [0,π]`, `2 sin(θ/2) < δ ↔ θ/2 < arcsin(δ/2)` by strict monotonicity of `sin` on `[-π/2, π/2]` (`Real.lt_arcsin_iff_sin_lt` and its variants).

### `exists_cap_eq_ball`
```lean
/-- Every geodesic ball is a ball of the chordal metric. -/
theorem exists_cap_eq_ball {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ', 0 < δ' ∧ ∀ u : Sph d, cap u δ = ball u δ'
```

If `δ > π`, both are `univ` (`δ' = 3`). If `δ ≤ π`, `δ' = 2 sin(δ/2) > 0`.

### `scaledCap_zero`
```lean
theorem scaledCap_zero (u : Sph d) {r : ℝ} (hr : 0 < r) : scaledCap u r 0 = univ
```

### `scaledCap_eq_cap`
```lean
theorem scaledCap_eq_cap (u : Sph d) (r : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    scaledCap u r L = cap u (r / L)
```
 Unfold; `lt_div_iff₀`.

### `exists_isONPair`
```lean
/-- For `d ≥ 1` there is a great circle through any two points `u`, `v` (also if `v = ± u`). -/
theorem exists_isONPair (hd : 1 ≤ d) (u v : Sph d) : ∃ b : 𝔼 d, IsONPair (u : 𝔼 d) b ∧
    (v : 𝔼 d) = Real.cos (geoDist u v) • (u : 𝔼 d) + Real.sin (geoDist u v) • b
```

Let `c = cos θ = ⟨u,v⟩` and `w = v - c u`; `w ⟂ u` and `‖w‖² = 1 - c² = sin² θ`. If `sin θ ≠ 0`, `b = w / sin θ`. If `sin θ = 0`, then `w = 0`, and `b` is any unit vector orthogonal to `u`; it exists as `finrank E = d + 1 ≥ 2` (the orthogonal complement of `ℝ ∙ u` has dimension `d ≥ 1`, or use the pair of basis vectors).

### `exists_geoDist_eq`
```lean
/-- The point at geodesic distance `s` from `v` on an arc from `v` to `u`. -/
theorem exists_geoDist_eq (hd : 1 ≤ d) (u v : Sph d) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ geoDist v u) :
    ∃ y : Sph d, geoDist v y = s ∧ geoDist y u = geoDist v u - s
```

`exists_isONPair` for `v, u`: `u = cos θ v + sin θ b`, `θ = geoDist v u`. Take `y = cos s v + sin s b`. `⟨v,y⟩ = cos s`, `⟨y,u⟩ = cos s cos θ + sin s sin θ = cos(θ - s)`, with `s, θ - s ∈ [0,π]` (`Real.arccos_cos`).

### `exists_geoDist_eq_of_le_pi`
```lean
/-- There is a point at any prescribed geodesic distance `s ∈ [0, π]`. -/
theorem exists_geoDist_eq_of_le_pi (hd : 1 ≤ d) (u : Sph d) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ Real.pi) : ∃ y : Sph d, geoDist u y = s
```
 The same `y` with any `b` orthogonal to `u`.

### `IsDoubling.mDoubling`
```lean
/-- Doubling for geodesic balls gives doubling for chordal balls. -/
theorem IsDoubling.mDoubling {D : ℝ≥0} {μ : Measure (Sph d)} (h : IsDoubling D μ) :
    MDoubling (D ^ 2) μ
```

`μ(ball u 2r) ≤ μ(cap u 4r) ≤ D μ(cap u 2r) ≤ D² μ(cap u r) ≤ D² μ(ball u r)`.

### `MDoubling.isDoubling`
```lean
/-- Doubling for chordal balls gives doubling for geodesic balls. -/
theorem MDoubling.isDoubling {D : ℝ≥0} {μ : Measure (Sph d)} (h : MDoubling D μ) :
    IsDoubling (D ^ 2) μ
```

`μ(cap u 2δ) ≤ μ(ball u 2δ) ≤ D² μ(ball u δ/2) ≤ D² μ(cap u δ)`.

### `DenseBound.ball`
```lean
/-- Relative density in geodesic balls gives relative density in chordal balls. -/
theorem DenseBound.ball {D ρ : ℝ≥0} {μ : Measure (Sph d)} (hD : IsDoubling D μ) {r : ℝ}
    (hr : 0 < r) {L : ℕ} (hL : 1 ≤ L) {E : Set (Sph d)} (h : DenseBound μ r ρ L E) (u : Sph d) :
    ρ * μ (ball u (r / L)) ≤ D * μ (E ∩ ball u (r / L))
```

`ρ μ(ball u r/L) ≤ ρ μ(cap u 2r/L) ≤ D ρ μ(cap u r/L) ≤ D μ(E ∩ cap u r/L) ≤ D μ(E ∩ ball u r/L)`.

### `denseBound_of_ball`
```lean
/-- Relative density in chordal balls gives relative density in geodesic balls, with the double
radius. -/
theorem denseBound_of_ball {D ρ : ℝ≥0} {μ : Measure (Sph d)} (hD : IsDoubling D μ) {r : ℝ}
    (hr : 0 < r) {L : ℕ} (hL : 1 ≤ L) {E : Set (Sph d)}
    (h : ∀ u : Sph d, D * ρ * μ (ball u (r / L)) ≤ μ (E ∩ ball u (r / L))) :
    DenseBound μ (2 * r) ρ L E
```

`ρ μ(cap u 2r/L) ≤ D ρ μ(cap u r/L) ≤ D ρ μ(ball u r/L) ≤ μ(E ∩ ball u r/L) ≤ μ(E ∩ cap u 2r/L)`.

### `DenseBound.one_of_zero`
```lean
/-- For `L = 0` relative density is a statement on the whole sphere, and it is the same as relative
density for `L = 1` at a radius larger than `π`. -/
theorem DenseBound.one_of_zero {ρ : ℝ≥0} {μ : Measure (Sph d)} {r : ℝ} (hr : 0 < r)
    {E : Set (Sph d)} (h : DenseBound μ r ρ 0 E) : DenseBound μ 4 ρ 1 E
```

Both scaled caps are `univ`: `0 * θ < r`, and `1 * θ ≤ π < 4`.

### `DenseBound.two_mul`
```lean
/-- Doubling the degree and the radius does not change the caps. -/
theorem DenseBound.two_mul {μ : Measure (Sph d)} {r : ℝ} {ρ : ℝ≥0} {L : ℕ} {E : Set (Sph d)}
    (h : DenseBound μ r ρ L E) : DenseBound μ (2 * r) ρ (2 * L) E
```

`2L·θ < 2r ↔ L·θ < r` (cast of `2 * L`): the two scaled caps are equal.

### `isOpen_cap`
```lean
theorem isOpen_cap (u : Sph d) (δ : ℝ) : IsOpen (cap u δ)
```

Preimage of `(-∞,δ)` under a continuous function.

## Implementation notes

* The formula `dist² = 2 - 2⟨u, v⟩` is a private lemma used both for `dist_eq_two_mul_sin` and for
  `inner_eq_one_sub`.
* The unit vector orthogonal to `u` (`exists_unit_orthogonal`) and the inner product of two points
  of a great circle, `cos (s - t)` (`IsONPair.inner_circle`), are private lemmas shared by
  `exists_isONPair`, `exists_geoDist_eq` and `exists_geoDist_eq_of_le_pi`.
* New public lemma `ball_half_subset_cap : ball u (δ / 2) ⊆ cap u δ`, used in
  `MDoubling.isDoubling` and in M13.
* New public lemmas `nonempty_sph` (used in M04 and M19) and `finrank_orthogonal_sph` (the
  dimension of `u^⊥`, used here and in M13).
