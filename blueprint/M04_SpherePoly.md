# M04 SpherePoly — `EquivalentNorms/SpherePoly.lean`
Depends on: M01, M03. Paper: "applying Bernstein's inequality to the polynomial restricted to a great circle".


## Definitions
```lean
/-- The vector `x` after a rotation by the angle `t` in the plane of `a` and `b`, from `a` towards
`b`. -/
def rotVec (a b : 𝔼 d) (t : ℝ) (x : 𝔼 d) : 𝔼 d :=
  x + Real.sin t • (inner ℝ x a • b - inner ℝ x b • a) +
    (Real.cos t - 1) • (inner ℝ x a • a + inner ℝ x b • b)
```
```lean
/-- The rotation by the angle `t` in the plane of `a` and `b`, on the sphere. -/
def rot {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : Sph d) : Sph d :=
  ⟨rotVec a b t x, by simp [norm_rotVec h]⟩
```
```lean
/-- The angular derivative `X_i ∂_j - X_j ∂_i`. -/
def angDeriv (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial (Fin (d + 1)) ℂ :=
  .X i * MvPolynomial.pderiv j q - .X j * MvPolynomial.pderiv i q
```
```lean
/-- The derivative along the rotations in the plane of `a` and `b`:
`∑_{i,j} a_i b_j (X_i ∂_j - X_j ∂_i)`. -/
def rotDeriv (a b : 𝔼 d) (q : MvPolynomial (Fin (d + 1)) ℂ) : MvPolynomial (Fin (d + 1)) ℂ :=
  ∑ i, ∑ j, .C ((a i * b j : ℝ) : ℂ) * angDeriv i j q
```

## Statements and proofs

### `evalSph_apply`
```lean
theorem evalSph_apply (q : MvPolynomial (Fin (d + 1)) ℂ) (u : Sph d) :
    evalSph d q u = MvPolynomial.eval (fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ)) q
```
 `MvPolynomial.aeval` into `C(Sph d, ℂ)` followed by evaluation at `u`: induction on `q` or `MvPolynomial.aeval` composed with the evaluation algebra homomorphism.

### `mem_polySpace`
```lean
theorem mem_polySpace {L : ℕ} {Q : C(Sph d, ℂ)} :
    Q ∈ polySpace d L ↔ ∃ q : MvPolynomial (Fin (d + 1)) ℂ, q.totalDegree ≤ L ∧ evalSph d q = Q
```
 `Submodule.mem_map`, `MvPolynomial.mem_restrictTotalDegree`.

### `polySpace_mono`
```lean
theorem polySpace_mono {L M : ℕ} (h : L ≤ M) : polySpace d L ≤ polySpace d M
```

### `one_mem_polySpace`
```lean
theorem one_mem_polySpace (L : ℕ) : (1 : C(Sph d, ℂ)) ∈ polySpace d L
```

### `mul_mem_polySpace`
```lean
theorem mul_mem_polySpace {L M : ℕ} {P Q : C(Sph d, ℂ)} (hP : P ∈ polySpace d L)
    (hQ : Q ∈ polySpace d M) : P * Q ∈ polySpace d (L + M)
```

### `pow_mem_polySpace`
```lean
theorem pow_mem_polySpace {L : ℕ} {P : C(Sph d, ℂ)} (hP : P ∈ polySpace d L) (k : ℕ) :
    P ^ k ∈ polySpace d (k * L)
```
 `totalDegree_mul`, `map_mul`; induction for powers.

### `exists_eq_const_of_mem_polySpace_zero`
```lean
/-- The elements of `Π_0` are the constants. -/
theorem exists_eq_const_of_mem_polySpace_zero {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d 0) :
    ∃ c : ℂ, ∀ u, Q u = c
```
 `totalDegree_eq_zero_iff_eq_C`.

### `exists_norm_eq`
```lean
/-- The sup norm is attained. -/
theorem exists_norm_eq (Q : C(Sph d, ℂ)) : ∃ u, ‖Q u‖ = ‖Q‖
```
 The sphere is compact and nonempty (no instance: `(NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype`): the continuous function `u ↦ ‖Q u‖` attains its maximum, and it is `‖Q‖` (`ContinuousMap.norm_le`, `norm_coe_le_norm`).

**Rotations.** `rotVec a b t x`: the component of `x` in the plane `(a,b)` is rotated, the orthogonal one is fixed.

### `norm_rotVec`
```lean
theorem norm_rotVec {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : 𝔼 d) :
    ‖rotVec a b t x‖ = ‖x‖
```
 With `α = ⟨x,a⟩`, `β = ⟨x,b⟩`, `rotVec x = x + p a + q b`, `p = (cos t - 1) α - sin t β`, `q = sin t α + (cos t - 1) β`; `‖x + pa + qb‖² = ‖x‖² + 2(pα + qβ) + p² + q² = ‖x‖²`.

### `rot_zero`
```lean
theorem rot_zero {a b : 𝔼 d} (h : IsONPair a b) (x : Sph d) : rot h 0 x = x
```

### `rot_add`
```lean
theorem rot_add {a b : 𝔼 d} (h : IsONPair a b) (s t : ℝ) (x : Sph d) :
    rot h (s + t) x = rot h s (rot h t x)
```
 Compute the coefficients on `a`, `b` with the addition formulas.

### `coe_rot_of_eq`
```lean
/-- The rotation moves `a` along the great circle of `a` and `b`. -/
theorem coe_rot_of_eq {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) {x : Sph d} (hx : (x : 𝔼 d) = a) :
    (rot h t x : 𝔼 d) = Real.cos t • a + Real.sin t • b
```
 `α = 1`, `β = 0`.

### `dist_rot_le`
```lean
theorem dist_rot_le {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : Sph d) :
    dist (rot h t x) x ≤ |t|
```
 `‖pa+qb‖² = p²+q² = (2 - 2 cos t)(α²+β²) ≤ t²`, by Bessel `α²+β² ≤ 1` and `1 - cos t ≤ t²/2`.

**Derivatives.**

### `totalDegree_angDeriv_le`
```lean
theorem totalDegree_angDeriv_le (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    (angDeriv i j q).totalDegree ≤ q.totalDegree
```
 `totalDegree (pderiv i q) ≤ totalDegree q - 1`, and `pderiv i q = 0` if `q` is constant. Not in Mathlib; `TauCeti.Algebra.MvPolynomial.PDeriv` has it (`totalDegree_pderiv_le`) but is not compiled in the store: prove it privately (`Finset.sup_le`, `coeff_pderiv`) or copy the short proof with a provenance line.

### `totalDegree_rotDeriv_le`
```lean
theorem totalDegree_rotDeriv_le (a b : 𝔼 d) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    (rotDeriv a b q).totalDegree ≤ q.totalDegree
```
 Sum of the previous ones.

### `isONPair_single`
```lean
/-- For `i ≠ j` the angular derivative belongs to a pair of vectors of the canonical basis. -/
theorem isONPair_single {i j : Fin (d + 1)} (hij : i ≠ j) :
    IsONPair (EuclideanSpace.single i (1 : ℝ) : 𝔼 d) (EuclideanSpace.single j 1)
```

### `rotDeriv_single`
```lean
theorem rotDeriv_single (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    rotDeriv (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) q = angDeriv i j q
```
 Orthonormality of the canonical basis; only one term of the sum is not zero.

### `hasDerivAt_evalSph_rot`
```lean
theorem hasDerivAt_evalSph_rot {a b : 𝔼 d} (h : IsONPair a b)
    (q : MvPolynomial (Fin (d + 1)) ℂ) (x : Sph d) (t : ℝ) :
    HasDerivAt (fun s ↦ evalSph d q (rot h s x)) (evalSph d (rotDeriv a b q) (rot h t x)) t
```

By `rot_add` it is enough to have the derivative at any `t` of the coordinates: `d/dt (rot h t x) = ⟨y,a⟩ b - ⟨y,b⟩ a` with `y = rot h t x`. Chain rule for polynomials: for a curve `γ` with derivatives `γ_k'`, `d/dt q(γ) = ∑_k γ_k' (∂_k q)(γ)` (induction on `q`: constants, sums, products with `X_k`). Finally `∑_k (⟨y,a⟩ b_k - ⟨y,b⟩ a_k) ∂_k q = ∑_{i,j} a_i b_j (y_i ∂_j q - y_j ∂_i q)`.

### `isTrig_evalSph_rot`
```lean
theorem isTrig_evalSph_rot {a b : 𝔼 d} (h : IsONPair a b) {q : MvPolynomial (Fin (d + 1)) ℂ}
    {L : ℕ} (hq : q.totalDegree ≤ L) (x : Sph d) : IsTrig L fun t ↦ evalSph d q (rot h t x)
```

Each coordinate of `rot h t x` is `A cos t + B sin t + C`, so it is `IsTrig 1`; a monomial of degree `k ≤ L` is `IsTrig k`; sums. (`MvPolynomial.as_sum`, `IsTrig.mul`, `IsTrig.mono`.)

### `norm_evalSph_rotDeriv_le`
```lean
/-- **Bernstein's inequality** on the sphere, with the constant `9`. -/
theorem norm_evalSph_rotDeriv_le {a b : 𝔼 d} (h : IsONPair a b)
    {q : MvPolynomial (Fin (d + 1)) ℂ} {L : ℕ} (hq : q.totalDegree ≤ L) :
    ‖evalSph d (rotDeriv a b q)‖ ≤ 9 * L * ‖evalSph d q‖
```

At `x`: `f(t) = q(rot h t x)` is `IsTrig L` and `|f| ≤ ‖evalSph q‖`, so `|f'(0)| ≤ 9 L ‖evalSph q‖`, and `f'(0) = (rotDeriv a b q)(x)`.

### `norm_evalSph_angDeriv_le`
```lean
/-- Bernstein's inequality for the angular derivatives. -/
theorem norm_evalSph_angDeriv_le (i j : Fin (d + 1)) {q : MvPolynomial (Fin (d + 1)) ℂ} {L : ℕ}
    (hq : q.totalDegree ≤ L) : ‖evalSph d (angDeriv i j q)‖ ≤ 9 * L * ‖evalSph d q‖
```
 If `i = j`, `angDeriv = 0`; otherwise `rotDeriv_single`.

### `norm_sub_le_of_mem_polySpace`
```lean
/-- A polynomial of degree `≤ L` is Lipschitz with constant `18 L ‖Q‖`. -/
theorem norm_sub_le_of_mem_polySpace (hd : 1 ≤ d) {L : ℕ} {Q : C(Sph d, ℂ)}
    (hQ : Q ∈ polySpace d L) (u v : Sph d) : ‖Q u - Q v‖ ≤ 18 * L * ‖Q‖ * dist u v
```

`θ = geoDist u v ≤ 2 dist u v`. With `b` of `exists_isONPair u v`, `f(t) = Q(rot h t u)`, `f(0) = Q u`, `f(θ) = Q v` (`coe_rot_of_eq`), `|f'| ≤ 9L‖Q‖`; mean value inequality: `|f(θ) - f(0)| ≤ 9L‖Q‖θ ≤ 18 L ‖Q‖ dist u v`.

## Implementation notes

* SIMPLIFICATION: in `hasDerivAt_evalSph_rot` the rotation is differentiated directly at every
  `t`, so `rot_add` is not used there.
* The bound on the degree of `X i * pderiv j q` uses `MvPolynomial.totalDegree_pderiv_le` of
  Tau Ceti, which is now compiled; there is no private copy of it.
* The powers and finite products of trigonometric polynomials needed for `isTrig_evalSph_rot` are
  private lemmas (`isTrig_pow`, `isTrig_prod`).
