# M16 Harmonics — `EquivalentNorms/Harmonics.lean`
Depends on: M04, M13a, `TauCeti.RingTheory.MvPolynomial.Harmonic`. Paper: §1, decomposition in spherical harmonics (quoted).


### `polySpace_eq_iSup`
```lean
/-- `Π_L` is the span of the spherical harmonics of degree at most `L`. -/
theorem polySpace_eq_iSup (d L : ℕ) : polySpace d L = ⨆ l ≤ L, harmonicSpace d l
```

`⊇`: homogeneous of degree `l ≤ L`. `⊆`: a polynomial of degree `≤ L` is a sum of homogeneous ones; Fischer decomposition (Tau Ceti): `p = ∑_k |x|^{2k}h_{l-2k}`, `h` harmonic; restrict to the sphere, `|x| = 1`.

### `sum_angDeriv_angDeriv`
```lean
/-- The angular Laplacian on harmonic homogeneous polynomials. -/
theorem sum_angDeriv_angDeriv {l : ℕ} {q : MvPolynomial (Fin (d + 1)) ℂ}
    (hq : q ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l) :
    ∑ i, ∑ j, angDeriv i j (angDeriv i j q) =
      MvPolynomial.C (-(2 * l * (l + d - 1)) : ℂ) * q
```

In `n = d+1` variables, `∑_{i,j}(X_i∂_j - X_j∂_i)² = 2(|X|²Δ - 𝓔² - (n-2)𝓔)`, `𝓔 = ∑X_i∂_i`. Expand with the Leibniz rule and commuting derivatives. On harmonic homogeneous polynomials of degree `l`: `Δ = 0`, `𝓔 = l` (Euler): `-2l(l+n-2) = -2l(l+d-1)`.

### `integral_evalSph_angDeriv`
```lean
/-- The integral of an angular derivative is zero. -/
theorem integral_evalSph_angDeriv (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    ∫ u, evalSph d (angDeriv i j q) u ∂(surface d) = 0
```

`i = j`: zero. Otherwise `t ↦ ∫q(rot h t u)dσ(u)` is constant (`measurePreserving_rot`), and its derivative at `0` is `∫angDeriv i j q dσ` (`hasDerivAt_evalSph_rot`, `rotDeriv_single`, differentiation under the integral, bounded derivative).

### `harmonicL2_isOrtho`
```lean
/-- Spherical harmonics of different degrees are orthogonal in `L²(σ)`. -/
theorem harmonicL2_isOrtho (hd : 1 ≤ d) {l m : ℕ} (hlm : l ≠ m) :
    harmonicL2 d l ⟂ harmonicL2 d m
```

For `f ∈ H_l`, `g ∈ H_m`, `ḡ` is the restriction of the conjugated polynomial, again in `H_m`. `angDeriv` is a derivation, so `∫(Df)ḡ = -∫f Dḡ`, and twice, `∑∫(D²f)ḡ = ∑∫f D²ḡ`: `l(l+d-1)⟨g,f⟩ = m(m+d-1)⟨g,f⟩`. The numbers are different for `l ≠ m`, `d ≥ 1`.

### `topologicalClosure_iSup_harmonicL2`
```lean
/-- The spherical harmonics span a dense subspace of `L²(σ)`. -/
theorem topologicalClosure_iSup_harmonicL2 (d : ℕ) :
    (⨆ l, harmonicL2 d l).topologicalClosure = ⊤
```

The polynomials are a star subalgebra of `C(Sph d,ℂ)` that separates points: dense by Stone–Weierstrass (`ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`); `C(Sph d,ℂ)` is dense in `L²` (`ContinuousMap.toLp_denseRange`); `polySpace_eq_iSup`.

### `hasSum_starProjection_harmonicL2`
```lean
/-- **Expansion in spherical harmonics**: `f = ∑ P_ℓ(f)` in `L²(σ)`. -/
theorem hasSum_starProjection_harmonicL2 (hd : 1 ≤ d) (f : Lp ℂ 2 (surface d)) :
    HasSum (fun l ↦ (harmonicL2 d l).starProjection f) f
```

`OrthogonalFamily` from `harmonicL2_isOrtho`, `IsHilbertSum.mkInternal` with the dense span, `IsHilbertSum.hasSum_linearIsometryEquiv_symm`: `f = ∑ w_l`, `w_l ∈ harmonicL2 d l`; by continuity of `starProjection` and orthogonality `P_l f = w_l`.

## Implementation notes

* `harmonicSpace` is defined in `Defs.lean` with Mathlib operations only; the proofs rewrite it with
  `harmonicSpace_eq_map` into the image of `MvPolynomial.harmonicSubmodule` of Tau Ceti.
* The orthogonality is first proved for the bilinear form `∫ p q dσ` (without conjugation) and then
  applied to the conjugate of one of the two polynomials.
