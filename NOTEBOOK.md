# Notebook: Equivalent norms for polynomials on the sphere (MR2418285)

Pages refer to the published PDF (IMRN 2008, rnm154). "Corrected in `fixed/`" marks what changes in the corrected version.

## 1. Errors and gaps in the paper
1. **Proposition 2.2, last step (gap, repaired).** The proof says that the support of the limit measure lies in a real analytic submanifold and that a doubling measure does not charge it. The zero set of a harmonic function on the sphere or plane need not be a submanifold, and doubling measures may charge rectifiable curves, so more is needed than smoothness. Repair (module ZeroSet): each zero of a real analytic function that is not identically zero is a *porous point* of the zero set (look at the first nonzero homogeneous Taylor term). By the Besicovitch density theorem and doubling, the zero set is null.
2. **Proposition 2.2, blow-up.** The degrees `L_n` of the contradicting sequence may stay bounded. Then the rescaled spheres do not flatten, and the limit surface is a sphere `2⟨y,N⟩ + κ|y|² = 0`, `κ = lim r/L_n`, not a plane. The proof here treats all `κ ≥ 0` together.
3. **Proposition 2.2, mass at the boundary.** The limit of the measures on `E_n ∩ B(z_n, r/L_n)` may charge the boundary of the unit ball, so the functions `f_n` must converge uniformly up to it. For this the mean in the definition of the set `A` is taken over the ball of radius `2r/L`.
4. **Inequality (4).** The lower bound is false for `r > π`, where the balls are the whole sphere (`growth_printed_false`). It holds for `r ≤ π`. Later in the text the exponents `γ` and `1/γ` are interchanged.
5. **Proposition 2.1, order of the constants.** The implicit constants depend on the power `ℓ`, so `ℓ` must be chosen first (from the doubling constant), then `r`, then `R`.
6. **Lemma 1.7.** The dyadic sum is `∑ 2^{-j}`, not `∑ 2^{-dj}`.
7. **`L = 0`.** `r/L` and `1 - 1/L` make no sense for `L = 0`, and the theorem of the introduction fails if `E_0 = ∅` and `L = 0` is allowed. It is stated for `L ≥ 1`. In Definition 1.4 the ball for `L = 0` is the whole sphere.
8. **Corollary 3.3.** The class `RH_∞` is defined by an inequality almost everywhere, so the statement needs the essential supremum. With the inequality at every point it is true for the supremum (`corollary3_3_sup`). The constants must be chosen in the order `δ`, constant of Theorem 3.1, `ε`.
9. **After Definition 3.2.** The exponent in the reverse Hölder inequality is `1/s`.
10. **Remark after Definition 1.6.** The equivalence of the two relative densities needs `ω ≠ 0`.

## 2. Changes with respect to the paper
* (3) is only used as an upper bound; this bound is proved from the differential equation (Sonin's functions).
* Proposition 2.1: for a given `L` the test function is a power `M` of the kernel of degree `⌊L/M⌋`; the paper passes through `E_{ℓL}, E_{ℓL+1}, …`.
* Theorem 3.1: Bernstein's inequality without the sharp constant, so `1 - 1/(16L)` in place of `1 - 1/(4L)`.
* Constants depend only on `d`, `p`, `r`, `ρ` and the doubling constant, for one set and one degree; the statements for sequences follow.

## 3. Quoted results that are proved here
Szegő's upper bound (3); Bernstein (non-sharp); Dai, Corollary 3.4 and Lemma 4.6 for doubling measures; Marzo [7], Corollary 4.3; Stein V.1.7 (both forms of `A_∞`); decomposition in spherical harmonics.

## 4. Simplifications (not used in the formalization)
* *Peaks.* Powers of the Fejér kernel in `⟨u,z⟩` peak at scale `1/L` just as well as the Jacobi polynomials, with no asymptotics.
* *Proposition 2.2 without compactness.* For a polynomial with `|Q J_z| ≤ 1` there is a quantitative estimate of the sublevel sets: a chain of angular derivatives, one of which is large, shows that the set where `|Q|` is small is porous at scales between `t/L` and `1/L`; a doubling measure gives it a small proportion. This gives explicit constants and all `p > 0`.
* *Theorem 3.1 and Corollary 3.3* follow from the same estimate directly.

## 5. Not formalized
* The identification of the reproducing kernel `K_L = κ P_L^{(1+λ,λ)}` (not used in proofs), the remark `RH_∞ ⊊ ⋂ RH_s`, and remarks that compare with other papers.
