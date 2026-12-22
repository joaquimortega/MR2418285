# Notebook: Equivalent norms for polynomials on the sphere (MR2418285)

Pages refer to the published PDF (IMRN 2008, rnm154). "Corrected in `fixed/`" marks what changes in the corrected version.

## 1. Errors and gaps in the paper
1. **Proposition 2.2, last step (gap, repaired).** The proof treats only the case in which the limit measure lies on a real analytic submanifold ("the worst case"). The zero set of a real analytic function may be singular, and the reduction to submanifolds (for example by a stratification of analytic sets) is not given. Here it is avoided (module ZeroSet): each zero of a real analytic function that is not identically zero is a *porous point* of the zero set (look at the first nonzero homogeneous Taylor term), and by the Besicovitch density theorem and doubling the zero set is null.
2. **Proposition 2.2, blow-up.** The degrees `L_n` of the contradicting sequence may stay bounded. Then the rescaled spheres do not flatten, and the limit surface is a sphere `2⟨y,N⟩ + κ|y|² = 0`, `κ = lim r/L_n`, not a plane. The proof here treats all `κ ≥ 0` together.
3. **Proposition 2.2, mass at the boundary.** The limit of the measures on `E_n ∩ B(z_n, r/L_n)` is not excluded from charging the boundary of the unit ball, so the functions `f_n` must converge uniformly up to it. The simplest remedy, used here, is to take the mean in the definition of the set `A` over the ball of radius `2r/L`; nothing else in the argument changes.
4. **Inequality (4).** The lower bound cannot hold with uniform constants as `r → ∞`, since the balls are the whole sphere for `r > π` (`growth_printed_false`). It holds for `r ≤ π`. On p. 8 the exponents `γ` and `1/γ` are interchanged twice (`R^γ/L^{γ+pℓ}` and `μ(B(N,r/L)) ≥ (r/L)^{1/γ}`).
5. **Proposition 2.1, order of the constants.** The constants hidden in `≲`, and `r`, depend on the power `ℓ`, but the paper chooses `ℓ` after `r` and `R`. Here `ℓ` is chosen first (from the doubling constant), then `r`, then `R`.
6. **Lemma 1.7.** The dyadic sum is `∑ 2^{-j}`, not `∑ 2^{-dj}` (harmless). The numerator of the bound for `P(|x|N,u)` is `2/L - 1/L²`, not `2/L - 1/L`.
7. **`L = 0`.** `r/L` and `1 - 1/L` make no sense for `L = 0`, and the theorem of the introduction fails if `E_0 = ∅` and `L = 0` is allowed. It is stated for `L ≥ 1`. In Definition 1.4 the ball for `L = 0` is the whole sphere.
8. **Corollary 3.3.** The class `RH_∞` is defined by an inequality almost everywhere, so the statement needs the essential supremum. Counterexample to the printed form: `ω = 1` except `ω(x_n) = n` on a sequence of points, `E_L = 𝕊^d ∖ {x_n}`, `Q = 1`. With the inequality at every point it is true for the supremum (`corollary3_3_sup`). The constants must be chosen in the order `δ`, constant of Theorem 3.1, `ε`.
9. **After Definition 3.2.** The exponent in the reverse Hölder inequality is `1/s`.
10. **Remark after Definition 1.6.** The equivalence of the two relative densities needs `ω ≠ 0`.
11. **Corollary 3.3, density of `E*_L` (p. 16).** Inequality (17) is not justified, as the bad caps can leave `B(u, r/L)`, and (16) and (17) do not combine: (16) has `σ(B(u, r/2L))` on the left and (17) bounds the bad caps by `(1-ϱ/2)σ(B(u, r/L))`, which can be larger; also the caps of `V_g(u)` need not lie in `B(u, r/L)`. The idea is right: the bad caps contain only a proportion `C_d δ` of `E_L`, so at least half of `E_L ∩ B(u, r/L)` lies in `E*_L`. This is what is proved (`exists_denseBound_goodCaps`).
12. **Theorem 3.1, slicing (p. 14).** The density is `|sin θ|^{d-1}`, not `sin^{d-1} θ`, as `θ` takes negative values. The formalization uses arcs that start at `N` (`0 < θ < r/L`).
13. **Misprints.** P. 12: `γ_n(x + (α,α)ν_x)` should be `(-α,α)`. P. 17: "there exists `u ∈ V_g`" should be `v ∈ V_g`, and constants are missing in the last display. P. 8: `(C(μ)/2^{α+λ})^j` should be `(C(μ)/2^{(d+1)ℓp/2})^j`.
14. **Remark on `A_1` (p. 13).** "`ω ∈ A_1` if and only if `1/ω ∈ RH_∞`" is true only from left to right: `d(u,N)^a`, `a ≥ d`, is in `RH_∞` and its inverse is not integrable. The remark is not used.
15. **P. 12, doubling of `γ_n`.** `B(y_j, 5α/4)` is not contained in the band `|η| < α`; one more doubling, to the radius `5α/8`, repairs it. This step is replaced here (see 1).
16. **P. 14, `d = 1`.** `max_{𝕊¹}|q| ≤ C max_{|x|=1-1/L}|q|` can fail for `L = 1` (`q(z) = z`). The point `1 - 1/(4L)` used for `d > 1` avoids it.

## 2. Changes with respect to the paper
* (3) is only used as an upper bound; this bound is proved from the differential equation (Sonin's functions).
* Proposition 2.1: for a given `L` the test function is a power `M` of the kernel of degree `⌊L/M⌋`; the paper passes through `E_{ℓL}, E_{ℓL+1}, …`.
* Proposition 2.2: inequality (9) is applied to `M = QR`, and `R^p ∼ μ_L` is used only at the end; the monotonicity of the means comes from the Poisson kernel instead of the subharmonicity of `|h|^p`.
* Propositions 2.1, 2.2 and Theorem 1.5 hold for arbitrary sets `E_L` (with the outer measure), so measurability is not assumed.
* Theorem 3.1: Bernstein's inequality without the sharp constant, so `1 - 1/(16L)` in place of `1 - 1/(4L)`.
* Constants depend only on `d`, `p`, `r`, `ρ` and the doubling constant, for one set and one degree; the statements for sequences follow.

## 3. Quoted results that are proved here
Szegő's upper bound (3); Bernstein (non-sharp); Dai, Corollary 3.4 and Lemma 4.6 for doubling measures; Marzo [7], Corollary 4.3; Stein V.1.7 (both forms of `A_∞`); decomposition in spherical harmonics.

## 4. Simplifications (not used in the formalization)
* *Peaks.* Powers of the Fejér kernel in `⟨u,z⟩` peak at scale `1/L` just as well as the Jacobi polynomials, with no asymptotics.
* *Proposition 2.2 without compactness.* For a polynomial with `|Q J_z| ≤ 1` there is a quantitative estimate of the sublevel sets: a chain of angular derivatives, one of which is large, shows that the set where `|Q|` is small is porous at scales between `t/L` and `1/L`; a doubling measure gives it a small proportion. This gives explicit constants and all `p > 0`.
* *Theorem 3.1 and Corollary 3.3* follow from the same estimate directly.

## 5. Not formalized
Quoted facts and remarks that no proof uses: the Euclidean Logvinenko–Sereda theorem (p. 1); the formula `K_L = κ P_L^{(1+λ,λ)}` for the reproducing kernel (p. 3; the proofs use the Jacobi polynomials directly); doubling does not imply `A_∞` (p. 5); the equivalence of the two densities fails for general doubling measures (p. 6); the remark on simpler test polynomials (p. 9); the remark on `A_1` (p. 13, see 14); `RH_∞ ⊊ ⋂ RH_s` (p. 15).
