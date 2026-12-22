# Blueprint: Equivalent norms for polynomials on the sphere (MR2418285)
Paper: J. Marzo, J. Ortega-Cerdà, IMRN 2008, rnm154. One document per Lean module; statements are those of `EquivalentNorms/*.lean`.
Proofs follow the paper; the changes and their reasons are in `NOTEBOOK.md`.

| Doc | Module | Content | Paper |
|---|---|---|---|
| – | Defs | definitions | §1, §3 |
| M01 | Geodesic | geodesic and chordal metric, caps | §1.1 |
| M02 | Doubling | doubling measures, kernels | (4) |
| M03 | TrigPoly | trigonometric polynomials, Bernstein | quoted |
| M04 | SpherePoly | Π_L, rotations, Bernstein on great circles | quoted |
| M05 | Jacobi | P_n^{(1+λ,λ)}: values, maximum, Szegő's bound | (3), quoted |
| M06 | Peak | powers of the reproducing kernel | Prop. 2.1 |
| M07 | Necessity | Proposition 2.1 | §2 |
| M08 | Regularization | Dai, Cor. 3.4 and Lemma 4.6; L^p Bernstein | quoted in Prop. 2.2 |
| M09 | HarmonicExtension | harmonic extension; Marzo [7, Cor. 4.3] | quoted in Prop. 2.2 |
| M10 | ZeroSet | zeros of harmonic functions are null for doubling measures | end of Prop. 2.2, gap repaired |
| M11 | BlowUp | normal families, weak limits, inequality (9) | Prop. 2.2 |
| M12 | Sufficiency | Luecking's set, Proposition 2.2 | §2 |
| M13a | Surface | σ(B(u,δ)) ∼ δ^d, invariance | – |
| M13 | Slicing | great circles through a point | Thm 3.1 |
| M14 | Uniform | (14), Theorem 3.1, converse false | §3 |
| M15 | Iteration | self-improvement of A_∞ | Stein V.1.7, quoted |
| M16 | Harmonics | spherical harmonics, orthogonality, density | §1, quoted |
| M17 | PoissonKernel | Lemma 1.7 | §1 |
| M18 | Uncertainty | Corollary 1.1 | §1 |
| M19 | Growth | inequality (4) | (4) |
| M20 | Weights | A_∞, RH_∞ | Def. 1.6, 3.2 and remarks |
| M21 | WeightedUniform | Corollary 3.3 | §3 |
| M22 | Main | Theorem 1.5, theorem of the introduction | §1 |

Import order: Defs → Doubling → Geodesic → (Growth) ; TrigPoly, Geodesic → SpherePoly → Surface → {Slicing, PoissonKernel, Harmonics}; Jacobi, SpherePoly → Peak → {Necessity, Regularization}; Surface → Regularization;
Harmonics, Regularization → HarmonicExtension; Geodesic → ZeroSet → BlowUp; BlowUp, HarmonicExtension → Sufficiency → Uncertainty; Slicing → Uniform; Iteration, Slicing → Weights; {Regularization, Uniform, Weights} → WeightedUniform → Main.
