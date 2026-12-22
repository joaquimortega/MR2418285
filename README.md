# Formalization of Marzo–Ortega-Cerdà, *Equivalent norms for polynomials on the sphere* (2008)

A Lean 4 / Mathlib formalization of

> J. Marzo, J. Ortega-Cerdà, *Equivalent norms for polynomials on the sphere*, Int. Math. Res. Not. IMRN **2008**, rnm154, 18 pp. MR2418285.

Page numbers are those of the published version. The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

`Π_L` is the space of spherical harmonics of degree at most `L` on the sphere `𝕊^d` (here `polySpace d L`, the restrictions of the polynomials of degree
at most `L`). The paper describes the sequences of sets `E_L ⊂ 𝕊^d` such that `∫ |Q|^p dμ ≤ C ∫_{E_L} |Q|^p dμ` for all `Q ∈ Π_L` and all `L`, with a constant
that does not depend on `L`, when `μ` is a doubling measure.

| Paper | Lean (namespace `ENS`) |
|---|---|
| **Theorem of the introduction**: for the surface measure, the comparison of norms holds iff the harmonic measure of `E_L` is bounded below on `\|z\| = 1 - 1/L` | `theorem_introduction` |
| **Theorem 1.5**: for a doubling `μ` and `1 ≤ p < ∞`, `(E_L)` is `L^p(μ)`-Logvinenko–Sereda iff it is `μ`-relatively dense; so the property does not depend on `p` | `theorem1_5`, `isLogvinenkoSereda_congr` |
| **Corollary 1.1**, an uncertainty principle | `corollary1_1` |
| **Lemma 1.7**: relative density and harmonic measure | `lemma1_7` |
| Inequality (4), growth of doubling measures, for radii up to `π`; it fails without this restriction | `exists_growth`, `growth_printed_false` |
| **Proposition 2.1** (necessity, `0 < p < ∞`) and **Proposition 2.2** (sufficiency), with the dependence of the constants | `proposition2_1`, `proposition2_2` |
| **Theorem 3.1**: relatively dense sets are norming for the uniform norm; the converse fails | `theorem3_1`, `theorem3_1_converse_false` |
| **Corollary 3.3**: the weighted uniform norm, weights in `RH_∞` | `corollary3_3`, `corollary3_3_sup` |
| The classes `A_∞` and `RH_∞` (pp. 5–6, 15) | `isAInfty_iff_isAInftyRev`, `IsRHInfty.isAInfty`, `isRHInfty_iff_forall_reverseHolder`, `isRelDense_weightMeasure_iff`, `isLogvinenkoSereda_weightMeasure_iff` |
| Szegő's upper bound (3) for Jacobi polynomials (quoted in the paper) | `exists_abs_eval_cos_jacobiPoly_le` |

All definitions used in these statements are in [`EquivalentNorms/Defs.lean`](EquivalentNorms/Defs.lean).

**No hypotheses from the literature.** The results that the paper quotes and uses are proved here too: Szegő's bound, Bernstein's inequality for trigonometric
polynomials (without the sharp constant), the regularization of doubling measures of F. Dai, the growth of the means of harmonic polynomials (Marzo), the
equivalence of the two forms of `A_∞`, and the decomposition in spherical harmonics.

**Not formalized**: quoted facts and remarks that no proof uses. They are listed in section 5 of [`NOTEBOOK.md`](NOTEBOOK.md).

## What the formalization found

Theorem 1.5, Propositions 2.1 and 2.2, Lemma 1.7 and Theorem 3.1 are correct for `L ≥ 1`. [`NOTEBOOK.md`](NOTEBOOK.md) has 16 entries on errors and gaps; the main ones:

- **Gap in Proposition 2.2** (1): the zero set of the limit function need not be a submanifold. It is null for doubling measures because each of its points is a porous point.
- **Gap in Proposition 2.2** (2): the degrees `L_n` may stay bounded, and then the limit surface is a sphere, not a plane.
- **Inequality (4)** (4): the lower bound holds only for radii up to `π`.
- **Corollary 3.3** (8, 11): with `RH_∞` defined almost everywhere the statement needs the essential supremum, and the estimate (17) of the good caps has to be replaced.
- **Remark on `A_1`** (14): `1/ω ∈ RH_∞` does not imply `ω ∈ A_1`.

A corrected version of the paper is [`fixed/equivalent_norms_fixed.pdf`](fixed/equivalent_norms_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 19 theorems are accepted by
[comparator](https://github.com/leanprover/comparator) against the self-contained file [`EquivalentNormsChallenge.lean`](EquivalentNormsChallenge.lean)
(see [`comparator/README.md`](comparator/README.md)). The library (10715 lines, 26 files) builds without warnings with the Mathlib standard linter set;
see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, and the library `AnalysisToolkit` `v0.2.0` (private repository
`joaquimortega/AnalysisToolkit`, which fixes the versions of the other two).

```sh
lake exe cache get
lake build EquivalentNorms
```

## Repository

| Path | Content |
|---|---|
| `EquivalentNorms/` | the formalization, one file per module (table in `blueprint/README.md`) |
| `EquivalentNormsChallenge.lean`, `EquivalentNormsSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, changes and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
