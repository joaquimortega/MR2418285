# Quality pass (Tau Ceti filters)

Final pass (22 December 2026) on the finished formalization (tag `proved`), with the guide `GUIDE_quality.md`: five agents on disjoint groups of modules, and a last pass over the whole project.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `EquivalentNorms/`.
* The 19 main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The library builds without warnings with the Mathlib standard linter set (`weak.linter.mathlibStandardSet`, `unusedVariables.analyzeTactics`, `longFile = 1500`).
* `#lint in EquivalentNorms` (14 linters): 0 errors in 512 declarations, plus 316 automatically generated ones.
* No line is longer than 100 characters; the longest declaration has 79 lines (184 before the pass).
* `scripts/check_binders.py EquivalentNorms`: 0 numerals or variables of doubtful type.
* The statements quoted in `blueprint/Mxx_*.md` are those of the code.
* `lake comparator` accepts the 19 theorems (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by results of Mathlib, Tau Ceti or AnalysisToolkit, among others: polar coordinates and invariance of the surface measure, Tonelli for sections, Euler's limit formula for
  `(a+1)_n/n!`, derivatives and scaling of polynomials, cutoff functions, closed sets under weak limits, the dyadic sum in Lemma 1.7. `exact?` timed out on several statements, so other duplicates cannot be excluded.
  `homogeneousComponent_pderiv'` stays as an attributed private copy of a Tau Ceti lemma.
- **Q2, project duplicates.** One lemma each for: the upper bound of `σ(B(u, δ))` for all radii (`exists_surface_ball_le`), positivity of caps, the cosine of the geodesic distance, nonemptiness of the
  sphere, the absorption step, cancellation of powers in the `A_∞` inequalities, facts on rescaled measures.
- **Q3, hypotheses and imports.** See the table. The definitions import only Mathlib and one module of Tau Ceti. Unused imports were removed; whether each hypothesis can be weakened was not tested systematically.
- **Q4, proofs.** All the proofs of more than 80 lines were split into lemmas that state a mathematical step.
- **Q5, names and docstrings.** Every public declaration has a docstring, and the module docstrings say what is proved, how, and where it is in the paper.
- **Q6, blueprint.** Section "Implementation notes" in the documents, with the differences between the final proofs and the plan.

Public statements that differ from the scaffold that was reviewed (tag `scaffold-reviewed`):

| Declaration | Change |
|---|---|
| `exists_growth` (Growth) | `[IsFiniteMeasure μ]` dropped |
| `exists_rpow_bound` (Iteration) | `MeasurableSet E` dropped in the conclusion |
| `MDoubling.lintegral_indicator_div_measure_ball_le` (Doubling) | `0 < s` dropped |
| `exists_lintegral_shell_le` (HarmonicExtension), `exists_lintegral_compl_lueckingSet_le` (Sufficiency) | `0 < r` dropped |
| `measure_zeroSet_eq_zero` (ZeroSet) | locally finite measure instead of finite |
| `harmonicSpace` (Defs) | same space, written with Mathlib only (`harmonicSpace_eq_map`) |
