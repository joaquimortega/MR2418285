# M22 Main — `EquivalentNorms/Main.lean`
Depends on: all.

### `theorem1_5`
```lean
/-- **Theorem 1.5.** Let `μ` be a doubling measure on `𝕊^d` and `1 ≤ p < ∞`. A sequence of
sets is `L^p(μ)`-Logvinenko–Sereda if and only if it is `μ`-relatively dense. -/
theorem theorem1_5 (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) {D : ℝ≥0} {μ : Measure (Sph d)}
    [IsFiniteMeasure μ] (hμ : IsDoubling D μ) {E : ℕ → Set (Sph d)}
    (hE : ∀ L, MeasurableSet (E L)) : IsLogvinenkoSereda p μ E ↔ IsRelDense μ E
```
 (→) `proposition2_1` for each `L`, constants uniform. (←) `proposition2_2`.

### `isLogvinenkoSereda_congr`
```lean
/-- The Logvinenko–Sereda property does not depend on the exponent. -/
theorem isLogvinenkoSereda_congr (hd : 1 ≤ d) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) {D : ℝ≥0}
    {μ : Measure (Sph d)} [IsFiniteMeasure μ] (hμ : IsDoubling D μ) {E : ℕ → Set (Sph d)}
    (hE : ∀ L, MeasurableSet (E L)) : IsLogvinenkoSereda p μ E ↔ IsLogvinenkoSereda q μ E
```
 Twice Theorem 1.5.

### `theorem_introduction`
```lean
/-- **Theorem of the introduction.** For the surface measure and `L ≥ 1`, the comparison of the
`L^p` norms on `E_L` and on the sphere is equivalent to `inf h_z(E_L) > 0`, `1 - |z| = 1/L`. -/
theorem theorem_introduction (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) {E : ℕ → Set (Sph d)}
    (hE : ∀ L, MeasurableSet (E L)) :
    (∃ C : ℝ≥0, ∀ L, 1 ≤ L → LSBound p (surface d) C L (E L)) ↔
      ∃ α : ℝ, 0 < α ∧ ∀ L : ℕ, 1 ≤ L → ∀ z : EuclideanSpace ℝ (Fin (d + 1)),
        1 - ‖z‖ = 1 / (L : ℝ) → α ≤ harmonicMeasure z (E L)
```

Replace `E_0` by the sphere: `E'`. The left side is equivalent to `IsLogvinenkoSereda p σ E'` (for `L = 0`, `C ≥ 1`), to `IsRelDense σ E'` (Theorem 1.5, `exists_isDoubling_surface`), to the left side of `lemma1_7` (`univ` has density `1`), to the right side (`1-‖z‖ = 1/L ↔ ‖z‖ = 1-1/L`).

### `isLogvinenkoSereda_weightMeasure_iff`
```lean
/-- **Comparison of norms for `A_∞` weights** (end of Section 1): it holds for a weight `ω ≠ 0` of
the class `A_∞` if and only if the sequence is relatively dense for the surface measure. -/
theorem isLogvinenkoSereda_weightMeasure_iff (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) {w : Sph d → ℝ≥0}
    (hw : IsWeight w) (h : IsAInfty w) (h0 : weightMeasure w ≠ 0) {E : ℕ → Set (Sph d)}
    (hE : ∀ L, MeasurableSet (E L)) :
    IsLogvinenkoSereda p (weightMeasure w) E ↔ IsRelDense (surface d) E
```
 Theorem 1.5 for the doubling measure `ω dσ` (`IsAInfty.exists_isDoubling`; finite by `IsWeight`) and `isRelDense_weightMeasure_iff`.
