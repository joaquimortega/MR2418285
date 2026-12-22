# M07 Necessity — `EquivalentNorms/Necessity.lean`
Depends on: M02, M06, `Regularization` is not needed. Paper: Proposition 2.1.


### `exists_dense_ball_of_lsBound`
```lean
/-- **Proposition 2.1** for one set and one degree, in chordal balls. -/
theorem exists_dense_ball_of_lsBound (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D C : ℝ≥0) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      MDoubling D μ → ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d), LSBound p μ C L E →
        ∀ u : Sph d, ρ * μ (ball u (r / L)) ≤ μ (E ∩ ball u (r / L))
```

If `μ = 0` the claim is trivial. Order of the choices: `m`, `M`, `C_J`, `a`, `R` (the paper chooses `ℓ` last, but the implicit constants depend on `ℓ`; NOTEBOOK).
1. `m ∈ ℕ` with `2D ≤ 2^m`. `M ∈ ℕ` with `Mp ≥ m + 1`. `C_J` from `exists_peak d M`. `J = J_z ∈ Π_L`.
2. Lower bound near `z`: by `norm_sub_le_of_mem_polySpace`, `|J(v) - 1| ≤ 18 L dist v z ≤ 1/2` on `B(z, a/L)`, `a = 1/36`. So `2^{-p} μ(B(z,a/L)) ≤ ∫ |J|^p dμ ≤ C ∫_E |J|^p dμ` (hypothesis).
3. Let `R ≥ 1` (a power of `2`, `R = 2^k`). `∫_E |J|^p ≤ μ(E ∩ B(z,R/L)) + ∫_{dist ≥ R/L} |J|^p dμ` as `|J| ≤ 1`.
4. Dyadic bands: on `dist v z ≥ R/L`, `|J|^p ≤ C_J^p (1+L dist)^{-Mp} ≤ C_J^p (1+R)^{-1} (1+L dist)^{-m}`; `AnalysisToolkit.lintegral_one_add_dist_div_rpow_le` with `ρ = 1/L`, `B = μ(B(z,1/L))`, `q = D` (this lemma is the sum over dyadic bands of the paper): `∫ (1+L dist)^{-m} dμ ≤ (1+2D) μ(B(z,1/L))`. And `μ(B(z,1/L)) ≤ D^6 μ(B(z,a/L))` as `1 ≤ 2^6/36`.
5. So `2^{-p}μ(B(z,a/L)) ≤ C μ(E∩B(z,R/L)) + C C_J^p (1+2D) D^6 (1+R)^{-1} μ(B(z,a/L))`. Take `R` so large that the last factor is `≤ 2^{-p}/2`. As `μ(B(z,a/L)) < ∞`, `μ(B(z,a/L)) ≤ 2^{p+1} C μ(E∩B(z,R/L))`.
6. `μ(B(z,R/L)) ≤ D^{k+6} μ(B(z,a/L))`. Result with `r = R`, `ρ = (2^{p+1} (C+1) (D+1)^{k+6})⁻¹`.

### `proposition2_1`
```lean
/-- **Proposition 2.1**, quantitative: if `∫ |Q|^p dμ ≤ C ∫_E |Q|^p dμ` for all `Q ∈ Π_L`, then
`μ(E ∩ B(u, r/L)) ≥ ρ μ(B(u, r/L))` for all `u`, where `r` and `ρ` depend only on `d`, `p`, `C` and
the doubling constant. -/
theorem proposition2_1 (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (D C : ℝ≥0) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      IsDoubling D μ → ∀ (L : ℕ) (E : Set (Sph d)), LSBound p μ C L E →
        DenseBound μ r ρ L E
```

`L ≥ 1`: `μ` is `MDoubling (D²)`; apply 1 and `denseBound_of_ball` (`r` doubled, `ρ` divided by `D + 1`). `L = 0`: the scaled cap is `univ`; the constant `1 ∈ Π_0` gives `μ(univ) ≤ C μ(E)`; so `ρ ≤ (C+1)⁻¹` is enough. Take the minimum of the two `ρ`.

## Implementation notes

* No case `μ = 0` is needed.
* Step 5: the absorption is done in `ℝ≥0∞`, cancelling the finite term `(2^{-p}/2) μ(B(z, a/L))`.
* The final constant is `ρ = (2^{-p}/2) / ((C + 1) (D + 1)^{k+6})`.
