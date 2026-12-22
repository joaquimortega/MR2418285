# M17 PoissonKernel — `EquivalentNorms/PoissonKernel.lean`
Depends on: M01, M13a. Paper: Lemma 1.7.


### `norm_smul_sub_sq`
```lean
/-- The Poisson kernel at `x = s z`, in terms of the chordal distance. -/
theorem norm_smul_sub_sq (s : ℝ) (z u : Sph d) :
    ‖s • (z : EuclideanSpace ℝ (Fin (d + 1))) - (u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      (1 - s) ^ 2 + s * dist z u ^ 2
```
 `s²+1-2s⟨z,u⟩ = (1-s)²+2s(1-⟨z,u⟩)` and `‖z-u‖² = 2(1-⟨z,u⟩)`.

### `exists_le_harmonicMeasure`
```lean
/-- **Lemma 1.7**, first half, for one set and one degree. -/
theorem exists_le_harmonicMeasure (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ α : ℝ, 0 < α ∧ ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d),
      DenseBound (surface d) r ρ L E → ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        ‖x‖ = 1 - 1 / (L : ℝ) → α ≤ harmonicMeasure x E
```

`s = 1-1/L ∈ [0,1)`, `x = sz` (any `z` if `x = 0`). With `B = B(z,r/L)` (chordal; `DenseBound.ball`), on `B` `‖x-u‖² ≤ (1+r²)/L²`, and `1-s² ≥ 1/L`: the kernel is `≥ (1+r²)^{-(d+1)/2}L^d`. So `h_x(E) ≥ cL^dσ(E∩B) ≥ cρ'L^dσ(B) ≥ cρ'L^d c'min(r/L,2)^d ≥ α`.

### `exists_denseBound_of_le_harmonicMeasure`
```lean
/-- **Lemma 1.7**, second half, for one set and one degree: `r` and `ρ` depend only on `d` and
`α`. -/
theorem exists_denseBound_of_le_harmonicMeasure (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ L : ℕ, 1 ≤ L → ∀ E : Set (Sph d),
      (∀ x : EuclideanSpace ℝ (Fin (d + 1)), ‖x‖ = 1 - 1 / (L : ℝ) → α ≤ harmonicMeasure x E) →
        DenseBound (surface d) r ρ L E
```

`L = 1`: `x = 0`, `h_0(E) = σ(E)/σ(univ) ≥ α`; any `r > π` and `ρ ≤ α`; the same `r` must serve `L ≥ 2`, so take `R ≥ 2` below, `r = 2R > π`. `L ≥ 2`: `s ≥ 1/2`, `‖x-u‖² ≥ (1+(Lτ)²/2)/L²`, `τ = ‖z-u‖`, `1-s² ≤ 2/L`: the kernel is `≤ C L^d(1+Lτ)^{-(d+1)}`. Tail over `τ ≥ R/L`, `R = 2^k`: dyadic shells (`σ(B(z,t)) ≤ Ct^d` for all `t > 0` after enlarging `C`), `∑_jCL^d(2^jR)^{-d-1}σ(B(z,2^{j+1}R/L)) ≤ C'∑_j2^{-j}/R = 2C'/R ≤ α/2·σ(univ)` for `R` large. (The paper prints `2^{-dj}` for `2^{-j}`.) So `CL^dσ(E∩B(z,R/L)) ≥ cα`, and `σ(B(z,R/L)) ≤ CR^dL^{-d}`: density `≥ ρ`; `denseBound_of_ball`.

### `lemma1_7`
```lean
/-- **Lemma 1.7.** A sequence of sets is relatively dense, for `L ≥ 1`, if and only if the harmonic
measures `h_x(E_L)`, `|x| = 1 - 1/L`, are bounded below. -/
theorem lemma1_7 (hd : 1 ≤ d) {E : ℕ → Set (Sph d)} :
    (∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ L, 1 ≤ L → DenseBound (surface d) r ρ L (E L)) ↔
      ∃ α : ℝ, 0 < α ∧ ∀ L : ℕ, 1 ≤ L → ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        ‖x‖ = 1 - 1 / (L : ℝ) → α ≤ harmonicMeasure x (E L)
```
 The two halves for all `L ≥ 1`.

## Implementation notes

* `E` need not be measurable: `h_x(E)` is compared with the lower Lebesgue integral of the kernel for
  `σ.restrict E`, which is split with measurable balls only.
* The tail of the Poisson kernel is not summed over dyadic shells here: the kernel is bounded by
  `2^{2d+3} L^d R^{-(d+1)} (1 + L τ / R)^{-(d+1)}` for `τ ≥ R/L`, and
  `AnalysisToolkit.lintegral_one_add_dist_div_rpow_le` with `ρ = R/L`, `q = 2^d` gives `O(1/R)`.
* `R = max 2 (2 K / (α σ(𝕊^d)))`; it need not be a power of `2`.
* The upper bounds of the kernel used for `L ≥ 2` are `2 L^d` everywhere and
  `2^{d+2} L^d (L τ)^{-(d+1)}` away from `z`, in place of `C L^d (1 + L τ)^{-(d+1)}`.
* NOTEBOOK: the paper prints `2^{-dj}` for `2^{-j}` in the tail estimate.
