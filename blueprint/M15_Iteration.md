# M15 Iteration — `EquivalentNorms/Iteration.lean`
Depends on: M02, Mathlib Vitali covering. Paper: quoted, Stein, *Harmonic Analysis*, V.1.7 (remark after Definition 1.6).


### `exists_isOpen_enlargement`
```lean
/-- One step of the iteration: a set `U` that is open and of small `ν`-measure is contained in an
open set `U'` which is not much larger for `ν`, and larger by a fixed factor for `ω`. -/
theorem exists_isOpen_enlargement (D : ℝ≥0) {α β : ℝ≥0} (hα : 0 < α) (hβ : β < 1) :
    ∃ (a : ℕ) (q : ℝ≥0), 0 < a ∧ q < 1 ∧
      ∀ (ν ω : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ω],
      MDoubling D ν → MDoubling D ω →
      (∀ (u : X) (r : ℝ), 0 < r → ∀ E ⊆ ball u r, MeasurableSet E →
        ν E ≤ α * ν (ball u r) → ω E ≤ β * ω (ball u r)) →
      ∀ (u : X) (r R : ℝ), 0 < r → R ≤ 2 * r → ∀ U ⊆ ball u R, IsOpen U → ∀ j : ℕ,
        (2 : ℝ≥0∞) ^ (a * (j + 1)) * ν U < ν (ball u r) →
        ∃ U', IsOpen U' ∧ U ⊆ U' ∧ U' ⊆ ball u (R + 2⁻¹ ^ (j + 1) * r) ∧
          ν U' ≤ 2 ^ a * ν U ∧ ω U ≤ q * ω U'
```

If `ν = 0` the hypothesis on `U` fails; so `D ≥ 1`. `λ = min(α,1)`, `a ≥ 1` with `2^a ≥ D⁴/λ`, `K = D³/(1-β)`, `q = K/(1+K)` (`D` replaced by `max D 1`). `ρ_n = 2^{-n}r`.
For `x ∈ U`: `B(u,r) ⊆ B(x,4r)`, so `ν(B(u,r)) ≤ D^{n+2}ν(B(x,ρ_n))`; with `n = j+2`, `ν(U) < 2^{-a(j+1)}D^{j+4}ν(B(x,ρ_n)) ≤ λν(B(x,ρ_n))`. For `n` large `B(x,ρ_n) ⊆ U`. So there is a least `n = n(x) > j+2` with `ν(U∩B(x,ρ_n)) ≥ λν(B(x,ρ_n))`. Let `t(x) = ρ_{n(x)-1} ≤ 2^{-(j+2)}r`: `ν(U∩B(x,t(x))) < λν(B(x,t(x)))`. `U' = ⋃_{x∈U}B(x,t(x))`; open, contains `U`, contained in `B(u,R+2^{-(j+1)}r)`.
Vitali (`Vitali.exists_disjoint_subfamily_covering_enlargement_ball` or the closed ball version): disjoint `B_i = B(x_i,t_i)`, countable, with `U' ⊆ ⋃B(x_i,5t_i)`, or with `6` and closed balls; `D³` covers a factor `8`.
`ν(U') ≤ D³∑ν(B_i) ≤ D⁴∑ν(½B_i) ≤ (D⁴/λ)∑ν(U∩½B_i) ≤ 2^aν(U)`.
`ω(U∩B_i) ≤ βω(B_i)` by hypothesis, so `ω(U'\U) ≥ ∑ω(B_i\U) ≥ (1-β)∑ω(B_i) ≥ K⁻¹ω(U') ≥ K⁻¹ω(U)`; so `ω(U') ≥ (1+K⁻¹)ω(U)`.

### `exists_rpow_bound`
```lean
/-- **Self-improvement**: the relative `ω`-measure is bounded by a power of the relative
`ν`-measure. -/
theorem exists_rpow_bound (D : ℝ≥0) {α β : ℝ≥0} (hα : 0 < α) (hβ : β < 1) :
    ∃ (A : ℝ≥0) (γ : ℝ), 0 < γ ∧ ∀ (ν ω : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ω],
      MDoubling D ν → MDoubling D ω →
      (∀ (u : X) (r : ℝ), 0 < r → ∀ E ⊆ ball u r, MeasurableSet E →
        ν E ≤ α * ν (ball u r) → ω E ≤ β * ω (ball u r)) →
      ∀ (u : X) (r : ℝ), 0 < r → ∀ E ⊆ ball u r,
        ν (ball u r) ^ γ * ω E ≤ A * ν E ^ γ * ω (ball u r)
```

`ν = 0` or `ω = 0`: trivial (`A ≥ 1`; check `0^γ = 0`). If `E = ∅` the claim is trivial; otherwise `U` below is open and not empty, so `ν(U) > 0` (`MDoubling.measure_ball_pos`). Let `B = B(u,r)`. For `E ⊆ B` and `κ > 0` choose `U` open, `E ⊆ U ⊆ B`, `ν(U) ≤ ν(E)+κ`. Start with `U_0 = U`, `R_0 = r`, and apply the lemma with `j = 0,1,…,k-1`: `R_j ≤ r(2-2^{-j}) ≤ 2r`, `ν(U_j) ≤ 2^{aj}ν(U)`, as long as `2^{a(2j+1)}ν(U) < ν(B)`. So `ω(U) ≤ q^kω(B(u,2r)) ≤ Dq^kω(B)`, for the largest `k` with `2^{a(2k-1)}ν(U) < ν(B)` (or `k = 0`). Then `2^{a(2k+1)}ν(U) ≥ ν(B)`, and with `q = 2^{-2aγ}` (enlarge `q` so that `0 < q < 1`; `a ≥ 1`, so `γ > 0`), `q^k = 2^{-2akγ} ≤ 2^{aγ}(ν(U)/ν(B))^γ`. `A = D2^{aγ}`. Let `κ → 0`.

## Implementation notes
* Vitali is used for closed balls with enlargement factor `5`; the dilates of the open balls are by `8` (three doublings).
* `ω = 0` is not a separate case in `exists_rpow_bound`; only `ν = 0` and `E = ∅` are.
* The number of steps is taken as the least `k` with `ν(B) ≤ 2^{a(2k+1)}ν(U)`, and `γ = -log₂(max q ½)/(2a)`.
