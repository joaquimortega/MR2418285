# M11 BlowUp — `EquivalentNorms/BlowUp.lean`
Depends on: M01, M02, M10, Tau Ceti `Harmonic.{Decay, Convergence, MeanValue}`, Mathlib `Prokhorov`. Paper: proof of (9), from "To prove (9), we argue by contradiction" to the end.


## Definitions
```lean
/-- The change of variables of the blow-up at `z`: `v ↦ s⁻¹ T⁻¹ (v - z)`, where the isometry `T`
takes the unit vector `N` to `z`. It sends the sphere into the quadric of curvature `s`. -/
def blowUp (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) (s : ℝ) (v : Sph d) : 𝔼 d :=
  s⁻¹ • T.symm ((v : 𝔼 d) - z)
```
```lean
/-- Weak convergence of measures, tested on bounded continuous functions. -/
def WeakLim (m : ℕ → Measure (𝔼 d)) (m' : Measure (𝔼 d)) : Prop :=
  ∀ g : BoundedContinuousFunction (𝔼 d) ℝ,
    Filter.Tendsto (fun n ↦ ∫ y, g y ∂(m n)) Filter.atTop (nhds (∫ y, g y ∂m'))
```
```lean
/-- The restriction of `μ` to `F`, divided by `μ(B(z, s))` and rescaled. -/
def rescaled (μ : Measure (Sph d)) (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) (s : ℝ)
    (F : Set (Sph d)) : Measure (𝔼 d) :=
  (μ (ball z s))⁻¹ • (μ.restrict F).map (blowUp T z s)
```

## Statements and proofs

### `exists_subseq_tendstoUniformlyOn`
```lean
/-- **Compactness for harmonic functions** (normal families): a sequence of harmonic functions on
the ball of radius `2` with bounded `L^p` norm has a subsequence that converges uniformly on the
ball of radius `3/2` to a harmonic function. -/
theorem exists_subseq_tendstoUniformlyOn {p : ℝ} (hp : 1 ≤ p) {f : ℕ → (𝔼 d) → ℂ}
    (hf : ∀ n, InnerProductSpace.HarmonicOnNhd (f n) (ball 0 2)) {C : ℝ≥0}
    (hC : ∀ n, ∫⁻ x in ball (0 : 𝔼 d) 2, ‖f n x‖ₑ ^ p ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : (𝔼 d) → ℂ), StrictMono φ ∧
      InnerProductSpace.HarmonicOnNhd g (ball 0 (3 / 2)) ∧
      TendstoUniformlyOn (fun n ↦ f (φ n)) g Filter.atTop (ball 0 (3 / 2))
```

1. For `‖y‖ < 7/4`: `‖f‖ ≤ 1 + ‖f‖^p`, so `f_n` is integrable on `ball 0 2` with `∫‖f_n‖ ≤ m(B(0,2)) + C`, and `|f_n(y)| ≤ m(B_{1/8})⁻¹(m(B(0,2)) + C) = M` (`HarmonicOnNhd.norm_le_inv_measureReal_mul_integral_norm`).
2. `HarmonicOnNhd.norm_sub_le_of_norm_le` with `s = 1/8`: the `f_n` are uniformly Lipschitz on `closedBall 0 (13/8)`. (Not `lipschitzOnWith_ball_of_norm_le`: it only gives the ball of half the radius.)
3. Arzelà–Ascoli on the compact `closedBall 0 (13/8)` (`BoundedContinuousFunction.arzela_ascoli`, or `ArzelaAscoli.isCompact_of_equicontinuous`): a subsequence converges uniformly there. The limit is harmonic on `ball 0 (3/2)`: `harmonicOnNhd_of_tendstoLocallyUniformlyOn`.

### `blowUp_mem_quadric`
```lean
theorem blowUp_mem_quadric {T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)} {z : Sph d} {N : 𝔼 d} (hT : T N = z) {s : ℝ}
    (hs : 0 < s) (v : Sph d) : blowUp T z s v ∈ quadric N s
```
 `y = s⁻¹T⁻¹(v-z)`: `v = z + sTy = T(N+sy)`, `1 = ‖v‖² = ‖N+sy‖² = 1 + 2s⟨y,N⟩ + s²‖y‖²`; divide by `s`.

### `dist_blowUp`
```lean
theorem dist_blowUp (T : (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)) (z : Sph d) {s : ℝ} (hs : 0 < s) (v w : Sph d) :
    dist (blowUp T z s v) (blowUp T z s w) = dist v w / s
```
 `T` is an isometry.

### `exists_subseq_weakLim`
```lean
/-- Measures carried by a ball, with masses in a compact subset of `(0, ∞)`, have a weakly
convergent subsequence. -/
theorem exists_subseq_weakLim {R : ℝ} {a b : ℝ≥0} (ha : 0 < a) {m : ℕ → Measure (𝔼 d)}
    (hm : ∀ n, a ≤ m n univ ∧ m n univ ≤ b) (hR : ∀ n, m n (closedBall 0 R)ᶜ = 0) :
    ∃ (φ : ℕ → ℕ) (m' : Measure (𝔼 d)), StrictMono φ ∧ a ≤ m' univ ∧ m' univ ≤ b ∧
      m' (closedBall 0 R)ᶜ = 0 ∧ WeakLim (fun n ↦ m (φ n)) m'
```

Normalize to probability measures on the compact space `K = closedBall 0 R` (nonempty as the masses are positive): `SeqCompactSpace (ProbabilityMeasure K)` is found by `infer_instance` after `CompactSpace K` (tested in `scratch/seq.lean`). Extract a subsequence, and another one for the masses in `[a,b]`. `m'` is the mass limit times the image under `Subtype.val` of the limit. Test functions: restrict `g` to `K`; `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`.

### `WeakLim.compl_quadric`
```lean
/-- The limit measure is carried by the limit quadric. -/
theorem WeakLim.compl_quadric {m : ℕ → Measure (𝔼 d)} {m' : Measure (𝔼 d)}
    [∀ n, IsFiniteMeasure (m n)] [IsFiniteMeasure m'] (h : WeakLim m m') {R : ℝ}
    (hR : ∀ n, m n (closedBall 0 R)ᶜ = 0) {N : 𝔼 d} {s : ℕ → ℝ} {κ : ℝ}
    (hs : Filter.Tendsto s Filter.atTop (nhds κ)) (hq : ∀ n, m n (quadric N (s n))ᶜ = 0) :
    m' (quadric N κ)ᶜ = 0
```

`q_κ(y) = |2⟨y,N⟩ + κ‖y‖²|`, `g = min(1, q_κ)`, bounded and continuous. On `closedBall 0 R`, `|q_{s_n} - q_κ| ≤ R²|s_n - κ|`, so `0 ≤ ∫g dm_n ≤ R²|s_n - κ| m_n(univ) → 0` (the masses converge, `g = 1`). So `∫g dm' = 0`, and `g = 0` `m'`-a.e.

### `WeakLim.le`
```lean
/-- Weak limits preserve the order. -/
theorem WeakLim.le {m τ : ℕ → Measure (𝔼 d)} {m' τ' : Measure (𝔼 d)}
    [∀ n, IsFiniteMeasure (m n)] [IsFiniteMeasure m'] [IsFiniteMeasure τ'] (hm : WeakLim m m')
    (hτ : WeakLim τ τ') (h : ∀ n, τ n ≤ m n) : τ' ≤ m'
```

`∫g dτ' ≤ ∫g dm'` for `g ≥ 0` bounded continuous. Closed `F`: `thickenedIndicator` decreases to the indicator, so `τ'(F) ≤ m'(F)`; Borel sets: inner regularity by closed sets of the finite measure `τ'`.

### `exists_tendsto_blowUp`
```lean
/-- The points of the limit quadric are limits of points of the rescaled spheres. -/
theorem exists_tendsto_blowUp {N : 𝔼 d} (hN : ‖N‖ = 1) {T : ℕ → (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)}
    {z : ℕ → Sph d} (hT : ∀ n, T n N = z n) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {κ : ℝ}
    (hκ : Filter.Tendsto s Filter.atTop (nhds κ)) {y : 𝔼 d} (hy : y ∈ quadric N κ) :
    ∃ v : ℕ → Sph d,
      Filter.Tendsto (fun n ↦ blowUp (T n) (z n) (s n) (v n)) Filter.atTop (nhds y)
```

`κ ≥ 0`. If `κ > 0`: `v_n = T_n(N + κ y)`, which has norm `1` as `y ∈ quadric N κ`, and `blowUp(v_n) = (κ/s_n)y → y`. If `κ = 0`: `⟨y,N⟩ = 0`, `v_n = T_n((N + s_n y)/‖N + s_n y‖)`, and `s_n⁻¹((N+s_ny)/‖N+s_ny‖ - N) → y` as `‖N+s_ny‖ = (1+s_n²‖y‖²)^{1/2}`, `0 ≤ 1 - 1/‖N+s_ny‖ ≤ s_n²‖y‖²`.

### `WeakLim.measure_ball_le`
```lean
/-- The limit of the rescaled measures is doubling. -/
theorem WeakLim.measure_ball_le {D : ℝ≥0} {N : 𝔼 d} (hN : ‖N‖ = 1) {μ : ℕ → Measure (Sph d)}
    [∀ n, IsFiniteMeasure (μ n)] (h0 : ∀ n, μ n ≠ 0) (hμ : ∀ n, MDoubling D (μ n))
    {T : ℕ → (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)} {z : ℕ → Sph d} (hT : ∀ n, T n N = z n) {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) {κ : ℝ} (hκ : Filter.Tendsto s Filter.atTop (nhds κ))
    {m' : Measure (𝔼 d)} [IsFiniteMeasure m']
    (h : WeakLim (fun n ↦ rescaled (μ n) (T n) (z n) (s n) (closedBall (z n) (4 * s n))) m')
    {y : 𝔼 d} (hy : y ∈ quadric N κ) (hy1 : ‖y‖ ≤ 5 / 4) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) :
    m' (ball y (2 * t)) ≤ D ^ 3 * m' (closedBall y t)
```

`v_n` from the previous lemma, `y_n = blowUp(v_n) → y`. Portmanteau for the open ball (from `WeakLim` through `FiniteMeasure`, or with continuous functions between the indicators): `m'(ball y 2t) ≤ liminf m_n(ball y 2t) ≤ liminf m_n(ball y_n 3t)`. For `n` large `‖y_n‖ + 3t ≤ 4`, so `ball v_n (3ts_n) ⊆ closedBall z_n (4s_n)` (`dist_blowUp`; `blowUp z_n = 0`) and `m_n(ball y_n 3t) = μ_n(ball v_n (3ts_n))/μ_n(ball z_n s_n) ≤ D³ μ_n(ball v_n (ts_n/2))/μ_n(ball z_n s_n) = D³ m_n(ball y_n (t/2))` (`3 ≤ 8/2`), and `ball y_n (t/2) ⊆ closedBall y t` for `n` large; `limsup m_n(closedBall y t) ≤ m'(closedBall y t)`.

### `WeakLim.lintegral_eq_zero`
```lean
/-- Integrals of uniformly convergent functions against weakly convergent measures. -/
theorem WeakLim.lintegral_eq_zero {τ : ℕ → Measure (𝔼 d)} {τ' : Measure (𝔼 d)}
    [∀ n, IsFiniteMeasure (τ n)] [IsFiniteMeasure τ'] (h : WeakLim τ τ')
    (hτ : ∀ n, τ n (closedBall 0 1)ᶜ = 0) (hτ' : τ' (closedBall 0 1)ᶜ = 0) {g : ℕ → (𝔼 d) → ℝ}
    {g' : (𝔼 d) → ℝ} (hg' : ContinuousOn g' (closedBall 0 1))
    (hg : TendstoUniformlyOn g g' Filter.atTop (closedBall 0 1))
    (hlim : Filter.liminf (fun n ↦ ∫⁻ y, ENNReal.ofReal (g n y) ∂(τ n)) Filter.atTop = 0) :
    ∫⁻ y, ENNReal.ofReal (g' y) ∂τ' = 0
```

`g'` is continuous on the compact ball; let `G = g' ∘ (retraction onto the ball)`, or a Tietze extension: bounded and continuous on `𝔼 d`. `G⁺ ≤ ofReal(g_n) + η_n` on the ball, `η_n → 0`. So `∫G⁺dτ_n ≤ ∫⁻ofReal(g_n)dτ_n + η_nτ_n(univ)`; take the lower limit: `∫G⁺dτ' = 0`. No measurability of `g_n` is needed (`lintegral_mono`, `lintegral_add_right` with a constant).

### `exists_limit_measures`
```lean
/-- **Weak limits of the rescaled measures**: the limit `m` of the measures and the limit `τ ≤ m` of
their restrictions to the sets `E_n`. -/
theorem exists_limit_measures (D : ℝ≥0) {r : ℝ} {ρ : ℝ≥0} (hρ : 0 < ρ) {N : 𝔼 d}
    (hN : ‖N‖ = 1) {μ : ℕ → Measure (Sph d)} [∀ n, IsFiniteMeasure (μ n)] (h0 : ∀ n, μ n ≠ 0)
    (hμ : ∀ n, MDoubling D (μ n)) {T : ℕ → (𝔼 d) ≃ₗᵢ[ℝ] (𝔼 d)} {z : ℕ → Sph d}
    (hT : ∀ n, T n N = z n) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hsr : ∀ n, s n ≤ r)
    {E : ℕ → Set (Sph d)}
    (hdense : ∀ n, ρ * μ n (ball (z n) (s n)) ≤ μ n (E n ∩ ball (z n) (s n))) :
    ∃ (φ : ℕ → ℕ) (κ : ℝ) (m τ : Measure (𝔼 d)) (A : ℝ≥0), StrictMono φ ∧ 0 ≤ κ ∧
      IsFiniteMeasure m ∧ m (quadric N κ)ᶜ = 0 ∧
      (∀ y ∈ quadric N κ, ‖y‖ ≤ 5 / 4 → ∀ t, 0 < t → t ≤ 1 / 2 →
        m (ball y (2 * t)) ≤ A * m (closedBall y t)) ∧
      τ ≤ m ∧ τ (closedBall 0 1)ᶜ = 0 ∧ τ ≠ 0 ∧
      ∀ (g : ℕ → (𝔼 d) → ℝ) (g' : (𝔼 d) → ℝ), ContinuousOn g' (closedBall 0 1) →
        TendstoUniformlyOn g g' Filter.atTop (closedBall 0 1) →
        Filter.liminf (fun n ↦ (μ (φ n) (ball (z (φ n)) (s (φ n))))⁻¹ *
          ∫⁻ v in E (φ n) ∩ ball (z (φ n)) (s (φ n)),
            ENNReal.ofReal (g n (blowUp (T (φ n)) (z (φ n)) (s (φ n)) v)) ∂(μ (φ n)))
              Filter.atTop = 0 →
          ∫⁻ y, ENNReal.ofReal (g' y) ∂τ = 0
```

`m_n = rescaled μ_n T_n z_n s_n (closedBall z_n (4s_n))`, `τ_n = rescaled μ_n T_n z_n s_n (E_n ∩ ball z_n s_n)`. `1 ≤ m_n(univ) ≤ D³` (`4s < 8s`), `ρ ≤ τ_n(univ) ≤ 1`, `τ_n ≤ m_n`; supports in `closedBall 0 4`, `closedBall 0 1`, and in `quadric N s_n` (`blowUp_mem_quadric`). Extract three subsequences: for `m_n`, for `τ_n`, and for `s_n ∈ [0,r]`. Apply the previous lemmas; `A = D³`. For the last clause use `lintegral_map_le`: `∫⁻f d(map Φ ν) ≤ ∫⁻f∘Φ dν` for every `f`, and `lintegral_smul_measure`.

### `exists_key_estimate`
```lean
/-- **Inequality (9)**, in terms of the harmonic function: if `|h(z)|^p` is comparable to the mean
of `|h|^p` over the ball of radius `2s`, and `E` has density at least `ρ` in the ball `B(z, s)` of
the sphere, then `|h(z)|^p` is controlled by the mean over `E ∩ B(z, s)`. The constant does not
depend on the measure, the radius `s ≤ r`, the set, the point and the function. -/
theorem exists_key_estimate (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (D : ℝ≥0) {r : ℝ}
    {ρ ε : ℝ≥0} (hρ : 0 < ρ) (hε : 0 < ε) : ∃ C : ℝ≥0, ∀ (μ : Measure (Sph d)) [IsFiniteMeasure μ],
      MDoubling D μ → ∀ s : ℝ, 0 < s → s ≤ r → ∀ (E : Set (Sph d)) (z : Sph d),
        ρ * μ (ball z s) ≤ μ (E ∩ ball z s) → ∀ h : (𝔼 d) → ℂ,
          InnerProductSpace.HarmonicOnNhd h (ball (z : 𝔼 d) (2 * s)) →
          ε * ⨍⁻ x in ball (z : 𝔼 d) (2 * s), ‖h x‖ₑ ^ p ≤ ‖h z‖ₑ ^ p →
            ‖h z‖ₑ ^ p * μ (ball z s) ≤ C * ∫⁻ v in E ∩ ball z s, ‖h v‖ₑ ^ p ∂μ
```

By contradiction, for every `n` there are `μ_n, s_n, E_n, z_n, h_n` for which the inequality fails with the constant `n`. `μ_n ≠ 0`, `h_n(z_n) ≠ 0`.
1. Fix a unit vector `N` and isometries `T_n` with `T_nN = z_n` (a linear isometry equivalence of `E` exchanging two unit vectors: reflection in the bisector, Mathlib `reflection_sub` / `LinearIsometryEquiv` from `Submodule.reflection`).
2. `f_n(y) = c_n h_n(z_n + s_nT_ny)`, harmonic on `ball 0 2`, `c_n = 1/|h_n(z_n)|`, so `|f_n(0)| = 1`. The hypothesis gives `∫_{ball 0 2}|f_n|^p dm ≤ m(ball 0 2)/ε` (change of variables, the mean over balls is invariant). (The paper normalizes `∫|f_n|^p = 1`; this is the same up to constants and needs no lower bound afterwards.)
3. `exists_subseq_tendstoUniformlyOn`: subsequence `ψ`, limit `g` harmonic on `ball 0 (3/2)`, `|g(0)| = 1`.
4. `exists_limit_measures` for the sequences composed with `ψ`: `φ, κ, m, τ`. Failure of the inequality, divided by `|h_n(z_n)|^p μ_n(ball z_n s_n)`: `b_n⁻¹∫_{E_n∩ball}|f_n(Φ_n v)|^p dμ_n ≤ 1/n`, as `f_n(Φ_n(v)) = c_nh_n(v)`. So with `g_n = |f_{ψφn}|^p → |g|^p` uniformly on the closed unit ball, the last property gives `∫|g|^p dτ = 0`: `g = 0` `τ`-a.e.
5. `measure_zeroSet_eq_zero` with `R = 3/2`: `m{y ∈ closedBall 0 1 | g y = 0} = 0`, so `τ` of it is `0`, so `τ = 0`: contradiction.
If `n = 0` occurs, use the constant `n + 1`. `μ_n(ball) = ∞` does not occur.

## Implementation notes

Differences between the final proof and this document.

* `exists_subseq_tendstoUniformlyOn`: Arzelà–Ascoli is applied on `closedBall 0 (3/2)`, not
  `13/8`.
* `WeakLim.le`: for closed
  sets the approximating functions are `IsClosed.apprSeq` (`HasOuterApproxClosed`), not
  `thickenedIndicator`.
* `exists_tendsto_blowUp`, `κ = 0`: the points are `T ((1 - a)N + s y)/(1 + a)`,
  `a = s²‖y‖²/4`, which have norm `1` without a square root.
* `WeakLim.measure_ball_le`: no portmanteau theorem. Urysohn functions between the balls of radii
  `2t ⊂ 5t/2` and `3t/4 ⊂ t`; the inequality for fixed `n` compares `ball y (5t/2)` with
  `closedBall y (3t/4)` (`rescaled_ball_le`).
* The facts on one rescaled measure (value, total mass, support, comparison of integrals) are
  private lemmas `rescaled_*` and `lintegral_rescaled_le`, used by `WeakLim.measure_ball_le` and
  `exists_limit_measures`.
* `exists_key_estimate`: the functions are `f_n(y) = h_n(z_n)⁻¹ h_n(z_n + s_n T_n y)`, so
  `f_n 0 = 1` (the document divides by `|h_n(z_n)|`). The steps are
  `harmonicOnNhd_rescale`, `lintegral_rescale_le`, `tendstoUniformlyOn_norm_rpow`,
  `setLIntegral_rescale_blowUp`, `inv_mul_inv_mul_le_inv`,
  `eq_zero_of_lintegral_norm_rpow_eq_zero`.
