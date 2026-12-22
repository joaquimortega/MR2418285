# M06 Peak — `EquivalentNorms/Peak.lean`
Depends on: M04, M05. Paper: test function `Q(v) = (P_L^{(1+λ,λ)}(⟨v,N⟩))^ℓ` in Proposition 2.1.


### `exists_zonal_mem_polySpace`
```lean
/-- A polynomial in `⟨u, z⟩` is an element of `Π_L`. -/
theorem exists_zonal_mem_polySpace (z : Sph d) {L : ℕ} {g : ℝ[X]} (hg : g.natDegree ≤ L) :
    ∃ Q ∈ polySpace d L, ∀ u : Sph d,
      Q u = ((g.eval (inner ℝ (u : 𝔼 d) (z : 𝔼 d)) : ℝ) : ℂ)
```

`q = Polynomial.aeval (∑_i C (z_i) X_i) (g.map ofReal)`; the linear form has total degree `≤ 1`, so `totalDegree q ≤ natDegree g`; `evalSph q u = g(⟨u,z⟩)`.

### `exists_zonal_peak`
```lean
/-- **Zonal peaking polynomials**, powers of the reproducing kernel: for every `L` there is one
polynomial `G` of degree at most `L` with `G(1) = 1`, `0 ≤ G ≤ 1` on `[-1, 1]` and
`G(⟨u, v⟩) ≤ C (1 + L ‖u - v‖)^{-M}`, with `C` independent of `L`. -/
theorem exists_zonal_peak (hd : 1 ≤ d) (M : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∃ G : ℝ[X],
    G.natDegree ≤ L ∧ G.eval 1 = 1 ∧ (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ G.eval x ∧ G.eval x ≤ 1) ∧
      ∀ u v : Sph d, G.eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) * (1 + L * dist u v) ^ M ≤ C
```

Enlarge `M` so that it is even and positive: `M' = 2M + 2`, prove the bound for `M'`; as `1 + L dist ≥ 1`, the bound for `M` follows. Let `n = L / M'` (natural division), so `n M' ≤ L < (n+1) M'`, and `G = (P_n/P_n(1))^{M'}`, `J(u) = G(⟨u,z⟩)`; `natDegree G ≤ nM' ≤ L` (`P_n(1) > 0` by the lower bound, or `P_0 = 1`). `J(z) = 1`, `|J| ≤ 1` (maximum at `1`), `J ≥ 0` since `M'` is even. With `θ = geoDist u z`, `⟨u,z⟩ = cos θ`: `J(u) ≤ (C/(1+nθ))^{M'}`. Moreover `1 + Lθ ≤ 1 + (n+1)M'θ ≤ (1+M'π)(1+nθ)·M'`: indeed `(n+1)M'θ = M'nθ + M'θ ≤ M'nθ + M'π`. And `dist ≤ θ`. So `J(u)(1+L dist)^{M'} ≤ (C M'(1+M'π))^{M'}`.
This treats all `L` at once; the paper takes `E_{ℓL}`, then `E_{ℓL+1}`, …

### `exists_peak`
```lean
/-- **Peaking polynomials**: for every exponent `M` there are `J ∈ Π_L`, powers of the reproducing
kernel at `z`, with `J(z) = 1`, `|J| ≤ 1` and `|J(u)| ≤ C (1 + L ‖u - z‖)^{-M}`, with `C`
independent of `L` and `z`. -/
theorem exists_peak (hd : 1 ≤ d) (M : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) (z : Sph d),
    ∃ J ∈ polySpace d L, J z = 1 ∧ ‖J‖ ≤ 1 ∧ (∀ u, 0 ≤ (J u).re ∧ (J u).im = 0) ∧
      ∀ u, ‖J u‖ * (1 + L * dist u z) ^ M ≤ C
```

`exists_zonal_mem_polySpace` for the `G` of `exists_zonal_peak`.

## Implementation notes

* The normalized bound `|P_n(⟨u, v⟩)/P_n(1)| (1 + n θ) ≤ C` and the comparison of
  `1 + L ‖u - v‖` with `1 + n θ` are two private lemmas; the constant of the comparison is
  `K = 1 + N π`, `N = 2 M + 2`, so that the final constant is `(C K)^N`.
* `P_n(1) > 0` for all `n` is `eval_one_jacobiPoly_pos`; the case `n = 0` needs no separate argument.
