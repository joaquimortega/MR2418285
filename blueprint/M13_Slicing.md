# M13 Slicing — `EquivalentNorms/Slicing.lean`
Depends on: M01, M04 (rotations), M13a. Paper: proof of Theorem 3.1, "there is a great circle through N such that…".

Private preparation. `W = EuclideanSpace ℝ (Fin d)` with a linear isometry `ι : W → 𝔼 d` onto `z^⊥`; `e(w) = cos‖w‖ z + sinc‖w‖ ι w` (`Real.sinc`).
(i) `e` is Lipschitz with constant `4`: `cos‖w‖` is 1-Lipschitz; for `b = ‖w'‖ ≤ a = ‖w‖`, `|sinc(a)w - sinc(b)w'| ≤ |w-w'| + |sinc a - sinc b| b` and `|sinc'(t)| ≤ 2/t`, so `|sinc a - sinc b| b ≤ 2(a-b)`.
(ii) **Claim.** There is `C = C(d)` such that for measurable `A ⊆ {v | geoDist z v ≤ δ}`, `δ ≤ π`, `σ(A) ≤ C vol_d(e⁻¹(A) ∩ closedBall 0 δ)`. By the definition of `toSphere`, `σ(A) = (d+1) vol_{d+1}((0,1)·A)`. The map `F(t,w) = t e(w)` on `(0,1) × closedBall 0 δ` is Lipschitz (constant `5` or so; `‖e(w)‖ = 1`) and `(0,1)·A ⊆ F((0,1) × (e⁻¹A ∩ closedBall 0 δ))`, as `v = e(θb)`, `θ = geoDist z v` (`exists_isONPair`). Compare with Hausdorff measure in dimension `d+1`: `LipschitzOnWith.hausdorffMeasure_image_le`; the Hausdorff measures are multiples of Lebesgue measure (`isAddHaarMeasure_hausdorffMeasure`, `Measure.isAddLeftInvariant_eq_smul`).

### `exists_direction`
```lean
/-- **Slicing**: a set of positive density in `B(z, δ)` has positive linear density on an arc of a
great circle that starts at `z`. -/
theorem exists_direction (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ (z : Sph d) (δ : ℝ), 0 < δ →
    δ ≤ Real.pi → ∀ (E : Set (Sph d)) (η : ℝ≥0), MeasurableSet E →
      η * surface d (cap z δ) ≤ surface d (E ∩ cap z δ) → ∃ (b : 𝔼 d) (h : IsONPair (z : 𝔼 d) b),
        ENNReal.ofReal (c * η * δ) ≤ volume {t ∈ Ioo 0 δ | rot h t z ∈ E}
```

`A = E ∩ cap z δ`, `G = e⁻¹(A) ∩ closedBall 0 δ`. (`σ(cap z δ) ≥ cδ^d` from `ball z (δ/2) ⊆ cap z δ`, `δ/2 ≤ 2`.) `ηcδ^d ≤ ησ(cap z δ) ≤ σ(A) ≤ C vol_d(G)`. Polar coordinates in `W` (`d ≥ 1`; `Measure.measurePreserving_homeomorphUnitSphereProd`): `vol_d(G) = ∫_{S(W)}∫_{(0,δ]} 1_G(tω)t^{d-1}dt dω ≤ δ^{d-1}∫_{S(W)}|T_ω|dω`, `T_ω = {t ∈ (0,δ) | e(tω) ∈ E}`. So some `ω` has `|T_ω| ≥ c'ηδ` (`exists_laverage_le` for `toSphere` of `W`, finite and not zero as `d ≥ 1`). `e(tω) = cos t z + sin t ιω = rot h t z` with `b = ιω`.

### `exists_surface_cap_diff_le`
```lean
/-- Thin annuli have small surface measure. -/
theorem exists_surface_cap_diff_le (hd : 1 ≤ d) {η : ℝ≥0} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ (u : Sph d) (δ : ℝ), 0 < δ →
      surface d (cap u δ \ cap u ((1 - t) * δ)) ≤ η * surface d (cap u δ)
```

`δ ≤ π`: by the claim, `σ(annulus) ≤ C vol_d{(1-t)δ ≤ ‖w‖ < δ} = C'δ^d(1-(1-t)^d) ≤ C'd t δ^d ≤ C''t σ(cap u δ)`. `δ > π`: `cap u δ` is everything; if `(1-t)δ > π` the difference is empty, otherwise it is contained in `{geoDist ≥ (1-t)π}`, of measure `≤ C'dtπ^d`. Take `t` small.

## Implementation notes

* SIMPLIFICATION: the Lipschitz constant of `w ↦ sinc ‖w‖ • ι w` is obtained from the inequalities
  for `sin`, without the derivative of `sinc`.
* Polar coordinates in `W` are `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`.
* In `exists_direction` the direction is found by contradiction with the total mass of the measure
  on the unit sphere of `W`, not with `exists_laverage_le`.
* In `exists_surface_cap_diff_le` the cases `δ ≤ π` and `δ > π` are treated together: the annulus is
  contained in `{(1 - t) ρ ≤ geoDist u v ≤ ρ}` with `ρ = min δ π`.
