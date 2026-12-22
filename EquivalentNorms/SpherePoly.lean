/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Geodesic
public import EquivalentNorms.TrigPoly

/-!
# Polynomials on the sphere: great circles and Bernstein's inequality (M04)

Along the rotations of the plane of an orthonormal pair `(a, b)` a polynomial of degree `≤ L` is a
trigonometric polynomial of degree `≤ L`, and its derivative is again a polynomial of degree `≤ L`
on the sphere, `ENS.rotDeriv`. This replaces covariant derivatives.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-! ### The spaces `Π_L` -/

theorem evalSph_apply (q : MvPolynomial (Fin (d + 1)) ℂ) (u : Sph d) :
    evalSph d q u = MvPolynomial.eval (fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ)) q := by sorry

theorem mem_polySpace {L : ℕ} {Q : C(Sph d, ℂ)} :
    Q ∈ polySpace d L ↔
      ∃ q : MvPolynomial (Fin (d + 1)) ℂ, q.totalDegree ≤ L ∧ evalSph d q = Q := by
  sorry

theorem polySpace_mono {L M : ℕ} (h : L ≤ M) : polySpace d L ≤ polySpace d M := by sorry

theorem one_mem_polySpace (L : ℕ) : (1 : C(Sph d, ℂ)) ∈ polySpace d L := by sorry

theorem mul_mem_polySpace {L M : ℕ} {P Q : C(Sph d, ℂ)} (hP : P ∈ polySpace d L)
    (hQ : Q ∈ polySpace d M) : P * Q ∈ polySpace d (L + M) := by sorry

theorem pow_mem_polySpace {L : ℕ} {P : C(Sph d, ℂ)} (hP : P ∈ polySpace d L) (k : ℕ) :
    P ^ k ∈ polySpace d (k * L) := by sorry

/-- The elements of `Π_0` are the constants. -/
theorem exists_eq_const_of_mem_polySpace_zero {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d 0) :
    ∃ c : ℂ, ∀ u, Q u = c := by sorry

/-- The sup norm is attained. -/
theorem exists_norm_eq (Q : C(Sph d, ℂ)) : ∃ u, ‖Q u‖ = ‖Q‖ := by sorry

/-! ### Rotations in a plane -/

/-- The vector `x` after a rotation by the angle `t` in the plane of `a` and `b`, from `a` towards
`b`. -/
def rotVec (a b : 𝔼 d) (t : ℝ) (x : 𝔼 d) : 𝔼 d :=
  x + Real.sin t • (inner ℝ x a • b - inner ℝ x b • a) +
    (Real.cos t - 1) • (inner ℝ x a • a + inner ℝ x b • b)

theorem norm_rotVec {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : 𝔼 d) :
    ‖rotVec a b t x‖ = ‖x‖ := by sorry

/-- The rotation by the angle `t` in the plane of `a` and `b`, on the sphere. -/
def rot {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : Sph d) : Sph d :=
  ⟨rotVec a b t x, by simp [norm_rotVec h]⟩

theorem rot_zero {a b : 𝔼 d} (h : IsONPair a b) (x : Sph d) : rot h 0 x = x := by sorry

theorem rot_add {a b : 𝔼 d} (h : IsONPair a b) (s t : ℝ) (x : Sph d) :
    rot h (s + t) x = rot h s (rot h t x) := by sorry

/-- The rotation moves `a` along the great circle of `a` and `b`. -/
theorem coe_rot_of_eq {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) {x : Sph d} (hx : (x : 𝔼 d) = a) :
    (rot h t x : 𝔼 d) = Real.cos t • a + Real.sin t • b := by sorry

theorem dist_rot_le {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : Sph d) :
    dist (rot h t x) x ≤ |t| := by sorry

/-! ### Derivatives along rotations -/

/-- The angular derivative `X_i ∂_j - X_j ∂_i`. -/
def angDeriv (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial (Fin (d + 1)) ℂ :=
  .X i * MvPolynomial.pderiv j q - .X j * MvPolynomial.pderiv i q

/-- The derivative along the rotations in the plane of `a` and `b`:
`∑_{i,j} a_i b_j (X_i ∂_j - X_j ∂_i)`. -/
def rotDeriv (a b : 𝔼 d) (q : MvPolynomial (Fin (d + 1)) ℂ) : MvPolynomial (Fin (d + 1)) ℂ :=
  ∑ i, ∑ j, .C ((a i * b j : ℝ) : ℂ) * angDeriv i j q

theorem totalDegree_angDeriv_le (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    (angDeriv i j q).totalDegree ≤ q.totalDegree := by sorry

theorem totalDegree_rotDeriv_le (a b : 𝔼 d) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    (rotDeriv a b q).totalDegree ≤ q.totalDegree := by sorry

/-- For `i ≠ j` the angular derivative belongs to a pair of vectors of the canonical basis. -/
theorem isONPair_single {i j : Fin (d + 1)} (hij : i ≠ j) :
    IsONPair (EuclideanSpace.single i (1 : ℝ) : 𝔼 d) (EuclideanSpace.single j 1) := by sorry

theorem rotDeriv_single (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    rotDeriv (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) q = angDeriv i j q := by sorry

theorem hasDerivAt_evalSph_rot {a b : 𝔼 d} (h : IsONPair a b)
    (q : MvPolynomial (Fin (d + 1)) ℂ) (x : Sph d) (t : ℝ) :
    HasDerivAt (fun s ↦ evalSph d q (rot h s x)) (evalSph d (rotDeriv a b q) (rot h t x)) t := by
  sorry

theorem isTrig_evalSph_rot {a b : 𝔼 d} (h : IsONPair a b) {q : MvPolynomial (Fin (d + 1)) ℂ}
    {L : ℕ} (hq : q.totalDegree ≤ L) (x : Sph d) : IsTrig L fun t ↦ evalSph d q (rot h t x) := by
  sorry

/-- **Bernstein's inequality** on the sphere, with the constant `9`. -/
theorem norm_evalSph_rotDeriv_le {a b : 𝔼 d} (h : IsONPair a b)
    {q : MvPolynomial (Fin (d + 1)) ℂ} {L : ℕ} (hq : q.totalDegree ≤ L) :
    ‖evalSph d (rotDeriv a b q)‖ ≤ 9 * L * ‖evalSph d q‖ := by sorry

/-- Bernstein's inequality for the angular derivatives. -/
theorem norm_evalSph_angDeriv_le (i j : Fin (d + 1)) {q : MvPolynomial (Fin (d + 1)) ℂ} {L : ℕ}
    (hq : q.totalDegree ≤ L) : ‖evalSph d (angDeriv i j q)‖ ≤ 9 * L * ‖evalSph d q‖ := by sorry

/-- A polynomial of degree `≤ L` is Lipschitz with constant `18 L ‖Q‖`. -/
theorem norm_sub_le_of_mem_polySpace (hd : 1 ≤ d) {L : ℕ} {Q : C(Sph d, ℂ)}
    (hQ : Q ∈ polySpace d L) (u v : Sph d) : ‖Q u - Q v‖ ≤ 18 * L * ‖Q‖ * dist u v := by sorry

end ENS
