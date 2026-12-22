/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import EquivalentNorms.Geodesic
public import EquivalentNorms.TrigPoly
public import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Polynomials on the sphere: great circles and Bernstein's inequality (M04)

This file gives the basic properties of the spaces `Π_L`, the rotations `ENS.rot` of the plane of
an orthonormal pair `(a, b)`, and Bernstein's inequality for polynomials on the sphere. J. Marzo
and J. Ortega-Cerdà, *Equivalent norms for polynomials on the sphere*, obtain it "applying
Bernstein's inequality to the polynomial restricted to a great circle".

Along the rotations a polynomial of degree `≤ L` is a trigonometric polynomial of degree `≤ L`
(`ENS.isTrig_evalSph_rot`), and its derivative is again a polynomial of degree `≤ L` on the sphere,
`ENS.rotDeriv`. This replaces covariant derivatives. As a consequence a polynomial of degree `≤ L`
is Lipschitz with constant `18 L ‖Q‖` (`ENS.norm_sub_le_of_mem_polySpace`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ENS

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-! ### The spaces `Π_L` -/

/-- The value of `evalSph d q` at `u` is the value of `q` at the coordinates of `u`. -/
theorem evalSph_apply (q : MvPolynomial (Fin (d + 1)) ℂ) (u : Sph d) :
    evalSph d q u = MvPolynomial.eval (fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ)) q := by
  have h : (ContinuousMap.evalAlgHom ℂ ℂ u).comp (evalSph d) =
      MvPolynomial.aeval fun i ↦ (((u : 𝔼 d) i : ℝ) : ℂ) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [evalSph, coord]
  exact congr($h q)

/-- `Q ∈ Π_L` if and only if `Q` is the restriction of a polynomial of total degree at most `L`. -/
theorem mem_polySpace {L : ℕ} {Q : C(Sph d, ℂ)} :
    Q ∈ polySpace d L ↔
      ∃ q : MvPolynomial (Fin (d + 1)) ℂ, q.totalDegree ≤ L ∧ evalSph d q = Q := by
  simp [polySpace, Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]

/-- The spaces `Π_L` increase with `L`. -/
theorem polySpace_mono {L M : ℕ} (h : L ≤ M) : polySpace d L ≤ polySpace d M := by
  intro Q hQ
  obtain ⟨q, hq, rfl⟩ := mem_polySpace.1 hQ
  exact mem_polySpace.2 ⟨q, hq.trans h, rfl⟩

/-- The constant function `1` belongs to every `Π_L`. -/
theorem one_mem_polySpace (L : ℕ) : (1 : C(Sph d, ℂ)) ∈ polySpace d L :=
  mem_polySpace.2 ⟨1, by simp, map_one _⟩

/-- The product of elements of `Π_L` and `Π_M` belongs to `Π_{L+M}`. -/
theorem mul_mem_polySpace {L M : ℕ} {P Q : C(Sph d, ℂ)} (hP : P ∈ polySpace d L)
    (hQ : Q ∈ polySpace d M) : P * Q ∈ polySpace d (L + M) := by
  obtain ⟨p, hp, rfl⟩ := mem_polySpace.1 hP
  obtain ⟨q, hq, rfl⟩ := mem_polySpace.1 hQ
  exact mem_polySpace.2
    ⟨p * q, (MvPolynomial.totalDegree_mul p q).trans (add_le_add hp hq), map_mul _ _ _⟩

/-- The `k`-th power of an element of `Π_L` belongs to `Π_{kL}`. -/
theorem pow_mem_polySpace {L : ℕ} {P : C(Sph d, ℂ)} (hP : P ∈ polySpace d L) (k : ℕ) :
    P ^ k ∈ polySpace d (k * L) := by
  induction k with
  | zero => simpa using one_mem_polySpace (d := d) 0
  | succ k ih =>
    rw [pow_succ, add_one_mul]
    exact mul_mem_polySpace ih hP

/-- The elements of `Π_0` are the constants. -/
theorem exists_eq_const_of_mem_polySpace_zero {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d 0) :
    ∃ c : ℂ, ∀ u, Q u = c := by
  obtain ⟨q, hq, rfl⟩ := mem_polySpace.1 hQ
  have h := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hq)
  refine ⟨q.coeff 0, fun u ↦ ?_⟩
  rw [evalSph_apply]
  conv_lhs => rw [h]
  rw [MvPolynomial.eval_C]

/-- The sup norm is attained. -/
theorem exists_norm_eq (Q : C(Sph d, ℂ)) : ∃ u, ‖Q u‖ = ‖Q‖ := by
  have := nonempty_sph d
  obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (map_continuous Q).norm.continuousOn
  exact ⟨u, le_antisymm (Q.norm_coe_le_norm u)
    ((Q.norm_le (norm_nonneg _)).2 fun v ↦ hu (mem_univ v))⟩

/-! ### Rotations in a plane -/

/-- The vector `x` after a rotation by the angle `t` in the plane of `a` and `b`, from `a` towards
`b`. -/
def rotVec (a b : 𝔼 d) (t : ℝ) (x : 𝔼 d) : 𝔼 d :=
  x + Real.sin t • (inner ℝ x a • b - inner ℝ x b • a) +
    (Real.cos t - 1) • (inner ℝ x a • a + inner ℝ x b • b)

/-- A rotation only changes the components along `a` and `b`. -/
private theorem rotVec_eq (a b : 𝔼 d) (t : ℝ) (x : 𝔼 d) :
    rotVec a b t x =
      x + ((Real.cos t - 1) * inner ℝ x a - Real.sin t * inner ℝ x b) • a +
        (Real.sin t * inner ℝ x a + (Real.cos t - 1) * inner ℝ x b) • b := by
  rw [rotVec]
  module

private theorem inner_rotVec_left {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : 𝔼 d) :
    inner ℝ (rotVec a b t x) a = Real.cos t * inner ℝ x a - Real.sin t * inner ℝ x b := by
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm]; exact h.inner_eq_zero
  rw [rotVec_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hba,
    real_inner_self_eq_norm_sq, h.norm_left]
  ring

private theorem inner_rotVec_right {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : 𝔼 d) :
    inner ℝ (rotVec a b t x) b = Real.sin t * inner ℝ x a + Real.cos t * inner ℝ x b := by
  rw [rotVec_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    h.inner_eq_zero, real_inner_self_eq_norm_sq, h.norm_right]
  ring

/-- The square of the norm of a vector of the plane of `a` and `b`. -/
private theorem norm_sq_smul_add_smul {a b : 𝔼 d} (h : IsONPair a b) (p q : ℝ) :
    ‖p • a + q • b‖ ^ 2 = p ^ 2 + q ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    h.inner_eq_zero, h.norm_left, h.norm_right]
  simp

/-- A rotation in the plane of an orthonormal pair preserves the norm. -/
theorem norm_rotVec {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : 𝔼 d) :
    ‖rotVec a b t x‖ = ‖x‖ := by
  have hsq : ‖rotVec a b t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [rotVec_eq, add_assoc, norm_add_sq_real, norm_sq_smul_add_smul h, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    linear_combination (inner ℝ x a ^ 2 + inner ℝ x b ^ 2) * Real.sin_sq_add_cos_sq t
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- The rotation by the angle `t` in the plane of `a` and `b`, on the sphere. -/
def rot {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : Sph d) : Sph d :=
  ⟨rotVec a b t x, by simp [norm_rotVec h]⟩

/-- The rotation by the angle `0` is the identity. -/
theorem rot_zero {a b : 𝔼 d} (h : IsONPair a b) (x : Sph d) : rot h 0 x = x :=
  Subtype.ext (by simp [rot, rotVec])

/-- The rotations of one plane form a group: the angles add. -/
theorem rot_add {a b : 𝔼 d} (h : IsONPair a b) (s t : ℝ) (x : Sph d) :
    rot h (s + t) x = rot h s (rot h t x) := by
  refine Subtype.ext ?_
  change rotVec a b (s + t) x = rotVec a b s (rotVec a b t x)
  rw [rotVec_eq a b s (rotVec a b t x), inner_rotVec_left h, inner_rotVec_right h, rotVec_eq,
    rotVec_eq, Real.cos_add, Real.sin_add]
  module

/-- The rotation moves `a` along the great circle of `a` and `b`. -/
theorem coe_rot_of_eq {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) {x : Sph d} (hx : (x : 𝔼 d) = a) :
    (rot h t x : 𝔼 d) = Real.cos t • a + Real.sin t • b := by
  change rotVec a b t x = _
  rw [rotVec_eq, hx, real_inner_self_eq_norm_sq, h.norm_left, h.inner_eq_zero]
  module

/-- A rotation by the angle `t` moves no point of the sphere more than `|t|`. -/
theorem dist_rot_le {a b : 𝔼 d} (h : IsONPair a b) (t : ℝ) (x : Sph d) :
    dist (rot h t x) x ≤ |t| := by
  have hx : ‖(x : 𝔼 d)‖ = 1 := by simp
  set α := inner ℝ (x : 𝔼 d) a with hα
  set β := inner ℝ (x : 𝔼 d) b with hβ
  have hbessel : α ^ 2 + β ^ 2 ≤ 1 := by
    have h0 := sq_nonneg ‖(x : 𝔼 d) - (α • a + β • b)‖
    rw [norm_sub_sq_real, norm_sq_smul_add_smul h, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, ← hα, ← hβ, hx] at h0
    linarith
  have hsub : rotVec a b t x - (x : 𝔼 d) =
      ((Real.cos t - 1) * α - Real.sin t * β) • a +
        (Real.sin t * α + (Real.cos t - 1) * β) • b := by
    rw [rotVec_eq, ← hα, ← hβ]
    module
  have hsq : dist (rot h t x) x ^ 2 = (2 - 2 * Real.cos t) * (α ^ 2 + β ^ 2) := by
    change dist (rotVec a b t x) (x : 𝔼 d) ^ 2 = _
    rw [dist_eq_norm, hsub, norm_sq_smul_add_smul h]
    linear_combination (α ^ 2 + β ^ 2) * Real.sin_sq_add_cos_sq t
  refine (sq_le_sq₀ dist_nonneg (abs_nonneg t)).1 ?_
  rw [sq_abs, hsq]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
  have h2 := Real.cos_le_one t
  exact (mul_le_of_le_one_right (by linarith) hbessel).trans (by linarith)

/-! ### Derivatives along rotations -/

/-- The angular derivative `X_i ∂_j - X_j ∂_i`. -/
def angDeriv (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial (Fin (d + 1)) ℂ :=
  .X i * MvPolynomial.pderiv j q - .X j * MvPolynomial.pderiv i q

/-- The derivative along the rotations in the plane of `a` and `b`:
`∑_{i,j} a_i b_j (X_i ∂_j - X_j ∂_i)`. -/
def rotDeriv (a b : 𝔼 d) (q : MvPolynomial (Fin (d + 1)) ℂ) : MvPolynomial (Fin (d + 1)) ℂ :=
  ∑ i, ∑ j, .C ((a i * b j : ℝ) : ℂ) * angDeriv i j q

/-- Multiplying a partial derivative by a variable does not increase the total degree. -/
private theorem totalDegree_X_mul_pderiv_le (i j : Fin (d + 1))
    (q : MvPolynomial (Fin (d + 1)) ℂ) :
    (.X i * MvPolynomial.pderiv j q).totalDegree ≤ q.totalDegree := by
  rcases eq_or_ne (MvPolynomial.pderiv j q) 0 with h | h
  · simp [h]
  have hq : q.totalDegree ≠ 0 := fun h0 ↦ h <| by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0, MvPolynomial.pderiv_C]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := MvPolynomial.totalDegree_pderiv_le j q
  rw [MvPolynomial.totalDegree_X]
  omega

/-- An angular derivative does not increase the total degree. -/
theorem totalDegree_angDeriv_le (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    (angDeriv i j q).totalDegree ≤ q.totalDegree :=
  (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (totalDegree_X_mul_pderiv_le i j q) (totalDegree_X_mul_pderiv_le j i q))

/-- The derivative along rotations does not increase the total degree. -/
theorem totalDegree_rotDeriv_le (a b : 𝔼 d) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    (rotDeriv a b q).totalDegree ≤ q.totalDegree := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
    MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_angDeriv_le i j q

/-- For `i ≠ j` the angular derivative belongs to a pair of vectors of the canonical basis. -/
theorem isONPair_single {i j : Fin (d + 1)} (hij : i ≠ j) :
    IsONPair (EuclideanSpace.single i (1 : ℝ) : 𝔼 d) (EuclideanSpace.single j 1) :=
  ⟨by simp, by simp, by simp [EuclideanSpace.inner_single_left, hij]⟩

/-- For two vectors of the canonical basis the derivative along the rotations is the angular
derivative. -/
theorem rotDeriv_single (i j : Fin (d + 1)) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    rotDeriv (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) q = angDeriv i j q := by
  rw [rotDeriv, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The chain rule for a polynomial along a curve. -/
private theorem hasDerivAt_eval_curve {γ : Fin (d + 1) → ℝ → ℂ} {γ' : Fin (d + 1) → ℂ} {t : ℝ}
    (hγ : ∀ k, HasDerivAt (γ k) (γ' k) t) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval (fun k ↦ γ k s) q)
      (∑ k, γ' k * MvPolynomial.eval (fun k ↦ γ k t) (MvPolynomial.pderiv k q)) t := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq =>
    simpa only [map_add, mul_add, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine (hp.fun_mul (hγ i)).congr_deriv ?_
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

/-- The derivative of a rotation. -/
private theorem hasDerivAt_rotVec {a b : 𝔼 d} (h : IsONPair a b) (x : 𝔼 d) (t : ℝ) :
    HasDerivAt (fun s ↦ rotVec a b s x)
      (inner ℝ (rotVec a b t x) a • b - inner ℝ (rotVec a b t x) b • a) t := by
  have h1 := ((Real.hasDerivAt_sin t).smul_const
    (inner ℝ x a • b - inner ℝ x b • a)).const_add x
  have h2 := ((Real.hasDerivAt_cos t).sub_const 1).smul_const (inner ℝ x a • a + inner ℝ x b • b)
  refine (h1.fun_add h2).congr_deriv ?_
  rw [inner_rotVec_left h, inner_rotVec_right h]
  module

/-- `rotDeriv`, evaluated at a point, is the directional derivative along the rotation. -/
private theorem eval_rotDeriv (a b y : 𝔼 d) (q : MvPolynomial (Fin (d + 1)) ℂ) :
    MvPolynomial.eval (fun i ↦ ((y i : ℝ) : ℂ)) (rotDeriv a b q) =
      ∑ k, (((inner ℝ y a • b - inner ℝ y b • a) k : ℝ) : ℂ) *
        MvPolynomial.eval (fun i ↦ ((y i : ℝ) : ℂ)) (MvPolynomial.pderiv k q) := by
  set D := fun k ↦ MvPolynomial.eval (fun i ↦ ((y i : ℝ) : ℂ)) (MvPolynomial.pderiv k q) with hD
  have hinner : ∀ c : 𝔼 d, ((inner ℝ y c : ℝ) : ℂ) = ∑ i, (c i : ℂ) * (y i : ℂ) := by
    intro c
    simp [PiLp.inner_apply]
  have hL : MvPolynomial.eval (fun i ↦ ((y i : ℝ) : ℂ)) (rotDeriv a b q) =
      ∑ i, ∑ j, ((a i : ℂ) * (y i : ℂ) * ((b j : ℂ) * D j) -
        (b j : ℂ) * (y j : ℂ) * ((a i : ℂ) * D i)) := by
    simp only [rotDeriv, angDeriv, map_sum, map_mul, map_sub, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Complex.ofReal_mul, hD]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hR : ∑ k, (((inner ℝ y a • b - inner ℝ y b • a) k : ℝ) : ℂ) * D k =
      (inner ℝ y a : ℂ) * ∑ j, (b j : ℂ) * D j - (inner ℝ y b : ℂ) * ∑ i, (a i : ℂ) * D i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul]
    ring
  rw [hL, hR, hinner, hinner, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

/-- The derivative of a polynomial along the rotations of the plane of `a` and `b` is `rotDeriv`. -/
theorem hasDerivAt_evalSph_rot {a b : 𝔼 d} (h : IsONPair a b)
    (q : MvPolynomial (Fin (d + 1)) ℂ) (x : Sph d) (t : ℝ) :
    HasDerivAt (fun s ↦ evalSph d q (rot h s x)) (evalSph d (rotDeriv a b q) (rot h t x)) t := by
  have hγ : ∀ k, HasDerivAt (fun s ↦ ((rotVec a b s x k : ℝ) : ℂ))
      (((inner ℝ (rotVec a b t x) a • b - inner ℝ (rotVec a b t x) b • a) k : ℝ) : ℂ) t :=
    fun k ↦ ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_rotVec h (x : 𝔼 d) t)).ofReal_comp
  simp only [evalSph_apply]
  rw [eval_rotDeriv]
  exact hasDerivAt_eval_curve hγ q

/-- The coordinates of a rotating point are trigonometric polynomials of degree one. -/
private theorem isTrig_rotVec_apply (a b x : 𝔼 d) (k : Fin (d + 1)) :
    IsTrig 1 fun t ↦ ((rotVec a b t x k : ℝ) : ℂ) := by
  set u := inner ℝ x a * b k - inner ℝ x b * a k
  set v := inner ℝ x a * a k + inner ℝ x b * b k
  have h : (fun t ↦ ((rotVec a b t x k : ℝ) : ℂ)) =
      (fun _ ↦ (x k : ℂ) - v) + (fun t ↦ (Real.sin t : ℂ)) * (fun _ ↦ (u : ℂ)) +
        (fun t ↦ (Real.cos t : ℂ)) * fun _ ↦ (v : ℂ) := by
    funext t
    simp only [rotVec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u, v,
      Pi.add_apply, Pi.mul_apply]
    push_cast
    ring
  rw [h]
  exact ((IsTrig.const 1 _).add (IsTrig.sin.mul (IsTrig.const 0 _))).add
    (IsTrig.cos.mul (IsTrig.const 0 _))

private theorem isTrig_pow {n : ℕ} {f : ℝ → ℂ} (hf : IsTrig n f) (k : ℕ) :
    IsTrig (k * n) (f ^ k) := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero]
    exact IsTrig.const 0 1
  | succ k ih =>
    rw [add_one_mul, pow_succ]
    exact ih.mul hf

private theorem isTrig_prod {ι : Type*} (s : Finset ι) {n : ι → ℕ} {F : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, IsTrig (n i) (F i)) : IsTrig (∑ i ∈ s, n i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact IsTrig.const 0 1
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (h a (Finset.mem_cons_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

/-- A polynomial of degree at most `L`, along the orbit of a point under the rotations of one
plane, is a trigonometric polynomial of degree at most `L`. -/
theorem isTrig_evalSph_rot {a b : 𝔼 d} (h : IsONPair a b) {q : MvPolynomial (Fin (d + 1)) ℂ}
    {L : ℕ} (hq : q.totalDegree ≤ L) (x : Sph d) : IsTrig L fun t ↦ evalSph d q (rot h t x) := by
  simp only [evalSph_apply, MvPolynomial.eval_eq']
  refine IsTrig.sum _ fun m hm ↦ ?_
  have hmon := isTrig_prod Finset.univ (n := fun i ↦ m i * 1)
    (F := fun i ↦ (fun t ↦ ((rotVec a b t x i : ℝ) : ℂ)) ^ m i)
    fun i _ ↦ isTrig_pow (isTrig_rotVec_apply a b x i) (m i)
  have hdeg : ∑ i, m i * 1 ≤ L := by
    refine le_trans (le_of_eq ?_) ((MvPolynomial.le_totalDegree hm).trans hq)
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    simp
  have := (IsTrig.const 0 (q.coeff m)).mul (hmon.mono hdeg)
  rw [zero_add] at this
  convert this using 1
  funext t
  simp [rot]

/-- **Bernstein's inequality** on the sphere, with the constant `9`. -/
theorem norm_evalSph_rotDeriv_le {a b : 𝔼 d} (h : IsONPair a b)
    {q : MvPolynomial (Fin (d + 1)) ℂ} {L : ℕ} (hq : q.totalDegree ≤ L) :
    ‖evalSph d (rotDeriv a b q)‖ ≤ 9 * L * ‖evalSph d q‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  have hb := (isTrig_evalSph_rot h hq x).norm_deriv_le
    (fun t ↦ (evalSph d q).norm_coe_le_norm (rot h t x)) 0
  rwa [(hasDerivAt_evalSph_rot h q x 0).deriv, rot_zero] at hb

/-- Bernstein's inequality for the angular derivatives. -/
theorem norm_evalSph_angDeriv_le (i j : Fin (d + 1)) {q : MvPolynomial (Fin (d + 1)) ℂ} {L : ℕ}
    (hq : q.totalDegree ≤ L) : ‖evalSph d (angDeriv i j q)‖ ≤ 9 * L * ‖evalSph d q‖ := by
  by_cases hij : i = j
  · subst hij
    rw [angDeriv, sub_self, map_zero, norm_zero]
    positivity
  rw [← rotDeriv_single]
  exact norm_evalSph_rotDeriv_le (isONPair_single hij) hq

/-- A polynomial of degree `≤ L` is Lipschitz with constant `18 L ‖Q‖`. -/
theorem norm_sub_le_of_mem_polySpace (hd : 1 ≤ d) {L : ℕ} {Q : C(Sph d, ℂ)}
    (hQ : Q ∈ polySpace d L) (u v : Sph d) : ‖Q u - Q v‖ ≤ 18 * L * ‖Q‖ * dist u v := by
  obtain ⟨q, hq, rfl⟩ := mem_polySpace.1 hQ
  obtain ⟨b, h, hv⟩ := exists_isONPair hd u v
  have hrot : rot h (geoDist u v) u = v :=
    Subtype.ext ((coe_rot_of_eq h _ rfl).trans hv.symm)
  set f : ℝ → ℂ := fun t ↦ evalSph d q (rot h t u) with hf
  have htrig : IsTrig L f := isTrig_evalSph_rot h hq u
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f)
    (C := 9 * L * ‖evalSph d q‖) (fun t _ ↦ htrig.differentiable t)
    (fun t _ ↦ htrig.norm_deriv_le (fun s ↦ (evalSph d q).norm_coe_le_norm (rot h s u)) t)
    (mem_univ (geoDist u v)) (mem_univ 0)
  simp only [hf, rot_zero, hrot, zero_sub, norm_neg,
    Real.norm_of_nonneg (geoDist_nonneg u v)] at hmv
  refine hmv.trans ?_
  have := mul_le_mul_of_nonneg_left (geoDist_le_two_mul_dist u v)
    (by positivity : (0 : ℝ) ≤ 9 * L * ‖evalSph d q‖)
  linarith

end ENS
