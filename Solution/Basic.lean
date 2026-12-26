/-
Copyright 2026 Hong Haomiao (dumbjack) & Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Polynomial ComplexInnerProductSpace

namespace CrouzeixConjecture

/-- The **numerical range** `W(T)` of an operator `T` on a finite-dimensional complex Hilbert
space: the set of values `⟪x, T x⟫` over unit vectors `x`. -/
def numericalRange {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) : Set ℂ :=
  {z | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ ⟪x, T x⟫ = z}

/-! ### Basic properties of `numericalRange` -/

lemma numericalRange_nonempty {n : ℕ} [NeZero n]
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    (numericalRange T).Nonempty := by
  let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single 0 1
  refine ⟨⟪e, T e⟫, e, ?_, rfl⟩
  simp [e]

lemma norm_le_opNorm_of_mem_numericalRange {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    {z : ℂ} (hz : z ∈ numericalRange T) : ‖z‖ ≤ ‖T‖ := by
  obtain ⟨x, hx, rfl⟩ := hz
  calc ‖⟪x, T x⟫‖ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm x (T x)
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
    _ = ‖T‖ := by simp [hx]

lemma bddAbove_image_norm_eval_numericalRange {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (p : ℂ[X]) :
    BddAbove ((fun z => ‖p.eval z‖) '' numericalRange T) := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) ‖T‖) := isCompact_closedBall 0 ‖T‖
  have hcont : Continuous (fun z : ℂ => ‖p.eval z‖) := p.continuous.norm
  obtain ⟨C, hC⟩ := (hcomp.image hcont).isBounded.subset_closedBall 0
  refine ⟨C, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzball : z ∈ Metric.closedBall (0 : ℂ) ‖T‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_opNorm_of_mem_numericalRange T hz
  have hmem : ‖p.eval z‖ ∈ Metric.closedBall (0 : ℝ) C := hC ⟨z, hzball, rfl⟩
  have hle := Metric.mem_closedBall.mp hmem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hle
  exact hle

lemma norm_eval_le_sSup_numericalRange {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (p : ℂ[X])
    {z : ℂ} (hz : z ∈ numericalRange T) :
    ‖p.eval z‖ ≤ sSup ((fun w => ‖p.eval w‖) '' numericalRange T) :=
  le_csSup (bddAbove_image_norm_eval_numericalRange T p) ⟨z, hz, rfl⟩

lemma sSup_numericalRange_nonneg {n : ℕ} [NeZero n]
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (p : ℂ[X]) :
    0 ≤ sSup ((fun w => ‖p.eval w‖) '' numericalRange T) := by
  obtain ⟨z, hz⟩ := numericalRange_nonempty T
  exact le_trans (norm_nonneg _) (norm_eval_le_sSup_numericalRange T p hz)

/-! ### Unitary and affine invariance -/

lemma numericalRange_conj_linearIsometryEquiv {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    numericalRange (U.symm.toContinuousLinearMap.comp (T.comp U.toContinuousLinearMap)) =
      numericalRange T := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨U x, by simpa using hx, ?_⟩
    change ⟪U x, T (U x)⟫ = ⟪x, U.symm (T (U x))⟫
    have h := U.inner_map_map x (U.symm (T (U x)))
    simpa using h
  · rintro ⟨y, hy, rfl⟩
    refine ⟨U.symm y, by simpa using hy, ?_⟩
    change ⟪U.symm y, U.symm (T (U (U.symm y)))⟫ = ⟪y, T y⟫
    rw [U.apply_symm_apply]
    exact U.symm.inner_map_map y (T y)

lemma aeval_conj_linearIsometryEquiv {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (p : ℂ[X]) :
    aeval (U.symm.toContinuousLinearMap.comp (T.comp U.toContinuousLinearMap)) p =
      U.symm.toContinuousLinearMap.comp ((aeval T p).comp U.toContinuousLinearMap) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ext x
    simp
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow :
        (U.symm.toContinuousLinearMap.comp (T.comp U.toContinuousLinearMap)) ^ k =
          U.symm.toContinuousLinearMap.comp ((T ^ k).comp U.toContinuousLinearMap) := by
      induction k with
      | zero =>
        ext x
        simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        ext x
        simp
    rw [hpow]
    ext x
    simp

lemma norm_conj_linearIsometryEquiv {n : ℕ}
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    ‖U.symm.toContinuousLinearMap.comp (A.comp U.toContinuousLinearMap)‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (fun x => ?_)
    change ‖U.symm (A (U x))‖ ≤ ‖A‖ * ‖x‖
    rw [U.symm.norm_map]
    calc ‖A (U x)‖ ≤ ‖A‖ * ‖U x‖ := A.le_opNorm (U x)
      _ = ‖A‖ * ‖x‖ := by rw [U.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => ?_)
    have h := (U.symm.toContinuousLinearMap.comp (A.comp U.toContinuousLinearMap)).le_opNorm
      (U.symm y)
    change ‖U.symm (A (U (U.symm y)))‖ ≤ _ at h
    rw [U.apply_symm_apply, U.symm.norm_map, U.symm.norm_map] at h
    exact h

/-! ### Explicit `2 × 2` upper-triangular operators -/

/-- The `2 × 2` upper-triangular operator `[[a, c], [0, d]]` on `ℂ²`. -/
noncomputable def upperTri (a d c : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![a * x 0 + c * x 1, d * x 1]
      map_add' := fun x y => by
        ext j
        fin_cases j
        · simp [mul_add]; ring
        · simp [mul_add]
      map_smul' := fun r x => by
        ext j
        fin_cases j
        · simp; ring
        · simp; ring }

@[simp] lemma upperTri_apply_zero (a d c : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    upperTri a d c x 0 = a * x 0 + c * x 1 := rfl

@[simp] lemma upperTri_apply_one (a d c : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    upperTri a d c x 1 = d * x 1 := rfl

lemma upperTri_add (a₁ d₁ c₁ a₂ d₂ c₂ : ℂ) :
    upperTri a₁ d₁ c₁ + upperTri a₂ d₂ c₂ = upperTri (a₁ + a₂) (d₁ + d₂) (c₁ + c₂) := by
  ext x j
  fin_cases j <;> simp <;> ring

lemma upperTri_smul (r a d c : ℂ) :
    r • upperTri a d c = upperTri (r * a) (r * d) (r * c) := by
  ext x j
  fin_cases j <;> simp <;> ring

lemma upperTri_mul (a₁ d₁ c₁ a₂ d₂ c₂ : ℂ) :
    upperTri a₁ d₁ c₁ * upperTri a₂ d₂ c₂ =
      upperTri (a₁ * a₂) (d₁ * d₂) (a₁ * c₂ + c₁ * d₂) := by
  ext x j
  fin_cases j <;> simp <;> ring

lemma upperTri_one : upperTri 1 1 0 = 1 := by
  ext x j
  fin_cases j <;> simp

lemma upperTri_zero : upperTri 0 0 0 = 0 := by
  ext x j
  fin_cases j <;> simp

lemma inner_upperTri (a d c : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, upperTri a d c x⟫ =
      a * ((starRingEnd ℂ) (x 0) * x 0) +
      c * ((starRingEnd ℂ) (x 0) * x 1) +
      d * ((starRingEnd ℂ) (x 1) * x 1) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    upperTri_apply_zero, upperTri_apply_one]
  ring

lemma diag_mem_numericalRange_upperTri (a d c : ℂ) :
    a ∈ numericalRange (upperTri a d c) ∧ d ∈ numericalRange (upperTri a d c) := by
  constructor
  · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    rw [inner_upperTri]
    simp
  · refine ⟨EuclideanSpace.single 1 1, by simp, ?_⟩
    rw [inner_upperTri]
    simp

/-! ### Polynomial evaluation on `upperTri` -/

lemma aeval_upperTri_diag (a d : ℂ) (p : ℂ[X]) :
    aeval (upperTri a d 0) p = upperTri (p.eval a) (p.eval d) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq, upperTri_add]
  | monomial k r =>
    simp only [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
    have hpow : (upperTri a d 0) ^ k = upperTri (a ^ k) (d ^ k) 0 := by
      induction k with
      | zero => simp [upperTri_one]
      | succ k ih =>
        rw [pow_succ, pow_succ, pow_succ, ih, upperTri_mul]
        simp
    rw [hpow, upperTri_smul, mul_zero]

lemma aeval_upperTri_repeated (a c : ℂ) (p : ℂ[X]) :
    aeval (upperTri a a c) p = upperTri (p.eval a) (p.eval a) (c * p.derivative.eval a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, eval_add, upperTri_add]
    congr 1
    ring
  | monomial k r =>
    simp only [aeval_monomial, eval_monomial, derivative_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    have hpow : (upperTri a a c) ^ k =
        upperTri (a ^ k) (a ^ k) (c * ((k : ℂ) * a ^ (k - 1))) := by
      induction k with
      | zero => simp [upperTri_one]
      | succ k ih =>
        rw [pow_succ, ih, upperTri_mul]
        congr 1
        · cases k with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
            ring
    rw [hpow, upperTri_smul]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      congr 1
      ring

lemma aeval_upperTri_involution (b : ℂ) (p : ℂ[X]) :
    aeval (upperTri 1 (-1) (2 * b)) p =
      upperTri (p.eval 1) (p.eval (-1)) (b * (p.eval 1 - p.eval (-1))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, eval_add, upperTri_add]
    congr 1
    ring
  | monomial k r =>
    simp only [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
    have hpow : (upperTri 1 (-1) (2 * b)) ^ k =
        upperTri ((1 : ℂ) ^ k) ((-1 : ℂ) ^ k) (b * ((1 : ℂ) ^ k - (-1 : ℂ) ^ k)) := by
      induction k with
      | zero => simp [upperTri_one]
      | succ k ih =>
        rw [pow_succ, ih, upperTri_mul]
        congr 1
        ring
    rw [hpow, upperTri_smul]
    congr 1
    ring

/-! ### Exact `2 × 2` operator norm criterion -/

lemma norm_upperTri_le_two {w₁ w₂ γ : ℂ} (hw₁ : ‖w₁‖ ≤ 1)
    (hdet : 4 * ‖γ‖ ^ 2 ≤ (4 - ‖w₁‖ ^ 2) * (4 - ‖w₂‖ ^ 2)) :
    ‖upperTri w₁ w₂ γ‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_)
  have hxsq : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq x
  have hysq : ‖upperTri w₁ w₂ γ x‖ ^ 2 = ‖w₁ * x 0 + γ * x 1‖ ^ 2 + ‖w₂ * x 1‖ ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq (upperTri w₁ w₂ γ x)
  have hle_sq : ‖upperTri w₁ w₂ γ x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [hysq, mul_pow, hxsq]
    have htri : ‖w₁ * x 0 + γ * x 1‖ ≤ ‖w₁‖ * ‖x 0‖ + ‖γ‖ * ‖x 1‖ := by
      calc ‖w₁ * x 0 + γ * x 1‖ ≤ ‖w₁ * x 0‖ + ‖γ * x 1‖ := norm_add_le _ _
        _ = ‖w₁‖ * ‖x 0‖ + ‖γ‖ * ‖x 1‖ := by rw [norm_mul, norm_mul]
    have htri_sq : ‖w₁ * x 0 + γ * x 1‖ ^ 2 ≤ (‖w₁‖ * ‖x 0‖ + ‖γ‖ * ‖x 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : ‖w₂ * x 1‖ ^ 2 = ‖w₂‖ ^ 2 * ‖x 1‖ ^ 2 := by rw [norm_mul, mul_pow]
    rw [h2]
    set u := ‖x 0‖
    set v := ‖x 1‖
    set r₁ := ‖w₁‖
    set r₂ := ‖w₂‖
    set g := ‖γ‖
    have hr₁_pos : 0 < 4 - r₁ ^ 2 := by nlinarith [norm_nonneg w₁]
    have hkey :
        (4 - r₁ ^ 2) * ((4 * (u ^ 2 + v ^ 2)) - ((r₁ * u + g * v) ^ 2 + r₂ ^ 2 * v ^ 2)) =
          ((4 - r₁ ^ 2) * u - r₁ * g * v) ^ 2 +
            ((4 - r₁ ^ 2) * (4 - r₂ ^ 2) - 4 * g ^ 2) * v ^ 2 := by ring
    have hnonneg :
        0 ≤ (4 - r₁ ^ 2) * ((4 * (u ^ 2 + v ^ 2)) - ((r₁ * u + g * v) ^ 2 + r₂ ^ 2 * v ^ 2)) := by
      rw [hkey]
      nlinarith [sq_nonneg ((4 - r₁ ^ 2) * u - r₁ * g * v), sq_nonneg v]
    have hquad : (r₁ * u + g * v) ^ 2 + r₂ ^ 2 * v ^ 2 ≤ 4 * (u ^ 2 + v ^ 2) := by
      nlinarith
    linarith
  nlinarith [norm_nonneg (upperTri w₁ w₂ γ x), norm_nonneg x]

lemma norm_upperTri_diag_le {w₁ w₂ : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hw₁ : ‖w₁‖ ≤ M) (hw₂ : ‖w₂‖ ≤ M) :
    ‖upperTri w₁ w₂ 0‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM (fun x => ?_)
  have hxsq : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq x
  have hysq : ‖upperTri w₁ w₂ 0 x‖ ^ 2 = ‖w₁‖ ^ 2 * ‖x 0‖ ^ 2 + ‖w₂‖ ^ 2 * ‖x 1‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (upperTri w₁ w₂ 0 x)
    simpa [Fin.sum_univ_two, norm_mul, mul_pow] using h
  have hle_sq : ‖upperTri w₁ w₂ 0 x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [hysq, mul_pow, hxsq]
    have h1 : ‖w₁‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw₁ 2
    have h2 : ‖w₂‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw₂ 2
    nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  nlinarith [norm_nonneg (upperTri w₁ w₂ 0 x), mul_nonneg hM (norm_nonneg x)]

/-! ### Schur triangularization for `2 × 2` complex operators -/

/-- Every `2 × 2` complex operator is unitarily equivalent to an upper-triangular operator
with nonnegative real off-diagonal entry. -/
lemma exists_schur_upperTri
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    ∃ (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
      (l₁ l₂ : ℂ) (c : ℝ), 0 ≤ c ∧
      U.symm.toContinuousLinearMap.comp (T.comp U.toContinuousLinearMap) =
        upperTri l₁ l₂ (c : ℂ) := by
  have : Nontrivial (EuclideanSpace ℂ (Fin 2)) := by
    refine ⟨⟨EuclideanSpace.single 0 1, 0, ?_⟩⟩
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
    simp at h0
  obtain ⟨l₁, hl₁⟩ := Module.End.exists_eigenvalue T.toLinearMap
  obtain ⟨v, hv_mem, hv_ne⟩ := hl₁.exists_hasEigenvector
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set e₁ : EuclideanSpace ℂ (Fin 2) := ((‖v‖ : ℂ)⁻¹) • v
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_norm_pos.le,
      inv_mul_cancel₀ hv_norm_pos.ne']
  have he₁_eig : T e₁ = l₁ • e₁ := by
    have hTv : T v = l₁ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    change T (((‖v‖ : ℂ)⁻¹) • v) = l₁ • (((‖v‖ : ℂ)⁻¹) • v)
    rw [map_smul, hTv, smul_comm]
  let e₂₀ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![-starRingEnd ℂ (e₁ 1), starRingEnd ℂ (e₁ 0)]
  have he₁_sq : ‖e₁ 0‖ ^ 2 + ‖e₁ 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq e₁
    rw [he₁_norm] at h
    simpa [Fin.sum_univ_two] using h.symm
  have he₂₀_norm : ‖e₂₀‖ = 1 := by
    have hsq : ‖e₂₀‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq e₂₀
      simp only [Fin.sum_univ_two, e₂₀, Matrix.cons_val_zero,
        Matrix.cons_val_one, norm_neg, RCLike.norm_conj] at h
      linarith
    nlinarith [norm_nonneg e₂₀]
  have he₁₂₀_orth : ⟪e₁, e₂₀⟫ = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, e₂₀,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  set c₀ : ℂ := ⟪e₁, T e₂₀⟫
  set c : ℝ := ‖c₀‖
  let ω : ℂ := if c₀ = 0 then 1 else starRingEnd ℂ c₀ / (c : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    by_cases hc : c₀ = 0
    · simp [ω, hc]
    · have hcpos : 0 < c := norm_pos_iff.mpr hc
      simp only [ω, hc, ↓reduceIte, norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hcpos.le, c]
      exact div_self hcpos.ne'
  set e₂ : EuclideanSpace ℂ (Fin 2) := ω • e₂₀
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, hω_norm, he₂₀_norm, mul_one]
  have he₁₂_orth : ⟪e₁, e₂⟫ = 0 := by
    simp [e₂, he₁₂₀_orth]
  have he₂₁_orth : ⟪e₂, e₁⟫ = 0 := by
    rw [← inner_conj_symm, he₁₂_orth, map_zero]
  have h_off : ⟪e₁, T e₂⟫ = (c : ℂ) := by
    simp only [e₂, map_smul, inner_smul_right]
    change ω * c₀ = (c : ℂ)
    by_cases hc : c₀ = 0
    · simp [ω, hc, c]
    · have hcpos : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      simp only [ω, hc, ↓reduceIte]
      have hmul : starRingEnd ℂ c₀ * c₀ = (c : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [div_mul_eq_mul_div, hmul, sq, mul_div_cancel_right₀ _ hcpos]
  let Ufun : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun x => x 0 • e₁ + x 1 • e₂
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun r x => by simp [smul_add, mul_smul] }
  let Uiso : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Ufun.isometryOfInner fun x y => by
      simp only [Ufun, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, he₁₂_orth, he₂₁_orth,
        inner_self_eq_norm_sq_to_K, he₁_norm, he₂_norm,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
      simp [mul_comm]
  let U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Uiso.toLinearIsometryEquiv rfl
  set l₂ : ℂ := ⟪e₂, T e₂⟫
  refine ⟨U, l₁, l₂, c, norm_nonneg c₀, ?_⟩
  ext x j
  have hU_apply : ∀ y : EuclideanSpace ℂ (Fin 2), U y = y 0 • e₁ + y 1 • e₂ := fun _ => rfl
  have hTe₂ : T e₂ = (c : ℂ) • e₁ + l₂ • e₂ := by
    set y : EuclideanSpace ℂ (Fin 2) := U.symm (T e₂)
    have hUy : T e₂ = y 0 • e₁ + y 1 • e₂ := by
      have := (U.apply_symm_apply (T e₂)).symm
      rwa [hU_apply] at this
    have hy0 : y 0 = (c : ℂ) := by
      have h := congrArg (fun w => ⟪e₁, w⟫) hUy
      simp only [h_off, inner_add_right, inner_smul_right, he₁₂_orth,
        inner_self_eq_norm_sq_to_K, he₁_norm, mul_zero, add_zero] at h
      simpa using h.symm
    have hy1 : y 1 = l₂ := by
      have h := congrArg (fun w => ⟪e₂, w⟫) hUy
      simp only [inner_add_right, inner_smul_right, he₂₁_orth,
        inner_self_eq_norm_sq_to_K, he₂_norm, mul_zero, zero_add] at h
      simpa using h.symm
    rw [hUy, hy0, hy1]
  have hTU : T (U x) = U (upperTri l₁ l₂ (c : ℂ) x) := by
    rw [hU_apply x, hU_apply (upperTri l₁ l₂ (c : ℂ) x)]
    simp only [map_add, map_smul, he₁_eig, hTe₂, upperTri_apply_zero, upperTri_apply_one,
      smul_add, add_smul, smul_smul]
    have h1 : x 0 * l₁ = l₁ * x 0 := mul_comm _ _
    have h2 : x 1 * (c : ℂ) = (c : ℂ) * x 1 := mul_comm _ _
    have h3 : x 1 * l₂ = l₂ * x 1 := mul_comm _ _
    rw [h1, h2, h3]
    abel
  have hfinal : U.symm (T (U x)) = upperTri l₁ l₂ (c : ℂ) x := by
    rw [hTU, U.symm_apply_apply]
  exact congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v j) hfinal

/-! ### Elementary 5-line algebraic inequality for the two-point Schwarz–Pick bound -/

/-- Pure algebraic inequality: if `α ∈ (0, 1)`, `b ≥ 0` with `4 b α ≤ 4 - α²`, and
`‖w₁ - w₂‖ ≤ (2α / (1 + α²)) * ‖1 - conj(w₂) w₁‖` with `‖w₁‖, ‖w₂‖ ≤ 1`, then
`4 (b ‖w₁ - w₂‖)² ≤ (4 - ‖w₁‖²)(4 - ‖w₂‖²)`. -/
lemma two_point_algebraic_bound {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 ≤ b)
    (hbα : 4 * b * α ≤ 4 - α ^ 2) {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1)
    (hsp : ‖w₁ - w₂‖ ≤ (2 * α / (1 + α ^ 2)) * ‖1 - starRingEnd ℂ w₂ * w₁‖) :
    4 * (b * ‖w₁ - w₂‖) ^ 2 ≤ (4 - ‖w₁‖ ^ 2) * (4 - ‖w₂‖ ^ 2) := by
  set x := ‖w₁‖
  set y := ‖w₂‖
  set d := ‖w₁ - w₂‖
  have hx0 : 0 ≤ x := norm_nonneg w₁
  have hy0 : 0 ≤ y := norm_nonneg w₂
  have hd0 : 0 ≤ d := norm_nonneg (w₁ - w₂)
  have hid : ‖1 - starRingEnd ℂ w₂ * w₁‖ ^ 2 - d ^ 2 = (1 - x ^ 2) * (1 - y ^ 2) := by
    have h1 : (‖1 - starRingEnd ℂ w₂ * w₁‖ ^ 2 : ℝ) =
        Complex.normSq (1 - starRingEnd ℂ w₂ * w₁) := (Complex.normSq_eq_norm_sq _).symm
    have h2 : (d ^ 2 : ℝ) = Complex.normSq (w₁ - w₂) := (Complex.normSq_eq_norm_sq _).symm
    have hx2 : (x ^ 2 : ℝ) = Complex.normSq w₁ := (Complex.normSq_eq_norm_sq _).symm
    have hy2 : (y ^ 2 : ℝ) = Complex.normSq w₂ := (Complex.normSq_eq_norm_sq _).symm
    rw [h1, h2, hx2, hy2]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  set u := Real.sqrt (1 - x ^ 2)
  set v := Real.sqrt (1 - y ^ 2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hv2 : v ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
  have hd_sp : (1 - α ^ 2) * d ≤ 2 * α * (u * v) := by
    have hsq : d ^ 2 ≤ (2 * α / (1 + α ^ 2)) ^ 2 * ‖1 - starRingEnd ℂ w₂ * w₁‖ ^ 2 := by
      have h := pow_le_pow_left₀ hd0 hsp 2
      rwa [mul_pow] at h
    have hpos : 0 < (1 + α ^ 2) ^ 2 := by positivity
    have hmul : (1 + α ^ 2) ^ 2 * d ^ 2 ≤ 4 * α ^ 2 * ‖1 - starRingEnd ℂ w₂ * w₁‖ ^ 2 := by
      have h' := mul_le_mul_of_nonneg_left hsq hpos.le
      have hrw : (1 + α ^ 2) ^ 2 * ((2 * α / (1 + α ^ 2)) ^ 2 * ‖1 - starRingEnd ℂ w₂ * w₁‖ ^ 2) =
          4 * α ^ 2 * ‖1 - starRingEnd ℂ w₂ * w₁‖ ^ 2 := by
        field_simp
        ring
      linarith
    have h1 : ‖1 - starRingEnd ℂ w₂ * w₁‖ ^ 2 = d ^ 2 + u ^ 2 * v ^ 2 := by
      rw [hu2, hv2]
      linarith [hid]
    have hsp_sq : ((1 - α ^ 2) * d) ^ 2 ≤ (2 * α * (u * v)) ^ 2 := by
      rw [h1] at hmul
      nlinarith
    have h1a : 0 ≤ (1 - α ^ 2) * d := mul_nonneg (by nlinarith) hd0
    have h2a : 0 ≤ 2 * α * (u * v) := by positivity
    nlinarith
  have hd_tri : d ≤ x + y := norm_sub_le w₁ w₂
  set p := u * v
  have hp0 : 0 ≤ p := mul_nonneg hu0 hv0
  have hp1 : p ≤ 1 := by
    have : u ^ 2 ≤ 1 := by nlinarith
    have : v ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (u - v)]
  have hstepA : (3 + p) ^ 2 ≤ (4 - x ^ 2) * (4 - y ^ 2) := by
    have h4x : 4 - x ^ 2 = 3 + u ^ 2 := by linarith
    have h4y : 4 - y ^ 2 = 3 + v ^ 2 := by linarith
    rw [h4x, h4y]
    nlinarith [sq_nonneg (u - v)]
  have hstepB : x + y ≤ 2 * Real.sqrt (1 - p) := by
    have hsq : (x + y) ^ 2 ≤ (2 * Real.sqrt (1 - p)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [sq_nonneg (x - y), sq_nonneg (u - v)]
    nlinarith [Real.sqrt_nonneg (1 - p)]
  have hstepC : (4 + α ^ 2) * p + 3 * α * (x + y) ≤ (1 + α ^ 2) * (3 + p) := by
    have hamgm : 2 * α * Real.sqrt (1 - p) ≤ α ^ 2 + (1 - p) := by
      have hsq : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
      nlinarith [sq_nonneg (Real.sqrt (1 - p) - α)]
    nlinarith
  have hstepD : (4 - α ^ 2) * d ≤ 2 * α * (3 + p) := by
    have h1 : (4 + α ^ 2) * ((1 - α ^ 2) * d) ≤ (4 + α ^ 2) * (2 * α * p) :=
      mul_le_mul_of_nonneg_left hd_sp (by positivity)
    have h2 : 6 * α ^ 2 * d ≤ 6 * α ^ 2 * (x + y) :=
      mul_le_mul_of_nonneg_left hd_tri (by positivity)
    have h3 : (1 + α ^ 2) * ((4 - α ^ 2) * d) ≤
        2 * α * ((4 + α ^ 2) * p + 3 * α * (x + y)) := by linarith
    have h4 : 2 * α * ((4 + α ^ 2) * p + 3 * α * (x + y)) ≤
        2 * α * ((1 + α ^ 2) * (3 + p)) :=
      mul_le_mul_of_nonneg_left hstepC (by positivity)
    have h5 : (1 + α ^ 2) * ((4 - α ^ 2) * d) ≤ (1 + α ^ 2) * (2 * α * (3 + p)) := by linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hbd : 2 * b * d ≤ 3 + p := by
    have h1 : 4 * b * α * d ≤ (4 - α ^ 2) * d := mul_le_mul_of_nonneg_right hbα hd0
    have h2 : (2 * α) * (2 * b * d) ≤ (2 * α) * (3 + p) := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hbd_sq : (2 * b * d) ^ 2 ≤ (3 + p) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hbd 2
  calc 4 * (b * d) ^ 2 = (2 * b * d) ^ 2 := by ring
    _ ≤ (3 + p) ^ 2 := hbd_sq
    _ ≤ (4 - x ^ 2) * (4 - y ^ 2) := hstepA

end CrouzeixConjecture
