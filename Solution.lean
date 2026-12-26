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

public import Solution.Basic
public import Solution.RepeatedCase
public import Solution.SzegoMap
public import Solution.AnnulusArgument

@[expose] public section

open Polynomial ComplexInnerProductSpace

namespace CrouzeixConjecture

/-- Normalized distinct-eigenvalue case: `A₀ = upperTri 1 (-1) (2 * b)` with `b > 0`. -/
private lemma crouzeix_distinct_normalized {b : ℝ} (hb : 0 < b) (q : ℂ[X])
    (hq : ∀ z ∈ numericalRange (upperTri 1 (-1) ((2 * b : ℝ) : ℂ)), ‖q.eval z‖ ≤ 1) :
    ‖aeval (upperTri 1 (-1) ((2 * b : ℝ) : ℂ)) q‖ ≤ 2 := by
  have h1_mem : (1 : ℂ) ∈ numericalRange (upperTri 1 (-1) ((2 * b : ℝ) : ℂ)) := by
    refine ⟨WithLp.toLp 2 ![(1 : ℂ), 0], ?_, ?_⟩
    · have hsq : ‖(WithLp.toLp 2 ![(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ![(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2))
        simpa [Fin.sum_univ_two] using h
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2))]
    · rw [inner_upperTri]
      simp
  have hm1_mem : (-1 : ℂ) ∈ numericalRange (upperTri 1 (-1) ((2 * b : ℝ) : ℂ)) := by
    refine ⟨WithLp.toLp 2 ![(0 : ℂ), 1], ?_, ?_⟩
    · have hsq : ‖(WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))
        simpa [Fin.sum_univ_two] using h
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))]
    · rw [inner_upperTri]
      simp
  have hw₁ : ‖q.eval 1‖ ≤ 1 := hq 1 h1_mem
  have hw₂ : ‖q.eval (-1)‖ ≤ 1 := hq (-1) hm1_mem
  have hsp := crouzeix_two_point_schwarz_pick hb q hq
  have hr : 1 < rho b := one_lt_rho hb
  have hbound := two_point_algebraic_bound (szegoAlpha_pos hr) (szegoAlpha_lt_one hr) hb.le
    (four_mul_b_mul_szegoAlpha_lt hb) hw₁ hw₂ hsp
  have hnorm_off : ‖(b : ℂ) * (q.eval 1 - q.eval (-1))‖ = b * ‖q.eval 1 - q.eval (-1)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
  have heval : aeval (upperTri 1 (-1) ((2 * b : ℝ) : ℂ)) q =
      upperTri (q.eval 1) (q.eval (-1)) ((b : ℂ) * (q.eval 1 - q.eval (-1))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact aeval_upperTri_involution (b : ℂ) q
  rw [heval]
  apply norm_upperTri_le_two hw₁
  rw [hnorm_off]
  exact hbound

/-- Unit-normalized Crouzeix bound for any `2 × 2` upper-triangular operator with `c ≥ 0`. -/
private lemma crouzeix_upperTri_unit (l₁ l₂ : ℂ) {c : ℝ} (hc : 0 ≤ c) (p : ℂ[X])
    (hp : ∀ z ∈ numericalRange (upperTri l₁ l₂ (c : ℂ)), ‖p.eval z‖ ≤ 1) :
    ‖aeval (upperTri l₁ l₂ (c : ℂ)) p‖ ≤ 2 := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · -- Diagonal case `c = 0`
    have hl₁ : l₁ ∈ numericalRange (upperTri l₁ l₂ 0) := by
      refine ⟨WithLp.toLp 2 ![(1 : ℂ), 0], ?_, ?_⟩
      · have hsq : ‖(WithLp.toLp 2 ![(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ![(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2))
          simpa [Fin.sum_univ_two] using h
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2))]
      · rw [inner_upperTri]; simp
    have hl₂ : l₂ ∈ numericalRange (upperTri l₁ l₂ 0) := by
      refine ⟨WithLp.toLp 2 ![(0 : ℂ), 1], ?_, ?_⟩
      · have hsq : ‖(WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))
          simpa [Fin.sum_univ_two] using h
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))]
      · rw [inner_upperTri]; simp
    have hw₁ : ‖p.eval l₁‖ ≤ 1 := by simpa using hp l₁ hl₁
    have hw₂ : ‖p.eval l₂‖ ≤ 1 := by simpa using hp l₂ hl₂
    have heval : aeval (upperTri l₁ l₂ (0 : ℂ)) p = upperTri (p.eval l₁) (p.eval l₂) 0 :=
      aeval_upperTri_diag l₁ l₂ p
    simpa only [Complex.ofReal_zero, heval] using
      le_trans (norm_upperTri_diag_le zero_le_one hw₁ hw₂) (by norm_num)
  · by_cases heq : l₁ = l₂
    · -- Repeated eigenvalue case `l₁ = l₂`, `c > 0`
      subst heq
      exact crouzeix_repeated hc_pos p hp
    · -- Distinct eigenvalues `l₁ ≠ l₂`, `c > 0`: affine reduction to `upperTri 1 (-1) (2 * b)`
      set μ : ℂ := (l₁ + l₂) / 2
      set δ : ℂ := (l₁ - l₂) / 2
      have hδ_ne : δ ≠ 0 := by
        simp only [δ]
        exact div_ne_zero (sub_ne_zero.mpr heq) (by norm_num)
      have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ_ne
      set b : ℝ := c / (2 * ‖δ‖)
      have hb_pos : 0 < b := div_pos hc_pos (by positivity)
      set ω : ℂ := δ / (‖δ‖ : ℂ)
      have hω_norm : ‖ω‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, div_self hδ_pos.ne']
      have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; norm_num)
      -- Diagonal unitary phase rotation `V !₂[x₀, x₁] = !₂[x₀, ω * x₁]`
      let Vfun : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
        { toFun := fun x => WithLp.toLp 2 ![x 0, ω * x 1]
          map_add' := fun x y => by ext j; fin_cases j <;> simp [mul_add]
          map_smul' := fun r x => by ext j; fin_cases j <;> simp [mul_left_comm] }
      let Viso : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
        Vfun.isometryOfInner fun x y => by
          have hω_conj : starRingEnd ℂ ω * ω = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; simp
          simp only [Vfun, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two,
            RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
          calc y 0 * starRingEnd ℂ (x 0) + ω * y 1 * (starRingEnd ℂ ω * starRingEnd ℂ (x 1))
              = y 0 * starRingEnd ℂ (x 0) + (starRingEnd ℂ ω * ω) * (y 1 * starRingEnd ℂ (x 1)) := by
                ring
            _ = y 0 * starRingEnd ℂ (x 0) + y 1 * starRingEnd ℂ (x 1) := by rw [hω_conj, one_mul]
      let V : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
        Viso.toLinearIsometryEquiv rfl
      set A₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
        upperTri 1 (-1) ((2 * b : ℝ) : ℂ)
      set A₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
        V.symm.toContinuousLinearMap.comp ((upperTri l₁ l₂ (c : ℂ)).comp V.toContinuousLinearMap)
      have hA₁_eq : A₁ = δ • A₀ + μ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
        have hV_eq : (upperTri l₁ l₂ (c : ℂ)).comp V.toContinuousLinearMap =
            V.toContinuousLinearMap.comp (δ • A₀ + μ • 1) := by
          ext x j
          have hV_apply : ∀ y : EuclideanSpace ℂ (Fin 2),
              V.toContinuousLinearMap y = WithLp.toLp 2 ![y 0, ω * y 1] :=
            fun _ => rfl
          simp only [ContinuousLinearMap.comp_apply, hV_apply, add_apply, smul_apply,
            one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          fin_cases j
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, upperTri_apply_zero, A₀]
            have hcb : (c : ℂ) * ω = δ * ((2 * b : ℝ) : ℂ) := by
              simp only [ω, b]
              push_cast
              have hδ_c : (‖δ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
              field_simp [hδ_c]
            have hdl : δ * 1 + μ = l₁ := by simp only [δ, μ]; ring
            calc l₁ * x 0 + (c : ℂ) * (ω * x 1)
                = (δ * 1 + μ) * x 0 + ((c : ℂ) * ω) * x 1 := by rw [hdl]; ring
              _ = (δ * 1 + μ) * x 0 + (δ * ((2 * b : ℝ) : ℂ)) * x 1 := by rw [hcb]
              _ = δ * (1 * x 0 + ((2 * b : ℝ) : ℂ) * x 1) + μ * x 0 := by ring
          · simp only [Fin.mk_one, Matrix.cons_val_one, upperTri_apply_one, A₀]
            have hdl : δ * (-1) + μ = l₂ := by simp only [δ, μ]; ring
            calc l₂ * (ω * x 1) = ω * ((δ * (-1) + μ) * x 1) := by rw [hdl]; ring
              _ = ω * (δ * (-1 * x 1) + μ * x 1) := by ring
        ext x j
        have h1 := congrArg (fun f => V.symm (f x)) hV_eq
        change A₁ x = V.symm (V ((δ • A₀ + μ • 1) x)) at h1
        rw [V.symm_apply_apply] at h1
        exact congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v j) h1
      -- Define `q(z) = p(δ * z + μ)`
      let q : ℂ[X] := p.comp (C δ * X + C μ)
      have hq_bound : ∀ z ∈ numericalRange A₀, ‖q.eval z‖ ≤ 1 := by
        intro z hz
        rcases hz with ⟨x, hx_norm, rfl⟩
        have hmem_A₁ : δ * ⟪x, A₀ x⟫ + μ ∈ numericalRange A₁ := by
          refine ⟨x, hx_norm, ?_⟩
          rw [hA₁_eq]
          simp [inner_self_eq_norm_sq_to_K, hx_norm]
        rw [numericalRange_conj_linearIsometryEquiv (upperTri l₁ l₂ (c : ℂ)) V] at hmem_A₁
        have hq_eval : q.eval ⟪x, A₀ x⟫ = p.eval (δ * ⟪x, A₀ x⟫ + μ) := by
          simp [q, eval_comp]
        rw [hq_eval]
        exact hp _ hmem_A₁
      have hq_norm : ‖aeval A₀ q‖ ≤ 2 := crouzeix_distinct_normalized hb_pos q hq_bound
      have haeval_eq : aeval A₀ q = aeval A₁ p := by
        simp only [q, aeval_comp, map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
          hA₁_eq, smul_mul_assoc, one_mul]
      rw [haeval_eq, aeval_conj_linearIsometryEquiv (upperTri l₁ l₂ (c : ℂ)) V,
        norm_conj_linearIsometryEquiv _ V] at hq_norm
      exact hq_norm

/--
**The `2 × 2` case (Crouzeix 2004).**

Crouzeix's conjecture holds for `2 × 2` matrices: for every operator `T` on `ℂ²` and every
polynomial `p`, `‖p(T)‖ ≤ 2 sup_{z ∈ W(T)} |p(z)|`.
-/
theorem crouzeix_conjecture.variants.two_by_two
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (p : ℂ[X]) :
    ‖aeval T p‖ ≤ 2 * sSup ((fun z => ‖p.eval z‖) '' numericalRange T) := by
  obtain ⟨U, l₁, l₂, c, hc, hU⟩ := exists_schur_upperTri T
  set A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := upperTri l₁ l₂ (c : ℂ)
  have hW_eq : numericalRange A = numericalRange T := by
    rw [← hU]
    exact numericalRange_conj_linearIsometryEquiv T U
  have hnorm_eq : ‖aeval T p‖ = ‖aeval A p‖ := by
    rw [← hU, aeval_conj_linearIsometryEquiv T U, norm_conj_linearIsometryEquiv _ U]
  rw [hnorm_eq, ← hW_eq]
  set M : ℝ := sSup ((fun z => ‖p.eval z‖) '' numericalRange A)
  have hM_nonneg : 0 ≤ M := sSup_numericalRange_nonneg A p
  -- Prove `‖aeval A p‖ ≤ 2 * (M + ε)` for every `ε > 0`, then let `ε → 0⁺`
  apply le_of_forall_pos_le_add
  intro ε hε
  have hMe_pos : 0 < M + ε / 2 := by linarith
  let p₁ : ℂ[X] := C (((M + ε / 2 : ℝ) : ℂ)⁻¹) * p
  have hp₁ : ∀ z ∈ numericalRange A, ‖p₁.eval z‖ ≤ 1 := by
    intro z hz
    have hle : ‖p.eval z‖ ≤ M := norm_eval_le_sSup_numericalRange A p hz
    simp only [p₁, eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hMe_pos.le]
    rw [← div_eq_inv_mul, div_le_one hMe_pos]
    linarith
  have h1 : ‖aeval A p₁‖ ≤ 2 := crouzeix_upperTri_unit l₁ l₂ hc p₁ hp₁
  have haeval : aeval A p₁ = (((M + ε / 2 : ℝ) : ℂ)⁻¹) • aeval A p := by
    simp [p₁, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [haeval, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMe_pos.le,
    ← div_eq_inv_mul, div_le_iff₀ hMe_pos] at h1
  linarith

end CrouzeixConjecture
