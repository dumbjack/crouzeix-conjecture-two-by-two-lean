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

@[expose] public section

open Polynomial ComplexInnerProductSpace

namespace CrouzeixConjecture

/-- For `c > 0`, the closed disk `closedBall a (c / 2)` is contained in the numerical range
of the `2 × 2` Jordan-like operator `upperTri a a c`. -/
lemma closedBall_subset_numericalRange_repeated {a : ℂ} {c : ℝ} (hc : 0 < c) :
    Metric.closedBall a (c / 2) ⊆ numericalRange (upperTri a a (c : ℂ)) := by
  intro z hz
  set w : ℂ := z - a
  have hw : ‖w‖ ≤ c / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm, w] using hz
  set r : ℝ := ‖w‖ / c
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg w) hc.le
  have hr_half : r ≤ 1 / 2 := by
    rw [div_le_iff₀ hc]
    linarith
  have h1m4 : 0 ≤ 1 - 4 * r ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (1 - 4 * r ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - 4 * r ^ 2 := Real.sq_sqrt h1m4
  have hs1 : s ≤ 1 := by nlinarith
  set u : ℝ := Real.sqrt ((1 + s) / 2)
  set v : ℝ := Real.sqrt ((1 - s) / 2)
  have hu2 : u ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
  have hv2 : v ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
  have huv_sq : u ^ 2 + v ^ 2 = 1 := by linarith
  have huv_prod : u * v = r := by
    have hsq : (u * v) ^ 2 = r ^ 2 := by
      rw [mul_pow, hu2, hv2]
      nlinarith
    have hnonneg : 0 ≤ u * v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  let ω : ℂ := if w = 0 then 1 else w / (‖w‖ : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    by_cases h0 : w = 0
    · simp [ω, h0]
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
      simp only [ω, h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      exact div_self hpos.ne'
  have hω_mul : (‖w‖ : ℂ) * ω = w := by
    by_cases h0 : w = 0
    · simp [ω, h0]
    · have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      simp only [ω, h0, ↓reduceIte]
      exact mul_div_cancel₀ w hne
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(u : ℂ), (v : ℂ) * ω]
  refine ⟨x, ?_, ?_⟩
  · have hsq : ‖x‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        norm_mul, Complex.norm_real, hω_norm, mul_one, Real.norm_eq_abs, sq_abs] at h
      linarith
    nlinarith [norm_nonneg x]
  · rw [inner_upperTri]
    have hx0 : x 0 = (u : ℂ) := rfl
    have hx1 : x 1 = (v : ℂ) * ω := rfl
    rw [hx0, hx1]
    have hconj0 : (starRingEnd ℂ) (u : ℂ) * (u : ℂ) = ((u ^ 2 : ℝ) : ℂ) := by
      simp [Complex.conj_ofReal, sq]
    have hconj1 : (starRingEnd ℂ) ((v : ℂ) * ω) * ((v : ℂ) * ω) = ((v ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, Complex.conj_ofReal]
      have hω1 : (starRingEnd ℂ) ω * ω = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]
        simp
      calc (v : ℂ) * (starRingEnd ℂ) ω * ((v : ℂ) * ω)
          = (v : ℂ) * (v : ℂ) * ((starRingEnd ℂ) ω * ω) := by ring
        _ = (v : ℂ) * (v : ℂ) * 1 := by rw [hω1]
        _ = ((v ^ 2 : ℝ) : ℂ) := by simp [sq]
    have hcross : (starRingEnd ℂ) (u : ℂ) * ((v : ℂ) * ω) = ((r : ℝ) : ℂ) * ω := by
      rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, huv_prod]
    rw [hconj0, hconj1, hcross]
    have hcr : (c : ℂ) * (r : ℂ) = (‖w‖ : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      exact mul_div_cancel₀ ‖w‖ hc.ne'
    calc a * ((u ^ 2 : ℝ) : ℂ) + (c : ℂ) * ((r : ℂ) * ω) + a * ((v ^ 2 : ℝ) : ℂ)
        = a * (((u ^ 2 + v ^ 2 : ℝ) : ℂ)) + ((c : ℂ) * (r : ℂ)) * ω := by push_cast; ring
      _ = a * 1 + (‖w‖ : ℂ) * ω := by rw [huv_sq, hcr]; simp
      _ = a + w := by rw [mul_one, hω_mul]
      _ = z := by simp [w]

/-- Crouzeix's inequality for the repeated-eigenvalue `2 × 2` operator `upperTri a a c` (`c > 0`). -/
lemma crouzeix_repeated {a : ℂ} {c : ℝ} (hc : 0 < c) (p : ℂ[X])
    (hp : ∀ z ∈ numericalRange (upperTri a a (c : ℂ)), ‖p.eval z‖ ≤ 1) :
    ‖aeval (upperTri a a (c : ℂ)) p‖ ≤ 2 := by
  rw [aeval_upperTri_repeated]
  set R : ℝ := c / 2
  have hR : 0 < R := half_pos hc
  have hdisk : ∀ z ∈ Metric.closedBall a R, ‖p.eval z‖ ≤ 1 := fun z hz =>
    hp z (closedBall_subset_numericalRange_repeated hc hz)
  set w₀ : ℂ := p.eval a
  have hw₀ : ‖w₀‖ ≤ 1 := hdisk a (Metric.mem_closedBall_self hR.le)
  by_cases h1 : ‖w₀‖ = 1
  · -- Maximum modulus principle: `p.eval` is constant on `ball a R`, so `p.derivative.eval a = 0`
    have hconst : Set.EqOn (fun z => p.eval z) (fun _ => w₀) (Metric.ball a R) := by
      apply Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball a R).isPreconnected
        Metric.isOpen_ball p.differentiable.differentiableOn (Metric.mem_ball_self hR)
      intro z hz
      simpa [w₀, h1] using hdisk z (Metric.ball_subset_closedBall hz)
    have hderiv0 : deriv (fun z => p.eval z) a = 0 := by
      have hev : (fun z => p.eval z) =ᶠ[nhds a] (fun _ => w₀) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball a R, Metric.ball_mem_nhds a hR, hconst⟩
      rw [hev.deriv_eq, deriv_const]
    have hpd : p.derivative.eval a = 0 := by
      rwa [← p.hasDerivAt a |>.deriv]
    rw [hpd, mul_zero]
    exact le_trans (norm_upperTri_diag_le zero_le_one hw₀ hw₀) (by norm_num)
  · -- `‖w₀‖ < 1`: apply Schwarz–Pick to `g(ζ) = (p(a + R ζ) - w₀) / (1 - conj(w₀) p(a + R ζ))`
    have hw₀_lt : ‖w₀‖ < 1 := lt_of_le_of_ne hw₀ h1
    let g : ℂ → ℂ := fun ζ =>
      (p.eval (a + (R : ℂ) * ζ) - w₀) / (1 - starRingEnd ℂ w₀ * p.eval (a + (R : ℂ) * ζ))
    have hdenom_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        1 - starRingEnd ℂ w₀ * p.eval (a + (R : ℂ) * ζ) ≠ 0 := by
      intro ζ hζ hzero
      have hz : a + (R : ℂ) * ζ ∈ Metric.closedBall a R := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hR.le]
        have hζ' : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
        nlinarith
      have hpz : ‖p.eval (a + (R : ℂ) * ζ)‖ ≤ 1 := hdisk _ hz
      have hmul : ‖starRingEnd ℂ w₀ * p.eval (a + (R : ℂ) * ζ)‖ < 1 := by
        rw [norm_mul, RCLike.norm_conj]
        nlinarith [norm_nonneg w₀, norm_nonneg (p.eval (a + (R : ℂ) * ζ))]
      have heq : starRingEnd ℂ w₀ * p.eval (a + (R : ℂ) * ζ) = 1 :=
        (sub_eq_zero.mp hzero).symm
      rw [heq, norm_one] at hmul
      exact lt_irrefl 1 hmul
    have hg_maps : Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1) := by
      intro ζ hζ
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz : a + (R : ℂ) * ζ ∈ Metric.closedBall a R := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hR.le]
        have hζ' : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
        nlinarith
      set w : ℂ := p.eval (a + (R : ℂ) * ζ)
      have hw : ‖w‖ ≤ 1 := hdisk _ hz
      have hden_pos : 0 < ‖1 - starRingEnd ℂ w₀ * w‖ := norm_pos_iff.mpr (hdenom_ne ζ hζ)
      change ‖(w - w₀) / (1 - starRingEnd ℂ w₀ * w)‖ ≤ 1
      rw [norm_div, div_le_one hden_pos]
      have hid : ‖1 - starRingEnd ℂ w₀ * w‖ ^ 2 - ‖w - w₀‖ ^ 2 =
          (1 - ‖w‖ ^ 2) * (1 - ‖w₀‖ ^ 2) := by
        have h1' : ‖1 - starRingEnd ℂ w₀ * w‖ ^ 2 =
            Complex.normSq (1 - starRingEnd ℂ w₀ * w) := (Complex.normSq_eq_norm_sq _).symm
        have h2' : ‖w - w₀‖ ^ 2 = Complex.normSq (w - w₀) := (Complex.normSq_eq_norm_sq _).symm
        have h3' : ‖w‖ ^ 2 = Complex.normSq w := (Complex.normSq_eq_norm_sq _).symm
        have h4' : ‖w₀‖ ^ 2 = Complex.normSq w₀ := (Complex.normSq_eq_norm_sq _).symm
        rw [h1', h2', h3', h4']
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have hnonneg : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖w₀‖ ^ 2) :=
        mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg w₀])
      nlinarith [norm_nonneg (w - w₀), norm_nonneg (1 - starRingEnd ℂ w₀ * w)]
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
      have hcomp : Differentiable ℂ (fun ζ : ℂ => p.eval (a + (R : ℂ) * ζ)) :=
        p.differentiable.comp ((differentiable_const a).add ((differentiable_const _).mul differentiable_id))
      refine DifferentiableOn.div (hcomp.sub (differentiable_const w₀)).differentiableOn
        ((differentiable_const 1).sub ((differentiable_const _).mul hcomp)).differentiableOn
        hdenom_ne
    have hderiv_le : ‖deriv g 0‖ ≤ 1 := by
      have hg0 : g 0 = 0 := by simp [g, w₀]
      exact Complex.norm_deriv_le_one_of_mapsTo_ball hg_diff (by simpa [hg0] using hg_maps) zero_lt_one
    have h1mw0 : (1 - starRingEnd ℂ w₀ * w₀) = ((1 - ‖w₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have h1mw0_ne : (1 - starRingEnd ℂ w₀ * w₀) ≠ 0 := by
      rw [h1mw0]
      exact Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg w₀])
    have hg_hasDeriv : HasDerivAt g (((R : ℂ) * p.derivative.eval a) / (1 - starRingEnd ℂ w₀ * w₀)) 0 := by
      have haff : HasDerivAt (fun ζ : ℂ => a + (R : ℂ) * ζ) (R : ℂ) 0 := by
        have h1' : HasDerivAt (fun ζ : ℂ => (R : ℂ) * ζ) (R : ℂ) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)
        exact h1'.const_add a
      have hp_comp : HasDerivAt (fun ζ : ℂ => p.eval (a + (R : ℂ) * ζ))
          (p.derivative.eval a * (R : ℂ)) 0 := by
        have hpa : HasDerivAt (fun z => p.eval z) (p.derivative.eval a) (a + (R : ℂ) * 0) := by
          simpa using p.hasDerivAt a
        exact hpa.comp 0 haff
      have hnum : HasDerivAt (fun ζ : ℂ => p.eval (a + (R : ℂ) * ζ) - w₀)
          (p.derivative.eval a * (R : ℂ)) 0 := by
        simpa using hp_comp.sub_const w₀
      have hden : HasDerivAt (fun ζ : ℂ => 1 - starRingEnd ℂ w₀ * p.eval (a + (R : ℂ) * ζ))
          (-(starRingEnd ℂ w₀ * (p.derivative.eval a * (R : ℂ)))) 0 := by
        exact (hp_comp.const_mul (starRingEnd ℂ w₀)).const_sub 1
      have hq := hnum.div hden (by simpa [w₀] using h1mw0_ne)
      convert hq using 1
      simp only [mul_zero, add_zero, w₀, sub_self, zero_mul, sub_zero]
      field_simp [h1mw0_ne]
    have hsp_bound : R * ‖p.derivative.eval a‖ ≤ 1 - ‖w₀‖ ^ 2 := by
      rw [hg_hasDeriv.deriv, h1mw0, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (by nlinarith [norm_nonneg w₀])] at hderiv_le
      rwa [div_le_one (by nlinarith [norm_nonneg w₀])] at hderiv_le
    apply norm_upperTri_le_two hw₀
    have hc_bound : ‖(c : ℂ) * p.derivative.eval a‖ ≤ 2 * (1 - ‖w₀‖ ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      dsimp only [R] at hsp_bound
      linarith
    have hsq : ‖(c : ℂ) * p.derivative.eval a‖ ^ 2 ≤ (2 * (1 - ‖w₀‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hc_bound 2
    have hwsq : ‖w₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w₀]
    nlinarith [sq_nonneg ‖w₀‖, hwsq]

end CrouzeixConjecture
