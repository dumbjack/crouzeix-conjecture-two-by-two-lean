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

open ComplexInnerProductSpace

namespace CrouzeixConjecture

/-! ### Joukowsky parameter `ρ(b)` and the ellipse boundary in `W(A₀)` -/

/-- The Joukowsky radius `ρ(b) = √(b² + 1) + b > 1` for `b > 0`. -/
noncomputable def rho (b : ℝ) : ℝ := Real.sqrt (b ^ 2 + 1) + b

lemma one_lt_rho {b : ℝ} (hb : 0 < b) : 1 < rho b := by
  unfold rho
  have h1 : 1 ≤ Real.sqrt (b ^ 2 + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (b ^ 2 + 1) := Real.sqrt_le_sqrt (by nlinarith)
  linarith

lemma rho_pos {b : ℝ} (hb : 0 < b) : 0 < rho b := lt_trans zero_lt_one (one_lt_rho hb)

lemma rho_inv {b : ℝ} (hb : 0 < b) : (rho b)⁻¹ = Real.sqrt (b ^ 2 + 1) - b := by
  apply inv_eq_of_mul_eq_one_right
  unfold rho
  have hsq : Real.sqrt (b ^ 2 + 1) ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  nlinarith

lemma rho_sub_inv {b : ℝ} (hb : 0 < b) : rho b - (rho b)⁻¹ = 2 * b := by
  rw [rho_inv hb, rho]
  ring

lemma rho_add_inv {b : ℝ} (hb : 0 < b) : rho b + (rho b)⁻¹ = 2 * Real.sqrt (b ^ 2 + 1) := by
  rw [rho_inv hb, rho]
  ring

/-- The Joukowsky map `J(ζ) = (ζ + ζ⁻¹) / 2`. -/
noncomputable def joukowsky (ζ : ℂ) : ℂ := (ζ + ζ⁻¹) / 2

lemma joukowsky_inv (ζ : ℂ) : joukowsky ζ⁻¹ = joukowsky ζ := by
  simp [joukowsky, add_comm]

lemma joukowsky_one : joukowsky 1 = 1 := by
  norm_num [joukowsky]

lemma joukowsky_neg_one : joukowsky (-1) = -1 := by
  norm_num [joukowsky]

lemma joukowsky_differentiableAt {ζ : ℂ} (hζ : ζ ≠ 0) : DifferentiableAt ℂ joukowsky ζ := by
  unfold joukowsky
  exact ((differentiableAt_id.add (differentiableAt_id.inv hζ)).div_const 2)

/-- Every point on the outer circle `‖ζ‖ = ρ(b)` maps under `joukowsky` into the numerical range
of `upperTri 1 (-1) (2 * b)`. -/
lemma joukowsky_mem_numericalRange_of_norm_eq_rho {b : ℝ} (hb : 0 < b) {ζ : ℂ}
    (hζ : ‖ζ‖ = rho b) :
    joukowsky ζ ∈ numericalRange (upperTri 1 (-1) ((2 * b : ℝ) : ℂ)) := by
  set a : ℝ := Real.sqrt (b ^ 2 + 1)
  have ha_sq : a ^ 2 = b ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have ha_gt : 1 < a := by
    have : 1 < a ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg (b ^ 2 + 1)]
  have ha_pos : 0 < a := lt_trans zero_lt_one ha_gt
  have hr_pos : 0 < rho b := rho_pos hb
  set u : ℂ := ζ / (rho b : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hζ, div_self hr_pos.ne']
  have hζ_eq : ζ = (rho b : ℂ) * u := by
    simp only [u]
    exact (mul_div_cancel₀ ζ (Complex.ofReal_ne_zero.mpr hr_pos.ne')).symm
  have hu_inv : u⁻¹ = starRingEnd ℂ u := by
    have hmul : u * starRingEnd ℂ u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
      simp
    exact inv_eq_of_mul_eq_one_right hmul
  have hζ_inv : ζ⁻¹ = ((rho b)⁻¹ : ℂ) * starRingEnd ℂ u := by
    rw [hζ_eq, mul_inv, hu_inv]
  set c : ℝ := u.re
  set s : ℝ := u.im
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq u
    rw [Complex.normSq_apply, hu_norm] at h
    nlinarith
  have hc_le : |c| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hJ_eq : joukowsky ζ = ⟨a * c, b * s⟩ := by
    unfold joukowsky
    rw [hζ_inv, hζ_eq, ← Complex.ofReal_inv]
    apply Complex.ext
    · simp only [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re]
      have hadd := rho_add_inv hb
      change (rho b * c + (rho b)⁻¹ * c) / 2 = a * c
      calc (rho b * c + (rho b)⁻¹ * c) / 2 = (rho b + (rho b)⁻¹) * c / 2 := by ring
        _ = (2 * a) * c / 2 := by rw [hadd]
        _ = a * c := by ring
    · simp only [Complex.div_ofNat_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.conj_im]
      have hsub := rho_sub_inv hb
      change (rho b * s + (rho b)⁻¹ * -s) / 2 = b * s
      calc (rho b * s + (rho b)⁻¹ * -s) / 2 = (rho b - (rho b)⁻¹) * s / 2 := by ring
        _ = (2 * b) * s / 2 := by rw [hsub]
        _ = b * s := by ring
  -- Construct the explicit unit vector `x = !₂[r₀, w / r₀]`
  set t : ℝ := c / a
  have ht_abs : |t| < 1 := by
    rw [abs_div, abs_of_pos ha_pos, div_lt_one ha_pos]
    exact lt_of_le_of_lt hc_le ha_gt
  have h1pt : 0 < (1 + t) / 2 := by
    have := (abs_lt.mp ht_abs).1
    linarith
  have h1mt : 0 < (1 - t) / 2 := by
    have := (abs_lt.mp ht_abs).2
    linarith
  set r₀ : ℝ := Real.sqrt ((1 + t) / 2)
  set r₁ : ℝ := Real.sqrt ((1 - t) / 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr h1pt
  have hr₀_sq : r₀ ^ 2 = (1 + t) / 2 := Real.sq_sqrt h1pt.le
  have hr₁_sq : r₁ ^ 2 = (1 - t) / 2 := Real.sq_sqrt h1mt.le
  set w : ℂ := ⟨(b / a) * c / 2, s / 2⟩
  have hw_norm_sq : ‖w‖ ^ 2 = r₀ ^ 2 * r₁ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr₀_sq, hr₁_sq]
    simp only [w, t]
    have ha_ne : a ≠ 0 := ha_pos.ne'
    field_simp [ha_ne]
    nlinarith [ha_sq, hcs]
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(r₀ : ℂ), w / (r₀ : ℂ)]
  refine ⟨x, ?_, ?_⟩
  · have hsq : ‖x‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x
      simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        norm_div, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow] at h
      rw [hw_norm_sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr₀_pos.ne')] at h
      linarith
    nlinarith [norm_nonneg x]
  · rw [inner_upperTri, hJ_eq]
    have hx0 : x 0 = (r₀ : ℂ) := rfl
    have hx1 : x 1 = w / (r₀ : ℂ) := rfl
    rw [hx0, hx1]
    have hc0 : (starRingEnd ℂ) (r₀ : ℂ) * (r₀ : ℂ) = ((r₀ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.conj_ofReal, sq]
    have hc1 : (starRingEnd ℂ) (w / (r₀ : ℂ)) * (w / (r₀ : ℂ)) = ((r₁ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hr₀_pos.le, div_pow, hw_norm_sq,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hr₀_pos.ne')]
    have hcross : (starRingEnd ℂ) (r₀ : ℂ) * (w / (r₀ : ℂ)) = w := by
      rw [Complex.conj_ofReal]
      exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
    rw [hc0, hc1, hcross]
    apply Complex.ext
    · simp only [one_mul, neg_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, w]
      have ha_ne : a ≠ 0 := ha_pos.ne'
      have hdiff : r₀ ^ 2 - r₁ ^ 2 = c / a := by simp only [t] at hr₀_sq hr₁_sq; linarith
      have : r₀ ^ 2 + 2 * b * (b / a * c / 2) + -(r₁ ^ 2) = (r₀ ^ 2 - r₁ ^ 2) + b ^ 2 / a * c := by
        ring
      rw [this, hdiff]
      field_simp [ha_ne]
      rw [ha_sq]
      ring
    · simp only [one_mul, neg_mul, Complex.add_im, Complex.neg_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, w]
      ring

lemma joukowsky_mem_numericalRange_of_norm_eq_rho_inv {b : ℝ} (hb : 0 < b) {ζ : ℂ}
    (hζ : ‖ζ‖ = (rho b)⁻¹) :
    joukowsky ζ ∈ numericalRange (upperTri 1 (-1) ((2 * b : ℝ) : ℂ)) := by
  rw [← joukowsky_inv]
  apply joukowsky_mem_numericalRange_of_norm_eq_rho hb
  rw [norm_inv, hζ, inv_inv]

/-! ### Open and closed annuli -/

/-- The open annulus `{ζ : ℂ | r₁ < ‖ζ‖ ∧ ‖ζ‖ < r₂}`. -/
def openAnnulus (r₁ r₂ : ℝ) : Set ℂ := {ζ : ℂ | r₁ < ‖ζ‖ ∧ ‖ζ‖ < r₂}

/-- The closed annulus `{ζ : ℂ | r₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r₂}`. -/
def closedAnnulus (r₁ r₂ : ℝ) : Set ℂ := {ζ : ℂ | r₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r₂}

lemma isOpen_openAnnulus (r₁ r₂ : ℝ) : IsOpen (openAnnulus r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma isCompact_closedAnnulus (r₁ r₂ : ℝ) : IsCompact (closedAnnulus r₁ r₂) := by
  have hclosed : IsClosed (closedAnnulus r₁ r₂) :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hsub : closedAnnulus r₁ r₂ ⊆ Metric.closedBall 0 r₂ := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hζ.2
  exact (isCompact_closedBall (0 : ℂ) r₂).of_isClosed_subset hclosed hsub

lemma isPreconnected_openAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    IsPreconnected (openAnnulus r₁ r₂) := by
  let f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hf_cont : Continuous f := by
    fun_prop
  have hconn : IsPreconnected (Set.Ioo r₁ r₂ ×ˢ (Set.univ : Set ℝ)) :=
    isPreconnected_Ioo.prod isPreconnected_univ
  have hsub : f '' (Set.Ioo r₁ r₂ ×ˢ Set.univ) = openAnnulus r₁ r₂ := by
    ext ζ
    constructor
    · rintro ⟨⟨t, θ⟩, ⟨⟨ht1, ht2⟩, _⟩, rfl⟩
      have ht_pos : 0 < t := lt_of_le_of_lt hr₁ ht1
      simp only [f, openAnnulus, Set.mem_ofPred_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨ht1, ht2⟩
    · intro hζ
      refine ⟨⟨‖ζ‖, Complex.arg ζ⟩, ⟨⟨hζ.1, hζ.2⟩, trivial⟩, ?_⟩
      exact Complex.norm_mul_exp_arg_mul_I ζ
  rw [← hsub]
  exact hconn.image f hf_cont.continuousOn

lemma frontier_openAnnulus_subset (r₁ r₂ : ℝ) :
    frontier (openAnnulus r₁ r₂) ⊆ {ζ : ℂ | ‖ζ‖ = r₁ ∨ ‖ζ‖ = r₂} := by
  intro ζ hζ
  have hcl : ζ ∈ closedAnnulus r₁ r₂ := by
    have hsub : openAnnulus r₁ r₂ ⊆ closedAnnulus r₁ r₂ := fun z hz => ⟨hz.1.le, hz.2.le⟩
    have hclosed : IsClosed (closedAnnulus r₁ r₂) :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    exact closure_minimal hsub hclosed hζ.1
  have hnot : ζ ∉ openAnnulus r₁ r₂ := by
    simpa [(isOpen_openAnnulus r₁ r₂).interior_eq] using hζ.2
  simp only [Set.mem_ofPred_eq]
  by_contra hne
  push Not at hne
  exact hnot ⟨lt_of_le_of_ne hcl.1 (Ne.symm hne.1), lt_of_le_of_ne hcl.2 hne.2⟩

/-! ### Explicit Szegő conformal map on the Joukowsky annulus -/

/-- The `n`-th term (`k = n + 1 ≥ 1`) of the Szegő exponent series. -/
noncomputable def szegoTerm (r : ℝ) (ζ : ℂ) (n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (n + 1) * (ζ ^ (2 * (n + 1)) + ζ⁻¹ ^ (2 * (n + 1)))) /
    (((n + 1 : ℕ) : ℂ) * (1 + (r : ℂ) ^ (4 * (n + 1))))

/-- The Szegő exponent series `S(ζ) = ∑_{n=1}^∞ ((-1)^n (ζ^{2n} + ζ^{-2n})) / (n (1 + r^{4n}))`. -/
noncomputable def szegoSeries (r : ℝ) (ζ : ℂ) : ℂ :=
  ∑' n : ℕ, szegoTerm r ζ n

/-- The explicit Szegő map `Φ(ζ) = ((ζ + ζ⁻¹) / r) * exp(S(ζ))`. -/
noncomputable def szegoPhi (r : ℝ) (ζ : ℂ) : ℂ :=
  ((ζ + ζ⁻¹) / (r : ℂ)) * Complex.exp (szegoSeries r ζ)

lemma szegoTerm_inv (r : ℝ) (ζ : ℂ) (n : ℕ) : szegoTerm r ζ⁻¹ n = szegoTerm r ζ n := by
  simp [szegoTerm, inv_inv, add_comm]

lemma szegoSeries_inv (r : ℝ) (ζ : ℂ) : szegoSeries r ζ⁻¹ = szegoSeries r ζ := by
  simp only [szegoSeries, szegoTerm_inv]

lemma szegoPhi_inv (r : ℝ) (ζ : ℂ) : szegoPhi r ζ⁻¹ = szegoPhi r ζ := by
  simp only [szegoPhi, szegoSeries_inv, inv_inv, add_comm]

lemma szegoTerm_neg (r : ℝ) (ζ : ℂ) (n : ℕ) : szegoTerm r (-ζ) n = szegoTerm r ζ n := by
  unfold szegoTerm
  have h1 : (-ζ) ^ (2 * (n + 1)) = ζ ^ (2 * (n + 1)) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  have h2 : (-ζ)⁻¹ ^ (2 * (n + 1)) = ζ⁻¹ ^ (2 * (n + 1)) := by
    rw [inv_neg, pow_mul, neg_sq, ← pow_mul]
  rw [h1, h2]

lemma szegoSeries_neg (r : ℝ) (ζ : ℂ) : szegoSeries r (-ζ) = szegoSeries r ζ := by
  simp only [szegoSeries, szegoTerm_neg]

lemma szegoPhi_neg (r : ℝ) (ζ : ℂ) : szegoPhi r (-ζ) = -szegoPhi r ζ := by
  unfold szegoPhi
  rw [szegoSeries_neg, inv_neg]
  ring

/-- Uniform M-test bound on `szegoTerm r ζ n` for `R₁ ≤ ‖ζ‖ ≤ R₂` inside `r⁻² < R₁ ≤ R₂ < r²`. -/
lemma norm_szegoTerm_le {r R₁ R₂ : ℝ} (hr : 1 < r) (hR₁ : 0 < R₁)
    {ζ : ℂ} (hlo : R₁ ≤ ‖ζ‖) (hhi : ‖ζ‖ ≤ R₂) (n : ℕ) :
    ‖szegoTerm r ζ n‖ ≤ (R₂ / r ^ 2) ^ (2 * (n + 1)) + (1 / (r ^ 2 * R₁)) ^ (2 * (n + 1)) := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le hR₁ (le_trans hlo hhi)
  have hden_pos : 0 < ((n + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (n + 1))) := by positivity
  have hden_ge : r ^ (4 * (n + 1)) ≤ ((n + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (n + 1))) := by
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hrpow : 0 ≤ r ^ (4 * (n + 1)) := by positivity
    nlinarith
  have hden_norm : ‖(((n + 1 : ℕ) : ℂ) * (1 + (r : ℂ) ^ (4 * (n + 1))))‖ =
      ((n + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (n + 1))) := by
    rw [norm_mul, Complex.norm_natCast]
    have hcast : (1 : ℂ) + (r : ℂ) ^ (4 * (n + 1)) = ((1 + r ^ (4 * (n + 1)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnum_le : ‖(-1 : ℂ) ^ (n + 1) * (ζ ^ (2 * (n + 1)) + ζ⁻¹ ^ (2 * (n + 1)))‖ ≤
      R₂ ^ (2 * (n + 1)) + R₁⁻¹ ^ (2 * (n + 1)) := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖ζ ^ (2 * (n + 1)) + ζ⁻¹ ^ (2 * (n + 1))‖
        ≤ ‖ζ ^ (2 * (n + 1))‖ + ‖ζ⁻¹ ^ (2 * (n + 1))‖ := norm_add_le _ _
      _ = ‖ζ‖ ^ (2 * (n + 1)) + ‖ζ‖⁻¹ ^ (2 * (n + 1)) := by simp [norm_pow, norm_inv]
      _ ≤ R₂ ^ (2 * (n + 1)) + R₁⁻¹ ^ (2 * (n + 1)) := by
          gcongr
  unfold szegoTerm
  rw [norm_div, hden_norm]
  calc ‖(-1 : ℂ) ^ (n + 1) * (ζ ^ (2 * (n + 1)) + ζ⁻¹ ^ (2 * (n + 1)))‖ /
        (((n + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (n + 1))))
      ≤ (R₂ ^ (2 * (n + 1)) + R₁⁻¹ ^ (2 * (n + 1))) / r ^ (4 * (n + 1)) := by
        exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = (R₂ / r ^ 2) ^ (2 * (n + 1)) + (1 / (r ^ 2 * R₁)) ^ (2 * (n + 1)) := by
        have h4 : r ^ (4 * (n + 1)) = (r ^ 2) ^ (2 * (n + 1)) := by
          rw [← pow_mul]
          ring_nf
        rw [add_div, h4, ← div_pow, ← div_pow]
        congr 2
        field_simp [hr_pos.ne', hR₁.ne']

/-- The Szegő series is holomorphic on the wide open annulus `r⁻² < ‖ζ‖ < r²`. -/
lemma differentiableOn_szegoSeries {r : ℝ} (hr : 1 < r) :
    DifferentiableOn ℂ (szegoSeries r) (openAnnulus ((r ^ 2)⁻¹) (r ^ 2)) := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  intro ζ₀ hζ₀
  -- Choose `R₁, R₂` strictly between `r⁻²`, `‖ζ₀‖`, and `r²`
  set R₁ : ℝ := ((r ^ 2)⁻¹ + ‖ζ₀‖) / 2
  set R₂ : ℝ := (‖ζ₀‖ + r ^ 2) / 2
  have hR₁_lo : (r ^ 2)⁻¹ < R₁ := by dsimp [R₁]; linarith [hζ₀.1]
  have hR₁_pos : 0 < R₁ := lt_trans (by positivity) hR₁_lo
  have hR₁_lt : R₁ < ‖ζ₀‖ := by dsimp [R₁]; linarith [hζ₀.1]
  have hR₂_gt : ‖ζ₀‖ < R₂ := by dsimp [R₂]; linarith [hζ₀.2]
  have hR₂_hi : R₂ < r ^ 2 := by dsimp [R₂]; linarith [hζ₀.2]
  have hdiff_sub : DifferentiableOn ℂ (szegoSeries r) (openAnnulus R₁ R₂) := by
    let u : ℕ → ℝ := fun n =>
      (R₂ / r ^ 2) ^ (2 * (n + 1)) + (1 / (r ^ 2 * R₁)) ^ (2 * (n + 1))
    have hu_summable : Summable u := by
      have hq1 : 0 ≤ (R₂ / r ^ 2) ^ 2 := by positivity
      have hq1_lt : (R₂ / r ^ 2) ^ 2 < 1 := by
        have hlt : R₂ / r ^ 2 < 1 := (div_lt_one (by positivity)).mpr hR₂_hi
        have hnn : 0 ≤ R₂ / r ^ 2 := by positivity
        nlinarith
      have hq2 : 0 ≤ (1 / (r ^ 2 * R₁)) ^ 2 := by positivity
      have hq2_lt : (1 / (r ^ 2 * R₁)) ^ 2 < 1 := by
        have hlt : 1 / (r ^ 2 * R₁) < 1 := by
          rw [div_lt_one (by positivity)]
          have := mul_lt_mul_of_pos_left hR₁_lo (by positivity : (0 : ℝ) < r ^ 2)
          rwa [mul_inv_cancel₀ (by positivity)] at this
        have hnn : 0 ≤ 1 / (r ^ 2 * R₁) := by positivity
        nlinarith
      have hs1 : Summable (fun n : ℕ => (R₂ / r ^ 2) ^ (2 * (n + 1))) := by
        have h := (summable_geometric_of_lt_one hq1 hq1_lt).mul_left ((R₂ / r ^ 2) ^ 2)
        refine h.congr fun n => ?_
        rw [← pow_succ', ← pow_mul]
      have hs2 : Summable (fun n : ℕ => (1 / (r ^ 2 * R₁)) ^ (2 * (n + 1))) := by
        have h := (summable_geometric_of_lt_one hq2 hq2_lt).mul_left ((1 / (r ^ 2 * R₁)) ^ 2)
        refine h.congr fun n => ?_
        rw [← pow_succ', ← pow_mul]
      exact hs1.add hs2
    have hf : ∀ n : ℕ, DifferentiableOn ℂ (fun ζ => szegoTerm r ζ n) (openAnnulus R₁ R₂) := by
      intro n ζ hζ
      have hζ_ne : ζ ≠ 0 := by
        intro h0
        simp only [openAnnulus, Set.mem_ofPred_eq, h0, norm_zero] at hζ
        linarith [hζ.1]
      unfold szegoTerm
      have hd : DifferentiableAt ℂ
          (fun w : ℂ => ((-1 : ℂ) ^ (n + 1) * (w ^ (2 * (n + 1)) + w⁻¹ ^ (2 * (n + 1)))) /
            (((n + 1 : ℕ) : ℂ) * (1 + (r : ℂ) ^ (4 * (n + 1))))) ζ := by
        refine ((((differentiableAt_id.pow _).add ((differentiableAt_id.inv hζ_ne).pow _)).const_mul
          _).div_const _)
      exact hd.differentiableWithinAt
    exact Complex.differentiableOn_tsum_of_summable_norm hu_summable hf (isOpen_openAnnulus R₁ R₂)
      (fun n ζ hζ => norm_szegoTerm_le hr hR₁_pos hζ.1.le hζ.2.le n)
  exact (hdiff_sub.differentiableAt
    ((isOpen_openAnnulus R₁ R₂).mem_nhds ⟨hR₁_lt, hR₂_gt⟩)).differentiableWithinAt

lemma differentiableAt_szegoSeries {r : ℝ} (hr : 1 < r) {ζ : ℂ}
    (hζ : ζ ∈ openAnnulus ((r ^ 2)⁻¹) (r ^ 2)) :
    DifferentiableAt ℂ (szegoSeries r) ζ :=
  (differentiableOn_szegoSeries hr).differentiableAt
    ((isOpen_openAnnulus _ _).mem_nhds hζ)

lemma differentiableOn_szegoPhi {r : ℝ} (hr : 1 < r) :
    DifferentiableOn ℂ (szegoPhi r) (openAnnulus ((r ^ 2)⁻¹) (r ^ 2)) := by
  intro ζ hζ
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    simp only [openAnnulus, Set.mem_ofPred_eq, h0, norm_zero] at hζ
    have : (0 : ℝ) < (r ^ 2)⁻¹ := by positivity
    linarith [hζ.1]
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => (w + w⁻¹) / (r : ℂ)) ζ :=
    (differentiableAt_id.add (differentiableAt_id.inv hζ_ne)).div_const _
  have hd2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (szegoSeries r w)) ζ :=
    Complex.differentiableAt_exp.comp ζ (differentiableAt_szegoSeries hr hζ)
  exact (hd1.mul hd2).differentiableWithinAt

lemma differentiableAt_szegoPhi {r : ℝ} (hr : 1 < r) {ζ : ℂ}
    (hζ : ζ ∈ openAnnulus ((r ^ 2)⁻¹) (r ^ 2)) :
    DifferentiableAt ℂ (szegoPhi r) ζ :=
  (differentiableOn_szegoPhi hr).differentiableAt
    ((isOpen_openAnnulus _ _).mem_nhds hζ)

/-- On the outer circle `‖ζ‖ = r`, the Szegő map has unit modulus `‖szegoPhi r ζ‖ = 1`. -/
lemma norm_szegoPhi_of_norm_eq {r : ℝ} (hr : 1 < r) {ζ : ℂ} (hζ : ‖ζ‖ = r) :
    ‖szegoPhi r ζ‖ = 1 := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  set u : ℂ := ζ / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hζ, div_self hr_pos.ne']
  have hζ_eq : ζ = (r : ℂ) * u := by
    simp only [u]
    exact (mul_div_cancel₀ ζ (Complex.ofReal_ne_zero.mpr hr_pos.ne')).symm
  have hu_inv : u⁻¹ = starRingEnd ℂ u := by
    have hmul : u * starRingEnd ℂ u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
      simp
    exact inv_eq_of_mul_eq_one_right hmul
  have hζ_inv : ζ⁻¹ = ((r : ℂ)⁻¹) * starRingEnd ℂ u := by
    rw [hζ_eq, mul_inv, hu_inv]
  set z : ℂ := -((r : ℂ)⁻¹ ^ 2) * u ^ 2
  have hz_norm : ‖z‖ < 1 := by
    simp only [z, norm_mul, norm_neg, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, hu_norm, one_pow, mul_one]
    have h1 : (1 : ℝ) < r ^ 2 := by nlinarith
    exact (inv_lt_one_of_one_lt₀ hr).trans_eq rfl |> fun h => by
      have : r⁻¹ ^ 2 < 1 := by nlinarith [inv_pos.mpr hr_pos]
      exact this
  -- Relate `(szegoTerm r ζ n).re` to `(z ^ (n + 1) / (n + 1)).re`
  have hterm_re : ∀ n : ℕ, (szegoTerm r ζ n).re = (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).re := by
    intro n
    have hpow_re : (ζ ^ (2 * (n + 1)) + ζ⁻¹ ^ (2 * (n + 1))).re =
        (r ^ (2 * (n + 1)) + (r⁻¹) ^ (2 * (n + 1))) * (u ^ (2 * (n + 1))).re := by
      rw [hζ_inv, hζ_eq, mul_pow, mul_pow, ← map_pow (starRingEnd ℂ)]
      have hc1 : (r : ℂ) ^ (2 * (n + 1)) = ((r ^ (2 * (n + 1)) : ℝ) : ℂ) := by push_cast; rfl
      have hc2 : (r : ℂ)⁻¹ ^ (2 * (n + 1)) = ((r⁻¹ ^ (2 * (n + 1)) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc1, hc2]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.conj_re]
      ring
    have hden_real : (((n + 1 : ℕ) : ℂ) * (1 + (r : ℂ) ^ (4 * (n + 1)))) =
        ((((n + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (n + 1))) : ℝ) : ℂ) := by
      push_cast; rfl
    have hsign_real : (-1 : ℂ) ^ (n + 1) = (((-1 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    have hLHS : (szegoTerm r ζ n).re =
        ((-1 : ℝ) ^ (n + 1) * (r ^ (2 * (n + 1)) + r⁻¹ ^ (2 * (n + 1))) * (u ^ (2 * (n + 1))).re) /
          (((n + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (n + 1)))) := by
      unfold szegoTerm
      rw [hden_real, hsign_real, Complex.div_ofReal_re, Complex.re_ofReal_mul, hpow_re]
      ring
    have hRHS : (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).re =
        ((-1 : ℝ) ^ (n + 1) * r⁻¹ ^ (2 * (n + 1)) * (u ^ (2 * (n + 1))).re) / ((n + 1 : ℕ) : ℝ) := by
      have hzpow : z ^ (n + 1) =
          ((((-1 : ℝ) ^ (n + 1) * r⁻¹ ^ (2 * (n + 1)) : ℝ) : ℂ)) * u ^ (2 * (n + 1)) := by
        simp only [z]
        rw [mul_pow, neg_eq_neg_one_mul, mul_pow, ← pow_mul, ← pow_mul]
        push_cast
        ring
      have hncast : ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hzpow, hncast, Complex.div_ofReal_re, Complex.re_ofReal_mul]
    rw [hLHS, hRHS]
    have hfactor : (r ^ (2 * (n + 1)) + r⁻¹ ^ (2 * (n + 1))) / (1 + r ^ (4 * (n + 1))) =
        r⁻¹ ^ (2 * (n + 1)) := by
      rw [div_eq_iff (by positivity : (1 + r ^ (4 * (n + 1))) ≠ 0)]
      have h4 : r⁻¹ ^ (2 * (n + 1)) * r ^ (4 * (n + 1)) = r ^ (2 * (n + 1)) := by
        rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]
        rw [← pow_add]
        congr 1
        omega
      linarith
    have h1 : ((-1 : ℝ) ^ (n + 1) * (r ^ (2 * (n + 1)) + r⁻¹ ^ (2 * (n + 1))) *
          (u ^ (2 * (n + 1))).re) / (((n + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (n + 1)))) =
        ((-1 : ℝ) ^ (n + 1) * ((r ^ (2 * (n + 1)) + r⁻¹ ^ (2 * (n + 1))) /
          (1 + r ^ (4 * (n + 1)))) * (u ^ (2 * (n + 1))).re) / ((n + 1 : ℕ) : ℝ) := by
      field_simp
    rw [h1, hfactor]
  -- Sum the real parts using `Complex.hasSum_taylorSeries_neg_log'`
  have hsum_log : HasSum (fun n : ℕ => (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).re)
      ((-Complex.log (1 - z)).re) := by
    have h := Complex.hasSum_taylorSeries_neg_log' hz_norm
    simpa using Complex.reCLM.hasSum h
  have hsum_szego : Summable (fun n : ℕ => szegoTerm r ζ n) := by
    have hR₂ : r < r ^ 2 := by nlinarith
    have hbound : ∀ n, ‖szegoTerm r ζ n‖ ≤
        (r / r ^ 2) ^ (2 * (n + 1)) + (1 / (r ^ 2 * r)) ^ (2 * (n + 1)) :=
      fun n => norm_szegoTerm_le hr hr_pos hζ.ge hζ.le n
    have hs1 : Summable (fun n : ℕ => (r / r ^ 2) ^ (2 * (n + 1))) := by
      have hq : (r / r ^ 2) ^ 2 < 1 := by
        have hlt : r / r ^ 2 < 1 := (div_lt_one (by positivity)).mpr hR₂
        nlinarith [div_nonneg hr_pos.le (by positivity : (0 : ℝ) ≤ r ^ 2)]
      refine ((summable_geometric_of_lt_one (by positivity) hq).mul_left ((r / r ^ 2) ^ 2)).congr
        fun n => ?_
      rw [← pow_succ', ← pow_mul]
    have hs2 : Summable (fun n : ℕ => (1 / (r ^ 2 * r)) ^ (2 * (n + 1))) := by
      have hq : (1 / (r ^ 2 * r)) ^ 2 < 1 := by
        have hlt : 1 / (r ^ 2 * r) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
        nlinarith [div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ r ^ 2 * r)]
      refine ((summable_geometric_of_lt_one (by positivity) hq).mul_left
        ((1 / (r ^ 2 * r)) ^ 2)).congr fun n => ?_
      rw [← pow_succ', ← pow_mul]
    exact Summable.of_norm_bounded (hs1.add hs2) hbound
  have hseries_re : (szegoSeries r ζ).re = -Real.log ‖1 - z‖ := by
    have h1 := Complex.reCLM.hasSum hsum_szego.hasSum
    have h2 : HasSum (fun n : ℕ => (szegoTerm r ζ n).re) (-Real.log ‖1 - z‖) := by
      have hre : (-Complex.log (1 - z)).re = -Real.log ‖1 - z‖ := by
        simp [Complex.log_re]
      rw [← hre]
      exact hsum_log.congr_fun fun n => hterm_re n
    exact h1.unique h2
  -- Compute `‖(ζ + ζ⁻¹) / r‖ = ‖1 - z‖`
  have h1mz_pos : 0 < ‖1 - z‖ := by
    have hne : 1 - z ≠ 0 := by
      intro h0
      have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [hz1, norm_one] at hz_norm
      exact lt_irrefl 1 hz_norm
    exact norm_pos_iff.mpr hne
  have hpre_norm : ‖(ζ + ζ⁻¹) / (r : ℂ)‖ = ‖1 - z‖ := by
    have hfac : (ζ + ζ⁻¹) / (r : ℂ) = u * starRingEnd ℂ (1 - z) := by
      rw [hζ_inv, hζ_eq]
      simp only [z, map_sub, map_one, map_mul, map_neg, map_pow, map_inv₀, Complex.conj_ofReal,
        ← hu_inv]
      have hru : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
      field_simp [hru, hu_ne]
      ring
    rw [hfac, norm_mul, hu_norm, one_mul, RCLike.norm_conj]
  -- Combine both factors
  unfold szegoPhi
  rw [norm_mul, hpre_norm, Complex.norm_exp, hseries_re, Real.exp_neg, Real.exp_log h1mz_pos,
    mul_inv_cancel₀ h1mz_pos.ne']

/-- On the inner circle `‖ζ‖ = r⁻¹`, the Szegő map also has unit modulus `‖szegoPhi r ζ‖ = 1`. -/
lemma norm_szegoPhi_of_norm_eq_inv {r : ℝ} (hr : 1 < r) {ζ : ℂ} (hζ : ‖ζ‖ = r⁻¹) :
    ‖szegoPhi r ζ‖ = 1 := by
  rw [← szegoPhi_inv]
  apply norm_szegoPhi_of_norm_eq hr
  rw [norm_inv, hζ, inv_inv]

/-! ### The real value `α = Φ(1)` and its sharp bounds -/

/-- The real term of `szegoSeries r 1`. -/
noncomputable def szegoRealTerm (r : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * 2 / (((n + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (n + 1))))

/-- The positive real number `α(r) = Φ(1) = (2 / r) * exp(S(1))`. -/
noncomputable def szegoAlpha (r : ℝ) : ℝ :=
  (2 / r) * Real.exp (∑' n : ℕ, szegoRealTerm r n)

lemma szegoTerm_one (r : ℝ) (n : ℕ) : szegoTerm r 1 n = (szegoRealTerm r n : ℂ) := by
  unfold szegoTerm szegoRealTerm
  push_cast
  norm_num

lemma szegoPhi_one (r : ℝ) : szegoPhi r 1 = (szegoAlpha r : ℂ) := by
  unfold szegoPhi szegoSeries szegoAlpha
  have hser : (∑' n : ℕ, szegoTerm r 1 n) = ((∑' n : ℕ, szegoRealTerm r n : ℝ) : ℂ) := by
    simp_rw [szegoTerm_one]
    exact (Complex.ofReal_tsum _).symm
  rw [hser, ← Complex.ofReal_exp]
  push_cast
  ring

lemma szegoPhi_neg_one (r : ℝ) : szegoPhi r (-1) = -(szegoAlpha r : ℂ) := by
  rw [szegoPhi_neg, szegoPhi_one]

lemma szegoAlpha_pos {r : ℝ} (hr : 1 < r) : 0 < szegoAlpha r := by
  unfold szegoAlpha
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  positivity

lemma summable_szegoRealTerm {r : ℝ} (hr : 1 < r) : Summable (szegoRealTerm r) := by
  have hbound : ∀ n : ℕ, ‖szegoRealTerm r n‖ ≤ 2 * (r ^ 4)⁻¹ ^ (n + 1) := by
    intro n
    unfold szegoRealTerm
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < ((n + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (n + 1))))]
    have hden_ge : r ^ (4 * (n + 1)) ≤ ((n + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (n + 1))) := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hrpow : 0 ≤ r ^ (4 * (n + 1)) := by positivity
      nlinarith
    calc 2 / (((n + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (n + 1))))
        ≤ 2 / r ^ (4 * (n + 1)) := by
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
      _ = 2 * (r ^ 4)⁻¹ ^ (n + 1) := by
          rw [inv_pow, ← pow_mul, div_eq_mul_inv]
  have hq : (r ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hr (by norm_num))
  have hsum : Summable (fun n : ℕ => 2 * (r ^ 4)⁻¹ ^ (n + 1)) := by
    refine ((summable_geometric_of_lt_one (by positivity) hq).mul_left (2 * (r ^ 4)⁻¹)).congr
      fun n => ?_
    rw [pow_succ']
    ring
  exact Summable.of_norm_bounded hsum hbound

/-- Grouping consecutive terms `(2k, 2k+1)` shows `S(1) < 0`, hence `α(r) < 2 / r`. -/
lemma szegoAlpha_lt_two_div {r : ℝ} (hr : 1 < r) : szegoAlpha r < 2 / r := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hsum := summable_szegoRealTerm hr
  have heven : Summable (fun k : ℕ => szegoRealTerm r (2 * k)) :=
    hsum.comp_injective (fun _ _ h => by omega)
  have hodd : Summable (fun k : ℕ => szegoRealTerm r (2 * k + 1)) :=
    hsum.comp_injective (fun _ _ h => by omega)
  have hsplit : (∑' n : ℕ, szegoRealTerm r n) =
      ∑' k : ℕ, (szegoRealTerm r (2 * k) + szegoRealTerm r (2 * k + 1)) := by
    have hpair_sum : Summable (fun k : ℕ => szegoRealTerm r (2 * k) + szegoRealTerm r (2 * k + 1)) :=
      heven.add hodd
    have ht1 : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range (2 * N), szegoRealTerm r i)
        Filter.atTop (nhds (∑' n : ℕ, szegoRealTerm r n)) :=
      hsum.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_mono (fun N : ℕ => show N ≤ 2 * N by omega) Filter.tendsto_id)
    have ht2 : Filter.Tendsto
        (fun N : ℕ => ∑ k ∈ Finset.range N, (szegoRealTerm r (2 * k) + szegoRealTerm r (2 * k + 1)))
        Filter.atTop (nhds (∑' k : ℕ, (szegoRealTerm r (2 * k) + szegoRealTerm r (2 * k + 1)))) :=
      hpair_sum.hasSum.tendsto_sum_nat
    have heq_part : ∀ N : ℕ, ∑ i ∈ Finset.range (2 * N), szegoRealTerm r i =
        ∑ k ∈ Finset.range N, (szegoRealTerm r (2 * k) + szegoRealTerm r (2 * k + 1)) := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
        have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h2m, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        ring
    simp_rw [heq_part] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hpair_neg : ∀ k : ℕ, szegoRealTerm r (2 * k) + szegoRealTerm r (2 * k + 1) < 0 := by
    intro k
    unfold szegoRealTerm
    have hsign1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have hsign2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [this, pow_mul]; norm_num
    rw [hsign1, hsign2]
    have hlt_num : ((2 * k + 1 : ℕ) : ℝ) < ((2 * k + 1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (2 * k + 1)
    have hlt_pow : r ^ (4 * (2 * k + 1)) < r ^ (4 * (2 * k + 1 + 1)) := by
      exact pow_lt_pow_right₀ hr (by omega)
    have hden_lt : ((2 * k + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (2 * k + 1))) <
        ((2 * k + 1 + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (2 * k + 1 + 1))) := by
      have h1 : 0 < ((2 * k + 1 : ℕ) : ℝ) := by positivity
      have h2 : 0 < 1 + r ^ (4 * (2 * k + 1)) := by positivity
      nlinarith
    have hdiv : 2 / (((2 * k + 1 + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (2 * k + 1 + 1)))) <
        2 / (((2 * k + 1 : ℕ) : ℝ) * (1 + r ^ (4 * (2 * k + 1)))) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hden_lt
    ring_nf at hdiv ⊢
    linarith
  have hS_neg : (∑' n : ℕ, szegoRealTerm r n) < 0 := by
    rw [hsplit]
    have hpair_sum : Summable (fun k : ℕ => szegoRealTerm r (2 * k) + szegoRealTerm r (2 * k + 1)) :=
      heven.add hodd
    have hle : (∑' k : ℕ, (szegoRealTerm r (2 * k) + szegoRealTerm r (2 * k + 1))) ≤
        szegoRealTerm r (2 * 0) + szegoRealTerm r (2 * 0 + 1) := by
      have h0 : (∑' k : ℕ, (szegoRealTerm r (2 * k) + szegoRealTerm r (2 * k + 1))) =
          (szegoRealTerm r 0 + szegoRealTerm r 1) +
            ∑' k : ℕ, (szegoRealTerm r (2 * (k + 1)) + szegoRealTerm r (2 * (k + 1) + 1)) :=
        hpair_sum.tsum_eq_zero_add
      have htail : (∑' k : ℕ, (szegoRealTerm r (2 * (k + 1)) + szegoRealTerm r (2 * (k + 1) + 1))) ≤ 0 :=
        tsum_nonpos fun k => (hpair_neg (k + 1)).le
      linarith
    exact lt_of_le_of_lt hle (hpair_neg 0)
  unfold szegoAlpha
  have hexp : Real.exp (∑' n : ℕ, szegoRealTerm r n) < 1 := Real.exp_lt_one_iff.mpr hS_neg
  have h2r : 0 < 2 / r := by positivity
  nlinarith

/-- By the Maximum Modulus Principle on the annulus `r⁻¹ ≤ ‖ζ‖ ≤ r`, `‖szegoPhi r ζ‖ ≤ 1`
on the closed annulus and `szegoAlpha r < 1`. -/
lemma norm_szegoPhi_le_one_on_closedAnnulus {r : ℝ} (hr : 1 < r) {ζ : ℂ}
    (hζ : ζ ∈ closedAnnulus r⁻¹ r) :
    ‖szegoPhi r ζ‖ ≤ 1 := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hsub_wide : closedAnnulus r⁻¹ r ⊆ openAnnulus ((r ^ 2)⁻¹) (r ^ 2) := by
    intro w hw
    have h1 : (r ^ 2)⁻¹ < r⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) hr_pos]
      nlinarith
    have h2 : r < r ^ 2 := by nlinarith
    exact ⟨lt_of_lt_of_le h1 hw.1, lt_of_le_of_lt hw.2 h2⟩
  have hcont : ContinuousOn (szegoPhi r) (closure (openAnnulus r⁻¹ r)) := by
    have hcl_sub : closure (openAnnulus r⁻¹ r) ⊆ closedAnnulus r⁻¹ r :=
      closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
    exact (differentiableOn_szegoPhi hr).continuousOn.mono (hcl_sub.trans hsub_wide)
  have hdiff : DiffContOnCl ℂ (szegoPhi r) (openAnnulus r⁻¹ r) := by
    refine ⟨(differentiableOn_szegoPhi hr).mono ?_, hcont⟩
    exact fun w hw => hsub_wide ⟨hw.1.le, hw.2.le⟩
  have hbd : ∀ w ∈ frontier (openAnnulus r⁻¹ r), ‖szegoPhi r w‖ ≤ 1 := by
    intro w hw
    rcases frontier_openAnnulus_subset r⁻¹ r hw with h1 | h2
    · rw [norm_szegoPhi_of_norm_eq_inv hr h1]
    · rw [norm_szegoPhi_of_norm_eq hr h2]
  by_cases hmem : ζ ∈ openAnnulus r⁻¹ r
  · exact Complex.norm_le_of_forall_mem_frontier_norm_le
      ((isCompact_closedAnnulus r⁻¹ r).isBounded.subset
        (fun w (hw : w ∈ openAnnulus r⁻¹ r) => ⟨hw.1.le, hw.2.le⟩))
      hdiff hbd (subset_closure hmem)
  · -- `ζ` is on one of the boundary circles
    have hbd' : ‖ζ‖ = r⁻¹ ∨ ‖ζ‖ = r := by
      by_contra hne
      push Not at hne
      exact hmem ⟨lt_of_le_of_ne hζ.1 (Ne.symm hne.1), lt_of_le_of_ne hζ.2 hne.2⟩
    rcases hbd' with h1 | h2
    · rw [norm_szegoPhi_of_norm_eq_inv hr h1]
    · rw [norm_szegoPhi_of_norm_eq hr h2]

lemma szegoAlpha_lt_one {r : ℝ} (hr : 1 < r) : szegoAlpha r < 1 := by
  have hpos := szegoAlpha_pos hr
  have h1_mem : (1 : ℂ) ∈ openAnnulus r⁻¹ r := by
    simp only [openAnnulus, Set.mem_ofPred_eq, norm_one]
    exact ⟨inv_lt_one_of_one_lt₀ hr, hr⟩
  have hm1_mem : (-1 : ℂ) ∈ openAnnulus r⁻¹ r := by
    simp only [openAnnulus, Set.mem_ofPred_eq, norm_neg, norm_one]
    exact ⟨inv_lt_one_of_one_lt₀ hr, hr⟩
  have hle : szegoAlpha r ≤ 1 := by
    have h := norm_szegoPhi_le_one_on_closedAnnulus hr ⟨h1_mem.1.le, h1_mem.2.le⟩
    rw [szegoPhi_one, Complex.norm_real, Real.norm_of_nonneg hpos.le] at h
    exact h
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hsub_wide : openAnnulus r⁻¹ r ⊆ openAnnulus ((r ^ 2)⁻¹) (r ^ 2) := by
    intro w hw
    have hr_pos : 0 < r := lt_trans zero_lt_one hr
    have h1 : (r ^ 2)⁻¹ < r⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) hr_pos]; nlinarith
    have h2 : r < r ^ 2 := by nlinarith
    exact ⟨lt_trans h1 hw.1, lt_trans hw.2 h2⟩
  have hconst : Set.EqOn (szegoPhi r) (fun _ => szegoPhi r 1) (openAnnulus r⁻¹ r) := by
    apply Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (isPreconnected_openAnnulus (by positivity))
      (isOpen_openAnnulus r⁻¹ r)
      ((differentiableOn_szegoPhi hr).mono hsub_wide)
      h1_mem
    intro w hw
    have h1 := norm_szegoPhi_le_one_on_closedAnnulus hr ⟨hw.1.le, hw.2.le⟩
    have h2 : ‖szegoPhi r 1‖ = 1 := by
      rw [szegoPhi_one, Complex.norm_real, Real.norm_of_nonneg hpos.le, heq]
    change ‖szegoPhi r w‖ ≤ ‖szegoPhi r 1‖
    linarith
  have hm1_eq := hconst hm1_mem
  rw [szegoPhi_neg_one, szegoPhi_one] at hm1_eq
  have : (szegoAlpha r : ℂ) = 0 := by
    have h2 : (2 : ℂ) * (szegoAlpha r : ℂ) = 0 := by
      calc (2 : ℂ) * (szegoAlpha r : ℂ) = (szegoAlpha r : ℂ) - -(szegoAlpha r : ℂ) := by ring
        _ = 0 := by rw [hm1_eq, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have h0 : szegoAlpha r = 0 := Complex.ofReal_eq_zero.mp this
  linarith

/-- The exact algebraic cancellation `4 * b * α < 4 - α²` that feeds `two_point_algebraic_bound`. -/
lemma four_mul_b_mul_szegoAlpha_lt {b : ℝ} (hb : 0 < b) :
    4 * b * szegoAlpha (rho b) ≤ 4 - szegoAlpha (rho b) ^ 2 := by
  set r := rho b
  have hr : 1 < r := one_lt_rho hb
  have hr_pos : 0 < r := rho_pos hb
  have hα_pos : 0 < szegoAlpha r := szegoAlpha_pos hr
  have hα_lt : szegoAlpha r < 2 / r := szegoAlpha_lt_two_div hr
  have h2b : 2 * b = r - r⁻¹ := (rho_sub_inv hb).symm
  have hprod : (2 / r) * (2 / r + 2 * (r - r⁻¹)) = 4 := by
    field_simp [hr_pos.ne']
    ring
  nlinarith

end CrouzeixConjecture
