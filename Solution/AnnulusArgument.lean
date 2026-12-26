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

public import Solution.SzegoMap

@[expose] public section

open ComplexInnerProductSpace Polynomial MeasureTheory

namespace CrouzeixConjecture

/-! ### Annulus circle-integral invariance and FTC on circles -/

/-- If `g : ℂ → ℂ` is differentiable at every point of the circle `‖z‖ = R` (`R > 0`)
and `deriv g` is continuous on the circle, then `∮ z in C(0, R), deriv g z = 0`. -/
lemma circleIntegral_deriv_eq_zero {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : ∀ z : ℂ, ‖z‖ = R → DifferentiableAt ℂ g z)
    (hg' : ContinuousOn (deriv g) (Metric.sphere 0 R)) :
    (∮ z in C(0, R), deriv g z) = 0 := by
  unfold circleIntegral
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => g (circleMap 0 R t))
        (deriv (circleMap 0 R) θ • deriv g (circleMap 0 R θ)) θ := by
    intro θ _
    have hnorm : ‖circleMap 0 R θ‖ = R := by
      simp [circleMap, abs_of_pos hR]
    have h1 := (hg (circleMap 0 R θ) hnorm).hasDerivAt
    have h2 : HasDerivAt (circleMap 0 R) (deriv (circleMap 0 R) θ) θ :=
      (hasDerivAt_circleMap 0 R θ).deriv ▸ hasDerivAt_circleMap 0 R θ
    have hcomp : HasDerivAt (fun t : ℝ => g (circleMap 0 R t))
        (deriv g (circleMap 0 R θ) * deriv (circleMap 0 R) θ) θ :=
      HasDerivAt.comp (h := fun t : ℝ => circleMap 0 R t) θ h1 h2
    simpa [smul_eq_mul, mul_comm] using hcomp
  have hint : IntervalIntegrable (fun θ : ℝ => deriv (circleMap 0 R) θ • deriv g (circleMap 0 R θ))
      volume 0 (2 * Real.pi) := by
    have hcont : ContinuousOn (fun θ : ℝ => deriv (circleMap 0 R) θ • deriv g (circleMap 0 R θ))
        (Set.uIcc 0 (2 * Real.pi)) := by
      have hcm : Continuous (fun θ : ℝ => circleMap 0 R θ) := continuous_circleMap 0 R
      have hdcm : Continuous (fun θ : ℝ => deriv (circleMap 0 R) θ) := by
        simp_rw [deriv_circleMap]
        fun_prop
      have hmaps : Set.MapsTo (circleMap 0 R) (Set.uIcc 0 (2 * Real.pi)) (Metric.sphere 0 R) := by
        intro θ _
        simp [circleMap, abs_of_pos hR]
      exact hdcm.continuousOn.smul (hg'.comp hcm.continuousOn hmaps)
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [circleMap, Complex.exp_two_pi_mul_I]

/-- Circle-integral invariance on a closed annulus: if `h` is holomorphic on an open set `U`
containing `closedAnnulus r₁ r₂` (`0 < r₁ < r₂`), then `∮ C(0, r₂) h = ∮ C(0, r₁) h`. -/
lemma circleIntegral_eq_of_differentiableOn_closedAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {U : Set ℂ} (hU : IsOpen U) (hsub : closedAnnulus r₁ r₂ ⊆ U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) :
    (∮ z in C(0, r₂), h z) = (∮ z in C(0, r₁), h z) := by
  have hh_anal : AnalyticOnNhd ℂ h U := hh.analyticOnNhd hU
  have hh'_cont : ContinuousOn (deriv h) U := hh_anal.deriv.continuousOn
  have hh_cont : ContinuousOn h U := hh.continuousOn
  -- Show `ρ ↦ ∮ z in C(0, ρ), h z` has derivative `0` at every `ρ ∈ [r₁, r₂]`
  let Φ : ℝ → ℂ := fun ρ => ∮ z in C(0, ρ), h z
  have hΦ_deriv : ∀ ρ ∈ Set.Icc r₁ r₂, HasDerivAt Φ 0 ρ := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₁ hρ.1
    -- Find `δ > 0` such that `closedAnnulus (ρ - δ) (ρ + δ) ⊆ U` and `0 < ρ - δ`
    have hcompact_sphere : IsCompact (Metric.sphere (0 : ℂ) ρ) := isCompact_sphere 0 ρ
    have hsphere_sub : Metric.sphere (0 : ℂ) ρ ⊆ U := by
      intro z hz
      apply hsub
      have hz' : ‖z‖ = ρ := by simpa [Metric.mem_sphere] using hz
      exact ⟨hz'.symm ▸ hρ.1, hz'.symm ▸ hρ.2⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := hcompact_sphere.exists_thickening_subset_open hU hsphere_sub
    set δ : ℝ := min (ρ / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hρ_pos) (half_pos hε_pos)
    have hband_sub : closedAnnulus (ρ - δ) (ρ + δ) ⊆ U := by
      intro z hz
      apply hε_sub
      rw [Metric.mem_thickening_iff]
      have hz_pos : 0 < ‖z‖ := by
        have : ρ / 2 ≤ ρ - δ := by linarith [min_le_left (ρ / 2) (ε / 2)]
        linarith [hz.1]
      refine ⟨((ρ / ‖z‖ : ℝ) : ℂ) * z, ?_, ?_⟩
      · simp only [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hρ_pos.le hz_pos.le)]
        exact div_mul_cancel₀ ρ hz_pos.ne'
      · rw [dist_eq_norm]
        have hfact : z - ((ρ / ‖z‖ : ℝ) : ℂ) * z = (((1 - ρ / ‖z‖ : ℝ) : ℂ)) * z := by
          push_cast; ring
        rw [hfact, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |1 - ρ / ‖z‖| * ‖z‖ = |‖z‖ - ρ| := by
          rw [← abs_of_pos hz_pos, ← abs_mul]
          congr 1
          rw [abs_of_pos hz_pos]
          field_simp [hz_pos.ne']
        rw [h1, abs_lt]
        have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)
        constructor <;> linarith [hz.1, hz.2]
    -- Define the integrand `F s θ = deriv (circleMap 0 s) θ • h (circleMap 0 s θ)`
    -- and its `s`-derivative `F' s θ`
    let F : ℝ → ℝ → ℂ := fun s θ =>
      ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
        h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    let F' : ℝ → ℝ → ℂ := fun s θ =>
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
        h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
      ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
        (deriv h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp ((θ : ℂ) * Complex.I))
    have hΦ_eq : ∀ s : ℝ, Φ s = ∫ θ in (0 : ℝ)..(2 * Real.pi), F s θ := by
      intro s
      unfold Φ circleIntegral
      congr 1
      ext θ
      simp [F, circleMap, deriv_circleMap, smul_eq_mul]
    -- Uniform bound on `F'` over `closedAnnulus (ρ - δ) (ρ + δ)`
    have hcomp_band : IsCompact (closedAnnulus (ρ - δ) (ρ + δ)) :=
      isCompact_closedAnnulus (ρ - δ) (ρ + δ)
    obtain ⟨M₁, hM₁⟩ := hcomp_band.exists_bound_of_continuousOn (hh_cont.mono hband_sub)
    obtain ⟨M₂, hM₂⟩ := hcomp_band.exists_bound_of_continuousOn (hh'_cont.mono hband_sub)
    set B : ℝ := max M₁ 0 + (ρ + δ) * max M₂ 0
    have hmem_band : ∀ s ∈ Metric.ball ρ δ, ∀ θ : ℝ,
        (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ closedAnnulus (ρ - δ) (ρ + δ) := by
      intro s hs θ
      have hs' : |s - ρ| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hs_pos : 0 < s := by
        have := (abs_lt.mp hs').1
        linarith [min_le_left (ρ / 2) (ε / 2)]
      simp only [closedAnnulus, Set.mem_ofPred_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have := abs_lt.mp hs'
      exact ⟨by linarith, by linarith⟩
    have hF_meas : ∀ᶠ s in nhds ρ,
        AEStronglyMeasurable (F s) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
      filter_upwards [Metric.ball_mem_nhds ρ hδ_pos] with s hs
      have hcont : Continuous (F s) := by
        have h1 : Continuous (fun θ : ℝ => (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          fun_prop
        have h2 : Continuous (fun θ : ℝ => h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
          hh_cont.comp_continuous h1 fun θ => hband_sub (hmem_band s hs θ)
        exact ((continuous_const.mul (by fun_prop : Continuous fun θ : ℝ =>
          Complex.exp ((θ : ℂ) * Complex.I))).mul continuous_const).mul h2
      exact hcont.aestronglyMeasurable
    have hF_int : IntervalIntegrable (F ρ) volume 0 (2 * Real.pi) := by
      have h1 : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        fun_prop
      have h2 : Continuous (fun θ : ℝ => h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hh_cont.comp_continuous h1 fun θ => hband_sub (hmem_band ρ (Metric.mem_ball_self hδ_pos) θ)
      have hcont : Continuous (F ρ) :=
        ((continuous_const.mul (by fun_prop : Continuous fun θ : ℝ =>
          Complex.exp ((θ : ℂ) * Complex.I))).mul continuous_const).mul h2
      exact hcont.intervalIntegrable 0 (2 * Real.pi)
    have hF'_meas : AEStronglyMeasurable (F' ρ) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
      have h1 : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        fun_prop
      have h2 : Continuous (fun θ : ℝ => h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hh_cont.comp_continuous h1 fun θ => hband_sub (hmem_band ρ (Metric.mem_ball_self hδ_pos) θ)
      have h3 : Continuous (fun θ : ℝ => deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hh'_cont.comp_continuous h1 fun θ => hband_sub (hmem_band ρ (Metric.mem_ball_self hδ_pos) θ)
      have hexp_c : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
      have hcont : Continuous (F' ρ) :=
        ((hexp_c.mul continuous_const).mul h2).add
          (((continuous_const.mul hexp_c).mul continuous_const).mul (h3.mul hexp_c))
      exact hcont.aestronglyMeasurable
    have h_bound : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) → ∀ s ∈ Metric.ball ρ δ,
        ‖F' s θ‖ ≤ B := by
      filter_upwards with θ _ s hs
      have hmem := hmem_band s hs θ
      have hs' : |s - ρ| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hs_pos : 0 < s := by linarith [(abs_lt.mp hs').1, min_le_left (ρ / 2) (ε / 2)]
      have hs_le : s ≤ ρ + δ := by linarith [(abs_lt.mp hs').2]
      have h1 : ‖h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ max M₁ 0 :=
        le_trans (hM₁ _ hmem) (le_max_left _ _)
      have h2 : ‖deriv h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ max M₂ 0 :=
        le_trans (hM₂ _ hmem) (le_max_left _ _)
      have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      unfold F'
      calc ‖(Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
              h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
              (deriv h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp ((θ : ℂ) * Complex.I))‖
          ≤ ‖(Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
              h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
            ‖((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
              (deriv h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp ((θ : ℂ) * Complex.I))‖ := norm_add_le _ _
        _ = ‖h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
            s * ‖deriv h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
            simp only [norm_mul, hexp, Complex.norm_I, Complex.norm_real,
              Real.norm_of_nonneg hs_pos.le, mul_one, one_mul]
        _ ≤ max M₁ 0 + (ρ + δ) * max M₂ 0 := by
            nlinarith [le_max_right M₂ 0]
    have h_diff : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) → ∀ s ∈ Metric.ball ρ δ,
        HasDerivAt (fun x : ℝ => F x θ) (F' s θ) s := by
      filter_upwards with θ _ s hs
      have hmem := hband_sub (hmem_band s hs θ)
      have hz_diff : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I)) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (Complex.exp ((θ : ℂ) * Complex.I))
      have hh_diff : HasDerivAt (fun x : ℝ => h ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (deriv h ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp ((θ : ℂ) * Complex.I)) s :=
        HasDerivAt.comp (h := fun x : ℝ => (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          s (hh.differentiableAt (hU.mem_nhds hmem)).hasDerivAt hz_diff
      have hpre_diff : HasDerivAt
          (fun x : ℝ => (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) s :=
        hz_diff.mul_const Complex.I
      exact hpre_diff.mul hh_diff
    have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds ρ hδ_pos) hF_meas hF_int hF'_meas h_bound
      intervalIntegrable_const h_diff).2
    -- Show `∫ θ in 0..2*π, F' ρ θ = 0` by FTC with antiderivative `K θ = e^{iθ} * h (ρ e^{iθ})`
    have hint_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), F' ρ θ) = 0 := by
      let K : ℝ → ℂ := fun θ =>
        Complex.exp ((θ : ℂ) * Complex.I) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hK_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt K (F' ρ θ) θ := by
        intro θ _
        have hmem := hband_sub (hmem_band ρ (Metric.mem_ball_self hδ_pos) θ)
        have hexp_d : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
          exact (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ h1
        have hz_d : HasDerivAt (fun t : ℝ => (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
            ((ρ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ :=
          hexp_d.const_mul (ρ : ℂ)
        have hh_d : HasDerivAt (fun t : ℝ => h ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
            (deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((ρ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))) θ :=
          HasDerivAt.comp (h := fun t : ℝ => (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
            θ (hh.differentiableAt (hU.mem_nhds hmem)).hasDerivAt hz_d
        have hmul := hexp_d.mul hh_d
        convert hmul using 1
        unfold F'
        ring
      have hF'_int : IntervalIntegrable (F' ρ) volume 0 (2 * Real.pi) := by
        have h1 : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          fun_prop
        have h2 : Continuous (fun θ : ℝ => h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
          hh_cont.comp_continuous h1 fun θ => hband_sub (hmem_band ρ (Metric.mem_ball_self hδ_pos) θ)
        have h3 : Continuous (fun θ : ℝ => deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
          hh'_cont.comp_continuous h1 fun θ => hband_sub (hmem_band ρ (Metric.mem_ball_self hδ_pos) θ)
        have hexp_c : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
        have hcont : Continuous (F' ρ) :=
          ((hexp_c.mul continuous_const).mul h2).add
            (((continuous_const.mul hexp_c).mul continuous_const).mul (h3.mul hexp_c))
        exact hcont.intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hK_deriv hF'_int]
      simp [K, Complex.exp_two_pi_mul_I]
    rw [hint_zero] at hmain
    convert hmain using 1
    ext s
    exact hΦ_eq s
  -- By `is_const_of_fderivWithin_eq_zero`, `Φ r₂ = Φ r₁`
  have hΦ_diff : DifferentiableOn ℝ Φ (Set.Icc r₁ r₂) := fun ρ hρ =>
    (hΦ_deriv ρ hρ).differentiableAt.differentiableWithinAt
  exact (convex_Icc r₁ r₂).is_const_of_fderivWithin_eq_zero hΦ_diff
    (fun ρ hρ => by
      have hd := (hΦ_deriv ρ hρ).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc r₁ r₂)
      have huniq : UniqueDiffWithinAt ℝ (Set.Icc r₁ r₂) ρ :=
        uniqueDiffOn_Icc hr ρ hρ
      rw [hd.fderivWithin huniq]
      ext
      simp)
    (Set.right_mem_Icc.mpr hr.le) (Set.left_mem_Icc.mpr hr.le)

/-! ### Winding number of `F(ζ) = szegoPhi r ζ + α` on `C(0, r)` and `C(0, r⁻¹)` -/

/-- Logarithmic derivative of `F(ζ) = szegoPhi r ζ + α` integrated over `C(0, r)` equals `2πi`. -/
lemma circleIntegral_logDeriv_szegoPhi_add_alpha_outer {r : ℝ} (hr : 1 < r) :
    let F : ℂ → ℂ := fun ζ => szegoPhi r ζ + (szegoAlpha r : ℂ)
    (∮ z in C(0, r), deriv F z / F z) = 2 * Real.pi * Complex.I := by
  intro F
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hα_pos : 0 < szegoAlpha r := szegoAlpha_pos hr
  have hα_lt : szegoAlpha r < 1 := szegoAlpha_lt_one hr
  -- Define the three single-valued holomorphic functions on a neighborhood of `‖z‖ = r`:
  let g₁ : ℂ → ℂ := fun z => Complex.log (1 + z⁻¹ ^ 2)
  let g₂ : ℂ → ℂ := szegoSeries r
  let g₃ : ℂ → ℂ := fun z => Complex.log (1 + (szegoAlpha r : ℂ) / szegoPhi r z)
  have hmem_wide : ∀ z : ℂ, ‖z‖ = r → z ∈ openAnnulus ((r ^ 2)⁻¹) (r ^ 2) := by
    intro z hz
    simp only [openAnnulus, Set.mem_ofPred_eq, hz]
    exact ⟨lt_trans (inv_lt_one_of_one_lt₀ (by nlinarith)) hr, by nlinarith⟩
  have h_slit1 : ∀ z : ℂ, ‖z‖ = r → 1 + z⁻¹ ^ 2 ∈ Complex.slitPlane := by
    intro z hz
    rw [Complex.mem_slitPlane_iff]
    left
    have hnorm : ‖z⁻¹ ^ 2‖ < 1 := by
      rw [norm_pow, norm_inv, hz]
      have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
      nlinarith [inv_pos.mpr hr_pos]
    have hre : -(z⁻¹ ^ 2).re ≤ ‖z⁻¹ ^ 2‖ := by
      calc -(z⁻¹ ^ 2).re ≤ |(z⁻¹ ^ 2).re| := neg_le_abs _
        _ ≤ ‖z⁻¹ ^ 2‖ := Complex.abs_re_le_norm _
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have h_slit3 : ∀ z : ℂ, ‖z‖ = r → 1 + (szegoAlpha r : ℂ) / szegoPhi r z ∈ Complex.slitPlane := by
    intro z hz
    rw [Complex.mem_slitPlane_iff]
    left
    have hphi : ‖szegoPhi r z‖ = 1 := norm_szegoPhi_of_norm_eq hr hz
    have hnorm : ‖(szegoAlpha r : ℂ) / szegoPhi r z‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, hphi, div_one]
      exact hα_lt
    have hre : -((szegoAlpha r : ℂ) / szegoPhi r z).re ≤ ‖(szegoAlpha r : ℂ) / szegoPhi r z‖ := by
      calc -((szegoAlpha r : ℂ) / szegoPhi r z).re ≤ |((szegoAlpha r : ℂ) / szegoPhi r z).re| :=
            neg_le_abs _
        _ ≤ ‖(szegoAlpha r : ℂ) / szegoPhi r z‖ := Complex.abs_re_le_norm _
    simp only [Complex.add_re, Complex.one_re]
    linarith
  -- Pointwise decomposition of `deriv F z / F z` on `‖z‖ = r`
  have h_eq_on : ∀ z : ℂ, ‖z‖ = r →
      deriv F z / F z = z⁻¹ + deriv g₁ z + deriv g₂ z + deriv g₃ z := by
    intro z hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact hr_pos.ne')
    have hphi_norm : ‖szegoPhi r z‖ = 1 := norm_szegoPhi_of_norm_eq hr hz
    have hphi_ne : szegoPhi r z ≠ 0 := norm_ne_zero_iff.mp (by rw [hphi_norm]; norm_num)
    have hF_ne : F z ≠ 0 := by
      intro h0
      have : szegoPhi r z = -(szegoAlpha r : ℂ) := eq_neg_of_add_eq_zero_left h0
      have h1 : ‖szegoPhi r z‖ = szegoAlpha r := by
        rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
      linarith
    have h1pz_ne : 1 + z⁻¹ ^ 2 ≠ 0 := Complex.slitPlane_ne_zero (h_slit1 z hz)
    have h1pa_ne : 1 + (szegoAlpha r : ℂ) / szegoPhi r z ≠ 0 :=
      Complex.slitPlane_ne_zero (h_slit3 z hz)
    -- Differentiability of factors at `z`
    have hd_phi : DifferentiableAt ℂ (szegoPhi r) z :=
      differentiableAt_szegoPhi hr (hmem_wide z hz)
    have hd_S : DifferentiableAt ℂ (szegoSeries r) z :=
      differentiableAt_szegoSeries hr (hmem_wide z hz)
    have hd_u1 : DifferentiableAt ℂ (fun w : ℂ => 1 + w⁻¹ ^ 2) z :=
      (differentiableAt_const 1).add ((differentiableAt_id.inv hz_ne).pow 2)
    have hd_u3 : DifferentiableAt ℂ (fun w : ℂ => 1 + (szegoAlpha r : ℂ) / szegoPhi r w) z :=
      (differentiableAt_const 1).add ((differentiableAt_const _).div hd_phi hphi_ne)
    -- Derivatives of `g₁` and `g₃`
    have hg₁_d : deriv g₁ z = deriv (fun w : ℂ => 1 + w⁻¹ ^ 2) z / (1 + z⁻¹ ^ 2) := by
      have h : HasDerivAt g₁ (deriv (fun w : ℂ => 1 + w⁻¹ ^ 2) z / (1 + z⁻¹ ^ 2)) z :=
        hd_u1.hasDerivAt.clog (h_slit1 z hz)
      exact h.deriv
    have hg₃_d : deriv g₃ z =
        deriv (fun w : ℂ => 1 + (szegoAlpha r : ℂ) / szegoPhi r w) z /
          (1 + (szegoAlpha r : ℂ) / szegoPhi r z) := by
      have h : HasDerivAt g₃
          (deriv (fun w : ℂ => 1 + (szegoAlpha r : ℂ) / szegoPhi r w) z /
            (1 + (szegoAlpha r : ℂ) / szegoPhi r z)) z :=
        hd_u3.hasDerivAt.clog (h_slit3 z hz)
      exact h.deriv
    -- Relate `deriv F z / F z` to `deriv (szegoPhi r) z / szegoPhi r z + deriv g₃ z`
    have hF_fac : F =ᶠ[nhds z] fun w => szegoPhi r w * (1 + (szegoAlpha r : ℂ) / szegoPhi r w) := by
      have hne_nhds : ∀ᶠ w in nhds z, szegoPhi r w ≠ 0 :=
        hd_phi.continuousAt.eventually_ne hphi_ne
      filter_upwards [hne_nhds] with w hw
      simp only [F]
      field_simp [hw]
    have hF_deriv : deriv F z / F z = deriv (szegoPhi r) z / szegoPhi r z + deriv g₃ z := by
      have h1 := hF_fac.deriv_eq
      have hsum_ne : szegoPhi r z + (szegoAlpha r : ℂ) ≠ 0 := hF_ne
      rw [h1, deriv_fun_mul hd_phi hd_u3, hF_fac.self_of_nhds, hg₃_d]
      field_simp [hphi_ne, h1pa_ne, hsum_ne]
    -- Relate `deriv (szegoPhi r) z / szegoPhi r z` to `z⁻¹ + deriv g₁ z + deriv g₂ z`
    have hphi_fac : szegoPhi r =ᶠ[nhds z] fun w =>
        (w * ((1 + w⁻¹ ^ 2) / (r : ℂ))) * Complex.exp (szegoSeries r w) := by
      have hne_nhds : ∀ᶠ w in nhds z, w ≠ 0 := continuousAt_id.eventually_ne hz_ne
      filter_upwards [hne_nhds] with w hw
      unfold szegoPhi
      have hru : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      field_simp [hw, hru]
    have hphi_deriv : deriv (szegoPhi r) z / szegoPhi r z = z⁻¹ + deriv g₁ z + deriv g₂ z := by
      have h1 := hphi_fac.deriv_eq
      have hd_pre : DifferentiableAt ℂ (fun w : ℂ => w * ((1 + w⁻¹ ^ 2) / (r : ℂ))) z :=
        differentiableAt_id.mul (hd_u1.div_const _)
      have hd_exp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (szegoSeries r w)) z :=
        Complex.differentiableAt_exp.comp z hd_S
      have hexp_d : deriv (fun w : ℂ => Complex.exp (szegoSeries r w)) z =
          Complex.exp (szegoSeries r z) * deriv (szegoSeries r) z := by
        have h : HasDerivAt (fun w : ℂ => Complex.exp (szegoSeries r w))
            (Complex.exp (szegoSeries r z) * deriv (szegoSeries r) z) z :=
          (Complex.hasDerivAt_exp (szegoSeries r z)).comp z hd_S.hasDerivAt
        exact h.deriv
      have hpre_d : deriv (fun w : ℂ => w * ((1 + w⁻¹ ^ 2) / (r : ℂ))) z =
          (1 + z⁻¹ ^ 2) / (r : ℂ) + z * (deriv (fun w : ℂ => 1 + w⁻¹ ^ 2) z / (r : ℂ)) := by
        rw [deriv_fun_mul differentiableAt_fun_id (hd_u1.div_const _), deriv_id'', one_mul,
          deriv_div_const]
      rw [h1, deriv_fun_mul hd_pre hd_exp, hphi_fac.self_of_nhds, hexp_d, hpre_d, hg₁_d]
      have hru : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hexp_ne : Complex.exp (szegoSeries r z) ≠ 0 := Complex.exp_ne_zero _
      have hz2p1_ne : z ^ 2 + 1 ≠ 0 := by
        intro h0
        apply h1pz_ne
        field_simp [hz_ne]
        linear_combination h0
      simp only [g₂]
      field_simp [hz_ne, h1pz_ne, hz2p1_ne, hru, hexp_ne]
    rw [hF_deriv, hphi_deriv]
  -- Show each `g_i` is differentiable on a neighborhood of `Metric.sphere 0 r`, so `deriv g_i` is
  -- continuous on the sphere and integrates to 0.
  have hg₁_diff : ∀ z : ℂ, ‖z‖ = r → DifferentiableAt ℂ g₁ z := by
    intro z hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact hr_pos.ne')
    exact (Complex.differentiableAt_log (h_slit1 z hz)).comp z
      ((differentiableAt_const (1 : ℂ)).add ((differentiableAt_id.inv hz_ne).pow 2))
  have hg₂_diff : ∀ z : ℂ, ‖z‖ = r → DifferentiableAt ℂ g₂ z := fun z hz =>
    differentiableAt_szegoSeries hr (hmem_wide z hz)
  have hg₃_diff : ∀ z : ℂ, ‖z‖ = r → DifferentiableAt ℂ g₃ z := by
    intro z hz
    have hphi_norm : ‖szegoPhi r z‖ = 1 := norm_szegoPhi_of_norm_eq hr hz
    have hphi_ne : szegoPhi r z ≠ 0 := norm_ne_zero_iff.mp (by rw [hphi_norm]; norm_num)
    exact (Complex.differentiableAt_log (h_slit3 z hz)).comp z
      ((differentiableAt_const 1).add
        ((differentiableAt_const _).div (differentiableAt_szegoPhi hr (hmem_wide z hz)) hphi_ne))
  -- Continuity of `deriv g_i` on `Metric.sphere 0 r` via `AnalyticAt` on open neighborhoods
  have hcont_deriv_on_sphere : ∀ (g : ℂ → ℂ),
      (∃ V : Set ℂ, IsOpen V ∧ Metric.sphere 0 r ⊆ V ∧ DifferentiableOn ℂ g V) →
      ContinuousOn (deriv g) (Metric.sphere 0 r) := by
    rintro g ⟨V, hV, hsub, hdiff⟩
    exact (hdiff.analyticOnNhd hV).deriv.continuousOn.mono hsub
  have hg₁'_cont : ContinuousOn (deriv g₁) (Metric.sphere 0 r) := by
    refine hcont_deriv_on_sphere g₁ ⟨{z : ℂ | z ≠ 0 ∧ 1 + z⁻¹ ^ 2 ∈ Complex.slitPlane}, ?_, ?_, ?_⟩
    · have h1 : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
      have h2 : ContinuousOn (fun z : ℂ => 1 + z⁻¹ ^ 2) {z : ℂ | z ≠ 0} :=
        continuousOn_const.add ((continuousOn_inv₀).pow 2)
      exact h2.isOpen_inter_preimage h1 Complex.isOpen_slitPlane
    · intro z hz
      have hz' : ‖z‖ = r := by simpa [Metric.mem_sphere] using hz
      exact ⟨norm_ne_zero_iff.mp (by rw [hz']; exact hr_pos.ne'), h_slit1 z hz'⟩
    · intro z hz
      exact ((Complex.differentiableAt_log hz.2).comp z
        ((differentiableAt_const (1 : ℂ)).add ((differentiableAt_id.inv hz.1).pow 2))).differentiableWithinAt
  have hg₂'_cont : ContinuousOn (deriv g₂) (Metric.sphere 0 r) := by
    refine hcont_deriv_on_sphere g₂ ⟨openAnnulus ((r ^ 2)⁻¹) (r ^ 2), isOpen_openAnnulus _ _, ?_,
      differentiableOn_szegoSeries hr⟩
    intro z hz
    exact hmem_wide z (by simpa [Metric.mem_sphere] using hz)
  have hg₃'_cont : ContinuousOn (deriv g₃) (Metric.sphere 0 r) := by
    let W := openAnnulus ((r ^ 2)⁻¹) (r ^ 2)
    refine hcont_deriv_on_sphere g₃
      ⟨{z ∈ W | szegoPhi r z ≠ 0 ∧ 1 + (szegoAlpha r : ℂ) / szegoPhi r z ∈ Complex.slitPlane},
        ?_, ?_, ?_⟩
    · have hW : IsOpen W := isOpen_openAnnulus _ _
      have hphi_cont : ContinuousOn (szegoPhi r) W := (differentiableOn_szegoPhi hr).continuousOn
      have hW1 : IsOpen {z ∈ W | szegoPhi r z ≠ 0} :=
        hphi_cont.isOpen_inter_preimage hW isOpen_ne
      have hdiv_cont : ContinuousOn (fun z => 1 + (szegoAlpha r : ℂ) / szegoPhi r z)
          {z ∈ W | szegoPhi r z ≠ 0} :=
        continuousOn_const.add (continuousOn_const.div (hphi_cont.mono fun _ h => h.1) fun _ h => h.2)
      have hopen := hdiv_cont.isOpen_inter_preimage hW1 Complex.isOpen_slitPlane
      have heq_set : {z ∈ W | szegoPhi r z ≠ 0 ∧ 1 + (szegoAlpha r : ℂ) / szegoPhi r z ∈ Complex.slitPlane} =
          {z ∈ W | szegoPhi r z ≠ 0} ∩
            (fun z => 1 + (szegoAlpha r : ℂ) / szegoPhi r z) ⁻¹' Complex.slitPlane := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        tauto
      rwa [heq_set]
    · intro z hz
      have hz' : ‖z‖ = r := by simpa [Metric.mem_sphere] using hz
      have hphi_norm : ‖szegoPhi r z‖ = 1 := norm_szegoPhi_of_norm_eq hr hz'
      exact ⟨hmem_wide z hz', norm_ne_zero_iff.mp (by rw [hphi_norm]; norm_num), h_slit3 z hz'⟩
    · intro z hz
      exact ((Complex.differentiableAt_log hz.2.2).comp z
        ((differentiableAt_const 1).add
          ((differentiableAt_const _).div (differentiableAt_szegoPhi hr hz.1) hz.2.1))).differentiableWithinAt
  -- Integrate term-by-term over `C(0, r)`
  have hci_inv : CircleIntegrable (fun z : ℂ => z⁻¹) 0 r := by
    apply ContinuousOn.circleIntegrable hr_pos.le
    exact continuousOn_inv₀.mono fun z hz => by
      have hz' : ‖z‖ = r := by simpa [Metric.mem_sphere, abs_of_pos hr_pos] using hz
      exact norm_ne_zero_iff.mp (by rw [hz']; exact hr_pos.ne')
  have hci1 : CircleIntegrable (deriv g₁) 0 r :=
    hg₁'_cont.circleIntegrable hr_pos.le
  have hci2 : CircleIntegrable (deriv g₂) 0 r :=
    hg₂'_cont.circleIntegrable hr_pos.le
  have hci3 : CircleIntegrable (deriv g₃) 0 r :=
    hg₃'_cont.circleIntegrable hr_pos.le
  have hcongr : (∮ z in C(0, r), deriv F z / F z) =
      ∮ z in C(0, r), (z⁻¹ + deriv g₁ z + deriv g₂ z + deriv g₃ z) := by
    apply circleIntegral.integral_congr hr_pos.le
    intro z hz
    exact h_eq_on z (by simpa [Metric.mem_sphere] using hz)
  have hsplit3 : (∮ z in C(0, r), (z⁻¹ + deriv g₁ z + deriv g₂ z + deriv g₃ z)) =
      (∮ z in C(0, r), (z⁻¹ + deriv g₁ z + deriv g₂ z)) + (∮ z in C(0, r), deriv g₃ z) :=
    circleIntegral.integral_add (f := fun z => z⁻¹ + deriv g₁ z + deriv g₂ z) (g := deriv g₃)
      ((hci_inv.add hci1).add hci2) hci3
  have hsplit2 : (∮ z in C(0, r), (z⁻¹ + deriv g₁ z + deriv g₂ z)) =
      (∮ z in C(0, r), (z⁻¹ + deriv g₁ z)) + (∮ z in C(0, r), deriv g₂ z) :=
    circleIntegral.integral_add (f := fun z => z⁻¹ + deriv g₁ z) (g := deriv g₂)
      (hci_inv.add hci1) hci2
  have hsplit1 : (∮ z in C(0, r), (z⁻¹ + deriv g₁ z)) =
      (∮ z in C(0, r), z⁻¹) + (∮ z in C(0, r), deriv g₁ z) :=
    circleIntegral.integral_add (f := fun z => z⁻¹) (g := deriv g₁) hci_inv hci1
  rw [hcongr, hsplit3, hsplit2, hsplit1,
    circleIntegral_deriv_eq_zero hr_pos hg₁_diff hg₁'_cont,
    circleIntegral_deriv_eq_zero hr_pos hg₂_diff hg₂'_cont,
    circleIntegral_deriv_eq_zero hr_pos hg₃_diff hg₃'_cont]
  simp only [add_zero]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr_pos
  simpa using circleIntegral.integral_sub_inv_of_mem_ball h0_mem

/-- By the inversion symmetry `F(ζ⁻¹) = F(ζ)`, the logarithmic derivative of `F` integrated over
the inner circle `C(0, r⁻¹)` equals `-2πi`. -/
lemma circleIntegral_logDeriv_szegoPhi_add_alpha_inner {r : ℝ} (hr : 1 < r) :
    let F : ℂ → ℂ := fun ζ => szegoPhi r ζ + (szegoAlpha r : ℂ)
    (∮ z in C(0, r⁻¹), deriv F z / F z) = -(2 * Real.pi * Complex.I) := by
  intro F
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hF_inv : ∀ z : ℂ, F z⁻¹ = F z := fun z => by simp [F, szegoPhi_inv]
  have hmem_wide : ∀ z : ℂ, ‖z‖ = r⁻¹ → z ∈ openAnnulus ((r ^ 2)⁻¹) (r ^ 2) := by
    intro z hz
    simp only [openAnnulus, Set.mem_ofPred_eq, hz]
    refine ⟨?_, lt_trans (inv_lt_one_of_one_lt₀ hr) (by nlinarith)⟩
    rw [inv_lt_inv₀ (by positivity) hr_pos]
    nlinarith
  have hmem_wide_outer : ∀ z : ℂ, ‖z‖ = r → z ∈ openAnnulus ((r ^ 2)⁻¹) (r ^ 2) := by
    intro z hz
    simp only [openAnnulus, Set.mem_ofPred_eq, hz]
    exact ⟨lt_trans (inv_lt_one_of_one_lt₀ (by nlinarith)) hr, by nlinarith⟩
  have hchain : ∀ z : ℂ, ‖z‖ = r⁻¹ →
      deriv F z / F z = -(z⁻¹ ^ 2) * (deriv F z⁻¹ / F z⁻¹) := by
    intro z hz
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; positivity)
    have hz_inv_norm : ‖z⁻¹‖ = r := by rw [norm_inv, hz, inv_inv]
    have hd_inv : DifferentiableAt ℂ F z⁻¹ :=
      (differentiableAt_szegoPhi hr (hmem_wide_outer z⁻¹ hz_inv_norm)).add (differentiableAt_const _)
    have hcomp : HasDerivAt (fun w : ℂ => F w⁻¹) (deriv F z⁻¹ * (-(z ^ 2)⁻¹)) z :=
      hd_inv.hasDerivAt.comp z (hasDerivAt_inv hz_ne)
    have heq : (fun w : ℂ => F w⁻¹) = F := funext hF_inv
    rw [heq] at hcomp
    rw [hcomp.deriv, ← hF_inv z]
    ring
  rw [← circleIntegral_logDeriv_szegoPhi_add_alpha_outer hr]
  unfold circleIntegral
  -- Change of variable `θ ↦ 2π - θ`
  have hsubst : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 r⁻¹) θ • (deriv F (circleMap 0 r⁻¹ θ) / F (circleMap 0 r⁻¹ θ))) =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 r) (2 * Real.pi - θ) •
          (deriv F (circleMap 0 r (2 * Real.pi - θ)) / F (circleMap 0 r (2 * Real.pi - θ)))) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    ext θ
    have hnorm : ‖circleMap 0 r⁻¹ θ‖ = r⁻¹ := by
      simp [circleMap, abs_of_pos hr_pos]
    have hcm_inv : (circleMap 0 r⁻¹ θ)⁻¹ = circleMap 0 r (2 * Real.pi - θ) := by
      simp only [circleMap, zero_add, mul_inv, Complex.ofReal_inv, inv_inv, ← Complex.exp_neg]
      congr 1
      have h2pi : Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-((θ : ℂ) * Complex.I)) := by
        have h1 : (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
            (2 * Real.pi * Complex.I) + (-((θ : ℂ) * Complex.I)) := by push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
      exact h2pi.symm
    rw [hchain (circleMap 0 r⁻¹ θ) hnorm, hcm_inv]
    simp only [deriv_circleMap, smul_eq_mul, circleMap, zero_add]
    have h2pi : Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((θ : ℂ) * Complex.I)) := by
      have h1 : (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
          (2 * Real.pi * Complex.I) + (-((θ : ℂ) * Complex.I)) := by push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    rw [h2pi, Complex.ofReal_inv]
    have hexp_mul : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hfac : (r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
        -(((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) ^ 2) =
        -((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.I) := by
      calc (r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
            -(((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) ^ 2)
          = -(((r : ℂ)⁻¹ * (r : ℂ)) * (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp (-((θ : ℂ) * Complex.I))) *
              ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.I)) := by ring
        _ = -(1 * 1 * ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.I)) := by
            rw [inv_mul_cancel₀ hr_ne, hexp_mul]
        _ = -((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.I) := by ring
    calc (r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
          (-(((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) ^ 2) *
            (deriv F ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) /
              F ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))))
        = ((r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
            -(((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) ^ 2)) *
          (deriv F ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) /
            F ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))) := by ring
      _ = -((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.I *
            (deriv F ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) /
              F ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))))) := by
          rw [hfac]; ring
  rw [hsubst]
  congr 1
  have hcomp_sub := intervalIntegral.integral_comp_sub_left
    (fun φ : ℝ => deriv (circleMap 0 r) φ • (deriv F (circleMap 0 r φ) / F (circleMap 0 r φ)))
    (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  simpa only [sub_self, sub_zero] using hcomp_sub

/-! ### Unique double zero of `F(ζ) = szegoPhi r ζ + α` at `ζ = -1` -/

/-- The function `F(ζ) = szegoPhi r ζ + α` has `-1` as its unique zero in `closedAnnulus r⁻¹ r`,
and its analytic order at `-1` is exactly `2`. -/
lemma szegoPhi_add_alpha_unique_double_zero {r : ℝ} (hr : 1 < r) :
    let F : ℂ → ℂ := fun ζ => szegoPhi r ζ + (szegoAlpha r : ℂ)
    (∀ ζ ∈ closedAnnulus r⁻¹ r, ζ ≠ -1 → F ζ ≠ 0) ∧
      analyticOrderNatAt F (-1) = 2 := by
  intro F
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hr_inv_lt : r⁻¹ < r := lt_trans (inv_lt_one_of_one_lt₀ hr) hr
  have hα_pos : 0 < szegoAlpha r := szegoAlpha_pos hr
  have hα_lt : szegoAlpha r < 1 := szegoAlpha_lt_one hr
  let W := openAnnulus ((r ^ 2)⁻¹) (r ^ 2)
  have hW_open : IsOpen W := isOpen_openAnnulus _ _
  have hW_conn : IsPreconnected W := isPreconnected_openAnnulus (by positivity)
  have hsub_W : closedAnnulus r⁻¹ r ⊆ W := by
    intro w hw
    have h1 : (r ^ 2)⁻¹ < r⁻¹ := by rw [inv_lt_inv₀ (by positivity) hr_pos]; nlinarith
    have h2 : r < r ^ 2 := by nlinarith
    exact ⟨lt_of_lt_of_le h1 hw.1, lt_of_le_of_lt hw.2 h2⟩
  have hF_diff : DifferentiableOn ℂ F W :=
    (differentiableOn_szegoPhi hr).add (differentiableOn_const _)
  have hF_anal : AnalyticOnNhd ℂ F W := hF_diff.analyticOnNhd hW_open
  -- `F` is nonzero on the boundary circles `‖ζ‖ = r⁻¹` and `‖ζ‖ = r`
  have hF_bd_ne : ∀ ζ : ℂ, ‖ζ‖ = r⁻¹ ∨ ‖ζ‖ = r → F ζ ≠ 0 := by
    intro ζ hζ h0
    have hphi : ‖szegoPhi r ζ‖ = 1 := by
      rcases hζ with h1 | h2
      · exact norm_szegoPhi_of_norm_eq_inv hr h1
      · exact norm_szegoPhi_of_norm_eq hr h2
    have heq : szegoPhi r ζ = -(szegoAlpha r : ℂ) := eq_neg_of_add_eq_zero_left h0
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hphi
    linarith
  -- `F` is not identically zero on `W`, since `F 1 = 2 * α ≠ 0`
  have h1_mem_W : (1 : ℂ) ∈ W := by
    simp only [W, openAnnulus, Set.mem_ofPred_eq, norm_one]
    exact ⟨inv_lt_one_of_one_lt₀ (by nlinarith), by nlinarith⟩
  have hF1_ne : F 1 ≠ 0 := by
    simp only [F, szegoPhi_one]
    have : ((szegoAlpha r : ℂ) + (szegoAlpha r : ℂ)) = (((2 * szegoAlpha r : ℝ) : ℂ)) := by
      push_cast; ring
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hF_ord_ne_top : ∀ z ∈ W, analyticOrderAt F z ≠ ⊤ := by
    intro z hz htop
    rw [analyticOrderAt_eq_top] at htop
    have hzero := hF_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hW_conn hz htop
    exact hF1_ne (hzero h1_mem_W)
  -- The zero set `Z_set = {z ∈ closedAnnulus r⁻¹ r | F z = 0}` is finite
  let Z_set : Set ℂ := {z ∈ closedAnnulus r⁻¹ r | F z = 0}
  have hZ_fin : Z_set.Finite := by
    by_contra hinf
    have hinf' : Z_set.Infinite := hinf
    obtain ⟨z₀, hz₀_mem, hz₀_acc⟩ := hinf'.exists_accPt_of_subset_isCompact
      (isCompact_closedAnnulus r⁻¹ r) (fun _ h => h.1)
    have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, F z = 0 := by
      rw [accPt_iff_frequently] at hz₀_acc
      rw [frequently_nhdsWithin_iff]
      exact hz₀_acc.mono fun z hz => ⟨hz.2.2, hz.1⟩
    have hzero := hF_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero hW_conn
      (hsub_W hz₀_mem) hfreq
    exact hF1_ne (hzero h1_mem_W)
  let Z : Finset ℂ := hZ_fin.toFinset
  have hZ_mem : ∀ z : ℂ, z ∈ Z ↔ z ∈ closedAnnulus r⁻¹ r ∧ F z = 0 := by
    intro z
    simp [Z, Z_set]
  -- Every `z ∈ Z` lies strictly in `openAnnulus r⁻¹ r`
  have hZ_open : ∀ z ∈ Z, z ∈ openAnnulus r⁻¹ r := by
    intro z hz
    have hcl := ((hZ_mem z).mp hz).1
    have hFz := ((hZ_mem z).mp hz).2
    refine ⟨lt_of_le_of_ne hcl.1 ?_, lt_of_le_of_ne hcl.2 ?_⟩
    · intro h; exact hF_bd_ne z (Or.inl h.symm) hFz
    · intro h; exact hF_bd_ne z (Or.inr h) hFz
  -- Every `z ∈ Z` has positive `analyticOrderNatAt F z`
  have hZ_ord_pos : ∀ z ∈ Z, 1 ≤ analyticOrderNatAt F z := by
    intro z hz
    have hne0 : analyticOrderAt F z ≠ 0 :=
      (hF_anal z (hsub_W ((hZ_mem z).mp hz).1)).analyticOrderAt_ne_zero.mpr ((hZ_mem z).mp hz).2
    have hne_top : analyticOrderAt F z ≠ ⊤ := hF_ord_ne_top z (hsub_W ((hZ_mem z).mp hz).1)
    have hcast : (analyticOrderNatAt F z : ENat) = analyticOrderAt F z :=
      Nat.cast_analyticOrderNatAt hne_top
    have hnat_ne0 : analyticOrderNatAt F z ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at hcast
      exact hne0 hcast.symm
    omega
  -- Define `Q ζ = ∏ z ∈ Z, (ζ - z) ^ (analyticOrderNatAt F z)`
  let m : ℂ → ℕ := fun z => analyticOrderNatAt F z
  let Q : ℂ → ℂ := fun ζ => ∏ z ∈ Z, (ζ - z) ^ m z
  -- For each `z ∈ Z`, extract the local nonvanishing analytic factor `g_z`
  have hfactor_loc : ∀ z ∈ Z, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
      F =ᶠ[nhds z] fun ζ => (ζ - z) ^ m z * g ζ := by
    intro z hz
    have hanal := hF_anal z (hsub_W ((hZ_mem z).mp hz).1)
    have hne_top := hF_ord_ne_top z (hsub_W ((hZ_mem z).mp hz).1)
    obtain ⟨g, hg_anal, hg_ne, hfg⟩ := hanal.analyticOrderAt_ne_top.mp hne_top
    exact ⟨g, hg_anal, hg_ne, hfg⟩
  -- Define `G : ℂ → ℂ` on `ℂ` with removable singularities at `Z` filled in
  classical
  let G : ℂ → ℂ := fun ζ =>
    if hz : ζ ∈ Z then
      (hfactor_loc ζ hz).choose ζ / ∏ w ∈ Z.erase ζ, (ζ - w) ^ m w
    else
      F ζ / Q ζ
  -- `G` is analytic and nonzero at every `ζ ∈ closedAnnulus r⁻¹ r`
  have hG_anal_ne : ∀ ζ ∈ closedAnnulus r⁻¹ r, AnalyticAt ℂ G ζ ∧ G ζ ≠ 0 := by
    intro ζ hζ
    by_cases hmem : ζ ∈ Z
    · set g := (hfactor_loc ζ hmem).choose
      have hg_anal : AnalyticAt ℂ g ζ := (hfactor_loc ζ hmem).choose_spec.1
      have hg_ne : g ζ ≠ 0 := (hfactor_loc ζ hmem).choose_spec.2.1
      have hfg : F =ᶠ[nhds ζ] fun w => (w - ζ) ^ m ζ * g w := (hfactor_loc ζ hmem).choose_spec.2.2
      let P_rest : ℂ → ℂ := fun w => ∏ u ∈ Z.erase ζ, (w - u) ^ m u
      have hPrest_anal : AnalyticAt ℂ P_rest ζ := by
        have : Differentiable ℂ P_rest := by
          unfold P_rest
          fun_prop
        exact this.analyticAt ζ
      have hPrest_ne : P_rest ζ ≠ 0 := by
        unfold P_rest
        rw [Finset.prod_ne_zero_iff]
        intro u hu
        have hne : ζ - u ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hu).symm
        exact pow_ne_zero _ hne
      have hG_eq_loc : G =ᶠ[nhds ζ] fun w => g w / P_rest w := by
        -- Find a punctured neighborhood of `ζ` disjoint from `Z.erase ζ`
        have hopen_avoid : (Z.erase ζ : Set ℂ)ᶜ ∈ nhds ζ := by
          apply IsOpen.mem_nhds (Finset.finite_toSet _).isClosed.isOpen_compl
          simp
        filter_upwards [hfg, hopen_avoid] with w hfw hwavoid
        by_cases hwζ : w = ζ
        · subst hwζ
          simp [G, hmem, g, P_rest]
        · have hw_notZ : w ∉ Z := by
            intro hwZ
            exact hwavoid (Finset.mem_erase.mpr ⟨hwζ, hwZ⟩)
          simp only [G, hw_notZ, ↓reduceDIte, Q]
          rw [hfw, ← Finset.mul_prod_erase Z (fun u => (w - u) ^ m u) hmem]
          have hw_sub_ne : (w - ζ) ^ m ζ ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hwζ)
          change ((w - ζ) ^ m ζ * g w) / ((w - ζ) ^ m ζ * P_rest w) = g w / P_rest w
          rw [mul_div_mul_left _ _ hw_sub_ne]
      have hquot_anal : AnalyticAt ℂ (fun w => g w / P_rest w) ζ := hg_anal.div hPrest_anal hPrest_ne
      exact ⟨hquot_anal.congr hG_eq_loc.symm, by
        rw [hG_eq_loc.self_of_nhds]
        exact div_ne_zero hg_ne hPrest_ne⟩
    · have hF_ne : F ζ ≠ 0 := fun h0 => hmem ((hZ_mem ζ).mpr ⟨hζ, h0⟩)
      have hQ_ne : Q ζ ≠ 0 := by
        unfold Q
        rw [Finset.prod_ne_zero_iff]
        intro u hu
        exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hmem (h ▸ hu))
      have hopen_avoid : (Z : Set ℂ)ᶜ ∈ nhds ζ :=
        IsOpen.mem_nhds (Finset.finite_toSet _).isClosed.isOpen_compl (by simpa using hmem)
      have hG_eq_loc : G =ᶠ[nhds ζ] fun w => F w / Q w := by
        filter_upwards [hopen_avoid] with w hw
        have hw' : w ∉ Z := by simpa using hw
        simp [G, hw']
      have hQ_anal : AnalyticAt ℂ Q ζ := by
        have : Differentiable ℂ Q := by unfold Q; fun_prop
        exact this.analyticAt ζ
      have hquot_anal : AnalyticAt ℂ (fun w => F w / Q w) ζ :=
        (hF_anal ζ (hsub_W hζ)).div hQ_anal hQ_ne
      exact ⟨hquot_anal.congr hG_eq_loc.symm, by
        rw [hG_eq_loc.self_of_nhds]
        exact div_ne_zero hF_ne hQ_ne⟩
  -- `G'/G` is holomorphic on an open neighborhood `V` of `closedAnnulus r⁻¹ r`
  let V : Set ℂ := {ζ : ℂ | AnalyticAt ℂ G ζ ∧ G ζ ≠ 0}
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro ζ hζ
    have h1 : {w : ℂ | AnalyticAt ℂ G w} ∈ nhds ζ :=
      isOpen_analyticAt ℂ G |>.mem_nhds hζ.1
    have h2 : {w : ℂ | G w ≠ 0} ∈ nhds ζ :=
      hζ.1.continuousAt.eventually_ne hζ.2
    exact Filter.inter_mem h1 h2
  have hsub_V : closedAnnulus r⁻¹ r ⊆ V := hG_anal_ne
  have hGlog_diff : DifferentiableOn ℂ (fun ζ => deriv G ζ / G ζ) V := by
    intro ζ hζ
    exact (hζ.1.deriv.differentiableAt.div hζ.1.differentiableAt hζ.2).differentiableWithinAt
  have hG_circ_eq : (∮ z in C(0, r), deriv G z / G z) = (∮ z in C(0, r⁻¹), deriv G z / G z) :=
    circleIntegral_eq_of_differentiableOn_closedAnnulus (inv_pos.mpr hr_pos) hr_inv_lt
      hV_open hsub_V hGlog_diff
  -- On both circles `‖z‖ = r` and `‖z‖ = r⁻¹`, `F'/F = ∑_{w ∈ Z} m(w)/(z - w) + G'/G`
  have hlog_split : ∀ z : ℂ, (‖z‖ = r⁻¹ ∨ ‖z‖ = r) →
      deriv F z / F z = (∑ w ∈ Z, (m w : ℂ) * (z - w)⁻¹) + deriv G z / G z := by
    intro z hz
    have hz_cl : z ∈ closedAnnulus r⁻¹ r := by
      rcases hz with h1 | h2
      · exact ⟨h1.ge, h1.le.trans hr_inv_lt.le⟩
      · exact ⟨hr_inv_lt.le.trans h2.ge, h2.le⟩
    have hz_notZ : z ∉ Z := fun hmem => hF_bd_ne z hz ((hZ_mem z).mp hmem).2
    have hQ_ne : Q z ≠ 0 := by
      unfold Q
      rw [Finset.prod_ne_zero_iff]
      intro u hu
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hz_notZ (h ▸ hu))
    have hG_ne : G z ≠ 0 := (hG_anal_ne z hz_cl).2
    have hopen_avoid : (Z : Set ℂ)ᶜ ∈ nhds z :=
      IsOpen.mem_nhds (Finset.finite_toSet _).isClosed.isOpen_compl (by simpa using hz_notZ)
    have hFGQ : F =ᶠ[nhds z] fun ζ => Q ζ * G ζ := by
      filter_upwards [hopen_avoid] with ζ hζ
      have hζ' : ζ ∉ Z := by simpa using hζ
      simp only [G, hζ', ↓reduceDIte]
      have hQζ_ne : Q ζ ≠ 0 := by
        unfold Q
        rw [Finset.prod_ne_zero_iff]
        intro u hu
        exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hζ' (h ▸ hu))
      exact (mul_div_cancel₀ (F ζ) hQζ_ne).symm
    have hQ_diff : DifferentiableAt ℂ Q z := by
      have : Differentiable ℂ Q := by unfold Q; fun_prop
      exact this z
    have hG_diff : DifferentiableAt ℂ G z := (hG_anal_ne z hz_cl).1.differentiableAt
    have hQ_logDeriv : deriv Q z / Q z = ∑ w ∈ Z, (m w : ℂ) * (z - w)⁻¹ := by
      have hgen : ∀ (S : Finset ℂ), (∀ w ∈ S, z ≠ w) →
          deriv (fun ζ => ∏ w ∈ S, (ζ - w) ^ m w) z / (∏ w ∈ S, (z - w) ^ m w) =
            ∑ w ∈ S, (m w : ℂ) * (z - w)⁻¹ := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          simp
        | @insert a S ha ih =>
          intro hne
          have hza : z - a ≠ 0 := sub_ne_zero.mpr (hne a (Finset.mem_insert_self a S))
          have hS_ne : ∀ w ∈ S, z ≠ w := fun w hw => hne w (Finset.mem_insert_of_mem hw)
          have hprod_ne : (∏ w ∈ S, (z - w) ^ m w) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro w hw
            exact pow_ne_zero _ (sub_ne_zero.mpr (hS_ne w hw))
          have hpow_ne : (z - a) ^ m a ≠ 0 := pow_ne_zero _ hza
          have hfn : (fun ζ => ∏ w ∈ insert a S, (ζ - w) ^ m w) =
              fun ζ => (ζ - a) ^ m a * ∏ w ∈ S, (ζ - w) ^ m w := by
            ext ζ; exact Finset.prod_insert ha
          have hd1 : HasDerivAt (fun ζ : ℂ => (ζ - a) ^ m a)
              ((m a : ℂ) * (z - a) ^ (m a - 1)) z := by
            have h1 : HasDerivAt (fun ζ : ℂ => ζ - a) 1 z := (hasDerivAt_id z).sub_const a
            simpa using h1.fun_pow (m a)
          have hd2 : DifferentiableAt ℂ (fun ζ => ∏ w ∈ S, (ζ - w) ^ m w) z := by
            have : Differentiable ℂ (fun ζ => ∏ w ∈ S, (ζ - w) ^ m w) := by fun_prop
            exact this z
          rw [hfn, deriv_fun_mul hd1.differentiableAt hd2, hd1.deriv, Finset.prod_insert ha,
            Finset.sum_insert ha, ← ih hS_ne]
          have h1 : ((m a : ℂ) * (z - a) ^ (m a - 1) * (∏ w ∈ S, (z - w) ^ m w) +
                (z - a) ^ m a * deriv (fun ζ => ∏ w ∈ S, (ζ - w) ^ m w) z) /
                ((z - a) ^ m a * ∏ w ∈ S, (z - w) ^ m w) =
              ((m a : ℂ) * (z - a) ^ (m a - 1)) / (z - a) ^ m a +
                deriv (fun ζ => ∏ w ∈ S, (ζ - w) ^ m w) z / (∏ w ∈ S, (z - w) ^ m w) := by
            field_simp [hpow_ne, hprod_ne]
          rw [h1]
          congr 1
          rcases Nat.eq_zero_or_pos (m a) with h0 | hpos
          · simp [h0]
          · have hsplit : (z - a) ^ m a = (z - a) ^ (m a - 1) * (z - a) := by
              rw [← pow_succ, Nat.sub_add_cancel hpos]
            rw [hsplit]
            field_simp [hza, pow_ne_zero (m a - 1) hza]
      exact hgen Z (fun w hw hzw => hz_notZ (hzw ▸ hw))
    rw [hFGQ.deriv_eq, deriv_fun_mul hQ_diff hG_diff, hFGQ.self_of_nhds]
    have hsplit_frac : (deriv Q z * G z + Q z * deriv G z) / (Q z * G z) =
        deriv Q z / Q z + deriv G z / G z := by
      field_simp [hQ_ne, hG_ne]
    rw [hsplit_frac, hQ_logDeriv]
  -- Integrate `hlog_split` over `C(0, r)` and `C(0, r⁻¹)`
  have hci_G_outer : CircleIntegrable (fun z => deriv G z / G z) 0 r := by
    apply (hGlog_diff.continuousOn.mono ?_).circleIntegrable hr_pos.le
    intro z hz
    have hz' : ‖z‖ = r := by simpa [Metric.mem_sphere] using hz
    exact hsub_V ⟨hr_inv_lt.le.trans hz'.ge, hz'.le⟩
  have hci_G_inner : CircleIntegrable (fun z => deriv G z / G z) 0 r⁻¹ := by
    apply (hGlog_diff.continuousOn.mono ?_).circleIntegrable (inv_pos.mpr hr_pos).le
    intro z hz
    have hz' : ‖z‖ = r⁻¹ := by simpa [Metric.mem_sphere] using hz
    exact hsub_V ⟨hz'.ge, hz'.le.trans hr_inv_lt.le⟩
  have hci_pole_outer : ∀ w ∈ Z, CircleIntegrable (fun z : ℂ => (m w : ℂ) * (z - w)⁻¹) 0 r := by
    intro w hw
    apply ContinuousOn.circleIntegrable hr_pos.le
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
    intro z hz
    have hz' : ‖z‖ = r := by simpa [Metric.mem_sphere] using hz
    have hw_lt : ‖w‖ < r := (hZ_open w hw).2
    intro h0
    have heq : z = w := sub_eq_zero.mp h0
    rw [heq] at hz'
    linarith
  have hci_pole_inner : ∀ w ∈ Z, CircleIntegrable (fun z : ℂ => (m w : ℂ) * (z - w)⁻¹) 0 r⁻¹ := by
    intro w hw
    apply ContinuousOn.circleIntegrable (inv_pos.mpr hr_pos).le
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
    intro z hz
    have hz' : ‖z‖ = r⁻¹ := by simpa [Metric.mem_sphere] using hz
    have hw_gt : r⁻¹ < ‖w‖ := (hZ_open w hw).1
    intro h0
    have heq : z = w := sub_eq_zero.mp h0
    rw [heq] at hz'
    linarith
  have hci_finset_sum : ∀ {R : ℝ} (S : Finset ℂ) (f : ℂ → ℂ → ℂ),
      (∀ w ∈ S, CircleIntegrable (f w) 0 R) →
      CircleIntegrable (fun z => ∑ w ∈ S, f w z) 0 R := by
    intro R S f hf
    induction S using Finset.induction_on with
    | empty =>
      simp
    | @insert a S ha ih =>
      have hfn : (fun z => ∑ w ∈ insert a S, f w z) = fun z => f a z + ∑ w ∈ S, f w z := by
        ext z; exact Finset.sum_insert ha
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a S)).add
        (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))
  have hintegral_finset_sum : ∀ {R : ℝ} (S : Finset ℂ) (f : ℂ → ℂ → ℂ),
      (∀ w ∈ S, CircleIntegrable (f w) 0 R) →
      (∮ z in C(0, R), ∑ w ∈ S, f w z) = ∑ w ∈ S, ∮ z in C(0, R), f w z := by
    intro R S f hf
    induction S using Finset.induction_on with
    | empty => simp [circleIntegral]
    | @insert a S ha ih =>
      have hfn : (fun z => ∑ w ∈ insert a S, f w z) = fun z => f a z + ∑ w ∈ S, f w z := by
        ext z; exact Finset.sum_insert ha
      have hS : ∀ w ∈ S, CircleIntegrable (f w) 0 R :=
        fun w hw => hf w (Finset.mem_insert_of_mem hw)
      rw [hfn, circleIntegral.integral_add (hf a (Finset.mem_insert_self a S))
        (hci_finset_sum S f hS), Finset.sum_insert ha, ih hS]
  have houter_eval : (∮ z in C(0, r), deriv F z / F z) =
      (∑ w ∈ Z, (m w : ℂ)) * (2 * Real.pi * Complex.I) + (∮ z in C(0, r), deriv G z / G z) := by
    have hcongr : (∮ z in C(0, r), deriv F z / F z) =
        ∮ z in C(0, r), ((∑ w ∈ Z, (m w : ℂ) * (z - w)⁻¹) + deriv G z / G z) := by
      apply circleIntegral.integral_congr hr_pos.le
      intro z hz
      exact hlog_split z (Or.inr (by simpa [Metric.mem_sphere] using hz))
    rw [hcongr,
      circleIntegral.integral_add (f := fun z => ∑ w ∈ Z, (m w : ℂ) * (z - w)⁻¹)
        (g := fun z => deriv G z / G z) (hci_finset_sum Z _ hci_pole_outer) hci_G_outer,
      hintegral_finset_sum Z _ hci_pole_outer]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [circleIntegral.integral_const_mul]
    have hw_ball : w ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right] using (hZ_open w hw).2
    rw [circleIntegral.integral_sub_inv_of_mem_ball hw_ball]
  have hinner_eval : (∮ z in C(0, r⁻¹), deriv F z / F z) =
      ∮ z in C(0, r⁻¹), deriv G z / G z := by
    have hcongr : (∮ z in C(0, r⁻¹), deriv F z / F z) =
        ∮ z in C(0, r⁻¹), ((∑ w ∈ Z, (m w : ℂ) * (z - w)⁻¹) + deriv G z / G z) := by
      apply circleIntegral.integral_congr (inv_pos.mpr hr_pos).le
      intro z hz
      exact hlog_split z (Or.inl (by simpa [Metric.mem_sphere] using hz))
    rw [hcongr,
      circleIntegral.integral_add (f := fun z => ∑ w ∈ Z, (m w : ℂ) * (z - w)⁻¹)
        (g := fun z => deriv G z / G z) (hci_finset_sum Z _ hci_pole_inner) hci_G_inner,
      hintegral_finset_sum Z _ hci_pole_inner]
    have hsum0 : (∑ w ∈ Z, ∮ z in C(0, r⁻¹), (m w : ℂ) * (z - w)⁻¹) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      rw [circleIntegral.integral_const_mul]
      have hzero : (∮ z in C(0, r⁻¹), (z - w)⁻¹) = 0 := by
        apply Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
          (inv_pos.mpr hr_pos).le Set.countable_empty
        · refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_
          have hz_le : ‖z‖ ≤ r⁻¹ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
          have hw_gt : r⁻¹ < ‖w‖ := (hZ_open w hw).1
          intro h0
          have heq : z = w := sub_eq_zero.mp h0
          rw [heq] at hz_le
          linarith
        · intro z hz
          have hz_lt : ‖z‖ < r⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
          have hw_gt : r⁻¹ < ‖w‖ := (hZ_open w hw).1
          have hne : z - w ≠ 0 := by
            intro h0
            have heq : z = w := sub_eq_zero.mp h0
            rw [heq] at hz_lt
            linarith
          exact ((differentiableAt_id.sub_const w).inv hne)
      rw [hzero, mul_zero]
    rw [hsum0, zero_add]
  -- Subtract `hinner_eval` from `houter_eval` to get `∑ w ∈ Z, m w = 2`
  have hsum_eq_two : ∑ w ∈ Z, m w = 2 := by
    have h1 := circleIntegral_logDeriv_szegoPhi_add_alpha_outer hr
    have h2 := circleIntegral_logDeriv_szegoPhi_add_alpha_inner hr
    dsimp only at h1 h2
    change (∮ z in C(0, r), deriv F z / F z) = 2 * Real.pi * Complex.I at h1
    change (∮ z in C(0, r⁻¹), deriv F z / F z) = -(2 * Real.pi * Complex.I) at h2
    rw [houter_eval] at h1
    rw [hinner_eval] at h2
    have hdiff : ((∑ w ∈ Z, (m w : ℂ))) * (2 * Real.pi * Complex.I) =
        (2 : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination h1 - h2 - hG_circ_eq
    have h2piI_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hcast_eq : (∑ w ∈ Z, (m w : ℂ)) = (2 : ℂ) := mul_right_cancel₀ h2piI_ne hdiff
    have hcast_eq' : ((∑ w ∈ Z, m w : ℕ) : ℂ) = ((2 : ℕ) : ℂ) := by
      simpa [Nat.cast_sum] using hcast_eq
    exact Nat.cast_injective hcast_eq'
  -- Show `-1 ∈ Z` and `2 ≤ m (-1)`
  have hm1_cl : (-1 : ℂ) ∈ closedAnnulus r⁻¹ r := by
    simp only [closedAnnulus, Set.mem_ofPred_eq, norm_neg, norm_one]
    exact ⟨(inv_lt_one_of_one_lt₀ hr).le, hr.le⟩
  have hm1_Z : (-1 : ℂ) ∈ Z := by
    rw [hZ_mem]
    refine ⟨hm1_cl, ?_⟩
    simp [F, szegoPhi_neg_one]
  have hm1_deriv : deriv F (-1) = 0 := by
    have hF_inv : (fun w : ℂ => F w⁻¹) = F := funext fun w => by simp [F, szegoPhi_inv]
    have hd : DifferentiableAt ℂ F (-1) := (hF_anal (-1) (hsub_W hm1_cl)).differentiableAt
    have hd' : HasDerivAt F (deriv F (-1)) (-1 : ℂ)⁻¹ := by simpa using hd.hasDerivAt
    have hcomp : HasDerivAt (fun w : ℂ => F w⁻¹) (deriv F (-1) * (-((-1 : ℂ) ^ 2)⁻¹)) (-1) :=
      hd'.comp (-1 : ℂ) (hasDerivAt_inv (by norm_num : (-1 : ℂ) ≠ 0))
    rw [hF_inv] at hcomp
    have heq := hcomp.deriv
    have : -((-1 : ℂ) ^ 2)⁻¹ = -1 := by norm_num
    rw [this] at heq
    have h2 : (2 : ℂ) * deriv F (-1) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hm1_ge_two : 2 ≤ m (-1) := by
    have hanal := hF_anal (-1) (hsub_W hm1_cl)
    have hne_top := hF_ord_ne_top (-1) (hsub_W hm1_cl)
    have hle : ((2 : ℕ) : ENat) ≤ analyticOrderAt F (-1) := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hanal]
      intro k hk
      interval_cases k
      · simp [F, szegoPhi_neg_one]
      · simpa [iteratedDeriv_one] using hm1_deriv
    rw [← Nat.cast_analyticOrderNatAt hne_top] at hle
    exact_mod_cast hle
  -- Conclude `m (-1) = 2` and `Z = {-1}`
  have hsum_split : m (-1) + ∑ w ∈ Z.erase (-1), m w = 2 := by
    rw [Finset.add_sum_erase Z m hm1_Z, hsum_eq_two]
  have herase_zero : ∑ w ∈ Z.erase (-1), m w = 0 := by omega
  have hm1_eq_two : m (-1) = 2 := by omega
  refine ⟨?_, hm1_eq_two⟩
  intro ζ hζ hne hF0
  have hζ_Z : ζ ∈ Z := (hZ_mem ζ).mpr ⟨hζ, hF0⟩
  have hζ_erase : ζ ∈ Z.erase (-1) := Finset.mem_erase.mpr ⟨hne, hζ_Z⟩
  have hpos := hZ_ord_pos ζ hζ_Z
  have hle : m ζ ≤ ∑ w ∈ Z.erase (-1), m w :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hζ_erase
  dsimp only [m] at hle herase_zero
  omega

/-! ### Two-point Schwarz–Pick inequality on the Joukowsky ellipse -/

/-- The two-point Schwarz–Pick inequality on `W(upperTri 1 (-1) (2 * b))` obtained via
Szegő's explicit conformal map and the Maximum Modulus Principle on the Joukowsky annulus. -/
theorem crouzeix_two_point_schwarz_pick {b : ℝ} (hb : 0 < b) (q : ℂ[X])
    (hq : ∀ z ∈ numericalRange (upperTri 1 (-1) ((2 * b : ℝ) : ℂ)), ‖q.eval z‖ ≤ 1) :
    let α := szegoAlpha (rho b)
    ‖q.eval 1 - q.eval (-1)‖ ≤
      (2 * α / (1 + α ^ 2)) * ‖1 - starRingEnd ℂ (q.eval (-1)) * q.eval 1‖ := by
  intro α
  set r : ℝ := rho b
  have hr : 1 < r := one_lt_rho hb
  have hr_pos : 0 < r := rho_pos hb
  have hr_inv_lt : r⁻¹ < r := lt_trans (inv_lt_one_of_one_lt₀ hr) hr
  have hα_pos : 0 < α := szegoAlpha_pos hr
  have hα_lt : α < 1 := szegoAlpha_lt_one hr
  let W := openAnnulus ((r ^ 2)⁻¹) (r ^ 2)
  have hW_open : IsOpen W := isOpen_openAnnulus _ _
  have hsub_W : closedAnnulus r⁻¹ r ⊆ W := by
    intro w hw
    have h1 : (r ^ 2)⁻¹ < r⁻¹ := by rw [inv_lt_inv₀ (by positivity) hr_pos]; nlinarith
    have h2 : r < r ^ 2 := by nlinarith
    exact ⟨lt_of_lt_of_le h1 hw.1, lt_of_le_of_lt hw.2 h2⟩
  -- Pull back `q` to the annulus via `P(ζ) = q.eval (joukowsky ζ)`
  let P : ℂ → ℂ := fun ζ => q.eval (joukowsky ζ)
  have hP_diff : DifferentiableOn ℂ P W := by
    intro ζ hζ
    have hζ_ne : ζ ≠ 0 := by
      intro h0
      simp only [W, openAnnulus, Set.mem_ofPred_eq, h0, norm_zero] at hζ
      have : (0 : ℝ) < (r ^ 2)⁻¹ := by positivity
      linarith [hζ.1]
    exact (q.differentiable.differentiableAt.comp ζ (joukowsky_differentiableAt hζ_ne)).differentiableWithinAt
  have hP_bd : ∀ ζ : ℂ, (‖ζ‖ = r⁻¹ ∨ ‖ζ‖ = r) → ‖P ζ‖ ≤ 1 := by
    intro ζ hζ
    rcases hζ with h1 | h2
    · exact hq _ (joukowsky_mem_numericalRange_of_norm_eq_rho_inv hb h1)
    · exact hq _ (joukowsky_mem_numericalRange_of_norm_eq_rho hb h2)
  have hP_le_one : ∀ ζ ∈ closedAnnulus r⁻¹ r, ‖P ζ‖ ≤ 1 := by
    intro ζ hζ
    have hcl_sub : closure (openAnnulus r⁻¹ r) ⊆ closedAnnulus r⁻¹ r :=
      closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
    have hdiff_cl : DiffContOnCl ℂ P (openAnnulus r⁻¹ r) :=
      ⟨hP_diff.mono (fun w hw => hsub_W ⟨hw.1.le, hw.2.le⟩),
        hP_diff.continuousOn.mono (hcl_sub.trans hsub_W)⟩
    have hfront : ∀ w ∈ frontier (openAnnulus r⁻¹ r), ‖P w‖ ≤ 1 :=
      fun w hw => hP_bd w (frontier_openAnnulus_subset r⁻¹ r hw)
    by_cases hmem : ζ ∈ openAnnulus r⁻¹ r
    · exact Complex.norm_le_of_forall_mem_frontier_norm_le
        ((isCompact_closedAnnulus r⁻¹ r).isBounded.subset
          (fun w (hw : w ∈ openAnnulus r⁻¹ r) => ⟨hw.1.le, hw.2.le⟩))
        hdiff_cl hfront (subset_closure hmem)
    · have hbd' : ‖ζ‖ = r⁻¹ ∨ ‖ζ‖ = r := by
        by_contra hne
        push Not at hne
        exact hmem ⟨lt_of_le_of_ne hζ.1 (Ne.symm hne.1), lt_of_le_of_ne hζ.2 hne.2⟩
      exact hP_bd ζ hbd'
  set w₁ : ℂ := q.eval 1
  set w₂ : ℂ := q.eval (-1)
  have h1_mem : (1 : ℂ) ∈ openAnnulus r⁻¹ r := by
    simp only [openAnnulus, Set.mem_ofPred_eq, norm_one]
    exact ⟨inv_lt_one_of_one_lt₀ hr, hr⟩
  have hm1_mem : (-1 : ℂ) ∈ openAnnulus r⁻¹ r := by
    simp only [openAnnulus, Set.mem_ofPred_eq, norm_neg, norm_one]
    exact ⟨inv_lt_one_of_one_lt₀ hr, hr⟩
  have hw₂_le : ‖w₂‖ ≤ 1 := by
    have h := hP_le_one (-1) ⟨hm1_mem.1.le, hm1_mem.2.le⟩
    simpa [P, joukowsky_neg_one, w₂] using h
  -- Case 1: `‖w₂‖ = 1` ⇒ by Maximum Modulus Principle, `P` is constant, so `w₁ = w₂`
  by_cases hw₂_eq : ‖w₂‖ = 1
  · have hconst : Set.EqOn P (fun _ => P (-1)) (openAnnulus r⁻¹ r) := by
      apply Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (isPreconnected_openAnnulus (by positivity))
        (isOpen_openAnnulus r⁻¹ r)
        (hP_diff.mono (fun w hw => hsub_W ⟨hw.1.le, hw.2.le⟩))
        hm1_mem
      intro w hw
      have h1 := hP_le_one w ⟨hw.1.le, hw.2.le⟩
      have h2 : ‖P (-1)‖ = 1 := by simpa [P, joukowsky_neg_one, w₂] using hw₂_eq
      change ‖P w‖ ≤ ‖P (-1)‖
      linarith
    have heq : w₁ = w₂ := by
      have h := hconst h1_mem
      simpa [P, joukowsky_one, joukowsky_neg_one, w₁, w₂] using h
    rw [heq, sub_self, norm_zero]
    positivity
  -- Case 2: `‖w₂‖ < 1`
  have hw₂_lt : ‖w₂‖ < 1 := lt_of_le_of_ne hw₂_le hw₂_eq
  let M : ℂ → ℂ := fun ζ => (P ζ - w₂) / (1 - starRingEnd ℂ w₂ * P ζ)
  have hM_denom_ne : ∀ ζ ∈ closedAnnulus r⁻¹ r, 1 - starRingEnd ℂ w₂ * P ζ ≠ 0 := by
    intro ζ hζ h0
    have hPζ := hP_le_one ζ hζ
    have hmul : ‖starRingEnd ℂ w₂ * P ζ‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [norm_nonneg w₂, norm_nonneg (P ζ)]
    have heq : starRingEnd ℂ w₂ * P ζ = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hmul
    exact lt_irrefl 1 hmul
  have hM_norm_le : ∀ ζ ∈ closedAnnulus r⁻¹ r, ‖M ζ‖ ≤ 1 := by
    intro ζ hζ
    have hden_pos : 0 < ‖1 - starRingEnd ℂ w₂ * P ζ‖ := norm_pos_iff.mpr (hM_denom_ne ζ hζ)
    have hPζ := hP_le_one ζ hζ
    change ‖(P ζ - w₂) / (1 - starRingEnd ℂ w₂ * P ζ)‖ ≤ 1
    rw [norm_div, div_le_one hden_pos]
    have hid : ‖1 - starRingEnd ℂ w₂ * P ζ‖ ^ 2 - ‖P ζ - w₂‖ ^ 2 =
        (1 - ‖P ζ‖ ^ 2) * (1 - ‖w₂‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hnonneg : 0 ≤ (1 - ‖P ζ‖ ^ 2) * (1 - ‖w₂‖ ^ 2) :=
      mul_nonneg (by nlinarith [norm_nonneg (P ζ)]) (by nlinarith [norm_nonneg w₂])
    nlinarith [norm_nonneg (P ζ - w₂), norm_nonneg (1 - starRingEnd ℂ w₂ * P ζ)]
  -- `M` is analytic at `-1` with `M (-1) = 0` and `deriv M (-1) = 0`
  have hM_diff_open : DifferentiableOn ℂ M (openAnnulus r⁻¹ r) := by
    intro ζ hζ
    have hdP := (hP_diff.differentiableAt (hW_open.mem_nhds (hsub_W ⟨hζ.1.le, hζ.2.le⟩)))
    exact ((hdP.sub_const w₂).div ((differentiableAt_const 1).sub (hdP.const_mul _))
      (hM_denom_ne ζ ⟨hζ.1.le, hζ.2.le⟩)).differentiableWithinAt
  have hM_anal_m1 : AnalyticAt ℂ M (-1) :=
    (hM_diff_open.analyticOnNhd (isOpen_openAnnulus r⁻¹ r)) (-1) hm1_mem
  have hM_m1 : M (-1) = 0 := by
    simp [M, P, joukowsky_neg_one, w₂]
  have hM_inv : ∀ ζ : ℂ, M ζ⁻¹ = M ζ := fun ζ => by
    simp [M, P, joukowsky_inv]
  have hM_deriv_m1 : deriv M (-1) = 0 := by
    have hdM' : HasDerivAt M (deriv M (-1)) (-1 : ℂ)⁻¹ := by
      simpa using hM_anal_m1.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun w : ℂ => M w⁻¹) (deriv M (-1) * (-((-1 : ℂ) ^ 2)⁻¹)) (-1) :=
      hdM'.comp (-1 : ℂ) (hasDerivAt_inv (by norm_num : (-1 : ℂ) ≠ 0))
    have heq_fn : (fun w : ℂ => M w⁻¹) = M := funext hM_inv
    rw [heq_fn] at hcomp
    have heq := hcomp.deriv
    have : -((-1 : ℂ) ^ 2)⁻¹ = -1 := by norm_num
    rw [this] at heq
    have h2 : (2 : ℂ) * deriv M (-1) = 0 := by linear_combination heq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hM_ord_ge2 : ((2 : ℕ) : ENat) ≤ analyticOrderAt M (-1) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hM_anal_m1]
    intro k hk
    interval_cases k
    · simpa using hM_m1
    · simpa [iteratedDeriv_one] using hM_deriv_m1
  obtain ⟨g_M, hgM_anal, hgM_eq⟩ := (natCast_le_analyticOrderAt hM_anal_m1).mp hM_ord_ge2
  -- Extract the unique double zero of `F(ζ) = szegoPhi r ζ + α` at `-1`
  let F : ℂ → ℂ := fun ζ => szegoPhi r ζ + (α : ℂ)
  obtain ⟨hF_ne_other, hF_ord2⟩ := szegoPhi_add_alpha_unique_double_zero hr
  have hF_anal_m1 : AnalyticAt ℂ F (-1) :=
    ((differentiableOn_szegoPhi hr).add (differentiableOn_const _)).analyticOnNhd hW_open
      (-1) (hsub_W ⟨hm1_mem.1.le, hm1_mem.2.le⟩)
  have hF_ord_ne_top : analyticOrderAt F (-1) ≠ ⊤ := by
    intro htop
    have : analyticOrderNatAt F (-1) = 0 := by simp [analyticOrderNatAt, htop]
    change analyticOrderNatAt F (-1) = 2 at hF_ord2
    omega
  obtain ⟨g_F, hgF_anal, hgF_ne, hgF_eq⟩ := hF_anal_m1.analyticOrderAt_ne_top.mp hF_ord_ne_top
  rw [hF_ord2] at hgF_eq
  -- Define `H` with the removable singularity at `-1` filled in
  let H : ℂ → ℂ := fun ζ =>
    if ζ = -1 then
      (g_M (-1) / g_F (-1)) * (1 + (α : ℂ) * szegoPhi r (-1))
    else
      M ζ * ((1 + (α : ℂ) * szegoPhi r ζ) / F ζ)
  have hH_loc_m1 : H =ᶠ[nhds (-1)] fun ζ =>
      (g_M ζ / g_F ζ) * (1 + (α : ℂ) * szegoPhi r ζ) := by
    filter_upwards [hgM_eq, hgF_eq] with ζ hMζ hFζ
    by_cases hζ : ζ = -1
    · subst hζ; simp [H]
    · simp only [H, hζ, ↓reduceIte]
      have hsq_ne : (ζ - (-1 : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hζ)
      simp only [smul_eq_mul] at hMζ hFζ
      rw [hMζ, hFζ]
      field_simp [hsq_ne]
  have hH_diff_open : DifferentiableOn ℂ H (openAnnulus r⁻¹ r) := by
    intro ζ hζ
    by_cases hζ_m1 : ζ = -1
    · subst hζ_m1
      have h1 : AnalyticAt ℂ (fun w => (g_M w / g_F w) * (1 + (α : ℂ) * szegoPhi r w)) (-1) :=
        (hgM_anal.div hgF_anal hgF_ne).mul
          (analyticAt_const.add (analyticAt_const.mul
            ((differentiableOn_szegoPhi hr).analyticOnNhd hW_open (-1)
              (hsub_W ⟨hm1_mem.1.le, hm1_mem.2.le⟩))))
      exact (h1.congr hH_loc_m1.symm).differentiableAt.differentiableWithinAt
    · have hne_nhds : {w : ℂ | w ≠ -1} ∈ nhds ζ := isOpen_ne.mem_nhds hζ_m1
      have hH_eq : H =ᶠ[nhds ζ] fun w => M w * ((1 + (α : ℂ) * szegoPhi r w) / F w) := by
        filter_upwards [hne_nhds] with w hw
        simp [H, hw]
      have hdM := hM_diff_open.differentiableAt ((isOpen_openAnnulus r⁻¹ r).mem_nhds hζ)
      have hdPhi := differentiableAt_szegoPhi hr (hsub_W ⟨hζ.1.le, hζ.2.le⟩)
      have hdF : DifferentiableAt ℂ F ζ := hdPhi.add (differentiableAt_const _)
      have hFζ_ne : F ζ ≠ 0 := hF_ne_other ζ ⟨hζ.1.le, hζ.2.le⟩ hζ_m1
      have hd_rhs : DifferentiableAt ℂ (fun w => M w * ((1 + (α : ℂ) * szegoPhi r w) / F w)) ζ :=
        hdM.mul (((differentiableAt_const 1).add (hdPhi.const_mul _)).div hdF hFζ_ne)
      exact (hd_rhs.congr_of_eventuallyEq hH_eq).differentiableWithinAt
  have hH_cont_cl : ContinuousOn H (closedAnnulus r⁻¹ r) := by
    intro ζ hζ
    by_cases hζ_open : ζ ∈ openAnnulus r⁻¹ r
    · exact (hH_diff_open.differentiableAt
        ((isOpen_openAnnulus r⁻¹ r).mem_nhds hζ_open)).continuousAt.continuousWithinAt
    · have hζ_ne_m1 : ζ ≠ -1 := fun h => hζ_open (h ▸ hm1_mem)
      have hne_nhds : {w : ℂ | w ≠ -1} ∈ nhds ζ := isOpen_ne.mem_nhds hζ_ne_m1
      have hH_eq : H =ᶠ[nhds ζ] fun w => M w * ((1 + (α : ℂ) * szegoPhi r w) / F w) := by
        filter_upwards [hne_nhds] with w hw
        simp [H, hw]
      have hP_cont : ContinuousAt P ζ :=
        (hP_diff.differentiableAt (hW_open.mem_nhds (hsub_W hζ))).continuousAt
      have hM_cont : ContinuousAt M ζ :=
        (hP_cont.sub continuousAt_const).div
          (continuousAt_const.sub (continuousAt_const.mul hP_cont)) (hM_denom_ne ζ hζ)
      have hPhi_cont : ContinuousAt (szegoPhi r) ζ :=
        (differentiableAt_szegoPhi hr (hsub_W hζ)).continuousAt
      have hF_cont : ContinuousAt F ζ := hPhi_cont.add continuousAt_const
      have hFζ_ne : F ζ ≠ 0 := hF_ne_other ζ hζ hζ_ne_m1
      have hrhs_cont : ContinuousAt (fun w => M w * ((1 + (α : ℂ) * szegoPhi r w) / F w)) ζ :=
        hM_cont.mul ((continuousAt_const.add (continuousAt_const.mul hPhi_cont)).div hF_cont hFζ_ne)
      exact (hrhs_cont.congr hH_eq.symm).continuousWithinAt
  -- Boundary bound `‖H ζ‖ ≤ 1` on `frontier (openAnnulus r⁻¹ r)`
  have hH_bd : ∀ ζ ∈ frontier (openAnnulus r⁻¹ r), ‖H ζ‖ ≤ 1 := by
    intro ζ hζ
    have hcirc := frontier_openAnnulus_subset r⁻¹ r hζ
    have hζ_cl : ζ ∈ closedAnnulus r⁻¹ r := by
      rcases hcirc with h1 | h2
      · exact ⟨h1.ge, h1.le.trans hr_inv_lt.le⟩
      · exact ⟨hr_inv_lt.le.trans h2.ge, h2.le⟩
    have hζ_ne_m1 : ζ ≠ -1 := by
      intro h
      simp only [Set.mem_ofPred_eq, h, norm_neg, norm_one] at hcirc
      rcases hcirc with h1 | h2
      · linarith [inv_lt_one_of_one_lt₀ hr]
      · linarith
    simp only [H, hζ_ne_m1, ↓reduceIte, norm_mul]
    have hM_le : ‖M ζ‖ ≤ 1 := hM_norm_le ζ hζ_cl
    have hphi_norm : ‖szegoPhi r ζ‖ = 1 := by
      rcases hcirc with h1 | h2
      · exact norm_szegoPhi_of_norm_eq_inv hr h1
      · exact norm_szegoPhi_of_norm_eq hr h2
    have hblaschke_norm : ‖(1 + (α : ℂ) * szegoPhi r ζ) / F ζ‖ = 1 := by
      have hFζ_ne : F ζ ≠ 0 := hF_ne_other ζ hζ_cl hζ_ne_m1
      rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hFζ_ne)]
      have hconj_eq : F ζ = szegoPhi r ζ * starRingEnd ℂ (1 + (α : ℂ) * szegoPhi r ζ) := by
        simp only [F, map_add, map_one, map_mul, Complex.conj_ofReal]
        have hmul1 : szegoPhi r ζ * starRingEnd ℂ (szegoPhi r ζ) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hphi_norm]; simp
        calc szegoPhi r ζ + (α : ℂ)
            = szegoPhi r ζ + (α : ℂ) * (szegoPhi r ζ * starRingEnd ℂ (szegoPhi r ζ)) := by
              rw [hmul1, mul_one]
          _ = szegoPhi r ζ * (1 + (α : ℂ) * starRingEnd ℂ (szegoPhi r ζ)) := by ring
      rw [hconj_eq, norm_mul, hphi_norm, one_mul, RCLike.norm_conj]
    rw [hblaschke_norm, mul_one]
    exact hM_le
  -- Apply Maximum Modulus Principle at `ζ = 1 ∈ openAnnulus r⁻¹ r`
  have hcl_sub : closure (openAnnulus r⁻¹ r) ⊆ closedAnnulus r⁻¹ r :=
    closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hH1_le : ‖H 1‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le
      ((isCompact_closedAnnulus r⁻¹ r).isBounded.subset
        (fun w (hw : w ∈ openAnnulus r⁻¹ r) => ⟨hw.1.le, hw.2.le⟩))
      ⟨hH_diff_open, hH_cont_cl.mono hcl_sub⟩ hH_bd (subset_closure h1_mem)
  -- Unpack `‖H 1‖ ≤ 1`
  have h1_ne_m1 : (1 : ℂ) ≠ -1 := by norm_num
  simp only [H, h1_ne_m1, ↓reduceIte, M, P, joukowsky_one, F, szegoPhi_one] at hH1_le
  have hden_pos : 0 < ‖1 - starRingEnd ℂ w₂ * w₁‖ := by
    have h := hM_denom_ne 1 ⟨h1_mem.1.le, h1_mem.2.le⟩
    simpa [P, joukowsky_one, w₁, w₂] using norm_pos_iff.mpr h
  have hnum_cast : (1 : ℂ) + (α : ℂ) * (α : ℂ) = ((1 + α ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hden_cast : (α : ℂ) + (α : ℂ) = ((2 * α : ℝ) : ℂ) := by push_cast; ring
  rw [hnum_cast, hden_cast, norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hH1_le
  have hratio_pos : 0 < (1 + α ^ 2) / (2 * α) := by positivity
  have hle1 : ‖w₁ - w₂‖ / ‖1 - starRingEnd ℂ w₂ * w₁‖ ≤ 2 * α / (1 + α ^ 2) := by
    have h := (le_div_iff₀ hratio_pos).mpr hH1_le
    rwa [one_div, inv_div] at h
  exact (div_le_iff₀ hden_pos).mp hle1

end CrouzeixConjecture
