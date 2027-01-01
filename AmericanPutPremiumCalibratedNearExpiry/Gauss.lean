/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Params
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Calculus of the normal density and distribution function

Derivatives of `φ`, `Φ` and of the density `p_t` with variance `t > 0`, the upper tail, and the call
function of the centred normal laws with its time derivative `p_t / 2`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem stdPdf_eq (x : ℝ) : stdPdf x = Real.exp (-x ^ 2 / 2) / √(2 * Real.pi) := by
  simp [stdPdf, gaussianPDFReal, div_eq_inv_mul]

theorem hasDerivAt_stdPdf (x : ℝ) : HasDerivAt stdPdf (-x * stdPdf x) x := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2) / √(2 * Real.pi))
      (Real.exp (-x ^ 2 / 2) * (-(2 * x) / 2) / √(2 * Real.pi)) x := by
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-(2 * x) / 2) x := by
      simpa using ((hasDerivAt_pow 2 x).neg.div_const 2)
    exact h1.exp.div_const _
  rw [show stdPdf = fun x : ℝ => Real.exp (-x ^ 2 / 2) / √(2 * Real.pi) from funext stdPdf_eq]
  convert h using 1
  ring

theorem continuous_stdPdf : Continuous stdPdf :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_stdPdf x).continuousAt

theorem stdPdf_neg (x : ℝ) : stdPdf (-x) = stdPdf x := by
  rw [stdPdf_eq, stdPdf_eq, neg_sq]

theorem stdPdf_le (x : ℝ) : stdPdf x ≤ 2 / 5 := by
  have h1 : (5 / 2 : ℝ) ≤ √(2 * Real.pi) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.pi_gt_d2
    norm_num at this ⊢
    linarith
  rw [stdPdf_eq, div_le_iff₀ (by linarith)]
  have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  linarith

theorem stdCdf_sub (x y : ℝ) : stdCdf y - stdCdf x = ∫ z in x..y, stdPdf z := by
  wlog hxy : x ≤ y generalizing x y
  · rw [intervalIntegral.integral_symm, ← this y x (le_of_not_ge hxy)]
    ring
  have h := measureReal_sdiff (μ := gaussianReal 0 1) (Set.Iic_subset_Iic.2 hxy) measurableSet_Iic
  rw [stdCdf, stdCdf, cdf_eq_real, cdf_eq_real, ← h, Set.Iic_sdiff_Iic, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal,
    intervalIntegral.integral_of_le hxy]
  · rfl
  · exact integral_nonneg fun z => gaussianPDFReal_nonneg _ _ _

theorem hasDerivAt_stdCdf (x : ℝ) : HasDerivAt stdCdf (stdPdf x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (continuous_stdPdf.intervalIntegrable 0 x)
    continuous_stdPdf.stronglyMeasurable.stronglyMeasurableAtFilter continuous_stdPdf.continuousAt
  have e : stdCdf = fun y => (∫ z in (0 : ℝ)..y, stdPdf z) + stdCdf 0 := by
    ext y
    rw [← stdCdf_sub]
    ring
  rw [e]
  exact h.add_const _

theorem continuous_stdCdf : Continuous stdCdf :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_stdCdf x).continuousAt

theorem stdCdf_neg (x : ℝ) : stdCdf (-x) = 1 - stdCdf x := by
  have h : ∀ y, HasDerivAt (fun x => stdCdf (-x) + stdCdf x) 0 y := fun y => by
    have h1 := ((hasDerivAt_stdCdf (-y)).comp y (hasDerivAt_neg y)).add (hasDerivAt_stdCdf y)
    refine h1.congr_deriv ?_
    rw [stdPdf_neg]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) x 0
  simp only [neg_zero, stdCdf_zero] at h2
  linarith

theorem stdCdf_mono : Monotone stdCdf := monotone_cdf _

theorem stdCdf_strictMono : StrictMono stdCdf :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_stdCdf x).deriv]; exact stdPdf_pos x

theorem stdCdf_lt_one (x : ℝ) : stdCdf x < 1 := by
  have h1 := stdCdf_neg x
  have h2 := stdCdf_pos (-x)
  linarith

theorem tendsto_stdCdf_atBot : Tendsto stdCdf atBot (𝓝 0) := tendsto_cdf_atBot _

theorem tendsto_stdCdf_atTop : Tendsto stdCdf atTop (𝓝 1) := tendsto_cdf_atTop _

theorem gaussDensity_pos {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 < gaussDensity t y :=
  div_pos (stdPdf_pos _) (Real.sqrt_pos.2 ht)

theorem gaussDensity_exp {t : ℝ} (ht : 0 < t) (y : ℝ) :
    gaussDensity t y = Real.exp (-y ^ 2 / (2 * t)) / (√(2 * Real.pi) * √t) := by
  rw [gaussDensity, stdPdf_eq, div_pow, Real.sq_sqrt ht.le, div_div]
  congr 2
  field_simp

theorem gaussDensity_eq {t : ℝ} (ht : 0 < t) (y : ℝ) :
    gaussDensity t y = gaussianPDFReal 0 t.toNNReal y := by
  rw [gaussDensity_exp ht, gaussianPDFReal, Real.coe_toNNReal t ht.le, sub_zero,
    Real.sqrt_mul (x := 2 * Real.pi) (by positivity), div_eq_inv_mul]

theorem gaussianReal_eq_withDensity {t : ℝ} (ht : 0 < t) :
    gaussianReal 0 t.toNNReal =
      volume.withDensity fun y => ENNReal.ofReal (gaussDensity t y) := by
  rw [gaussianReal_of_var_ne_zero 0 (by simpa using ht)]
  congr 1
  ext y
  rw [gaussDensity_eq ht, gaussianPDF]

theorem hasDerivAt_gaussDensity {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (gaussDensity t) (-(y / t) * gaussDensity t y) y := by
  have h := ((hasDerivAt_stdPdf (y / √t)).comp y ((hasDerivAt_id y).div_const √t)).div_const √t
  refine h.congr_deriv ?_
  have h0 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hs : √t ^ 2 = t := Real.sq_sqrt ht.le
  simp only [gaussDensity]
  field_simp
  rw [hs]
  ring

theorem hasDerivAt_div_sqrt {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun s => y / √s) (-(y / (2 * t * √t))) t := by
  have h := (hasDerivAt_const t y).fun_div (Real.hasDerivAt_sqrt ht.ne') (Real.sqrt_pos.2 ht).ne'
  convert h using 1
  have : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  rw [Real.sq_sqrt ht.le]
  field_simp
  ring

theorem hasDerivAt_gaussDensity_time {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun s => gaussDensity s y) ((y ^ 2 / t - 1) / t * gaussDensity t y / 2) t := by
  have h0 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have h := ((hasDerivAt_stdPdf (y / √t)).comp t (hasDerivAt_div_sqrt ht y)).fun_div
    (Real.hasDerivAt_sqrt ht.ne') h0
  refine h.congr_deriv ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ t = r ^ 2 :=
    ⟨√t, Real.sqrt_pos.2 ht, (Real.sq_sqrt ht.le).symm⟩
  simp only [gaussDensity, Function.comp, Real.sqrt_sq hr.le]
  field_simp

theorem continuousOn_gaussDensity :
    ContinuousOn (fun p : ℝ × ℝ => gaussDensity p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have h : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), √p.1 ≠ 0 := fun p hp =>
    (Real.sqrt_pos.2 hp.1).ne'
  have h1 : ContinuousOn (fun p : ℝ × ℝ => √p.1) (Set.Ioi 0 ×ˢ Set.univ) := by fun_prop
  exact (continuous_stdPdf.comp_continuousOn (continuousOn_snd.div h1 h)).div h1 h

theorem gaussDensity_le {t : ℝ} (ht : 0 < t) (y : ℝ) : gaussDensity t y ≤ 1 / (2 * √t) := by
  have h := Real.sqrt_pos.2 ht
  rw [gaussDensity, div_le_div_iff₀ h (by positivity)]
  nlinarith [stdPdf_le (y / √t)]

theorem intervalIntegrable_gaussDensity (s v y : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) :
    IntervalIntegrable (fun z => gaussDensity z y) volume s v := by
  have h1 : IntervalIntegrable (fun z : ℝ => z ^ (-(1 / 2) : ℝ)) volume s v :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine h1.mono_fun' ?_ ?_
  · have : Measurable fun z => gaussDensity z y := by
      unfold gaussDensity
      exact (continuous_stdPdf.measurable.comp (by fun_prop)).div (by fun_prop)
    exact this.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun z hz => ?_)
    have hz0 : 0 < z := (le_min hs hv).trans_lt hz.1
    change ‖gaussDensity z y‖ ≤ z ^ (-(1 / 2) : ℝ)
    rw [Real.norm_of_nonneg (gaussDensity_pos hz0 y).le, Real.rpow_neg hz0.le,
      ← Real.sqrt_eq_rpow, ← one_div]
    refine (gaussDensity_le hz0 y).trans ?_
    have := Real.sqrt_pos.2 hz0
    exact one_div_le_one_div_of_le this (by linarith)

theorem hasDerivAt_stdCdf_div {t : ℝ} (_ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun y => stdCdf (y / √t)) (gaussDensity t y) y := by
  refine ((hasDerivAt_stdCdf (y / √t)).comp y ((hasDerivAt_id y).div_const √t)).congr_deriv ?_
  simp only [gaussDensity]
  ring

theorem continuous_gaussDensity {t : ℝ} (ht : 0 < t) : Continuous (gaussDensity t) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_gaussDensity ht x).continuousAt

theorem integral_gaussDensity {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ∫ z in x..y, gaussDensity t z = stdCdf (y / √t) - stdCdf (x / √t) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hasDerivAt_stdCdf_div ht z)
    ((continuous_gaussDensity ht).intervalIntegrable _ _)

/-- The incomplete normal moment. -/
theorem integral_mul_gaussDensity {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ∫ z in x..y, z * gaussDensity t z = t * (gaussDensity t x - gaussDensity t y) := by
  have h : ∀ z ∈ Set.uIcc x y, HasDerivAt (fun z => -(t * gaussDensity t z))
      (z * gaussDensity t z) z := fun z _ => by
    convert ((hasDerivAt_gaussDensity ht z).const_mul t).neg using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_id.mul (continuous_gaussDensity ht)).intervalIntegrable _ _)]
  ring

theorem tendsto_stdCdf_div_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y => stdCdf (y / √t)) atTop (𝓝 1) :=
  tendsto_stdCdf_atTop.comp (tendsto_id.atTop_div_const (Real.sqrt_pos.2 ht))

theorem tendsto_gaussDensity_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (gaussDensity t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => -y ^ 2 / (2 * t)) atTop atBot := by
    have : Tendsto (fun y : ℝ => y ^ 2 / (2 * t)) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    refine (tendsto_neg_atTop_atBot.comp this).congr fun y => ?_
    simp [neg_div]
  have h2 := (Real.tendsto_exp_atBot.comp h1).div_const (√(2 * Real.pi) * √t)
  rw [zero_div] at h2
  exact h2.congr fun y => (gaussDensity_exp ht y).symm

theorem gaussianReal_Ioi {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (gaussianReal 0 t.toNNReal).real (Set.Ioi y) = stdCdf (-(y / √t)) := by
  have ht' : t.toNNReal ≠ 0 := by simpa using ht
  have hnn : ∀ z ∈ Set.Ioi y, 0 ≤ gaussDensity t z := fun z _ => (gaussDensity_pos ht z).le
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 ht', ENNReal.toReal_ofReal
    (integral_nonneg fun z => gaussianPDFReal_nonneg _ _ _)]
  simp_rw [← gaussDensity_eq ht]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun z _ => hasDerivAt_stdCdf_div ht z) hnn
    (tendsto_stdCdf_div_atTop ht), stdCdf_neg]

theorem call_gauss {t : ℝ} (ht : 0 < t) (k : ℝ) :
    call (gaussianReal 0 t.toNNReal) k = √t * stdPdf (k / √t) - k * stdCdf (-(k / √t)) := by
  have h0 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have e : ∀ y, max (y - k) 0 * gaussDensity t y =
      (Set.Ioi k).indicator (fun y => (y - k) * gaussDensity t y) y := fun y => by
    by_cases hy : y ∈ Set.Ioi k
    · rw [Set.indicator_of_mem hy, max_eq_left (sub_nonneg.2 (le_of_lt hy))]
    · rw [Set.indicator_of_notMem hy, max_eq_right (sub_nonpos.2 (not_lt.1 hy)), zero_mul]
  have h1 : call (gaussianReal 0 t.toNNReal) k =
      ∫ y in Set.Ioi k, (y - k) * gaussDensity t y := by
    rw [call, gaussianReal_eq_withDensity ht, integral_withDensity_eq_integral_toReal_smul
      ((continuous_gaussDensity ht).measurable.ennreal_ofReal) (by simp)]
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change (ENNReal.ofReal (gaussDensity t y)).toReal • max (y - k) 0 = _
    rw [ENNReal.toReal_ofReal (gaussDensity_pos ht y).le, smul_eq_mul, mul_comm, e]
  have hd : ∀ y ∈ Set.Ici k, HasDerivAt (fun y => -(t * gaussDensity t y) - k * stdCdf (y / √t))
      ((y - k) * gaussDensity t y) y := fun y _ => by
    convert ((hasDerivAt_gaussDensity ht y).const_mul t).neg.sub
      ((hasDerivAt_stdCdf_div ht y).const_mul k) using 1
    field_simp
  have hl : Tendsto (fun y => -(t * gaussDensity t y) - k * stdCdf (y / √t)) atTop
      (𝓝 (-(t * 0) - k * 1)) :=
    ((tendsto_gaussDensity_atTop ht).const_mul t).neg.sub
      ((tendsto_stdCdf_div_atTop ht).const_mul k)
  rw [h1, integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun y hy => mul_nonneg (sub_nonneg.2 (le_of_lt hy)) (gaussDensity_pos ht y).le) hl,
    stdCdf_neg, gaussDensity]
  have hs : √t * √t = t := Real.mul_self_sqrt ht.le
  have : t * (stdPdf (k / √t) / √t) = √t * stdPdf (k / √t) := by
    field_simp
    rw [Real.sq_sqrt ht.le]
  linarith

theorem hasDerivAt_call_gauss {t : ℝ} (ht : 0 < t) (k : ℝ) :
    HasDerivAt (fun t : ℝ => √t * stdPdf (k / √t) - k * stdCdf (-(k / √t)))
      (gaussDensity t k / 2) t := by
  have h0 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hd := hasDerivAt_div_sqrt ht k
  have h1 := ((Real.hasDerivAt_sqrt ht.ne').fun_mul ((hasDerivAt_stdPdf (k / √t)).comp t hd)).sub
    (((hasDerivAt_stdCdf (-(k / √t))).comp t hd.neg).const_mul k)
  refine h1.congr_deriv ?_
  rw [stdPdf_neg, gaussDensity]
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ t = r ^ 2 :=
    ⟨√t, Real.sqrt_pos.2 ht, (Real.sq_sqrt ht.le).symm⟩
  simp only [Real.sqrt_sq hr.le, Function.comp]
  field_simp
  ring

theorem call_dirac_zero (k : ℝ) : call (gaussianReal 0 (0 : ℝ).toNNReal) k = max (-k) 0 := by
  rw [Real.toNNReal_zero, gaussianReal_zero_var, call, integral_dirac, zero_sub]

theorem tendsto_sqrt_inv_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t => k / √t) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.sqrt_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with t ht using Real.sqrt_pos.2 ht
  exact (tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop hk

theorem tendsto_call_gauss_zero (k : ℝ) :
    Tendsto (fun t => √t * stdPdf (k / √t) - k * stdCdf (-(k / √t))) (𝓝[>] 0)
      (𝓝 (max (-k) 0)) := by
  have hs : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.sqrt_zero] at this
  have h1 : Tendsto (fun t => √t * stdPdf (k / √t)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero (fun t => mul_nonneg (Real.sqrt_nonneg _) (stdPdf_pos _).le)
      (fun t => mul_le_mul_of_nonneg_left (stdPdf_le _) (Real.sqrt_nonneg _)) ?_
    simpa using hs.mul_const (2 / 5)
  have h2 : Tendsto (fun t => k * stdCdf (-(k / √t))) (𝓝[>] 0) (𝓝 (-max (-k) 0)) := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have := (tendsto_stdCdf_atTop.comp (tendsto_sqrt_inv_zero (neg_pos.2 hk))).const_mul k
      rw [max_eq_left (by linarith), neg_neg]
      rw [mul_one] at this
      exact this.congr fun t => by simp [neg_div]
    · simp
    · have := (tendsto_stdCdf_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_sqrt_inv_zero hk))).const_mul k
      rw [max_eq_right (by linarith), neg_zero]
      rw [mul_zero] at this
      exact this
  have := h1.sub h2
  rwa [zero_sub, neg_neg] at this

theorem call_gauss_sub {s v : ℝ} (hs : 0 ≤ s) (hv : s ≤ v) (k : ℝ) :
    call (gaussianReal 0 v.toNNReal) k - call (gaussianReal 0 s.toNNReal) k =
      ∫ z in s..v, gaussDensity z k / 2 := by
  rcases hv.eq_or_lt with rfl | hsv
  · simp
  have hv0 : 0 < v := hs.trans_lt hsv
  have hint := (intervalIntegrable_gaussDensity s v k hs hv0.le).div_const 2
  have hb := ((hasDerivAt_call_gauss hv0 k).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio v))
  have ha : Tendsto (fun t => √t * stdPdf (k / √t) - k * stdCdf (-(k / √t))) (𝓝[>] s)
      (𝓝 (call (gaussianReal 0 s.toNNReal) k)) := by
    rcases hs.eq_or_lt with rfl | hs0
    · rw [call_dirac_zero]
      exact tendsto_call_gauss_zero k
    · rw [call_gauss hs0]
      exact ((hasDerivAt_call_gauss hs0 k).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hsv
    (fun t ht => hasDerivAt_call_gauss (hs.trans_lt ht.1) k) hint ha hb, call_gauss hv0]

end AmericanPutPremiumCalibratedNearExpiry
