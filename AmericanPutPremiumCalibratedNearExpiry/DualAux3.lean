/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.DualAux2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Normal integrals of the dual function

`dualTheta t` is the closed form of `∫_{L(t)}^{R(t)} (R(t) - y) p_t(y) dy`. Its time derivative
on `(1, S)` and the means of `dualG` under the centred normal laws are computed.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem dual_continuous_stdCdf : Continuous stdCdf :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_stdCdf x).continuousAt

theorem dual_continuous_stdPdf : Continuous stdPdf :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_stdPdf x).continuousAt

theorem dual_continuous_gaussDensity {t : ℝ} (ht : 0 < t) : Continuous (gaussDensity t) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_gaussDensity ht x).continuousAt

/-- The integral of `f` over `(l, r)` against the centred normal law with variance `t`. -/
theorem dual_integral_gaussian {t : ℝ} (ht : 0 < t) {l r : ℝ} (hlr : l ≤ r) (f : ℝ → ℝ) :
    ∫ y, (Set.Ioo l r).indicator f y ∂gaussianReal 0 t.toNNReal =
      ∫ y in l..r, gaussDensity t y * f y := by
  rw [integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.2 ht).ne',
    intervalIntegral.integral_of_le hlr, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, ← gaussDensity_eq ht, Set.indicator_apply]
  split_ifs <;> simp

theorem dual_integral_left {t : ℝ} (ht : 0 < t) (l r : ℝ) :
    ∫ y in l..r, gaussDensity t y * (y - l) = t * (gaussDensity t l - gaussDensity t r) -
      l * (stdCdf (r / √t) - stdCdf (l / √t)) := by
  have hc := dual_continuous_gaussDensity ht
  rw [← integral_mul_gaussDensity ht, ← integral_gaussDensity ht,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · exact intervalIntegral.integral_congr fun y _ => by ring
  · exact (continuous_id.mul hc).intervalIntegrable _ _
  · exact (continuous_const.mul hc).intervalIntegrable _ _

theorem dual_integral_right {t : ℝ} (ht : 0 < t) (l r : ℝ) :
    ∫ y in l..r, gaussDensity t y * (r - y) = r * (stdCdf (r / √t) - stdCdf (l / √t)) -
      t * (gaussDensity t l - gaussDensity t r) := by
  have hc := dual_continuous_gaussDensity ht
  rw [← integral_mul_gaussDensity ht, ← integral_gaussDensity ht,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · exact intervalIntegral.integral_congr fun y _ => by ring
  · exact (continuous_const.mul hc).intervalIntegrable _ _
  · exact (continuous_id.mul hc).intervalIntegrable _ _

theorem dual_gaussian_Ici {t : ℝ} (ht : 0 < t) (r : ℝ) :
    (gaussianReal 0 t.toNNReal).real (Set.Ici r) = stdCdf (-(r / √t)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.2 ht).ne'
  rw [← gaussianReal_Ioi ht, measureReal_def, measureReal_def, Ioi_ae_eq_Ici.measure_eq]

theorem dual_integral_step {t : ℝ} (ht : 0 < t) {l r : ℝ} (hlr : l ≤ r) (k : ℝ) :
    ∫ y, ((Set.Ici r).indicator (fun _ => (1 : ℝ)) y +
        k * (Set.Ioo l r).indicator (fun y => y - l) y) ∂gaussianReal 0 t.toNNReal =
      stdCdf (-(r / √t)) + k * (t * (gaussDensity t l - gaussDensity t r) -
        l * (stdCdf (r / √t) - stdCdf (l / √t))) := by
  rw [integral_add, integral_const_mul, dual_integral_gaussian ht hlr, dual_integral_left ht,
    integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
    dual_gaussian_Ici ht]
  · exact (integrable_const _).indicator measurableSet_Ici
  · refine Integrable.const_mul ?_ k
    refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
    exact ((continuous_id.sub continuous_const).continuousOn.integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self

/-- The mean of `dualG` under the centred normal law with variance `t`. -/
theorem dual_integral_dualG (lamC : ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Ioc 0 lateHorizon) :
    ∫ y, dualG lamC t y ∂gaussianReal 0 t.toNNReal =
      stdCdf (-(upperEdge t / √t)) + dualRate lamC t *
        (t * (gaussDensity t (lowerEdge t) - gaussDensity t (upperEdge t)) -
          lowerEdge t * (stdCdf (upperEdge t / √t) - stdCdf (lowerEdge t / √t))) := by
  have ht' : t ∈ Set.Icc 0 lateHorizon := ⟨ht.1.le, ht.2⟩
  by_cases h1 : t ≤ 1
  · have h := dual_integral_step ht.1 (le_refl (upperEdge t)) 0
    rw [DualSlope.rate_early h1, zero_mul]
    rw [zero_mul] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [dualG, ite_eq_left ht', DualSlope.rate_early h1, Set.indicator_apply, Set.mem_Ici]
    split_ifs <;> simp
  · have hlr := dual_lowerEdge_lt ⟨(not_le.1 h1).le, ht.2⟩
    rw [← dual_integral_step ht.1 hlr.le]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [dualG, ite_eq_left ht', Set.indicator_apply, Set.mem_Ici, Set.mem_Ioo]
    by_cases h2 : upperEdge t ≤ y
    · simp [h2, not_lt.2 h2]
    · by_cases h3 : lowerEdge t < y
      · simp [h2, h3, not_le.1 h2, max_eq_left (sub_nonneg.2 h3.le)]
      · simp [h2, h3, max_eq_right (sub_nonpos.2 (not_lt.1 h3))]

/-! ### Time derivatives -/

theorem dual_hasDerivAt_ratio {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (ht : 0 < t) :
    HasDerivAt (fun s => f s / √s) ((f' - f t / (2 * t)) / √t) t := by
  have hs := Real.sqrt_pos.2 ht
  refine (hf.fun_div (Real.hasDerivAt_sqrt ht.ne') hs.ne').congr_deriv ?_
  have h2 : √t ^ 2 = t := Real.sq_sqrt ht.le
  generalize √t = x at *
  subst h2
  field_simp

theorem dual_hasDerivAt_cdf {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (ht : 0 < t) :
    HasDerivAt (fun s => stdCdf (f s / √s)) (gaussDensity t (f t) * (f' - f t / (2 * t))) t := by
  refine ((hasDerivAt_stdCdf _).comp t (dual_hasDerivAt_ratio hf ht)).congr_deriv ?_
  rw [gaussDensity]
  ring

theorem dual_hasDerivAt_density {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (ht : 0 < t) :
    HasDerivAt (fun s => gaussDensity s (f s))
      (gaussDensity t (f t) * (f t ^ 2 / (2 * t ^ 2) - 1 / (2 * t) - f t * f' / t)) t := by
  have hs := Real.sqrt_pos.2 ht
  refine (((hasDerivAt_stdPdf _).comp t (dual_hasDerivAt_ratio hf ht)).fun_div
    (Real.hasDerivAt_sqrt ht.ne') hs.ne').congr_deriv ?_
  rw [gaussDensity]
  simp only [Function.comp_apply]
  generalize stdPdf (f t / √t) = p
  have h2 : √t ^ 2 = t := Real.sq_sqrt ht.le
  generalize √t = x at *
  generalize f t = y at *
  subst h2
  field_simp
  ring

/-- The closed form of `∫_{L(t)}^{R(t)} (R(t) - y) p_t(y) dy`. -/
noncomputable def dualTheta (t : ℝ) : ℝ :=
  upperEdge t * (stdCdf (upperEdge t / √t) - stdCdf (lowerEdge t / √t)) -
    t * (gaussDensity t (lowerEdge t) - gaussDensity t (upperEdge t))

theorem dual_hasDerivAt_lowerEdge {t : ℝ} (ht : t ∈ Set.Ioo 1 lateHorizon) :
    HasDerivAt lowerEdge ((lowerEdge t / t * gaussDensity t (lowerEdge t) -
      upperEdge t / t * gaussDensity t (upperEdge t)) / (2 * gaussDensity t (lowerEdge t))) t :=
  (hasDerivWithinAt_lowerEdge ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem dual_hasDerivAt_theta {t R' : ℝ} (ht : t ∈ Set.Ioo 1 lateHorizon)
    (hR : HasDerivAt upperEdge R' t) :
    HasDerivAt dualTheta (R' * (stdCdf (upperEdge t / √t) - stdCdf (lowerEdge t / √t))) t := by
  have h0 : 0 < t := zero_lt_one.trans ht.1
  have hL := dual_hasDerivAt_lowerEdge ht
  have hT := tangent_lowerEdge ⟨ht.1.le, ht.2.le⟩
  have hQ := gaussDensity_pos h0 (lowerEdge t)
  refine ((hR.fun_mul ((dual_hasDerivAt_cdf hR h0).fun_sub (dual_hasDerivAt_cdf hL h0))).fun_sub
    ((hasDerivAt_id' t).fun_mul ((dual_hasDerivAt_density hL h0).fun_sub
      (dual_hasDerivAt_density hR h0)))).congr_deriv ?_
  generalize stdCdf (upperEdge t / √t) - stdCdf (lowerEdge t / √t) = D
  generalize gaussDensity t (lowerEdge t) = Q at *
  generalize gaussDensity t (upperEdge t) = P at *
  generalize upperEdge t = R at *
  generalize lowerEdge t = L at *
  field_simp at hT ⊢
  linear_combination (-1 : ℝ) * hT

theorem dual_continuousOn_theta : ContinuousOn dualTheta (Set.Icc 1 lateHorizon) := by
  have hs : ContinuousOn (fun t : ℝ => √t) (Set.Icc 1 lateHorizon) :=
    Real.continuous_sqrt.continuousOn
  have hs0 : ∀ t ∈ Set.Icc 1 lateHorizon, √t ≠ 0 := fun t ht =>
    (Real.sqrt_pos.2 (zero_lt_one.trans_le ht.1)).ne'
  have hR : ContinuousOn upperEdge (Set.Icc 1 lateHorizon) :=
    dual_upperEdge_continuousOn.mono (Set.Icc_subset_Icc_left zero_le_one)
  have hL := lowerEdge_continuousOn
  have h1 := hR.div hs hs0
  have h2 := hL.div hs hs0
  exact (hR.mul ((dual_continuous_stdCdf.comp_continuousOn h1).sub
    (dual_continuous_stdCdf.comp_continuousOn h2))).sub (continuousOn_id.mul
      (((dual_continuous_stdPdf.comp_continuousOn h2).div hs hs0).sub
        ((dual_continuous_stdPdf.comp_continuousOn h1).div hs hs0)))

end AmericanPutPremiumCalibratedNearExpiry
