/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.LossLawAux
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The call function of the rescaled lognormal loss

For `ε > 0` and `t > 0` the call function of `lossLaw ε t` at the strike `k` has the time derivative
`lossRate ε t k`. For `ε k < 1` it is the Black–Scholes put with strike `1 - ε k` on
`exp (ε √t Z - ε² t / 2)`, divided by `ε`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem call_loss_eq (ε t k : ℝ) :
    call (lossLaw ε t) k = ∫ z, max (lossVar ε t z - k) 0 ∂gaussianReal 0 1 := by
  rw [call, lossLaw_eq_map, integral_map (measurable_lossVar ε t).aemeasurable (by fun_prop)]

/-- For `ε > 0` the call function of the loss is continuous in time on `[0, ∞)`. -/
theorem continuousOn_call_loss {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    ContinuousOn (fun t => call (lossLaw ε t) k) (Set.Ici 0) := by
  let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => max (min y (1 / ε) - k) 0) (by fun_prop) |1 / ε - k| (fun y => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (abs_nonneg _)
      exact (sub_le_sub_right (min_le_right _ _) k).trans (le_abs_self _))
  refine (lossLaw_weak (ε := ε) f).congr fun t _ => ?_
  rw [call_loss_eq]
  change _ = ∫ y, max (min y (1 / ε) - k) 0 ∂lossLaw ε t
  rw [lossLaw_eq_map, integral_map (measurable_lossVar ε t).aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [min_eq_left (lossVar_lt hε t z).le]

theorem call_loss_top {ε k : ℝ} (hε : 0 < ε) (t : ℝ) (hk : 1 ≤ ε * k) :
    call (lossLaw ε t) k = 0 := by
  rw [call_loss_eq]
  have h : ∀ z, max (lossVar ε t z - k) 0 = 0 := fun z => by
    refine max_eq_right ?_
    have h1 := mul_lossVar_lt_one hε t z
    have h2 : lossVar ε t z < k := lt_of_mul_lt_mul_left (h1.trans_le hk) hε.le
    linarith
  simp [h]

/-- The exponential shift of the normal law: `∫_{z ≤ x} exp (a z - a² / 2) dΦ(z) = Φ(x - a)`. -/
theorem setIntegral_loss_exp (a x : ℝ) :
    ∫ z in Set.Iic x, Real.exp (a * z - a ^ 2 / 2) ∂gaussianReal 0 1 = stdCdf (x - a) := by
  have h1 : stdCdf (x - a) = (gaussianReal a 1).real (Set.Iic x) := by
    have h := gaussianReal_map_add_const (μ := 0) (v := 1) a
    rw [zero_add] at h
    rw [← h, map_measureReal_apply (by fun_prop) measurableSet_Iic, stdCdf, cdf_eq_real]
    congr 1
    ext z
    simp [le_sub_iff_add_le]
  rw [h1, measureReal_def, gaussianReal_apply_eq_integral a one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun z => gaussianPDFReal_nonneg _ _ _), ← integral_indicator measurableSet_Iic,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ Set.Iic x
  · simp only [Set.indicator_of_mem hz, gaussianPDFReal, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · simp [Set.indicator_of_notMem hz]

/-- The Black–Scholes put formula for the call function of the loss, when `ε > 0`, `t > 0` and
`ε k < 1`. -/
theorem call_loss_formula {ε t k : ℝ} (hε : 0 < ε) (ht : 0 < t) (hk : ε * k < 1) :
    call (lossLaw ε t) k =
      ((1 - ε * k) * stdCdf (lossInv ε t k) - stdCdf (lossInv ε t k - ε * √t)) / ε := by
  have h1 : ∀ z, max (lossVar ε t z - k) 0 = (Set.Iic (lossInv ε t k)).indicator (fun z =>
      ((1 - ε * k) - Real.exp (ε * √t * z - (ε * √t) ^ 2 / 2)) / ε) z := fun z => by
    have h2 : lossVar ε t z - k =
        ((1 - ε * k) - Real.exp (ε * √t * z - (ε * √t) ^ 2 / 2)) / ε := by
      rw [lossVar, mul_pow, Real.sq_sqrt ht.le]
      field_simp
      ring
    by_cases hz : z ≤ lossInv ε t k
    · rw [Set.indicator_of_mem (by exact hz), ← h2]
      refine max_eq_left (sub_nonneg.2 ?_)
      rw [← lossVar_lossInv hε ht hk]
      exact (lossVar_strictAnti hε ht).antitone hz
    · rw [Set.indicator_of_notMem (by exact hz)]
      refine max_eq_right (sub_nonpos.2 (not_lt.1 fun h => hz ?_))
      exact ((lt_lossVar_iff hε ht hk).1 h).le
  rw [call_loss_eq]
  simp_rw [h1]
  rw [integral_indicator measurableSet_Iic, integral_div, integral_sub
    (integrable_const _).integrableOn (integrable_loss_exp _ _).integrableOn,
    setIntegral_loss_exp, setIntegral_const, smul_eq_mul]
  simp only [stdCdf, cdf_eq_real]
  ring

theorem stdPdf_loss_shift {ε t k : ℝ} (hε : 0 < ε) (ht : 0 < t) (hk : ε * k < 1) :
    stdPdf (lossInv ε t k - ε * √t) = (1 - ε * k) * stdPdf (lossInv ε t k) := by
  have hs := Real.sqrt_pos.2 ht
  have h2 : Real.exp (lossInv ε t k * (ε * √t) - (ε * √t) ^ 2 / 2) = 1 - ε * k := by
    rw [← Real.exp_log (show 0 < 1 - ε * k by linarith)]
    congr 1
    rw [mul_pow, Real.sq_sqrt ht.le, lossInv]
    field_simp
    ring
  rw [stdPdf_eq, stdPdf_eq, ← h2, ← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

theorem hasDerivAt_call_loss {ε t k : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (fun t => call (lossLaw ε t) k) (lossRate ε t k) t := by
  rcases le_or_gt 1 (ε * k) with hk | hk
  · have h : (fun t => call (lossLaw ε t) k) = fun _ => 0 := by
      ext t; exact call_loss_top hε t hk
    rw [h, lossRate, ite_eq_left hk]
    exact hasDerivAt_const _ _
  have hs := Real.sqrt_pos.2 ht
  have hsq := Real.hasDerivAt_sqrt ht.ne'
  obtain ⟨D, hD⟩ : ∃ D, HasDerivAt (fun t => lossInv ε t k) D t := by
    have h1 : HasDerivAt (fun t => Real.log (1 - ε * k) / ε + ε * t / 2) (ε * 1 / 2) t :=
      (((hasDerivAt_id t).const_mul ε).div_const 2).const_add _
    exact ⟨_, h1.div hsq hs.ne'⟩
  have h1 := ((hasDerivAt_stdCdf _).comp t hD).const_mul (1 - ε * k)
  have h2 := (hasDerivAt_stdCdf _).comp t (hD.sub (hsq.const_mul ε))
  have h3 := (h1.sub h2).div_const ε
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.sub_apply]
    rw [stdPdf_loss_shift hε ht hk, lossRate_eq hk]
    field_simp
    ring
  · filter_upwards [lt_mem_nhds ht] with u hu
    exact call_loss_formula hε hu hk

theorem lossRate_le (ε t k : ℝ) : lossRate ε t k ≤ |1 - ε * k| * (1 / (5 * √t)) := by
  rcases le_or_gt 1 (ε * k) with hk | hk
  · rw [lossRate, ite_eq_left hk]; positivity
  · rw [lossRate_eq hk, abs_of_pos (by linarith)]
    have h1 := stdPdf_le (lossInv ε t k)
    have h2 : stdPdf (lossInv ε t k) / √t ≤ 2 / 5 / √t := by gcongr
    have h3 : 0 ≤ 1 - ε * k := by linarith
    calc (1 - ε * k) / 2 * (stdPdf (lossInv ε t k) / √t)
        ≤ (1 - ε * k) / 2 * (2 / 5 / √t) := by gcongr
      _ = _ := by rw [div_div, one_div]; ring

theorem continuousOn_lossRate (ε k : ℝ) :
    ContinuousOn (fun t => lossRate ε t k) (Set.Ioi 0) := by
  rcases le_or_gt 1 (ε * k) with hk | hk
  · simp only [lossRate, ite_eq_left hk]
    exact continuousOn_const
  · simp only [lossRate_eq hk]
    have hc : Continuous stdPdf := continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_stdPdf x).continuousAt
    have h0 : ∀ t ∈ Set.Ioi (0 : ℝ), √t ≠ 0 := fun t ht => (Real.sqrt_pos.2 ht).ne'
    have h1 : ContinuousOn (fun t => lossInv ε t k) (Set.Ioi 0) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) h0
    exact continuousOn_const.mul ((hc.comp_continuousOn h1).div (by fun_prop) h0)

theorem intervalIntegrable_lossRate {ε s v : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) (hv : 0 ≤ v) (k : ℝ) :
    IntervalIntegrable (fun z => lossRate ε z k) volume s v := by
  have _ := hε
  have h1 : IntervalIntegrable (fun z => |1 - ε * k| * (1 / 5 * z ^ (-(1 / 2) : ℝ))) volume s v :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _).const_mul _
  have hsub : Set.uIoc s v ⊆ Set.Ioi 0 := fun z hz => (le_min hs hv).trans_lt hz.1
  refine h1.mono_fun ((continuousOn_lossRate ε k).mono hsub |>.aestronglyMeasurable
    measurableSet_uIoc) ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun z hz => ?_
  have hz0 : 0 < z := hsub hz
  have h2 : 1 / 5 * z ^ (-(1 / 2) : ℝ) = 1 / (5 * √z) := by
    rw [Real.rpow_neg hz0.le, ← Real.sqrt_eq_rpow]; field_simp
  simp only
  rw [h2, Real.norm_of_nonneg (lossRate_nonneg _ _ _), Real.norm_of_nonneg (by positivity)]
  exact lossRate_le ε z k

theorem call_loss_sub {ε s v : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) (hv : s ≤ v) (k : ℝ) :
    call (lossLaw ε v) k - call (lossLaw ε s) k = ∫ z in s..v, lossRate ε z k :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv
    ((continuousOn_call_loss hε k).mono fun _ hz => hs.trans hz.1)
    (fun _ hz => hasDerivAt_call_loss hε (hs.trans_lt hz.1))
    (intervalIntegrable_lossRate hε hs (hs.trans hv) k)).symm

end AmericanPutPremiumCalibratedNearExpiry
