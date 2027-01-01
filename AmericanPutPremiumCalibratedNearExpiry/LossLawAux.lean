/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Gauss
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The rescaled lognormal loss: tail, density, moments and weak continuity

`lossVar ε t z = (1 - exp (ε √t z - ε² t / 2)) / ε`, and `lossLaw ε t` is its law under the standard
normal law.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- The loss `(1 - exp (ε √t z - ε² t / 2)) / ε`. -/
noncomputable def lossVar (ε t z : ℝ) : ℝ := (1 - Real.exp (ε * √t * z - ε ^ 2 * t / 2)) / ε

/-- The normal quantile `(log (1 - ε y) / ε + ε t / 2) / √t` at which the loss equals
`y`, when `ε > 0`, `t > 0` and `ε y < 1`. -/
noncomputable def lossInv (ε t y : ℝ) : ℝ := (Real.log (1 - ε * y) / ε + ε * t / 2) / √t

theorem measurable_lossVar (ε t : ℝ) : Measurable (lossVar ε t) := by
  unfold lossVar; fun_prop

theorem lossLaw_eq_map (ε t : ℝ) : lossLaw ε t = (gaussianReal 0 1).map (lossVar ε t) := rfl

theorem isProbabilityMeasure_lossLaw (ε t : ℝ) : IsProbabilityMeasure (lossLaw ε t) := by
  rw [lossLaw_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_lossVar ε t).aemeasurable).2 inferInstance

theorem lossLaw_zero (ε : ℝ) : lossLaw ε 0 = Measure.dirac 0 := by
  have h : lossVar ε 0 = fun _ => 0 := by ext z; simp [lossVar]
  rw [lossLaw_eq_map, h, Measure.map_const]
  simp

theorem mul_lossVar_lt_one {ε : ℝ} (hε : 0 < ε) (t z : ℝ) : ε * lossVar ε t z < 1 := by
  rw [lossVar, mul_div_cancel₀ _ hε.ne']
  linarith [Real.exp_pos (ε * √t * z - ε ^ 2 * t / 2)]

theorem lossVar_lt {ε : ℝ} (hε : 0 < ε) (t z : ℝ) : lossVar ε t z < 1 / ε := by
  rw [lt_div_iff₀ hε, mul_comm]; exact mul_lossVar_lt_one hε t z

theorem lossInv_lossVar {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (z : ℝ) :
    lossInv ε t (lossVar ε t z) = z := by
  have hs := Real.sqrt_pos.2 ht
  rw [lossInv, lossVar, mul_div_cancel₀ _ hε.ne', sub_sub_cancel, Real.log_exp]
  field_simp
  ring

theorem lossVar_lossInv {ε t y : ℝ} (hε : 0 < ε) (ht : 0 < t) (hy : ε * y < 1) :
    lossVar ε t (lossInv ε t y) = y := by
  have hs := Real.sqrt_pos.2 ht
  have h : ε * √t * lossInv ε t y - ε ^ 2 * t / 2 = Real.log (1 - ε * y) := by
    rw [lossInv]; field_simp; ring
  rw [lossVar, h, Real.exp_log (by linarith)]
  field_simp
  ring

theorem lossVar_strictAnti {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) : StrictAnti (lossVar ε t) := by
  intro x y hxy
  have hs := Real.sqrt_pos.2 ht
  have h : ε * √t * x < ε * √t * y := mul_lt_mul_of_pos_left hxy (by positivity)
  unfold lossVar
  gcongr

theorem lt_lossVar_iff {ε t y z : ℝ} (hε : 0 < ε) (ht : 0 < t) (hy : ε * y < 1) :
    y < lossVar ε t z ↔ z < lossInv ε t y := by
  conv_lhs => rw [← lossVar_lossInv hε ht hy]
  exact (lossVar_strictAnti hε ht).lt_iff_gt

theorem lossLaw_Ioi {ε t y : ℝ} (hε : 0 < ε) (ht : 0 < t) (hy : ε * y < 1) :
    (lossLaw ε t).real (Set.Ioi y) =
      stdCdf ((Real.log (1 - ε * y) / ε + ε * t / 2) / √t) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [lossLaw_eq_map, map_measureReal_apply (measurable_lossVar ε t) measurableSet_Ioi]
  have h : lossVar ε t ⁻¹' Set.Ioi y = Set.Iio (lossInv ε t y) := by
    ext z; exact lt_lossVar_iff hε ht hy
  rw [h, stdCdf, cdf_eq_real, measureReal_def, measureReal_def, Iio_ae_eq_Iic.measure_eq]
  rfl

theorem lossLaw_Ici_top {ε t : ℝ} (hε : 0 < ε) : lossLaw ε t (Set.Ici (1 / ε)) = 0 := by
  rw [lossLaw_eq_map, Measure.map_apply (measurable_lossVar ε t) measurableSet_Ici]
  have h : lossVar ε t ⁻¹' Set.Ici (1 / ε) = ∅ := by
    ext z; simpa using lossVar_lt hε t z
  rw [h, measure_empty]

theorem lossRate_nonneg (ε t k : ℝ) : 0 ≤ lossRate ε t k := by
  unfold lossRate
  split_ifs with h
  · exact le_rfl
  · have := (stdPdf_pos ((-Real.log (1 - ε * k) / ε - ε * t / 2) / √t)).le
    have h1 : 0 ≤ 1 - ε * k := by linarith
    positivity

theorem lossRate_eq {ε t k : ℝ} (hk : ε * k < 1) :
    lossRate ε t k = (1 - ε * k) / 2 * (stdPdf (lossInv ε t k) / √t) := by
  rw [lossRate, ite_eq_right (not_le.2 hk), ← stdPdf_neg (lossInv ε t k)]
  congr 3
  rw [lossInv]; ring

theorem hasDerivAt_lossInv {ε t y : ℝ} (hε : 0 < ε) (hy : ε * y < 1) :
    HasDerivAt (lossInv ε t) (-(1 / ((1 - ε * y) * √t))) y := by
  have h0 : 1 - ε * y ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y => 1 - ε * y) (-ε) y := by
    simpa using ((hasDerivAt_id y).const_mul ε).const_sub 1
  have h2 := (((h1.log h0).div_const ε).add_const (ε * t / 2)).div_const √t
  have e : -(1 / ((1 - ε * y) * √t)) = -ε / (1 - ε * y) / ε / √t := by
    by_cases hs : √t = 0
    · simp [hs]
    · field_simp
  rw [e]
  exact h2

theorem lossLaw_eq_withDensity {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    lossLaw ε t = volume.withDensity fun y => ENNReal.ofReal
      (if 1 ≤ ε * y then 0 else 2 * lossRate ε t y / (1 - ε * y) ^ 2) := by
  have hs := Real.sqrt_pos.2 ht
  ext A hA
  have hB : MeasurableSet {y : ℝ | ε * y < 1} := measurableSet_lt (by fun_prop) (by fun_prop)
  have hpre : lossVar ε t ⁻¹' A = lossInv ε t '' (A ∩ {y | ε * y < 1}) := by
    ext z
    constructor
    · exact fun hz => ⟨lossVar ε t z, ⟨hz, mul_lossVar_lt_one hε t z⟩, lossInv_lossVar hε ht z⟩
    · rintro ⟨y, ⟨hy, hy1⟩, rfl⟩
      rw [Set.mem_preimage, lossVar_lossInv hε ht hy1]; exact hy
  have hinj : Set.InjOn (lossInv ε t) (A ∩ {y | ε * y < 1}) := by
    intro x hx y hy h
    rw [← lossVar_lossInv hε ht hx.2, h, lossVar_lossInv hε ht hy.2]
  rw [lossLaw_eq_map, Measure.map_apply (measurable_lossVar ε t) hA, hpre,
    gaussianReal_apply 0 one_ne_zero,
    lintegral_image_eq_lintegral_abs_deriv_mul (hA.inter hB)
      (fun y hy => (hasDerivAt_lossInv hε hy.2).hasDerivWithinAt) hinj,
    withDensity_apply _ hA, Set.inter_comm, ← setLIntegral_indicator hB]
  refine lintegral_congr fun y => ?_
  by_cases hy : ε * y < 1
  · have h1 : 0 < 1 - ε * y := by linarith
    rw [Set.indicator_of_mem (by exact hy), ite_eq_right (not_le.2 hy), gaussianPDF_def,
      ← ENNReal.ofReal_mul (abs_nonneg _), lossRate_eq hy, abs_neg, abs_of_pos (by positivity),
      stdPdf]
    congr 1
    field_simp
  · rw [Set.indicator_of_notMem (by exact hy), ite_eq_left (not_lt.1 hy), ENNReal.ofReal_zero]

/-! ### Moments -/

theorem integrable_loss_exp (a b : ℝ) :
    Integrable (fun z => Real.exp (a * z - b)) (gaussianReal 0 1) := by
  simp_rw [Real.exp_sub]
  exact (integrable_exp_mul_gaussianReal a).div_const _

theorem integral_loss_exp (a b : ℝ) :
    ∫ z, Real.exp (a * z - b) ∂gaussianReal 0 1 = Real.exp (a ^ 2 / 2 - b) := by
  simp_rw [Real.exp_sub]
  rw [integral_div]
  congr 1
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) a
  simpa [mgf] using h

theorem lossVar_sq (ε t z : ℝ) : lossVar ε t z ^ 2 =
    (1 - 2 * Real.exp (ε * √t * z - ε ^ 2 * t / 2) +
      Real.exp (2 * (ε * √t) * z - ε ^ 2 * t)) / ε ^ 2 := by
  have h : Real.exp (2 * (ε * √t) * z - ε ^ 2 * t) =
      Real.exp (ε * √t * z - ε ^ 2 * t / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [lossVar, h, div_pow]; ring

theorem integrable_sq_lossVar (ε t : ℝ) :
    Integrable (fun z => lossVar ε t z ^ 2) (gaussianReal 0 1) := by
  simp_rw [lossVar_sq]
  exact (((integrable_const 1).sub ((integrable_loss_exp _ _).const_mul 2)).add
    (integrable_loss_exp _ _)).div_const _

theorem integrable_lossVar (ε t : ℝ) : Integrable (lossVar ε t) (gaussianReal 0 1) :=
  ((integrable_const 1).sub (integrable_loss_exp _ _)).div_const _

theorem integrable_sq_lossLaw {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    Integrable (fun y : ℝ => y ^ 2) (lossLaw ε t) := by
  have _ := hε
  have _ := ht
  rw [lossLaw_eq_map, integrable_map_measure (by fun_prop) (measurable_lossVar ε t).aemeasurable]
  exact integrable_sq_lossVar ε t

theorem integrable_id_lossLaw (ε t : ℝ) : Integrable (fun y : ℝ => y) (lossLaw ε t) := by
  rw [lossLaw_eq_map, integrable_map_measure (by fun_prop) (measurable_lossVar ε t).aemeasurable]
  exact integrable_lossVar ε t

theorem integral_lossLaw {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    ∫ y, y ∂lossLaw ε t = 0 := by
  have _ := hε
  rw [lossLaw_eq_map, integral_map (measurable_lossVar ε t).aemeasurable (by fun_prop)]
  unfold lossVar
  rw [integral_div, integral_sub (integrable_const 1) (integrable_loss_exp _ _),
    integral_loss_exp, mul_pow, Real.sq_sqrt ht]
  simp

theorem integral_sq_lossLaw {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    ∫ y, y ^ 2 ∂lossLaw ε t = (Real.exp (ε ^ 2 * t) - 1) / ε ^ 2 := by
  have _ := hε
  rw [lossLaw_eq_map, integral_map (measurable_lossVar ε t).aemeasurable (by fun_prop)]
  simp_rw [lossVar_sq]
  have h1 := (integrable_loss_exp (ε * √t) (ε ^ 2 * t / 2)).const_mul 2
  have h3 : Integrable (fun z => 1 - 2 * Real.exp (ε * √t * z - ε ^ 2 * t / 2))
      (gaussianReal 0 1) := (integrable_const 1).sub h1
  rw [integral_div, integral_add h3 (integrable_loss_exp _ _),
    integral_sub (integrable_const 1) h1, integral_const_mul, integral_loss_exp,
    integral_loss_exp, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht]
  have h2 : 2 ^ 2 * (ε ^ 2 * t) / 2 - ε ^ 2 * t = ε ^ 2 * t := by ring
  rw [sub_self, Real.exp_zero, h2]
  simp
  ring

theorem lossLaw_weak {ε : ℝ} (f : BoundedContinuousFunction ℝ ℝ) :
    ContinuousOn (fun t => ∫ y, f y ∂lossLaw ε t) (Set.Ici 0) := by
  have h : ∀ t, ∫ y, f y ∂lossLaw ε t = ∫ z, f (lossVar ε t z) ∂gaussianReal 0 1 := fun t => by
    rw [lossLaw_eq_map, integral_map (measurable_lossVar ε t).aemeasurable
      f.continuous.aestronglyMeasurable]
  simp_rw [h]
  refine Continuous.continuousOn (continuous_of_dominated (bound := fun _ => ‖f‖) (fun t => ?_)
    (fun t => ae_of_all _ fun z => f.norm_coe_le_norm _) (integrable_const _)
    (ae_of_all _ fun z => ?_))
  · exact (f.continuous.measurable.comp (measurable_lossVar ε t)).aestronglyMeasurable
  · unfold lossVar
    fun_prop

end AmericanPutPremiumCalibratedNearExpiry
