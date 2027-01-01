/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.DualAux3

/-!
# The dual certificate and the integral of the exercised mass

`exists_dual` gives a dual certificate, and `integral_massLaw` evaluates `∫_0^S massLaw` as
`S * exerciseValue`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem dual_massLaw_early {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : massLaw t = lineMass t := by
  rw [massLaw, ite_eq_right (not_le.2 ht.1), ite_eq_left ht.2]

theorem dual_massLaw_one : massLaw 1 = stdCdf (-switchA) := by
  rw [dual_massLaw_early ⟨one_pos, le_rfl⟩, lineMass_one]

theorem dual_lateBoundary_eq {t : ℝ} (ht : 0 < t) : lateBoundary t = lowerEdge t / √t := by
  rw [lowerEdge, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 ht).ne']

theorem dual_massLaw_late {t : ℝ} (ht : 1 ≤ t) : massLaw t = 1 - stdCdf (lowerEdge t / √t) := by
  rw [← dual_lateBoundary_eq (zero_lt_one.trans_le ht), ← stdCdf_neg]
  rcases ht.eq_or_lt with rfl | h
  · rw [dual_massLaw_one, lateBoundary_one]
  · rw [massLaw, ite_eq_right (not_le.2 (zero_lt_one.trans h)), ite_eq_right (not_le.2 h)]

theorem dual_massLaw_integrable {s v : ℝ} (hs : 0 ≤ s) (hsv : s ≤ v) (hv : v ≤ lateHorizon) :
    IntervalIntegrable massLaw volume s v := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hsv]
  exact massLaw_continuousOn.mono (Set.Icc_subset_Icc hs hv)

/-! ### Early phase -/

theorem dual_hasDerivAt_edge (t : ℝ) : HasDerivAt (fun t => switchC + switchD * t) switchD t := by
  simpa using ((hasDerivAt_id t).const_mul switchD).const_add switchC

theorem dual_hasDerivAt_frozenMass (t : ℝ) :
    HasDerivAt frozenMass (frozenDensity (switchC + switchD * t) * switchD) t := by
  have h := (hasDerivAt_frozenMass (switchC + switchD * t)).comp t (dual_hasDerivAt_edge t)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ dual_switchD_pos.ne']

theorem dual_hasDerivAt_frozenMoment (t : ℝ) : HasDerivAt frozenMoment
    ((switchC + switchD * t) * frozenDensity (switchC + switchD * t) * switchD) t := by
  have h := (hasDerivAt_frozenMoment (switchC + switchD * t)).comp t (dual_hasDerivAt_edge t)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ dual_switchD_pos.ne']

theorem dual_continuous_frozenMass : Continuous frozenMass :=
  continuous_iff_continuousAt.2 fun t => (dual_hasDerivAt_frozenMass t).continuousAt

theorem dual_frozenMass_one : frozenMass 1 = stdCdf switchB - stdCdf switchA := by
  rw [frozenMass, ite_eq_right (not_le.2 one_pos), lineMass_one, Real.sqrt_one, mul_one, div_one,
    switchC_add_switchD, stdCdf_neg, stdCdf_neg]
  ring

theorem dual_theta_one : dualTheta 1 = switchB * (stdCdf switchB - stdCdf switchA) -
    (stdPdf switchA - stdPdf switchB) := by
  simp only [dualTheta, gaussDensity, upperEdge_one, lowerEdge_one, Real.sqrt_one, div_one, one_mul]

theorem dual_integral_frozenMass :
    ∫ t in (0 : ℝ)..1, frozenMass t = 1 / switchD * dualTheta 1 := by
  have hd := dual_switchD_pos.ne'
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => 1 / switchD *
      ((switchC + switchD * t) * frozenMass t - frozenMoment t)) (frozenMass t) t := by
    intro t _
    refine ((((dual_hasDerivAt_edge t).fun_mul (dual_hasDerivAt_frozenMass t)).fun_sub
      (dual_hasDerivAt_frozenMoment t)).const_mul (1 / switchD)).congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (dual_continuous_frozenMass.intervalIntegrable _ _), dual_theta_one, dual_frozenMass_one,
    frozenMoment_one, mul_one, switchC_add_switchD]
  simp [frozenMass, frozenMoment]

/-! ### The value of the certificate -/

namespace DualSlope

variable {lam lamC Rd : ℝ → ℝ}

theorem integral_early (h : DualSlope lam lamC Rd) :
    IntervalIntegrable (fun t => ∫ y, dualG lamC t y ∂gaussianReal 0 t.toNNReal) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, ∫ y, dualG lamC t y ∂gaussianReal 0 t.toNNReal =
        (∫ t in (0 : ℝ)..1, massLaw t) - lam 1 * dualTheta 1 := by
  have hS := lateHorizon_gt
  have he : Set.EqOn (fun t => massLaw t - frozenMass t)
      (fun t => ∫ y, dualG lamC t y ∂gaussianReal 0 t.toNNReal) (Set.uIoc 0 1) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    simp only
    rw [dual_integral_dualG lamC ⟨ht.1, ht.2.trans hS.le⟩, rate_early ht.2, zero_mul, add_zero,
      dual_massLaw_early ht, frozenMass, ite_eq_right (not_le.2 ht.1), upperEdge_early ht.2]
    ring
  have h1 := dual_massLaw_integrable le_rfl zero_le_one hS.le
  have h2 := dual_continuous_frozenMass.intervalIntegrable (μ := volume) 0 1
  refine ⟨(h1.sub h2).congr he, ?_⟩
  rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => he ht),
    intervalIntegral.integral_sub h1 h2, dual_integral_frozenMass, h.early 1 le_rfl]

theorem integral_late (h : DualSlope lam lamC Rd) :
    IntervalIntegrable (fun t => ∫ y, dualG lamC t y ∂gaussianReal 0 t.toNNReal) volume 1
        lateHorizon ∧
      ∫ t in (1 : ℝ)..lateHorizon, ∫ y, dualG lamC t y ∂gaussianReal 0 t.toNNReal =
        (∫ t in (1 : ℝ)..lateHorizon, massLaw t) -
          (lam lateHorizon * dualTheta lateHorizon - lam 1 * dualTheta 1) := by
  have hS := lateHorizon_gt
  set D : ℝ → ℝ := fun t => stdCdf (upperEdge t / √t) - stdCdf (lowerEdge t / √t) with hD
  have hDc : ContinuousOn D (Set.Icc 1 lateHorizon) := by
    have hs : ContinuousOn (fun t : ℝ => √t) (Set.Icc 1 lateHorizon) :=
      Real.continuous_sqrt.continuousOn
    have hs0 : ∀ t ∈ Set.Icc 1 lateHorizon, √t ≠ 0 := fun t ht =>
      (Real.sqrt_pos.2 (zero_lt_one.trans_le ht.1)).ne'
    exact (dual_continuous_stdCdf.comp_continuousOn ((dual_upperEdge_continuousOn.mono
      (Set.Icc_subset_Icc_left zero_le_one)).div hs hs0)).sub
        (dual_continuous_stdCdf.comp_continuousOn (lowerEdge_continuousOn.div hs hs0))
  set F : ℝ → ℝ := fun t => lamC t * dualTheta t + lam t * (Rd t * D t) with hF
  have hFc : ContinuousOn F (Set.Icc 1 lateHorizon) :=
    (h.continuous_rate.continuousOn.mul dual_continuousOn_theta).add
      (h.continuous.continuousOn.mul (h.edge_continuous.mul hDc))
  have hFi : IntervalIntegrable F volume 1 lateHorizon := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hS.le]
  have he : Set.EqOn (fun t => massLaw t - F t)
      (fun t => ∫ y, dualG lamC t y ∂gaussianReal 0 t.toNNReal) (Set.uIoc 1 lateHorizon) := by
    intro t ht
    rw [Set.uIoc_of_le hS.le] at ht
    simp only
    rw [dual_integral_dualG lamC ⟨zero_lt_one.trans ht.1, ht.2⟩, rate_late ht,
      dual_massLaw_late ht.1.le, stdCdf_neg]
    simp only [hF, hD, dualTheta]
    linear_combination (stdCdf (lowerEdge t / √t) - stdCdf (upperEdge t / √t)) *
      h.ode t ⟨ht.1.le, ht.2⟩
  have h1 := dual_massLaw_integrable zero_le_one hS.le le_rfl
  have hI : ∫ t in (1 : ℝ)..lateHorizon, F t =
      lam lateHorizon * dualTheta lateHorizon - lam 1 * dualTheta 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS.le
      (h.continuous.continuousOn.mul dual_continuousOn_theta)
      (fun t ht => (h.deriv t ht).fun_mul (dual_hasDerivAt_theta ht (h.edge_deriv t ht))) hFi
  refine ⟨(h1.sub hFi).congr he, ?_⟩
  rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => he ht),
    intervalIntegral.integral_sub h1 hFi, hI]

theorem dualV_horizon (lam lamC : ℝ → ℝ) (y : ℝ) :
    dualV lam lamC lateHorizon y = lam lateHorizon * max (upperEdge lateHorizon - y) 0 := by
  rw [dualV, intervalIntegral.integral_same, add_zero]

theorem integral_terminal (lam lamC : ℝ → ℝ) :
    ∫ y in Set.Ioi 0, dualV lam lamC lateHorizon y ∂gaussianReal 0 lateHorizon.toNNReal =
      lam lateHorizon * dualTheta lateHorizon := by
  have h0 : 0 < lateHorizon := zero_lt_one.trans lateHorizon_gt
  have hR : 0 ≤ upperEdge lateHorizon :=
    (Real.sqrt_nonneg _).trans (sqrt_lt_upperEdge ⟨h0.le, le_rfl⟩).le
  have h := dual_integral_gaussian h0 hR fun y => upperEdge lateHorizon - y
  rw [dual_integral_right h0] at h
  simp only [dualV_horizon]
  rw [integral_const_mul, dualTheta, lowerEdge_horizon, ← h, ← integral_indicator measurableSet_Ioi]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Ioo]
  by_cases h1 : 0 < y
  · by_cases h2 : y < upperEdge lateHorizon
    · simp [h1, h2, max_eq_left (sub_nonneg.2 h2.le)]
    · simp [h1, h2, max_eq_right (sub_nonpos.2 (not_lt.1 h2))]
  · simp [h1]

theorem certificate (h : DualSlope lam lamC Rd) :
    DualCertificate (dualV lam lamC) (dualG lamC) (lam lateHorizon) where
  slope_pos := h.slope_pos _
  nonneg := h.dualV_nonneg
  kink_convex t ht := h.dualV_kink ht.2
  lipschitz t ht := h.dualV_lipschitz ht.2
  increment _ _ hs hsv hv y := (h.dualV_increment hs hsv hv y).le
  g_measurable := h.measurable_dualG
  g_nonneg := h.dualG_nonneg
  g_le_one := h.dualG_le_one
  g_mono := h.dualG_mono
  g_nonpos := dualG_nonpos
  g_above t ht y hy := by simp only [dualG, ite_eq_left ht, ite_eq_left hy.le]
  terminal := dualV_horizon lam lamC
  value := by
    have hS := lateHorizon_gt
    rw [integral_terminal, ← intervalIntegral.integral_add_adjacent_intervals h.integral_early.1
      h.integral_late.1, h.integral_early.2, h.integral_late.2,
      ← intervalIntegral.integral_add_adjacent_intervals
        (dual_massLaw_integrable le_rfl zero_le_one hS.le)
        (dual_massLaw_integrable zero_le_one hS.le le_rfl)]
    ring

end DualSlope

/-- There is a dual certificate. -/
theorem exists_dual : ∃ (V g : ℝ → ℝ → ℝ) (Λ : ℝ), DualCertificate V g Λ := by
  obtain ⟨lam, lamC, Rd, h⟩ := exists_dualSlope
  exact ⟨_, _, _, h.certificate⟩

/-! ### The integral of the exercised mass -/

theorem dual_integral_massLaw_early : ∫ t in (0 : ℝ)..1, massLaw t =
    stdCdf (-switchA) - (stdPdf switchA - stdPdf switchB) / (2 * switchD) := by
  have hS := lateHorizon_gt
  have hd := dual_switchD_pos.ne'
  have hN : Continuous frozenMoment :=
    continuous_iff_continuousAt.2 fun t => (dual_hasDerivAt_frozenMoment t).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun t => t * massLaw t - frozenMoment t / (2 * switchD))
    ((continuousOn_id.mul (massLaw_continuousOn.mono (Set.Icc_subset_Icc_right hS.le))).sub
      (hN.div_const _).continuousOn) (fun t ht => ?_)
    (dual_massLaw_integrable le_rfl zero_le_one hS.le)]
  · rw [dual_massLaw_one, frozenMoment_one]
    simp [frozenMoment]
  · refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_massLaw ⟨ht.1, ht.2.trans hS⟩)).fun_sub
      ((dual_hasDerivAt_frozenMoment t).div_const (2 * switchD))).congr_deriv ?_
    rw [frozenDensity_edge ht.1, upperEdge_early ht.2.le]
    have := ht.1.ne'
    field_simp
    ring

theorem dual_lateTime_continuousOn : ContinuousOn lateTime (Set.Icc 0 switchA) := by
  have ha : (0 : ℝ) ≤ switchA := by
    have := switchA_bounds.1
    norm_num at this
    linarith
  have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
    (f := lateRate) (a := 0) (b := switchA) (by
      rw [Set.uIcc_of_le ha]
      exact exercise_law_well_defined.2.1.integrableOn_Icc)
  rw [Set.uIcc_of_le ha] at h
  exact Real.continuous_exp.comp_continuousOn h

theorem dual_integral_massLaw_late : ∫ t in (1 : ℝ)..lateHorizon, massLaw t =
    lateHorizon / 2 - stdCdf (-switchA) - ∫ u in (0 : ℝ)..switchA, lateTime u * stdPdf u := by
  have hS := lateHorizon_gt
  have ha : (0 : ℝ) ≤ switchA := by
    have := switchA_bounds.1
    norm_num at this
    linarith
  have hfc : ContinuousOn (fun u => lateTime u * stdPdf u) (Set.Icc 0 switchA) :=
    dual_lateTime_continuousOn.mul dual_continuous_stdPdf.continuousOn
  have hJ : ContinuousOn (fun x => ∫ u in x..switchA, lateTime u * stdPdf u)
      (Set.Icc 0 switchA) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
      (f := fun u => lateTime u * stdPdf u) (a := 0) (b := switchA) (by
        rw [Set.uIcc_of_le ha]
        exact hfc.integrableOn_Icc)
    rwa [Set.uIcc_of_le ha] at h
  have hu : ContinuousOn lateBoundary (Set.Icc 1 lateHorizon) := by
    refine (lowerEdge_continuousOn.div Real.continuous_sqrt.continuousOn fun t ht =>
      (Real.sqrt_pos.2 (zero_lt_one.trans_le ht.1)).ne').congr fun t ht => ?_
    exact dual_lateBoundary_eq (zero_lt_one.trans_le ht.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS.le
    (f := fun t => t * massLaw t - ∫ u in lateBoundary t..switchA, lateTime u * stdPdf u)
    ((continuousOn_id.mul (massLaw_continuousOn.mono (Set.Icc_subset_Icc_left zero_le_one))).sub
      (hJ.comp hu fun t ht => lateBoundary_mem ht)) (fun t ht => ?_)
    (dual_massLaw_integrable zero_le_one hS.le le_rfl)]
  · simp only [lateBoundary_one, lateBoundary_horizon, massLaw_horizon, dual_massLaw_one,
      intervalIntegral.integral_same]
    ring
  · have h0 : 0 < t := zero_lt_one.trans ht.1
    have ht' : t ∈ Set.Icc 1 lateHorizon := ⟨ht.1.le, ht.2.le⟩
    have hmem : lateBoundary t ∈ Set.Ioo 0 switchA := by
      constructor
      · rw [← lateBoundary_horizon]
        exact lateBoundary_strictAntiOn ht' ⟨hS.le, le_rfl⟩ ht.2
      · rw [← lateBoundary_one]
        exact lateBoundary_strictAntiOn ⟨le_rfl, hS.le⟩ ht' ht.1
    have hL := dual_hasDerivAt_lowerEdge ht
    have hud : HasDerivAt lateBoundary _ t :=
      (dual_hasDerivAt_ratio hL h0).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds h0] with s hs
        exact dual_lateBoundary_eq hs)
    have hJd : HasDerivAt (fun x => ∫ u in x..switchA, lateTime u * stdPdf u)
        (-(lateTime (lateBoundary t) * stdPdf (lateBoundary t))) (lateBoundary t) := by
      refine intervalIntegral.integral_hasDerivAt_left ?_
        ((hfc.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hmem)
        (hfc.continuousAt (Icc_mem_nhds hmem.1 hmem.2))
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hmem.2.le]
      exact hfc.mono (Set.Icc_subset_Icc_left hmem.1.le)
    refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_massLaw ⟨h0, ht.2⟩)).fun_sub
      (hJd.comp t hud)).congr_deriv ?_
    have hT : lateTime (lateBoundary t) = t := (exercise_law_well_defined.2.2.2.2.2.1 t ht').2
    have hs := Real.sqrt_pos.2 h0
    have hQ : stdPdf (lateBoundary t) = √t * gaussDensity t (lowerEdge t) := by
      rw [gaussDensity, ← dual_lateBoundary_eq h0, mul_div_cancel₀ _ hs.ne']
    have hQ0 := gaussDensity_pos h0 (lowerEdge t)
    rw [hT, hQ]
    field_simp
    ring

/-- `∫_0^S m_*(t) dt = S C`. -/
theorem integral_massLaw :
    ∫ t in (0 : ℝ)..lateHorizon, massLaw t = lateHorizon * exerciseValue := by
  have hS := lateHorizon_gt
  have h0 : lateHorizon ≠ 0 := (zero_lt_one.trans hS).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (dual_massLaw_integrable le_rfl zero_le_one hS.le)
    (dual_massLaw_integrable zero_le_one hS.le le_rfl), dual_integral_massLaw_early,
    dual_integral_massLaw_late, exerciseValue]
  field_simp
  ring

end AmericanPutPremiumCalibratedNearExpiry
