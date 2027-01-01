/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.DualAux
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The dual function and its time derivative

For a `DualSlope`, `dualV t y = lam t (R(t) - y)⁺ + ∫_t^S lam'(z) (L(z) - y)⁺ dz` is convex in `y`
for `t ≤ S`. For `0 < t < S` with `t ≠ 1` and `R(t) ≠ y` its time derivative is `1 - dualG t y`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- The rate used for `lam'` in the integral, equal to `lamC` on `(1, S]` and to `0` elsewhere. -/
noncomputable def dualRate (lamC : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Set.Ioc 1 lateHorizon).indicator lamC t

/-- The integrand `lam'(z) (L(z) - y)⁺`. -/
noncomputable def dualTerm (lamC : ℝ → ℝ) (y z : ℝ) : ℝ :=
  dualRate lamC z * max (lowerEdge z - y) 0

/-- The dual function `lam t (R(t) - y)⁺ + ∫_t^S lam'(z) (L(z) - y)⁺ dz`. -/
noncomputable def dualV (lam lamC : ℝ → ℝ) (t y : ℝ) : ℝ :=
  lam t * max (upperEdge t - y) 0 + ∫ z in t..lateHorizon, dualTerm lamC y z

open scoped Classical in
/-- The function `g`: on `[0, S]` it is `1` for `y ≥ R(t)` and `lam'(t) (y - L(t))⁺` for `y < R(t)`.
It is `0` at all other times. -/
noncomputable def dualG (lamC : ℝ → ℝ) (t y : ℝ) : ℝ :=
  if t ∈ Set.Icc 0 lateHorizon then
    if upperEdge t ≤ y then 1 else dualRate lamC t * max (y - lowerEdge t) 0
  else 0

theorem dual_upperEdge_continuousOn : ContinuousOn upperEdge (Set.Icc 0 lateHorizon) := by
  obtain ⟨K, hK⟩ := upperEdge_lipschitz
  exact hK.continuousOn

theorem dual_continuousOn_max {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) (y : ℝ) :
    ContinuousOn (fun z => max (f z - y) 0) s :=
  (show Continuous fun x : ℝ => max (x - y) 0 by fun_prop).comp_continuousOn hf

namespace DualSlope

variable {lam lamC Rd : ℝ → ℝ}

theorem rate_early {t : ℝ} (ht : t ≤ 1) : dualRate lamC t = 0 :=
  Set.indicator_of_notMem (fun h => absurd h.1 (not_lt.2 ht)) _

theorem rate_late {t : ℝ} (ht : t ∈ Set.Ioc 1 lateHorizon) : dualRate lamC t = lamC t :=
  Set.indicator_of_mem ht _

theorem dualRate_nonneg (h : DualSlope lam lamC Rd) (t : ℝ) : 0 ≤ dualRate lamC t :=
  Set.indicator_nonneg (fun t ht => h.rate_nonneg t ⟨ht.1.le, ht.2⟩) t

theorem measurable_dualRate (h : DualSlope lam lamC Rd) : Measurable (dualRate lamC) :=
  h.continuous_rate.measurable.indicator measurableSet_Ioc

theorem integrable_dualRate (h : DualSlope lam lamC Rd) : Integrable (dualRate lamC) := by
  refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
  exact (h.continuous_rate.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

theorem dualTerm_nonneg (h : DualSlope lam lamC Rd) (y z : ℝ) : 0 ≤ dualTerm lamC y z :=
  mul_nonneg (h.dualRate_nonneg z) (le_max_right _ _)

theorem dualTerm_early {y z : ℝ} (hz : z ≤ 1) : dualTerm lamC y z = 0 := by
  rw [dualTerm, rate_early hz, zero_mul]

theorem dualTerm_off {y z : ℝ} (hz : lateHorizon < z) : dualTerm lamC y z = 0 := by
  rw [dualTerm, dualRate, Set.indicator_of_notMem (fun h => absurd h.2 (not_le.2 hz)), zero_mul]

theorem dualTerm_eq (y : ℝ) : dualTerm lamC y = (Set.Ioc 1 lateHorizon).indicator
    fun z => lamC z * max (lowerEdge z - y) 0 := by
  ext z
  simp only [dualTerm, dualRate, Set.indicator_apply]
  split_ifs <;> simp

theorem dualTerm_continuousOn (h : DualSlope lam lamC Rd) (y : ℝ) :
    ContinuousOn (fun z => lamC z * max (lowerEdge z - y) 0) (Set.Icc 1 lateHorizon) :=
  h.continuous_rate.continuousOn.mul (dual_continuousOn_max lowerEdge_continuousOn y)

theorem integrable_dualTerm (h : DualSlope lam lamC Rd) (y : ℝ) :
    Integrable (dualTerm lamC y) := by
  rw [dualTerm_eq]
  exact (integrable_indicator_iff measurableSet_Ioc).2
    ((h.dualTerm_continuousOn y).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

theorem dualTerm_continuousAt (h : DualSlope lam lamC Rd) (y : ℝ) {t : ℝ} (h1 : t ≠ 1)
    (hS : t < lateHorizon) : ContinuousAt (dualTerm lamC y) t := by
  rcases lt_or_gt_of_ne h1 with h1 | h1
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds h1] with z hz
    exact (dualTerm_early (le_of_lt hz)).symm
  · refine ((h.dualTerm_continuousOn y).continuousAt (Icc_mem_nhds h1 hS)).congr ?_
    filter_upwards [Ioo_mem_nhds h1 hS] with z hz
    rw [dualTerm, rate_late ⟨hz.1, hz.2.le⟩]

theorem hasDerivAt_tail (h : DualSlope lam lamC Rd) (y : ℝ) {t : ℝ} (h1 : t ≠ 1)
    (hS : t < lateHorizon) :
    HasDerivAt (fun t => ∫ z in t..lateHorizon, dualTerm lamC y z) (-dualTerm lamC y t) t :=
  intervalIntegral.integral_hasDerivAt_left (h.integrable_dualTerm y).intervalIntegrable
    (h.integrable_dualTerm y).aestronglyMeasurable.stronglyMeasurableAtFilter
    (h.dualTerm_continuousAt y h1 hS)

theorem continuous_tail (h : DualSlope lam lamC Rd) (y : ℝ) :
    Continuous fun t => ∫ z in t..lateHorizon, dualTerm lamC y z := by
  simp only [intervalIntegral.integral_symm lateHorizon]
  exact (intervalIntegral.continuous_primitive
    (fun _ _ => (h.integrable_dualTerm y).intervalIntegrable) _).neg

theorem tail_nonneg (h : DualSlope lam lamC Rd) (t y : ℝ) :
    0 ≤ ∫ z in t..lateHorizon, dualTerm lamC y z := by
  rcases le_total t lateHorizon with ht | ht
  · exact intervalIntegral.integral_nonneg ht fun z _ => h.dualTerm_nonneg y z
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_zero_ae]
    · simp
    · refine Eventually.of_forall fun z hz => dualTerm_off ?_
      rw [Set.uIoc_of_le ht] at hz
      exact hz.1

theorem slope_pos (h : DualSlope lam lamC Rd) (t : ℝ) : 0 < lam t :=
  (one_div_pos.2 dual_switchD_pos).trans_le (h.ge t)

theorem dualV_nonneg (h : DualSlope lam lamC Rd) (t y : ℝ) : 0 ≤ dualV lam lamC t y :=
  add_nonneg (mul_nonneg (h.slope_pos t).le (le_max_right _ _)) (h.tail_nonneg t y)

theorem integral_dualRate (h : DualSlope lam lamC Rd) {t : ℝ} (ht : t ≤ lateHorizon) :
    ∫ z in t..lateHorizon, dualRate lamC z = lam lateHorizon - lam t := by
  refine integral_eq_of_hasDerivAt_off_countable_of_le _ _ ht (Set.countable_singleton 1)
    h.continuous.continuousOn (fun z hz => ?_) h.integrable_dualRate.intervalIntegrable
  rcases lt_or_gt_of_ne hz.2 with h1 | h1
  · rw [rate_early h1.le]
    refine (hasDerivAt_const z (1 / switchD)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with x hx
    exact h.early x (le_of_lt hx)
  · rw [rate_late ⟨h1, hz.1.2.le⟩]
    exact h.deriv z ⟨h1, hz.1.2⟩

theorem dualV_lipschitz (h : DualSlope lam lamC Rd) {t : ℝ} (ht : t ≤ lateHorizon) (y y' : ℝ) :
    |dualV lam lamC t y - dualV lam lamC t y'| ≤ lam lateHorizon * |y - y'| := by
  have hm : ∀ x : ℝ, |max (x - y) 0 - max (x - y') 0| ≤ |y - y'| := fun x => by
    have := abs_max_sub_max_le_abs (x - y) (x - y') 0
    rwa [show x - y - (x - y') = -(y - y') by ring, abs_neg] at this
  have h1 : |(∫ z in t..lateHorizon, dualTerm lamC y z) -
      ∫ z in t..lateHorizon, dualTerm lamC y' z| ≤ (lam lateHorizon - lam t) * |y - y'| := by
    rw [← intervalIntegral.integral_sub (h.integrable_dualTerm y).intervalIntegrable
      (h.integrable_dualTerm y').intervalIntegrable, ← h.integral_dualRate ht,
      ← intervalIntegral.integral_mul_const, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun z _ => ?_)
      (h.integrable_dualRate.mul_const _).intervalIntegrable
    rw [dualTerm, dualTerm, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (h.dualRate_nonneg z)]
    exact mul_le_mul_of_nonneg_left (hm _) (h.dualRate_nonneg z)
  have h2 : |lam t * max (upperEdge t - y) 0 - lam t * max (upperEdge t - y') 0| ≤
      lam t * |y - y'| := by
    rw [← mul_sub, abs_mul, abs_of_pos (h.slope_pos t)]
    exact mul_le_mul_of_nonneg_left (hm _) (h.slope_pos t).le
  unfold dualV
  calc _ = |(lam t * max (upperEdge t - y) 0 - lam t * max (upperEdge t - y') 0) +
        ((∫ z in t..lateHorizon, dualTerm lamC y z) -
          ∫ z in t..lateHorizon, dualTerm lamC y' z)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

theorem max_convex (x : ℝ) : ConvexOn ℝ Set.univ fun y : ℝ => max (x - y) 0 := by
  refine ConvexOn.sup ⟨convex_univ, fun y _ z _ a b _ _ hab => ?_⟩ (convexOn_const 0 convex_univ)
  simp only [smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this
  exact le_of_eq (by ring)

theorem dualV_kink (h : DualSlope lam lamC Rd) {t : ℝ} (ht : t ≤ lateHorizon) :
    ConvexOn ℝ Set.univ fun y =>
      dualV lam lamC t y - 1 / switchD * max (y - upperEdge t) 0 := by
  have h1 : ConvexOn ℝ Set.univ fun y => ∫ z in t..lateHorizon, dualTerm lamC y z := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        ((h.integrable_dualTerm x).const_mul a).intervalIntegrable
        ((h.integrable_dualTerm y).const_mul b).intervalIntegrable]
    refine intervalIntegral.integral_mono_on ht (h.integrable_dualTerm _).intervalIntegrable
      (((h.integrable_dualTerm x).const_mul a).add
        ((h.integrable_dualTerm y).const_mul b)).intervalIntegrable fun z _ => ?_
    have := (max_convex (lowerEdge z)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at this
    have := mul_le_mul_of_nonneg_left this (h.dualRate_nonneg z)
    simp only [dualTerm]
    linarith
  have h2 : ConvexOn ℝ Set.univ fun y => (lam t - 1 / switchD) * max (upperEdge t - y) 0 :=
    (max_convex (upperEdge t)).smul (sub_nonneg.2 (h.ge t))
  have h3 : ConvexOn ℝ Set.univ fun y : ℝ => 1 / switchD * (upperEdge t - y) := by
    refine ⟨convex_univ, fun y _ z _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this
    exact le_of_eq (by ring)
  refine ((h2.add h3).add h1).congr fun y _ => ?_
  simp only [dualV, Pi.add_apply]
  have : max (upperEdge t - y) 0 - max (y - upperEdge t) 0 = upperEdge t - y := by
    rcases le_total y (upperEdge t) with hy | hy
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  linear_combination (-1 / switchD) * this

/-! ### The function `dualG` -/

theorem rate_mul_le (h : DualSlope lam lamC Rd) {t y : ℝ} (hy : y ≤ upperEdge t) :
    dualRate lamC t * max (y - lowerEdge t) 0 ≤ 1 := by
  by_cases ht : t ∈ Set.Ioc 1 lateHorizon
  · have ht' : t ∈ Set.Icc 1 lateHorizon := ⟨ht.1.le, ht.2⟩
    have h1 := h.ode t ht'
    have h2 := mul_pos (h.slope_pos t) (h.edge_pos t ht')
    have h3 : max (y - lowerEdge t) 0 ≤ upperEdge t - lowerEdge t :=
      max_le (by linarith) (by linarith [dual_lowerEdge_lt ht'])
    have := mul_le_mul_of_nonneg_left h3 (h.rate_nonneg t ht')
    rw [rate_late ht]
    linarith
  · rw [dualRate, Set.indicator_of_notMem ht, zero_mul]
    exact zero_le_one

theorem dualG_nonneg (h : DualSlope lam lamC Rd) (t y : ℝ) : 0 ≤ dualG lamC t y := by
  unfold dualG
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg (h.dualRate_nonneg t) (le_max_right _ _)
  · exact le_rfl

theorem dualG_le_one (h : DualSlope lam lamC Rd) (t y : ℝ) : dualG lamC t y ≤ 1 := by
  unfold dualG
  split_ifs with h1 h2
  · exact le_rfl
  · exact h.rate_mul_le (not_le.1 h2).le
  · exact zero_le_one

theorem dualG_mono (h : DualSlope lam lamC Rd) (t : ℝ) : Monotone (dualG lamC t) := by
  intro y y' hy
  by_cases h1 : t ∈ Set.Icc 0 lateHorizon
  · by_cases h2 : upperEdge t ≤ y'
    · have : dualG lamC t y' = 1 := by simp only [dualG, ite_eq_left h1, ite_eq_left h2]
      rw [this]
      exact h.dualG_le_one t y
    · have h3 : ¬upperEdge t ≤ y := fun h3 => h2 (h3.trans hy)
      simp only [dualG, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
      exact mul_le_mul_of_nonneg_left (max_le_max_right _ (by linarith)) (h.dualRate_nonneg t)
  · simp only [dualG, ite_eq_right h1, le_refl]

theorem dualG_nonpos (t y : ℝ) (hy : y ≤ 0) : dualG lamC t y = 0 := by
  unfold dualG
  split_ifs with h1 h2
  · exact absurd ((Real.sqrt_nonneg t).trans_lt (sqrt_lt_upperEdge h1)) (by linarith)
  · by_cases ht : t ∈ Set.Ioc 1 lateHorizon
    · have := lowerEdge_nonneg ⟨ht.1.le, ht.2⟩
      rw [max_eq_right (by linarith), mul_zero]
    · rw [dualRate, Set.indicator_of_notMem ht, zero_mul]
  · rfl

theorem measurable_dualG (h : DualSlope lam lamC Rd) :
    Measurable (Function.uncurry (dualG lamC)) := by
  classical
  have hR : Measurable ((Set.Icc 0 lateHorizon).piecewise upperEdge fun _ => 0) :=
    dual_upperEdge_continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  have hL : Measurable ((Set.Icc 1 lateHorizon).piecewise lowerEdge fun _ => 0) :=
    lowerEdge_continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  have key : Function.uncurry (dualG lamC) = fun p : ℝ × ℝ =>
      if p.1 ∈ Set.Icc 0 lateHorizon then
        if (Set.Icc 0 lateHorizon).piecewise upperEdge (fun _ => 0) p.1 ≤ p.2 then 1 else
          dualRate lamC p.1 *
            max (p.2 - (Set.Icc 1 lateHorizon).piecewise lowerEdge (fun _ => 0) p.1) 0
      else 0 := by
    ext ⟨t, y⟩
    simp only [Function.uncurry_apply_pair, dualG]
    by_cases h1 : t ∈ Set.Icc 0 lateHorizon
    · rw [ite_eq_left h1, ite_eq_left h1, Set.piecewise_eq_of_mem _ _ _ h1]
      by_cases ht : t ∈ Set.Ioc 1 lateHorizon
      · rw [Set.piecewise_eq_of_mem _ _ _ (Set.Ioc_subset_Icc_self ht)]
      · rw [dualRate, Set.indicator_of_notMem ht, zero_mul, zero_mul]
    · rw [ite_eq_right h1, ite_eq_right h1]
  rw [key]
  refine Measurable.ite (measurable_fst measurableSet_Icc) (Measurable.ite
    (measurableSet_le (hR.comp measurable_fst) measurable_snd) measurable_const ?_)
    measurable_const
  exact (h.measurable_dualRate.comp measurable_fst).mul
    ((measurable_snd.sub (hL.comp measurable_fst)).max measurable_const)

/-! ### The time derivative -/

theorem countable_edge (h : DualSlope lam lamC Rd) (y : ℝ) :
    {t | t ∈ Set.Icc 0 lateHorizon ∧ upperEdge t = y}.Countable := by
  have h1 : {t | t ≤ 1 ∧ upperEdge t = y}.Subsingleton := by
    rintro s ⟨hs, hs'⟩ t ⟨ht, ht'⟩
    rw [upperEdge_early hs] at hs'
    rw [upperEdge_early ht] at ht'
    have := dual_switchD_pos
    nlinarith
  have hm : StrictMonoOn upperEdge (Set.Icc 1 lateHorizon) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (dual_upperEdge_continuousOn.mono (Set.Icc_subset_Icc_left zero_le_one))
      (f' := Rd) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht ⊢
      exact (h.edge_deriv t ht).hasDerivWithinAt
    · rw [interior_Icc] at ht
      exact h.edge_pos t ⟨ht.1.le, ht.2.le⟩
  have h2 : {t | t ∈ Set.Icc 1 lateHorizon ∧ upperEdge t = y}.Subsingleton := by
    rintro s ⟨hs, hs'⟩ t ⟨ht, ht'⟩
    exact hm.injOn hs ht (hs'.trans ht'.symm)
  refine (h1.countable.union h2.countable).mono ?_
  rintro t ⟨ht, hy⟩
  rcases le_total t 1 with h3 | h3
  · exact Or.inl ⟨h3, hy⟩
  · exact Or.inr ⟨⟨h3, ht.2⟩, hy⟩

theorem hasDerivAt_dualV (h : DualSlope lam lamC Rd) (y : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 lateHorizon) (h1 : t ≠ 1) (hy : upperEdge t ≠ y) :
    HasDerivAt (fun t => dualV lam lamC t y) (1 - dualG lamC t y) t := by
  have ht' : t ∈ Set.Icc 0 lateHorizon := ⟨ht.1.le, ht.2.le⟩
  have hE := h.hasDerivAt_tail y h1 ht.2
  have hRc : ContinuousAt upperEdge t :=
    dual_upperEdge_continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2)
  rcases lt_or_gt_of_ne hy with hy | hy
  · have hz : dualTerm lamC y t = 0 := by
      rcases lt_or_gt_of_ne h1 with h1 | h1
      · exact dualTerm_early h1.le
      · have := dual_lowerEdge_lt ⟨h1.le, ht.2.le⟩
        rw [dualTerm, max_eq_right (by linarith), mul_zero]
    have hg : dualG lamC t y = 1 := by simp only [dualG, ite_eq_left ht', ite_eq_left hy.le]
    rw [hz, neg_zero] at hE
    rw [hg, sub_self]
    refine hE.congr_of_eventuallyEq ?_
    filter_upwards [hRc.eventually_lt continuousAt_const hy] with x hx
    rw [dualV, max_eq_right (by linarith), mul_zero, zero_add]
  · have hg : dualG lamC t y = dualRate lamC t * max (y - lowerEdge t) 0 := by
      simp only [dualG, ite_eq_left ht', ite_eq_right (not_le.2 hy)]
    have hev : (fun t => dualV lam lamC t y) =ᶠ[𝓝 t] fun t =>
        lam t * (upperEdge t - y) + ∫ z in t..lateHorizon, dualTerm lamC y z := by
      filter_upwards [continuousAt_const.eventually_lt hRc hy] with x hx
      rw [dualV, max_eq_left (by linarith)]
    rw [hg]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · have hl : HasDerivAt lam 0 t := by
        refine (hasDerivAt_const t (1 / switchD)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds h1] with x hx
        exact h.early x (le_of_lt hx)
      have hR : HasDerivAt upperEdge switchD t := by
        have : HasDerivAt (fun t => switchC + switchD * t) switchD t := by
          simpa using ((hasDerivAt_id t).const_mul switchD).const_add switchC
        refine this.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds h1] with x hx
        exact upperEdge_early (le_of_lt hx)
      refine ((hl.fun_mul (hR.sub_const y)).fun_add hE).congr_deriv ?_
      rw [dualTerm_early h1.le, rate_early h1.le, h.early t h1.le]
      have := dual_switchD_pos.ne'
      field_simp
      ring
    · have hl := h.deriv t ⟨h1, ht.2⟩
      have hR := h.edge_deriv t ⟨h1, ht.2⟩
      refine ((hl.fun_mul (hR.sub_const y)).fun_add hE).congr_deriv ?_
      rw [dualTerm, rate_late ⟨h1, ht.2.le⟩]
      have ho := h.ode t ⟨h1.le, ht.2.le⟩
      have : max (y - lowerEdge t) 0 - max (lowerEdge t - y) 0 = y - lowerEdge t := by
        rcases le_total y (lowerEdge t) with hy | hy
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      linear_combination ho + lamC t * this

theorem dualV_increment (h : DualSlope lam lamC Rd) {s v : ℝ} (hs : 0 ≤ s) (hsv : s ≤ v)
    (hv : v ≤ lateHorizon) (y : ℝ) :
    ∫ z in s..v, (1 - dualG lamC z y) = dualV lam lamC v y - dualV lam lamC s y := by
  have hsub : Set.Icc s v ⊆ Set.Icc 0 lateHorizon := Set.Icc_subset_Icc hs hv
  refine integral_eq_of_hasDerivAt_off_countable_of_le (fun t => dualV lam lamC t y) _ hsv
    ((Set.countable_singleton 1).union (h.countable_edge y)) ?_ (fun t ht => ?_) ?_
  · unfold dualV
    exact (h.continuous.continuousOn.mul (dual_continuousOn_max
      (dual_upperEdge_continuousOn.mono hsub) y)).add (h.continuous_tail y).continuousOn
  · have ht' : t ∈ Set.Ioo 0 lateHorizon := ⟨hs.trans_lt ht.1.1, ht.1.2.trans_le hv⟩
    exact h.hasDerivAt_dualV y ht' (fun e => ht.2 (Or.inl e))
      fun e => ht.2 (Or.inr ⟨⟨ht'.1.le, ht'.2.le⟩, e⟩)
  · have hm : Measurable fun z => 1 - dualG lamC z y :=
      measurable_const.sub (h.measurable_dualG.comp (measurable_id.prodMk measurable_const))
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have h0 := h.dualG_nonneg z y
    have h1 := h.dualG_le_one z y
    simp only [Real.norm_eq_abs, abs_one]
    rw [abs_le]
    constructor <;> linarith

end DualSlope

end AmericanPutPremiumCalibratedNearExpiry
