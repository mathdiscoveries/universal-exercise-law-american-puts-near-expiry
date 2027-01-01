/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Late
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The slope of the dual function

The slope `lam` is `1 / d` up to time `1` and solves `lam' (R - L) = 1 - lam R'` on `(1, S)`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- A slope `lam`, equal to `1 / d` up to time `1`, with `lamC (R - L) = 1 - lam Rd` on `[1, S]`,
where `lamC` and `Rd` are the derivatives of `lam` and `R` on `(1, S)`. -/
structure DualSlope (lam lamC Rd : ℝ → ℝ) : Prop where
  continuous : Continuous lam
  continuous_rate : Continuous lamC
  early : ∀ t ≤ 1, lam t = 1 / switchD
  ge : ∀ t, 1 / switchD ≤ lam t
  rate_nonneg : ∀ t ∈ Set.Icc 1 lateHorizon, 0 ≤ lamC t
  deriv : ∀ t ∈ Set.Ioo 1 lateHorizon, HasDerivAt lam (lamC t) t
  edge_pos : ∀ t ∈ Set.Icc 1 lateHorizon, 0 < Rd t
  edge_continuous : ContinuousOn Rd (Set.Icc 1 lateHorizon)
  edge_deriv : ∀ t ∈ Set.Ioo 1 lateHorizon, HasDerivAt upperEdge (Rd t) t
  ode : ∀ t ∈ Set.Icc 1 lateHorizon,
    lamC t * (upperEdge t - lowerEdge t) = 1 - lam t * Rd t

theorem dual_lowerEdge_lt {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    lowerEdge t < upperEdge t :=
  (lowerEdge_lt_sqrt ht).trans (sqrt_lt_upperEdge ⟨zero_le_one.trans ht.1, ht.2⟩)

theorem dual_switchD_pos : 0 < switchD := by
  have := switchD_bounds.1
  norm_num at this
  linarith

/-- The linear equation `l' = w (1 - l r)` with `l 1 = l₀` has a global solution with `l r < 1`
on `[1, ∞)`, if `r` and `w` are continuous, `w ≥ 0`, and `r` is positive and nonincreasing with
`l₀ r(1) < 1`. -/
theorem dual_ode {r w : ℝ → ℝ} (hr : Continuous r) (hw : Continuous w) (hr0 : ∀ t, 0 < r t)
    (hw0 : ∀ t, 0 ≤ w t) (hra : Antitone r) {l₀ : ℝ} (hl : l₀ * r 1 < 1) :
    ∃ l : ℝ → ℝ, l 1 = l₀ ∧ (∀ t, HasDerivAt l (w t * (1 - l t * r t)) t) ∧
      ∀ t, 1 ≤ t → l t * r t < 1 := by
  have hk : Continuous fun s => r s * w s := hr.mul hw
  set K : ℝ → ℝ := fun t => ∫ s in (1 : ℝ)..t, r s * w s with hK
  have hKd : ∀ t, HasDerivAt K (r t * w t) t :=
    fun t => hk.integral_hasStrictDerivAt 1 t |>.hasDerivAt
  have hKc : Continuous K := continuous_iff_continuousAt.2 fun t => (hKd t).continuousAt
  have hj : Continuous fun s => Real.exp (K s) * w s := (Real.continuous_exp.comp hKc).mul hw
  set J : ℝ → ℝ := fun t => ∫ s in (1 : ℝ)..t, Real.exp (K s) * w s with hJ
  have hJd : ∀ t, HasDerivAt J (Real.exp (K t) * w t) t :=
    fun t => hj.integral_hasStrictDerivAt 1 t |>.hasDerivAt
  have hK1 : K 1 = 0 := by simp [hK]
  have hJ1 : J 1 = 0 := by simp [hJ]
  have hld : ∀ t, HasDerivAt (fun t => Real.exp (-K t) * (l₀ + J t))
      (w t * (1 - Real.exp (-K t) * (l₀ + J t) * r t)) t := by
    intro t
    refine ((hKd t).fun_neg.exp.fun_mul ((hJd t).const_add l₀)).congr_deriv ?_
    have : Real.exp (-K t) * Real.exp (K t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination w t * this
  refine ⟨fun t => Real.exp (-K t) * (l₀ + J t), by simp [hK1, hJ1], hld, fun T hT => ?_⟩
  set l : ℝ → ℝ := fun t => Real.exp (-K t) * (l₀ + J t) with hldef
  have hud : ∀ t, HasDerivAt (fun t => (1 / r T - l t) * Real.exp (K t))
      (Real.exp (K t) * w t * (r t / r T - 1)) t := by
    intro t
    refine (((hld t).const_sub (1 / r T)).fun_mul (hKd t).exp).congr_deriv ?_
    simp only [hldef]
    ring
  have hmono : MonotoneOn (fun t => (1 / r T - l t) * Real.exp (K t)) (Set.Icc 1 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hud t).continuousAt.continuousWithinAt)
      (fun t _ => (hud t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have : 1 ≤ r t / r T := (one_le_div (hr0 T)).2 (hra ht.2.le)
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hw0 t)) (by linarith)
  have h := hmono (Set.left_mem_Icc.2 hT) (Set.right_mem_Icc.2 hT) hT
  have h1 : 0 < 1 / r T - l 1 := by
    have : l 1 = l₀ := by simp [hldef, hK1, hJ1]
    rw [this, sub_pos, lt_div_iff₀ (hr0 T)]
    by_cases h0 : 0 ≤ l₀
    · exact (mul_le_mul_of_nonneg_left (hra hT) h0).trans_lt hl
    · nlinarith [hr0 T]
  have h2 : 0 < (1 / r T - l T) * Real.exp (K T) := by
    refine lt_of_lt_of_le ?_ h
    exact mul_pos h1 (Real.exp_pos _)
  have h3 := pos_of_mul_pos_left h2 (Real.exp_pos _).le
  rw [sub_pos, lt_div_iff₀ (hr0 T)] at h3
  exact h3

theorem exists_dualSlope : ∃ lam lamC Rd : ℝ → ℝ, DualSlope lam lamC Rd := by
  obtain ⟨Rd, hc, ha, hp, h1, hd⟩ := exists_edgeSlope
  have hS := lateHorizon_gt
  set pr : ℝ → ℝ := fun t => max 1 (min t lateHorizon) with hpr
  have hprc : Continuous pr := by fun_prop
  have hprm : ∀ t, pr t ∈ Set.Icc 1 lateHorizon := fun t =>
    ⟨le_max_left _ _, max_le hS.le (min_le_right _ _)⟩
  have hpre : ∀ t ∈ Set.Icc 1 lateHorizon, pr t = t := fun t ht => by
    simp [hpr, min_eq_left ht.2, max_eq_right ht.1]
  have hprmono : Monotone pr := fun x y h => max_le_max_left _ (min_le_min_right _ h)
  have hR : ContinuousOn upperEdge (Set.Icc 1 lateHorizon) :=
    fun t ht => (hd t ht).continuousWithinAt
  have hr : Continuous fun t => Rd (pr t) := hc.comp_continuous hprc hprm
  have hgap : ∀ t, 0 < upperEdge (pr t) - lowerEdge (pr t) := fun t =>
    sub_pos.2 (dual_lowerEdge_lt (hprm t))
  have hw : Continuous fun t => 1 / (upperEdge (pr t) - lowerEdge (pr t)) :=
    continuous_const.div ((hR.sub lowerEdge_continuousOn).comp_continuous hprc hprm)
      fun t => (hgap t).ne'
  have hd0 := dual_switchD_pos
  have hone : (1 : ℝ) ∈ Set.Icc 1 lateHorizon := ⟨le_rfl, hS.le⟩
  obtain ⟨l, l1, ld, lr⟩ := dual_ode hr hw (fun t => hp _ (hprm t))
    (fun t => (one_div_pos.2 (hgap t)).le) (fun x y h => ha (hprm x) (hprm y) (hprmono h))
    (l₀ := 1 / switchD) (by
      rw [hpre 1 hone, one_div, inv_mul_lt_iff₀ hd0, mul_one]; exact h1)
  have hlc : Continuous l := continuous_iff_continuousAt.2 fun t => (ld t).continuousAt
  have hrate : ∀ t, 1 ≤ t →
      0 ≤ 1 / (upperEdge (pr t) - lowerEdge (pr t)) * (1 - l t * Rd (pr t)) := fun t ht =>
    mul_nonneg (one_div_pos.2 (hgap t)).le (by have := lr t ht; linarith)
  have hmono : MonotoneOn l (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hlc.continuousOn
      (fun t _ => (ld t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    exact hrate t ht.le
  refine ⟨fun t => l (max t 1),
    fun t => 1 / (upperEdge (pr t) - lowerEdge (pr t)) * (1 - l t * Rd (pr t)), Rd, ?_⟩
  refine ⟨by fun_prop, hw.mul (continuous_const.sub (hlc.mul hr)), fun t ht => ?_, fun t => ?_,
    fun t ht => hrate t ht.1, fun t ht => ?_, hp, hc, fun t ht => ?_, fun t ht => ?_⟩
  · simp [max_eq_right ht, l1]
  · rw [← l1]
    exact hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (le_max_right _ _)) (le_max_right _ _)
  · refine (ld t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with x hx
    rw [max_eq_left (le_of_lt hx)]
  · exact (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · have hg := hgap t
    simp only [hpre t ht, max_eq_left ht.1] at hg ⊢
    field_simp

end AmericanPutPremiumCalibratedNearExpiry
