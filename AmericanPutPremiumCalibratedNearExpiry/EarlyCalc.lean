/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Gauss
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Calculus of the early phase

Derivatives of the closed forms `lineMass`, `frozenMass`, `frozenMoment`, `earlyM` and `earlyQ`.
Together with the value `0` of `earlyM` and `earlyQ` at the edge `c + d t`, and the limit `0` of
`frozenMass` and `frozenMoment` at time `0`, they justify the integral descriptions of these four
functions.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem switchC_pos : 0 < switchC := by
  have := switchC_bounds.1
  norm_num at this
  linarith

theorem switchD_pos : 0 < switchD := by
  have := switchD_bounds.1
  norm_num at this
  linarith

/-- `φ(d r + c / r) = e^{-2cd} φ(d r - c / r)` with `r = √t`. -/
theorem stdPdf_edge {t : ℝ} (ht : 0 < t) : stdPdf ((switchC + switchD * t) / √t) =
    Real.exp (-2 * switchC * switchD) * stdPdf (switchD * √t - switchC / √t) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ t = r ^ 2 :=
    ⟨√t, Real.sqrt_pos.2 ht, (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hr.le, stdPdf_eq, stdPdf_eq, mul_div_assoc', ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem hasDerivAt_lineMass {t : ℝ} (ht : 0 < t) : HasDerivAt lineMass
    ((switchC + switchD * t) / (2 * t) * gaussDensity t (switchC + switchD * t)) t := by
  have h1 := ((Real.hasDerivAt_sqrt ht.ne').const_mul switchD).sub (hasDerivAt_div_sqrt ht switchC)
  have h2 := ((hasDerivAt_stdCdf (switchD * √t - switchC / √t)).comp t h1).const_mul
    (Real.exp (-2 * switchC * switchD))
  refine h2.congr_deriv ?_
  rw [gaussDensity, stdPdf_edge ht]
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ t = r ^ 2 :=
    ⟨√t, Real.sqrt_pos.2 ht, (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hr.le]
  field_simp
  ring

theorem tendsto_sqrt_zero : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [Real.sqrt_zero] at this

/-- `lineMass` tends to `0` at time `0`. -/
theorem tendsto_lineMass : Tendsto lineMass (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t => switchD * √t - switchC / √t) (𝓝[>] 0) atBot := by
    have h2 := tendsto_neg_atTop_atBot.comp (tendsto_sqrt_inv_zero switchC_pos)
    have h3 := (tendsto_sqrt_zero.const_mul switchD).add_atBot h2
    exact h3.congr fun t => by simp [sub_eq_add_neg]
  have h4 := (tendsto_stdCdf_atBot.comp h1).const_mul (Real.exp (-2 * switchC * switchD))
  rw [mul_zero] at h4
  exact h4

theorem hasDerivAt_edge_ratio {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => (switchC + switchD * t) / √t)
      ((switchD - (switchC + switchD * t) / (2 * t)) / √t) t := by
  have h1 : HasDerivAt (fun t : ℝ => switchC + switchD * t) switchD t := by
    simpa using ((hasDerivAt_id t).const_mul switchD).const_add switchC
  refine (h1.fun_div (Real.hasDerivAt_sqrt ht.ne') (Real.sqrt_pos.2 ht).ne').congr_deriv ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ t = r ^ 2 :=
    ⟨√t, Real.sqrt_pos.2 ht, (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hr.le]
  field_simp

theorem hasDerivAt_frozenMass_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt frozenMass (switchD * gaussDensity t (switchC + switchD * t)) t := by
  have h1 := (hasDerivAt_lineMass ht).sub
    ((hasDerivAt_stdCdf (-((switchC + switchD * t) / √t))).comp t (hasDerivAt_edge_ratio ht).neg)
  refine (h1.congr_of_eventuallyEq (f₁ := frozenMass) ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with s hs
    simp [frozenMass, not_le.2 hs]
  rw [stdPdf_neg, gaussDensity]
  have : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  field_simp
  ring

theorem hasDerivAt_frozenMoment_pos {t : ℝ} (ht : 0 < t) : HasDerivAt frozenMoment
    ((switchC + switchD * t) * (switchD * gaussDensity t (switchC + switchD * t))) t := by
  have h1 := ((hasDerivAt_frozenMass_pos ht).div_const switchD).add
    ((((hasDerivAt_lineMass ht).const_mul switchC).sub ((Real.hasDerivAt_sqrt ht.ne').fun_mul
      ((hasDerivAt_stdPdf ((switchC + switchD * t) / √t)).comp t
        (hasDerivAt_edge_ratio ht)))).const_mul 2)
  refine (h1.congr_of_eventuallyEq (f₁ := frozenMoment) ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with s hs
    simp [frozenMoment, not_le.2 hs]
  have hd := switchD_pos.ne'
  simp only [gaussDensity, Function.comp]
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ t = r ^ 2 :=
    ⟨√t, Real.sqrt_pos.2 ht, (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hr.le]
  generalize stdPdf ((switchC + switchD * r ^ 2) / r) = p
  field_simp
  ring

/-- For small variance the density at `y > 0` is at most `8 t √t / y⁴`. -/
theorem gaussDensity_le_small {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    gaussDensity t y ≤ 8 * (t * √t) / y ^ 4 := by
  have hs := Real.sqrt_pos.2 ht
  have hx : 0 < y ^ 2 / (2 * t) := by positivity
  have h1 : (y ^ 2 / (2 * t)) ^ 2 / 2 ≤ Real.exp (y ^ 2 / (2 * t)) := by
    have := Real.quadratic_le_exp_of_nonneg hx.le
    linarith
  have h2 : Real.exp (-y ^ 2 / (2 * t)) ≤ 8 * t ^ 2 / y ^ 4 := by
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) h1
    field_simp
    ring
  have h3 : (1 : ℝ) ≤ √(2 * Real.pi) := by
    refine Real.one_le_sqrt.2 ?_
    have := Real.pi_gt_three
    linarith
  rw [gaussDensity_exp ht, div_le_iff₀ (by positivity)]
  refine h2.trans ?_
  have h4 : 8 * t ^ 2 / y ^ 4 = 8 * (t * √t) / y ^ 4 * (1 * √t) := by
    rw [one_mul, div_mul_eq_mul_div]
    congr 1
    rw [mul_assoc, mul_assoc, Real.mul_self_sqrt ht.le]
    ring
  rw [h4]
  gcongr

theorem continuous_frozenDensity : Continuous frozenDensity := by
  have hc := switchC_pos
  have hd := switchD_pos
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases lt_trichotomy y switchC with hy | rfl | hy
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds hy] with z hz
    simp [frozenDensity, hz.le]
  · have h0 : frozenDensity switchC = 0 := by simp [frozenDensity]
    rw [ContinuousAt, h0]
    have hb : ∀ᶠ z in 𝓝 switchC, |frozenDensity z| ≤
        8 * (|(z - switchC) / switchD| * √|(z - switchC) / switchD|) / switchC ^ 4 := by
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ≤ switchC
      · simp only [frozenDensity, hz, ite_true, abs_zero]
        positivity
      · have hz' := not_le.1 hz
        have hs : 0 < (z - switchC) / switchD := div_pos (by linarith) hd
        simp only [frozenDensity, hz, ite_false]
        rw [abs_of_pos (gaussDensity_pos hs _), abs_of_pos hs]
        refine (gaussDensity_le_small hs (hc.trans hz')).trans ?_
        gcongr
    refine squeeze_zero_norm' hb ?_
    have : Continuous fun z => 8 * (|(z - switchC) / switchD| * √|(z - switchC) / switchD|) /
        switchC ^ 4 := by fun_prop
    simpa using this.tendsto switchC
  · have hs : 0 < (y - switchC) / switchD := div_pos (by linarith) hd
    have h1 : ContinuousAt (fun y => ((y - switchC) / switchD, y)) y := by fun_prop
    have h2 : ContinuousAt (fun p : ℝ × ℝ => gaussDensity p.1 p.2) ((y - switchC) / switchD, y) :=
      continuousOn_gaussDensity.continuousAt
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩)
    refine (ContinuousAt.comp (f := fun y => ((y - switchC) / switchD, y)) h2 h1).congr ?_
    filter_upwards [lt_mem_nhds hy] with z hz
    simp [frozenDensity, not_le.2 hz]

theorem frozenDensity_nonneg (y : ℝ) : 0 ≤ frozenDensity y := by
  unfold frozenDensity
  split_ifs with h
  · exact le_rfl
  · exact (gaussDensity_pos (div_pos (sub_pos.2 (not_le.1 h)) switchD_pos) y).le

theorem frozenDensity_edge {t : ℝ} (ht : 0 < t) :
    frozenDensity (switchC + switchD * t) = gaussDensity t (switchC + switchD * t) := by
  have hd := switchD_pos
  have h : ¬ switchC + switchD * t ≤ switchC := by
    have := mul_pos hd ht
    linarith
  rw [frozenDensity, ite_eq_right h, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']

theorem tendsto_edge_ratio : Tendsto (fun t => (switchC + switchD * t) / √t) (𝓝[>] 0) atTop := by
  have h3 := (tendsto_sqrt_zero.const_mul switchD).add_atTop (tendsto_sqrt_inv_zero switchC_pos)
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have h0 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  rw [add_div, add_comm]
  congr 1
  rw [mul_div_assoc, Real.div_sqrt]

theorem tendsto_frozenMass : Tendsto frozenMass (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_lineMass.sub
    (tendsto_stdCdf_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_edge_ratio))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  simp [frozenMass, not_le.2 ht]

theorem tendsto_frozenMoment : Tendsto frozenMoment (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t => √t * stdPdf ((switchC + switchD * t) / √t)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero (fun t => mul_nonneg (Real.sqrt_nonneg _) (stdPdf_pos _).le)
      (fun t => mul_le_mul_of_nonneg_left (stdPdf_le _) (Real.sqrt_nonneg _)) ?_
    simpa using tendsto_sqrt_zero.mul_const (2 / 5)
  have h := (tendsto_frozenMass.div_const switchD).add
    (((tendsto_lineMass.const_mul switchC).sub h1).const_mul 2)
  simp only [zero_div, mul_zero, sub_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  simp [frozenMoment, not_le.2 ht]

/-- Let `F` vanish on `(-∞, 0]` and tend to `0` at `0` from the right. If `g` is continuous,
vanishes on `(-∞, c]` and is the derivative of `F ((x - c) / d)` for `x > c`, then it is the
derivative at every `x`. -/
theorem hasDerivAt_glue {F g : ℝ → ℝ} (hg : Continuous g) (hF0 : ∀ t ≤ 0, F t = 0)
    (hF : Tendsto F (𝓝[>] 0) (𝓝 0)) (hg0 : ∀ y ≤ switchC, g y = 0)
    (hd : ∀ t, 0 < t → HasDerivAt F (switchD * g (switchC + switchD * t)) t) (x : ℝ) :
    HasDerivAt (fun x => F ((x - switchC) / switchD)) (g x) x := by
  have hD := switchD_pos
  have hoff : ∀ y, y ≠ switchC →
      HasDerivAt (fun x => F ((x - switchC) / switchD)) (g y) y := fun y hy => by
    rcases lt_or_gt_of_ne hy with hy | hy
    · rw [hg0 y hy.le]
      refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hy] with z hz
      exact hF0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le)
    · have hs : 0 < (y - switchC) / switchD := div_pos (by linarith) hD
      have h1 : HasDerivAt (fun x => (x - switchC) / switchD) (1 / switchD) y :=
        ((hasDerivAt_id y).sub_const switchC).div_const switchD
      refine ((hd _ hs).comp y h1).congr_deriv ?_
      rw [mul_div_cancel₀ _ hD.ne', add_sub_cancel]
      field_simp
  by_cases hx : x = switchC
  · subst hx
    refine hasDerivAt_of_hasDerivAt_of_ne (fun y hy => hoff y hy) ?_ hg.continuousAt
    have h0 : F ((switchC - switchC) / switchD) = 0 := hF0 _ (by simp)
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun y hy => ?_) h0
      exact hF0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith [Set.mem_Iio.1 hy]) hD.le)
    · rw [ContinuousWithinAt, h0]
      refine hF.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Continuous fun x => (x - switchC) / switchD := by fun_prop
        have h2 := (this.tendsto switchC).mono_left (nhdsWithin_le_nhds (s := Set.Ioi switchC))
        rwa [sub_self, zero_div] at h2
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact div_pos (sub_pos.2 hy) hD
  · exact hoff x hx

theorem hasDerivAt_frozenMass (x : ℝ) :
    HasDerivAt (fun x => frozenMass ((x - switchC) / switchD)) (frozenDensity x) x := by
  refine hasDerivAt_glue continuous_frozenDensity (fun t ht => by simp [frozenMass, ht])
    tendsto_frozenMass (fun y hy => by simp [frozenDensity, hy]) (fun t ht => ?_) x
  rw [frozenDensity_edge ht]
  exact hasDerivAt_frozenMass_pos ht

theorem hasDerivAt_frozenMoment (x : ℝ) :
    HasDerivAt (fun x => frozenMoment ((x - switchC) / switchD)) (x * frozenDensity x) x := by
  refine hasDerivAt_glue (g := fun x => x * frozenDensity x)
    (continuous_id.mul continuous_frozenDensity) (fun t ht => by simp [frozenMoment, ht])
    tendsto_frozenMoment (fun y hy => by simp [frozenDensity, hy]) (fun t ht => ?_) x
  rw [frozenDensity_edge ht]
  refine (hasDerivAt_frozenMoment_pos ht).congr_deriv ?_
  ring

theorem hasDerivAt_earlyM {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (earlyM t) (-earlyGap t x) x := by
  refine ((((hasDerivAt_stdCdf_div ht x).const_sub
    (stdCdf ((switchC + switchD * t) / √t))).sub_const (frozenMass t)).add
      (hasDerivAt_frozenMass x)).congr_deriv ?_
  rw [earlyGap]
  ring

theorem hasDerivAt_earlyQ {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (earlyQ t) (-earlyM t x) x := by
  have h0 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have h1 : HasDerivAt (fun x => √t * (stdPdf (x / √t) - stdPdf ((switchC + switchD * t) / √t)))
      (-(x * gaussDensity t x)) x := by
    refine ((((hasDerivAt_stdPdf (x / √t)).comp x ((hasDerivAt_id x).div_const √t)).sub_const
      (stdPdf ((switchC + switchD * t) / √t))).const_mul √t).congr_deriv ?_
    rw [gaussDensity]
    field_simp
  refine (((h1.sub_const (frozenMoment t)).add (hasDerivAt_frozenMoment x)).sub
    ((hasDerivAt_id x).fun_mul (hasDerivAt_earlyM ht x))).congr_deriv ?_
  simp only [earlyGap, id]
  ring

theorem hasDerivAt_earlyM_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => earlyM s x) ((x * gaussDensity t x -
      (switchC + switchD * t) * gaussDensity t (switchC + switchD * t)) / (2 * t)) t := by
  have h0 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  refine (((((hasDerivAt_stdCdf _).comp t (hasDerivAt_edge_ratio ht)).sub
    ((hasDerivAt_stdCdf _).comp t (hasDerivAt_div_sqrt ht x))).sub
      (hasDerivAt_frozenMass_pos ht)).add_const
        (frozenMass ((x - switchC) / switchD))).congr_deriv ?_
  simp only [gaussDensity]
  field_simp
  ring

theorem hasDerivAt_earlyQ_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => earlyQ s x) (-earlyE t x) t := by
  have h1 := (Real.hasDerivAt_sqrt ht.ne').fun_mul
    (((hasDerivAt_stdPdf _).comp t (hasDerivAt_div_sqrt ht x)).sub
      ((hasDerivAt_stdPdf _).comp t (hasDerivAt_edge_ratio ht)))
  refine (((h1.sub (hasDerivAt_frozenMoment_pos ht)).add_const
    (frozenMoment ((x - switchC) / switchD))).sub
      ((hasDerivAt_earlyM_time ht x).const_mul x)).congr_deriv ?_
  simp only [earlyE, gaussDensity, Pi.sub_apply, Function.comp]
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ t = r ^ 2 :=
    ⟨√t, Real.sqrt_pos.2 ht, (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hr.le]
  generalize stdPdf ((switchC + switchD * r ^ 2) / r) = p
  generalize stdPdf (x / r) = p'
  field_simp
  ring

theorem earlyM_edge {t : ℝ} (_ht : 0 < t) : earlyM t (switchC + switchD * t) = 0 := by
  rw [earlyM, add_sub_cancel_left, mul_div_cancel_left₀ _ switchD_pos.ne']
  ring

theorem earlyQ_edge {t : ℝ} (ht : 0 < t) : earlyQ t (switchC + switchD * t) = 0 := by
  rw [earlyQ, earlyM_edge ht, add_sub_cancel_left, mul_div_cancel_left₀ _ switchD_pos.ne']
  ring

end AmericanPutPremiumCalibratedNearExpiry
