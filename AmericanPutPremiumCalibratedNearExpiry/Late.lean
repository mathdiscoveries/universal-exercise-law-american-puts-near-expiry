/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.LateAux3
public import AmericanPutPremiumCalibratedNearExpiry.EarlyCalc
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The exercise law

The exercised mass `massLaw` is continuous and nondecreasing on `[0, S]`, from `0` to `1/2`. On
`(0, S)` its derivative is `R p_t(R) / (2 t)`, also at the switch time `1`. The exercise law `F`
is well defined and equals `massLaw` after the time change `t = S s`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Values of the exercised mass -/

theorem exerciseLaw_eq_massLaw (s : ℝ) : exerciseLaw s = massLaw (lateHorizon * s) := rfl

theorem massLaw_zero : massLaw 0 = 0 := by rw [massLaw, ite_eq_left le_rfl]

theorem late_massLaw_early {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : massLaw t = lineMass t := by
  rw [massLaw, ite_eq_right ht.1.not_ge, ite_eq_left ht.2]

/-- `massLaw t = Φ(-u(t))` on `[1, S]`, also at `t = 1`. -/
theorem late_massLaw_late {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    massLaw t = stdCdf (-lateBoundary t) := by
  rcases ht.1.eq_or_lt with rfl | h
  · rw [late_massLaw_early ⟨one_pos, le_rfl⟩, lineMass_one, lateBoundary_one]
  · rw [massLaw, ite_eq_right (one_pos.trans h).not_ge, ite_eq_right h.not_ge]

theorem massLaw_horizon : massLaw lateHorizon = 1 / 2 := by
  rw [late_massLaw_late (Set.right_mem_Icc.2 lateHorizon_gt.le), lateBoundary_horizon, neg_zero,
    stdCdf_zero]

/-! ### The derivative -/

theorem late_hasDerivWithinAt_massLaw_left {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivWithinAt massLaw (upperEdge t / (2 * t) * gaussDensity t (upperEdge t))
      (Set.Iic 1) t := by
  rw [upperEdge_early ht.2]
  refine (hasDerivAt_lineMass ht.1).hasDerivWithinAt.congr_of_eventuallyEq ?_
    (late_massLaw_early ht)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)] with x h1 h2
  exact late_massLaw_early ⟨h2, h1⟩

theorem late_hasDerivWithinAt_massLaw_right {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    HasDerivWithinAt massLaw (upperEdge t / (2 * t) * gaussDensity t (upperEdge t))
      (Set.Icc 1 lateHorizon) t := by
  have ht0 : 0 < t := one_pos.trans_le ht.1
  have hs := Real.sqrt_pos.2 ht0
  have hu := late_lt_one (lateBoundary_mem ht)
  have hm := late_root_mul_rate hu
  have hh := late_rate_pos hu
  have h1 := (hasDerivAt_stdCdf (-lateBoundary t)).comp_hasDerivWithinAt t
    (late_hasDerivWithinAt_boundary ht).neg
  refine (h1.congr (fun _ hx => late_massLaw_late hx) (late_massLaw_late ht)).congr_deriv ?_
  rw [late_upperEdge ht, late_gaussDensity_scaled ht0, stdPdf_neg, late_pdf_eq hu]
  set u := lateBoundary t
  set v := tangencyRoot u
  have hK : 1 + v * (v - u) = v * lateRate u / 2 := by linarith
  rw [hK]
  field_simp

theorem hasDerivAt_massLaw {t : ℝ} (ht : t ∈ Set.Ioo 0 lateHorizon) :
    HasDerivAt massLaw (upperEdge t / (2 * t) * gaussDensity t (upperEdge t)) t := by
  rcases lt_trichotomy t 1 with h | rfl | h
  · exact (late_hasDerivWithinAt_massLaw_left ⟨ht.1, h.le⟩).hasDerivAt (Iic_mem_nhds h)
  · have h1 := (late_hasDerivWithinAt_massLaw_left ⟨one_pos, le_rfl⟩).union
      (late_hasDerivWithinAt_massLaw_right (Set.left_mem_Icc.2 lateHorizon_gt.le))
    refine h1.hasDerivAt ?_
    rw [Set.Iic_union_Icc_eq_Iic lateHorizon_gt.le]
    exact Iic_mem_nhds lateHorizon_gt
  · exact (late_hasDerivWithinAt_massLaw_right ⟨h.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds h ht.2)

theorem massLaw_continuousOn : ContinuousOn massLaw (Set.Icc 0 lateHorizon) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h0
  · have h1 : Tendsto massLaw (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_lineMass.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
        with x h1 h2
      exact (late_massLaw_early ⟨h1, h2.le⟩).symm
    have h2 : ContinuousWithinAt massLaw (Set.Ioi 0) 0 := by
      rwa [ContinuousWithinAt, massLaw_zero]
    exact (continuousWithinAt_Ioi_iff_Ici.1 h2).mono fun _ hx => hx.1
  rcases ht.2.eq_or_lt with rfl | hS
  · have h1 := (late_hasDerivWithinAt_massLaw_right
      (Set.right_mem_Icc.2 lateHorizon_gt.le)).continuousWithinAt
    refine h1.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds lateHorizon_gt)]
      with x h2 h3
    exact ⟨h3.le, h2.2⟩
  · exact (hasDerivAt_massLaw ⟨h0, hS⟩).continuousAt.continuousWithinAt

theorem late_massRate_nonneg {t : ℝ} (ht : t ∈ Set.Ioc 0 lateHorizon) :
    0 ≤ upperEdge t / (2 * t) * gaussDensity t (upperEdge t) := by
  have h1 := late_switchC_pos.trans_le (late_switchC_le_upperEdge ⟨ht.1.le, ht.2⟩)
  have h2 := gaussDensity_pos ht.1 (upperEdge t)
  have h3 := ht.1
  positivity

/-- `x³ e^{-x²/2} ≤ 2` for every real `x`. -/
theorem late_cube_exp_le (x : ℝ) : x ^ 3 * Real.exp (-x ^ 2 / 2) ≤ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x ^ 2 / 2 by positivity)
  have h2 : x ^ 3 ≤ 2 * Real.exp (x ^ 2 / 2) := by
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (x - 2))]
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h2

/-- The rate `R p_t(R) / (2 t)` is at most `1 / c²` on `(0, S]`. -/
theorem late_massRate_le {t : ℝ} (ht : t ∈ Set.Ioc 0 lateHorizon) :
    upperEdge t / (2 * t) * gaussDensity t (upperEdge t) ≤ 1 / switchC ^ 2 := by
  have hc := late_switchC_pos
  have hR := late_switchC_le_upperEdge ⟨ht.1.le, ht.2⟩
  have hR0 := hc.trans_le hR
  have hs := Real.sqrt_pos.2 ht.1
  have hq := Real.sq_sqrt ht.1.le
  have h1 := late_cube_exp_le (upperEdge t / √t)
  have h2 : stdPdf (upperEdge t / √t) ≤ Real.exp (-(upperEdge t / √t) ^ 2 / 2) := by
    rw [stdPdf_eq]
    refine div_le_self (Real.exp_pos _).le (Real.one_le_sqrt.2 ?_)
    linarith [Real.pi_gt_three]
  have h3 : (upperEdge t / √t) ^ 3 * stdPdf (upperEdge t / √t) ≤ 2 :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  have h4 : upperEdge t / (2 * t) * gaussDensity t (upperEdge t) =
      (upperEdge t / √t) ^ 3 * stdPdf (upperEdge t / √t) / (2 * upperEdge t ^ 2) := by
    rw [gaussDensity]
    generalize stdPdf (upperEdge t / √t) = p
    set s := √t
    rw [← hq]
    field_simp
  rw [h4, div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : switchC ^ 2 ≤ upperEdge t ^ 2 := pow_le_pow_left₀ hc.le hR 2
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg switchC)]

theorem massLaw_monotoneOn : MonotoneOn massLaw (Set.Icc 0 lateHorizon) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) massLaw_continuousOn
    (f' := fun t => upperEdge t / (2 * t) * gaussDensity t (upperEdge t))
    (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Icc] at ht
    exact (hasDerivAt_massLaw ht).hasDerivWithinAt
  · rw [interior_Icc] at ht
    exact late_massRate_nonneg ⟨ht.1, ht.2.le⟩

theorem massLaw_sub {s v : ℝ} (hs : 0 ≤ s) (hv : s ≤ v) (hS : v ≤ lateHorizon) :
    massLaw v - massLaw s =
      ∫ z in s..v, upperEdge z / (2 * z) * gaussDensity z (upperEdge z) := by
  have hc : ContinuousOn massLaw (Set.Icc s v) :=
    massLaw_continuousOn.mono (Set.Icc_subset_Icc hs hS)
  have hd : ∀ z ∈ Set.Ioo s v,
      HasDerivAt massLaw (upperEdge z / (2 * z) * gaussDensity z (upperEdge z)) z :=
    fun z hz => hasDerivAt_massLaw ⟨hs.trans_lt hz.1, hz.2.trans_le hS⟩
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv hc hd ?_).symm
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (by rwa [Set.uIcc_of_le hv]) ?_ ?_
  · rwa [min_eq_left hv, max_eq_right hv]
  · rw [min_eq_left hv, max_eq_right hv]
    exact fun z hz => late_massRate_nonneg ⟨hs.trans_lt hz.1, hz.2.le.trans hS⟩

theorem massLaw_lipschitz :
    ∃ Km : NNReal, LipschitzOnWith Km massLaw (Set.Icc 0 lateHorizon) := by
  refine ⟨NNReal.mk (1 / switchC ^ 2) (by positivity), late_lipschitz_of_le _
    fun s hs v hv h => ?_⟩
  rw [massLaw_sub hs.1 h hv.2, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.2 h)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz => ?_
  rw [Set.uIoc_of_le h] at hz
  have hz' : z ∈ Set.Ioc 0 lateHorizon := ⟨hs.1.trans_lt hz.1, hz.2.trans hv.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (late_massRate_nonneg hz')]
  exact late_massRate_le hz'

/-! ### The exercise law -/

/-- **The exercise law is well defined.**

1. For `0 ≤ u ≤ a` the equation `e^{(v² - u²)/2} = 1 + v (v - u)` has exactly one root `v > 1`, and
   `tangencyRoot u` is that root.
2. The rate `h` is continuous on `[0, a]`, so the integral in `t(u)` is a true integral.
3. `t` is strictly decreasing and maps `[0, a]` bijectively onto `[1, S]`, with `S > 1`, and
   `lateBoundary` is its inverse on `[1, S]`.
4. `F` satisfies the three displayed formulas, the last one also at `t = 1`.
5. `F` is continuous and nondecreasing on `[0, 1]`, with `F(0) = 0` and `F(1) = 1/2`. -/
theorem exercise_law_well_defined :
    (∀ u ∈ Set.Icc 0 switchA,
      (∃! v : ℝ, 1 < v ∧ Real.exp ((v ^ 2 - u ^ 2) / 2) = 1 + v * (v - u)) ∧
        1 < tangencyRoot u ∧
        Real.exp ((tangencyRoot u ^ 2 - u ^ 2) / 2) =
          1 + tangencyRoot u * (tangencyRoot u - u)) ∧
      ContinuousOn lateRate (Set.Icc 0 switchA) ∧
      1 < lateHorizon ∧
      StrictAntiOn lateTime (Set.Icc 0 switchA) ∧
      Set.BijOn lateTime (Set.Icc 0 switchA) (Set.Icc 1 lateHorizon) ∧
      (∀ t ∈ Set.Icc 1 lateHorizon,
        lateBoundary t ∈ Set.Icc 0 switchA ∧ lateTime (lateBoundary t) = t) ∧
      exerciseLaw 0 = 0 ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, exerciseLaw (t / lateHorizon) =
        Real.exp (-2 * switchC * switchD) * stdCdf (switchD * √t - switchC / √t)) ∧
      (∀ t ∈ Set.Icc 1 lateHorizon,
        exerciseLaw (t / lateHorizon) = stdCdf (-lateBoundary t)) ∧
      ContinuousOn exerciseLaw (Set.Icc 0 1) ∧
      MonotoneOn exerciseLaw (Set.Icc 0 1) ∧
      exerciseLaw 1 = 1 / 2 := by
  have hS := lateHorizon_gt
  have hS0 : 0 < lateHorizon := one_pos.trans hS
  have hF : ∀ t, exerciseLaw (t / lateHorizon) = massLaw t := fun t => by
    rw [exerciseLaw_eq_massLaw, mul_div_cancel₀ _ hS0.ne']
  have hmaps : Set.MapsTo (fun s => lateHorizon * s) (Set.Icc 0 1) (Set.Icc 0 lateHorizon) :=
    fun s hs => ⟨mul_nonneg hS0.le hs.1, mul_le_of_le_one_right hS0.le hs.2⟩
  refine ⟨fun u hu => ?_, late_rate_continuousOn.mono fun _ hu => late_lt_one hu, hS,
    late_time_strictAntiOn_Icc, late_time_bijOn,
    fun t ht => ⟨lateBoundary_mem ht, late_time_boundary ht⟩, ?_, fun t ht => ?_, fun t ht => ?_,
    ?_, ?_, ?_⟩
  · have hu1 := late_lt_one hu
    refine ⟨⟨tangencyRoot u, ⟨late_root_gt hu1, late_root_exp hu1⟩, fun w hw => ?_⟩,
      late_root_gt hu1, late_root_exp hu1⟩
    exact (late_root_eq hu1 hw.1 (late_gap_eq_zero.2 hw.2)).symm
  · rw [exerciseLaw_eq_massLaw, mul_zero, massLaw_zero]
  · rw [hF, late_massLaw_early ht, lineMass]
  · rw [hF, late_massLaw_late ht]
  · exact massLaw_continuousOn.comp (continuous_const_mul lateHorizon).continuousOn hmaps
  · exact fun s hs v hv h =>
      massLaw_monotoneOn (hmaps hs) (hmaps hv) (mul_le_mul_of_nonneg_left h hS0.le)
  · rw [exerciseLaw_eq_massLaw, mul_one, massLaw_horizon]

end AmericanPutPremiumCalibratedNearExpiry
