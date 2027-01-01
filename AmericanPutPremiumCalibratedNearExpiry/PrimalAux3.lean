/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.PrimalAux2
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The marked density and its call function

1. The marked density `α_t`, with `0 ≤ α_t ≤ p_t`, and its mass.
2. The potential `U_t(k)`, the difference of the call functions of `α_t` and `β_t`. It is
   `redistributed` on the early phase.
3. For `k ≥ 0` both `U_t(k)` and the difference of the call function of `N(0, t)` at `k` and
   `U_t(k)` are nondecreasing in `t` on `[0, S]`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### The marked density -/

open scoped Classical in
/-- The density `α_t`. It is `0` for `t ≤ 0` or `y ≤ 0`. For `0 < t ≤ 1` it is `p_t` on
`(A t, B t)` and `β_t` elsewhere. For `t > 1` it is `p_t` on `(L(t), ∞)`. -/
noncomputable def primalAlpha (A B q : ℝ → ℝ) (t y : ℝ) : ℝ :=
  if t ≤ 0 ∨ y ≤ 0 then 0
  else if t ≤ 1 then
    if y ∈ Set.Ioo (A t) (B t) then gaussDensity t y else primalBeta q t y
  else if lowerEdge t < y then gaussDensity t y else 0

section

variable {A B q : ℝ → ℝ}

theorem primal_alpha_time_nonpos {t : ℝ} (ht : t ≤ 0) (y : ℝ) : primalAlpha A B q t y = 0 := by
  rw [primalAlpha, ite_eq_left (Or.inl ht)]

theorem primal_alpha_nonpos (t : ℝ) {y : ℝ} (hy : y ≤ 0) : primalAlpha A B q t y = 0 := by
  rw [primalAlpha, ite_eq_left (Or.inr hy)]

theorem primal_early_edge_le {t : ℝ} (ht : t ≤ 1) : switchC + switchD * t ≤ switchB := by
  have hd := switchD_bounds.1
  rw [← switchC_add_switchD]
  nlinarith

/-- On the early phase `α_t - β_t` is `p_t - q` on `(A t, B t)` and `0` elsewhere. -/
theorem primal_alpha_early (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (y : ℝ) :
    primalAlpha A B q t y = primalBeta q t y +
      (Set.Ioo (A t) (B t)).indicator (earlyGap t) y := by
  by_cases hy : y ∈ Set.Ioo (A t) (B t)
  · have hy0 : 0 < y := (hAB.nonneg t ht).trans_lt hy.1
    have hyR : y < switchC + switchD * t := hy.2.trans_le (hAB.le_edge t ht)
    have hyR' : y < upperEdge t := by rwa [upperEdge_early ht.2]
    rw [primalAlpha, ite_eq_right (by push Not; exact ⟨ht.1, hy0⟩), ite_eq_left ht.2,
      ite_eq_left hy, primal_beta_lt ht.1 hy0 hyR', Set.indicator_of_mem hy, earlyGap,
      hq.early y (hyR.le.trans (primal_early_edge_le ht.2))]
    ring
  · rw [Set.indicator_of_notMem hy, add_zero]
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [primal_alpha_nonpos t hy0, primal_beta_nonpos t hy0]
    · rw [primalAlpha, ite_eq_right (by push Not; exact ⟨ht.1, hy0⟩), ite_eq_left ht.2,
        ite_eq_right hy]

/-- On the late phase, `t = 1` included, `α_t` is `p_t` on `(L(t), ∞)`. -/
theorem primal_alpha_late (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Icc 1 lateHorizon) (y : ℝ) :
    primalAlpha A B q t y = if lowerEdge t < y then gaussDensity t y else 0 := by
  have ht0 : 0 < t := one_pos.trans_le ht.1
  rcases le_or_gt y 0 with hy | hy
  · rw [primal_alpha_nonpos t hy, ite_eq_right (not_lt.2 (hy.trans (lowerEdge_nonneg ht)))]
  rw [primalAlpha, ite_eq_right (by push Not; exact ⟨ht0, hy⟩)]
  rcases ht.1.eq_or_lt with h1 | h1
  · subst h1
    rw [ite_eq_left le_rfl, hAB.left_one, hAB.right_one, lowerEdge_one]
    by_cases ha : switchA < y
    · rw [ite_eq_left ha]
      split_ifs with hm
      · rfl
      · have hb : switchB ≤ y := not_lt.1 fun h => hm ⟨ha, h⟩
        rw [primal_beta_ge one_pos hy (by rwa [upperEdge_one])]
    · have hc := switchC_bounds.1
      have ha' := switchA_bounds.2
      have hb := switchB_bounds.1
      have hya := not_lt.1 ha
      norm_num at hc ha' hb
      rw [ite_eq_right ha, ite_eq_right fun hm => ha hm.1, primal_beta_lt one_pos hy (by
        rw [upperEdge_one]; linarith), hq.early y (by linarith), frozenDensity,
        ite_eq_left (by linarith)]
  · rw [ite_eq_right (not_le.2 h1)]

theorem primal_alpha_nonneg (hq : PrimalFrozen q) (t y : ℝ) :
    0 ≤ primalAlpha A B q t y := by
  rcases le_or_gt t 0 with ht | ht
  · rw [primal_alpha_time_nonpos ht]
  · unfold primalAlpha
    split_ifs
    exacts [le_rfl, (gaussDensity_pos ht y).le, (primal_good_beta hq t).nonneg y,
      (gaussDensity_pos ht y).le, le_rfl]

theorem primal_alpha_le (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ} (ht : 0 < t)
    (y : ℝ) : primalAlpha A B q t y ≤ gaussDensity t y := by
  have hp := (gaussDensity_pos ht y).le
  rcases le_or_gt y 0 with hy | hy
  · rw [primal_alpha_nonpos t hy]; exact hp
  rw [primalAlpha, ite_eq_right (by push Not; exact ⟨ht, hy⟩)]
  split_ifs with h1 h2 h3
  · exact le_rfl
  · rcases lt_or_ge y (upperEdge t) with h | h
    · have hR := upperEdge_early h1
      rw [primal_beta_lt ht hy h]
      rw [hR] at h
      rw [hq.early y (h.le.trans (primal_early_edge_le h1))]
      have := hAB.gap_nonneg t ⟨ht, h1⟩ y ⟨hy, h⟩ h2
      rw [earlyGap] at this
      linarith
    · rw [primal_beta_ge ht hy h]
  · exact le_rfl
  · exact hp

theorem primal_good_alpha (hAB : Redistribution A B) (hq : PrimalFrozen q) (t : ℝ) :
    PrimalGood (primalAlpha A B q t) := by
  rcases le_or_gt t 0 with ht | ht
  · convert primal_good_zero using 1
    ext y
    exact primal_alpha_time_nonpos ht y
  have hm : Measurable (primalAlpha A B q t) := by
    have hg := (primal_gauss_cont ht).measurable
    refine Measurable.ite ((MeasurableSet.const _).union measurableSet_Iic) measurable_const
      (Measurable.ite (MeasurableSet.const _)
        (Measurable.ite measurableSet_Ioo hg (primal_good_beta hq t).meas)
        (Measurable.ite measurableSet_Ioi hg measurable_const))
  have h0 := primal_alpha_nonneg (A := A) (B := B) hq t
  have hle := primal_alpha_le hAB hq ht
  refine ⟨hm, h0, fun y hy => primal_alpha_nonpos t hy, ?_, ?_⟩
  · refine (primal_gauss_int ht).mono' hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (h0 y)]
    exact hle y
  · refine (primal_gauss_int_mul ht).norm.mono' (hm.mul measurable_id).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (h0 y),
      Real.norm_of_nonneg (gaussDensity_pos ht y).le]
    exact mul_le_mul_of_nonneg_right (hle y) (norm_nonneg y)

/-! ### Early phase -/

theorem primal_gap_cont {t : ℝ} (ht : 0 < t) : Continuous (earlyGap t) :=
  (primal_gauss_cont ht).sub continuous_frozenDensity

theorem primal_gap_integral {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    ∫ y in x..z, earlyGap t y = earlyM t x - earlyM t z := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -earlyM t x)
    (fun y _ => (hasDerivAt_earlyM ht y).neg.congr_deriv (neg_neg _))
    ((primal_gap_cont ht).intervalIntegrable _ _)]
  ring

theorem primal_gap_integral_mul {t : ℝ} (ht : 0 < t) (k x z : ℝ) :
    ∫ y in x..z, earlyGap t y * (y - k) =
      (x - k) * earlyM t x + earlyQ t x - ((z - k) * earlyM t z + earlyQ t z) := by
  have hd : ∀ y, HasDerivAt (fun x => -((x - k) * earlyM t x + earlyQ t x))
      (earlyGap t y * (y - k)) y := fun y => by
    have h1 : HasDerivAt (fun x : ℝ => x - k) 1 y := (hasDerivAt_id y).sub_const k
    refine (((h1.mul (hasDerivAt_earlyM ht y)).add (hasDerivAt_earlyQ ht y)).neg).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (((primal_gap_cont ht).mul (by fun_prop)).intervalIntegrable _ _)]
  ring

/-- The potential `U_t(k)`: the difference of the call functions of `α_t` and `β_t`. -/
noncomputable def primalU (A B q : ℝ → ℝ) (k t : ℝ) : ℝ :=
  call (primalDens (primalAlpha A B q t)) k - call (primalDens (primalBeta q t)) k

theorem primal_U_early (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (k : ℝ) : primalU A B q k t = redistributed A B t k := by
  have hα := primal_good_alpha hAB hq t
  have hβ := primal_good_beta hq t
  have h1 : primalU A B q k t = ∫ y, (Set.Ioo (A t) (B t)).indicator (earlyGap t) y *
      max (y - k) 0 := by
    rw [primalU, primal_call hα, primal_call hβ,
      ← integral_sub (primal_int_call hα k) (primal_int_call hβ k)]
    congr 1
    ext y
    rw [primal_alpha_early hAB hq ht]
    ring
  have h2 : ∀ y, (Set.Ioo (A t) (B t)).indicator (earlyGap t) y * (y - k) =
      (Set.Ioo (A t) (B t)).indicator (fun y => earlyGap t y * (y - k)) y := fun y => by
    by_cases h : y ∈ Set.Ioo (A t) (B t) <;> simp [h]
  have h3 : Set.Ioi k ∩ Set.Ioo (A t) (B t) = Set.Ioo (max k (A t)) (B t) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, max_lt_iff, and_assoc]
  rw [h1, primal_call_Ioi]
  simp_rw [h2]
  rw [setIntegral_indicator measurableSet_Ioo, h3]
  have hM := hAB.mass t ht
  have hQ := hAB.moment t ht
  rcases le_or_gt (B t) (max k (A t)) with h | h
  · rw [Set.Ioo_eq_empty (not_lt.2 h), Measure.restrict_empty, integral_zero_measure,
      redistributed, ite_eq_right]
    rintro ⟨hk1, hk2⟩
    rw [max_eq_left hk1.le] at h
    linarith
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le,
      primal_gap_integral_mul ht.1]
    rcases le_or_gt k (A t) with hk | hk
    · rw [max_eq_right hk, redistributed, ite_eq_right fun hm => not_lt.2 hk hm.1, hM, hQ]
      ring
    · rw [max_eq_left hk.le] at h ⊢
      rw [redistributed, ite_eq_left ⟨hk, h⟩]
      ring

theorem primal_alpha_mass_early (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (primalDens (primalAlpha A B q t)).real Set.univ = lineMass t := by
  have hα := primal_good_alpha hAB hq t
  have hβ := primal_good_beta hq t
  have h : (∫ y, primalAlpha A B q t y) - (∫ y, primalBeta q t y) =
      ∫ y, (Set.Ioo (A t) (B t)).indicator (earlyGap t) y := by
    rw [← integral_sub hα.int hβ.int]
    congr 1
    ext y
    rw [primal_alpha_early hAB hq ht]
    ring
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hAB.le t ht), primal_gap_integral ht.1,
    hAB.mass t ht, sub_self] at h
  rw [primal_mass hα, ← primal_beta_mass_early hq ht, primal_mass hβ]
  linarith

/-! ### Time derivatives -/

/-- The closed form of `∫_x^∞ (y - k) p_t(y) dy`. -/
noncomputable def primalT (k x t : ℝ) : ℝ :=
  √t * stdPdf (x / √t) - k * stdCdf (-(x / √t))

theorem primal_ratio_deriv {x : ℝ → ℝ} {x' t : ℝ} {s : Set ℝ} (ht : 0 < t)
    (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun t => x t / √t) (x' / √t - x t / (2 * t * √t)) s t := by
  have hs := Real.sqrt_pos.2 ht
  refine (hx.div (Real.hasDerivAt_sqrt ht.ne').hasDerivWithinAt hs.ne').congr_deriv ?_
  have h2 : √t ^ 2 = t := Real.sq_sqrt ht.le
  rw [h2]
  field_simp
  rw [h2]
  ring

theorem primal_T_deriv {x : ℝ → ℝ} {x' t : ℝ} {s : Set ℝ} (ht : 0 < t)
    (hx : HasDerivWithinAt x x' s t) (k : ℝ) :
    HasDerivWithinAt (fun t => primalT k (x t) t)
      (-((x t - k) * gaussDensity t (x t) * x') +
        (gaussDensity t (x t) + x t / t * gaussDensity t (x t) * (x t - k)) / 2) s t := by
  have hs := Real.sqrt_pos.2 ht
  have h2 : √t ^ 2 = t := Real.sq_sqrt ht.le
  have hw := primal_ratio_deriv ht hx
  have h3 := (Real.hasDerivAt_sqrt ht.ne').hasDerivWithinAt (s := s)
  have h4 := (hasDerivAt_stdPdf (x t / √t)).comp_hasDerivWithinAt t hw
  have h5 := (hasDerivAt_stdCdf (-(x t / √t))).comp_hasDerivWithinAt t hw.neg
  refine ((h3.mul h4).sub (h5.const_mul k)).congr_deriv ?_
  simp only [Function.comp_apply, stdPdf_neg, gaussDensity]
  generalize stdPdf (x t / √t) = p
  have ht' : t = √t * √t := by rw [← sq, h2]
  generalize √t = r at *
  subst ht'
  field_simp
  ring

/-- The call function of `N(0, t)` has time derivative `p_t(k) / 2`. -/
theorem primal_gauss_call_deriv {t : ℝ} (ht : 0 < t) (k : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun t : ℝ => call (gaussianReal 0 t.toNNReal) k)
      (gaussDensity t k / 2) s t := by
  have h := primal_T_deriv (x := fun _ => k) (s := Set.univ) ht (hasDerivWithinAt_const _ _ _) k
  have h' : HasDerivAt (fun t => primalT k k t) (gaussDensity t k / 2) t := by
    rw [hasDerivWithinAt_univ] at h
    exact h.congr_deriv (by ring)
  refine (h'.congr_of_eventuallyEq ?_).hasDerivWithinAt
  filter_upwards [Ioi_mem_nhds ht] with z hz
  rw [call_gauss hz, primalT]

theorem primal_gauss_call_mono {s v : ℝ} (hs : 0 ≤ s) (hv : s ≤ v) (k : ℝ) :
    call (gaussianReal 0 s.toNNReal) k ≤ call (gaussianReal 0 v.toNNReal) k := by
  have h := call_gauss_sub hs hv k
  have h2 : 0 ≤ ∫ z in s..v, gaussDensity z k / 2 :=
    intervalIntegral.integral_nonneg hv fun z _ => by
      unfold gaussDensity
      have := (stdPdf_pos (k / √z)).le
      positivity
  linarith

theorem primal_integral_deriv {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ → ℝ} {x' t : ℝ}
    {s : Set ℝ} (hx : HasDerivWithinAt x x' s t) (k : ℝ) :
    HasDerivWithinAt (fun t => ∫ y in k..x t, f y) (f (x t) * x') s t :=
  (hf.integral_hasStrictDerivAt k (x t)).hasDerivAt.comp_hasDerivWithinAt t hx

theorem primal_late_mem {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    t ∈ Set.Ioc 0 lateHorizon := ⟨one_pos.trans_le ht.1, ht.2⟩

/-- The call function of `β_t` below the edge has as time derivative half the tangent to `p_t`
at `R(t)`. -/
theorem primal_N_deriv (hq : PrimalFrozen q) {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) (k : ℝ) :
    HasDerivWithinAt (primalN q k) ((gaussDensity t (upperEdge t) +
      upperEdge t / t * gaussDensity t (upperEdge t) * (upperEdge t - k)) / 2)
      (Set.Icc 1 lateHorizon) t := by
  obtain ⟨R', -, -, -, -, hder⟩ := exists_edgeSlope
  have hm := primal_late_mem ht
  have h1 := primal_integral_deriv (hq.cont.mul (continuous_id.sub continuous_const))
    (hder t ht) k (f := fun y => q y * (y - k))
  have h2 := primal_T_deriv hm.1 (hder t ht) k
  refine (h1.add h2).congr_deriv ?_
  rw [hq.edge t hm]
  ring

/-! ### Late phase -/

theorem primal_alpha_call_low (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Icc 1 lateHorizon) {k : ℝ} (hk : k ≤ lowerEdge t) :
    call (primalDens (primalAlpha A B q t)) k = primalT k (lowerEdge t) t := by
  have ht0 := (primal_late_mem ht).1
  rw [primal_call (primal_good_alpha hAB hq t), primal_call_Ioi, primalT,
    ← primal_tail_call ht0, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi]
  congr 1
  ext y
  by_cases h : lowerEdge t < y
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), Set.indicator_of_mem
      (Set.mem_Ioi.2 (hk.trans_lt h)), primal_alpha_late hAB hq ht, ite_eq_left h]
  · rw [Set.indicator_of_notMem (s := Set.Ioi (lowerEdge t)) (by simpa using h)]
    by_cases h' : k < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h'), primal_alpha_late hAB hq ht, ite_eq_right h,
        zero_mul]
    · rw [Set.indicator_of_notMem (by simpa using h')]

theorem primal_alpha_call_high (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Icc 1 lateHorizon) {k : ℝ} (hk : lowerEdge t ≤ k) :
    call (primalDens (primalAlpha A B q t)) k = call (gaussianReal 0 t.toNNReal) k := by
  have ht0 := (primal_late_mem ht).1
  rw [primal_call (primal_good_alpha hAB hq t), call, primal_gauss_integral ht0, primal_call_Ioi,
    primal_call_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [primal_alpha_late hAB hq ht, ite_eq_left (hk.trans_lt hy)]

theorem primal_alpha_mass_late (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Icc 1 lateHorizon) :
    (primalDens (primalAlpha A B q t)).real Set.univ = stdCdf (-lateBoundary t) := by
  have ht0 := (primal_late_mem ht).1
  have hs := Real.sqrt_pos.2 ht0
  have e : lowerEdge t / √t = lateBoundary t := by rw [lowerEdge]; field_simp
  rw [primal_mass (primal_good_alpha hAB hq t), ← e, ← primal_tail_mass ht0,
    ← integral_indicator measurableSet_Ioi]
  congr 1
  ext y
  rw [primal_alpha_late hAB hq ht]
  by_cases h : lowerEdge t < y <;> simp [h]

theorem primal_edge_order {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    lowerEdge t < upperEdge t :=
  (lowerEdge_lt_sqrt ht).trans
    (sqrt_lt_upperEdge ⟨(primal_late_mem ht).1.le, ht.2⟩)

theorem primal_U_above (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Icc 1 lateHorizon) {k : ℝ} (hk : upperEdge t ≤ k) :
    primalU A B q k t = 0 := by
  rw [primalU, primal_alpha_call_high hAB hq ht ((primal_edge_order ht).le.trans hk),
    primal_beta_call_above hq (primal_late_mem ht) hk, sub_self]

theorem primal_U_mid (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Icc 1 lateHorizon) {k : ℝ} (hk0 : 0 ≤ k) (hk : lowerEdge t ≤ k)
    (hk' : k ≤ upperEdge t) :
    primalU A B q k t = call (gaussianReal 0 t.toNNReal) k - primalN q k t := by
  rw [primalU, primal_alpha_call_high hAB hq ht hk,
    primal_beta_call hq (primal_late_mem ht) hk0 hk']

theorem primal_U_below (hAB : Redistribution A B) (hq : PrimalFrozen q) {v : ℝ}
    (hv : v ∈ Set.Icc 1 lateHorizon) {k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ lowerEdge v) :
    primalU A B q k v = 0 := by
  have hsub : Set.Icc 1 v ⊆ Set.Icc 1 lateHorizon := Set.Icc_subset_Icc le_rfl hv.2
  have hkL : ∀ t ∈ Set.Icc 1 v, k ≤ lowerEdge t := fun t ht =>
    hk.trans (lowerEdge_strictAntiOn.antitoneOn (hsub ht) hv ht.2)
  have hU : ∀ t ∈ Set.Icc 1 v, primalU A B q k t =
      primalT k (lowerEdge t) t - primalN q k t := fun t ht => by
    rw [primalU, primal_alpha_call_low hAB hq (hsub ht) (hkL t ht),
      primal_beta_call hq (primal_late_mem (hsub ht)) hk0
        ((hkL t ht).trans (primal_edge_order (hsub ht)).le)]
  have hd : ∀ t ∈ Set.Icc 1 v, HasDerivWithinAt
      (fun t => primalT k (lowerEdge t) t - primalN q k t) 0 (Set.Icc 1 lateHorizon) t := by
    intro t ht
    have ht0 := (primal_late_mem (hsub ht)).1
    have h1 := primal_T_deriv ht0 (hasDerivWithinAt_lowerEdge (hsub ht)) k
    refine (h1.sub (primal_N_deriv hq (hsub ht) k)).congr_deriv ?_
    have hp := gaussDensity_pos ht0 (lowerEdge t)
    have htan := tangent_lowerEdge (hsub ht)
    have e : (lowerEdge t - k) * gaussDensity t (lowerEdge t) *
        ((lowerEdge t / t * gaussDensity t (lowerEdge t) -
          upperEdge t / t * gaussDensity t (upperEdge t)) / (2 * gaussDensity t (lowerEdge t))) =
        (lowerEdge t - k) * (lowerEdge t / t * gaussDensity t (lowerEdge t) -
          upperEdge t / t * gaussDensity t (upperEdge t)) / 2 := by
      field_simp
    rw [e]
    linear_combination htan / 2
  have hc := constant_of_has_deriv_right_zero (a := 1) (b := v)
    (f := fun t => primalT k (lowerEdge t) t - primalN q k t)
    (fun t ht => (hd t ht).continuousWithinAt.mono hsub)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2.trans_le hv.2⟩))
  have h1 : (1 : ℝ) ∈ Set.Icc 1 v := ⟨le_rfl, hv.1⟩
  have hv1 : v ∈ Set.Icc 1 v := ⟨hv.1, le_rfl⟩
  have h2 := hc v hv1
  rw [hU v hv1, h2, ← hU 1 h1, primal_U_early hAB hq ⟨one_pos, le_rfl⟩, redistributed,
    ite_eq_right]
  intro hm
  have := hkL 1 h1
  rw [lowerEdge_one] at this
  rw [hAB.left_one] at hm
  exact not_lt.2 this hm.1

/-- Between `L(t)` and `R(t)` the density `p_t` is at least its tangent at `R(t)`. -/
theorem primal_tangent_le {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) {k : ℝ}
    (hk : lowerEdge t ≤ k) (hk' : k ≤ upperEdge t) :
    gaussDensity t (upperEdge t) + upperEdge t / t * gaussDensity t (upperEdge t) *
      (upperEdge t - k) ≤ gaussDensity t k := by
  have ht0 := (primal_late_mem ht).1
  have hs := Real.sqrt_pos.2 ht0
  have hsq := Real.sq_sqrt ht0.le
  have hsR := sqrt_lt_upperEdge ⟨ht0.le, ht.2⟩
  have hL0 := lowerEdge_nonneg ht
  have hLs := lowerEdge_lt_sqrt ht
  set R := upperEdge t
  set L := lowerEdge t
  set p := gaussDensity t with hp
  set m := R / t * p R with hm
  set g : ℝ → ℝ := fun y => p y - (p R + m * (R - y)) with hg
  have hpd : ∀ y, HasDerivAt p (-(y / t) * p y) y := hasDerivAt_gaussDensity ht0
  have hgd : ∀ y, HasDerivAt g (m - y / t * p y) y := fun y => by
    have h1 : HasDerivAt (fun y => p R + m * (R - y)) (-m) y := by
      have := (((hasDerivAt_id y).const_sub R).const_mul m).const_add (p R)
      simpa using this
    exact ((hpd y).sub h1).congr_deriv (by ring)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hgd y).continuousAt
  have hrd : ∀ y, HasDerivAt (fun y => y / t * p y) ((1 - y ^ 2 / t) / t * p y) y := fun y =>
    (((hasDerivAt_id y).div_const t).mul (hpd y)).congr_deriv (by simp only [id]; ring)
  have hrc : Continuous fun y => y / t * p y :=
    continuous_iff_continuousAt.2 fun y => (hrd y).continuousAt
  have hanti : AntitoneOn (fun y => y / t * p y) (Set.Icc √t R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hrc.continuousOn
      (fun y _ => (hrd y).hasDerivWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    have h1 : 1 ≤ y ^ 2 / t := by
      rw [le_div_iff₀ ht0]; nlinarith [hy.1]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le)
      (gaussDensity_pos ht0 y).le
  have hmono : MonotoneOn (fun y => y / t * p y) (Set.Icc 0 √t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hrc.continuousOn
      (fun y _ => (hrd y).hasDerivWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    have h1 : y ^ 2 / t ≤ 1 := by
      rw [div_le_one ht0]; nlinarith [hy.1, hy.2]
    exact mul_nonneg (div_nonneg (by linarith) ht0.le) (gaussDensity_pos ht0 y).le
  have hgR : g R = 0 := by simp [hg]
  have hgL : g L = 0 := by
    have := tangent_lowerEdge ht
    simp only [hg, hm]
    linarith
  have hganti : AntitoneOn g (Set.Icc √t R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hgc.continuousOn
      (fun y _ => (hgd y).hasDerivWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    have := hanti ⟨hy.1.le, hy.2.le⟩ ⟨hsR.le, le_rfl⟩ hy.2.le
    dsimp only at this
    linarith
  have hright : ∀ y ∈ Set.Icc √t R, 0 ≤ g y := fun y hy => by
    rw [← hgR]; exact hganti hy ⟨hsR.le, le_rfl⟩ hy.2
  have hgk : 0 ≤ g k := by
    rcases le_or_gt √t k with h | h
    · exact hright k ⟨h, hk'⟩
    · have hconc : ConcaveOn ℝ (Set.Icc 0 √t) g := by
        refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hgc.continuousOn
          (fun y _ => (hgd y).differentiableAt.differentiableWithinAt) fun x hx y hy hxy => ?_
        rw [(hgd x).deriv, (hgd y).deriv]
        have := hmono (interior_subset hx) (interior_subset hy) hxy
        dsimp only at this
        linarith
      have hmem : k ∈ segment ℝ L √t := by
        rw [segment_eq_Icc hLs.le]; exact ⟨hk, h.le⟩
      have := hconc.ge_on_segment ⟨hL0, hLs.le⟩ ⟨hs.le, le_rfl⟩ hmem
      rw [hgL] at this
      exact (le_min le_rfl (hright _ ⟨le_rfl, hsR.le⟩)).trans this
  simp only [hg] at hgk
  linarith

/-- The two monotonicity statements between the times `s` and `v`: the potential increases, by at
most the increase of the call function of the normal law. -/
def PrimalStep (A B q : ℝ → ℝ) (k s v : ℝ) : Prop :=
  primalU A B q k s ≤ primalU A B q k v ∧
    primalU A B q k v - primalU A B q k s ≤
      call (gaussianReal 0 v.toNNReal) k - call (gaussianReal 0 s.toNNReal) k

theorem primal_step_trans {k s z v : ℝ} (h1 : PrimalStep A B q k s z)
    (h2 : PrimalStep A B q k z v) : PrimalStep A B q k s v :=
  ⟨h1.1.trans h2.1, by linarith [h1.2, h2.2]⟩

theorem primal_step_zero {k s v : ℝ} (hs : 0 ≤ s) (hv : s ≤ v) (h1 : primalU A B q k s = 0)
    (h2 : primalU A B q k v = 0) : PrimalStep A B q k s v :=
  ⟨by rw [h1, h2], by linarith [primal_gauss_call_mono hs hv k]⟩

theorem primal_step_mid (hAB : Redistribution A B) (hq : PrimalFrozen q) {s v k : ℝ}
    (hs : 1 ≤ s) (hv : s ≤ v) (hS : v ≤ lateHorizon) (hk0 : 0 ≤ k) (hk : lowerEdge s ≤ k)
    (hk' : k ≤ upperEdge s) : PrimalStep A B q k s v := by
  have hsub : Set.Icc s v ⊆ Set.Icc 1 lateHorizon := Set.Icc_subset_Icc hs hS
  have hsm : s ∈ Set.Icc s v := ⟨le_rfl, hv⟩
  have hvm : v ∈ Set.Icc s v := ⟨hv, le_rfl⟩
  have hL : ∀ t ∈ Set.Icc s v, lowerEdge t ≤ k := fun t ht =>
    (lowerEdge_strictAntiOn.antitoneOn (hsub hsm) (hsub ht) ht.1).trans hk
  have hR : ∀ t ∈ Set.Icc s v, k ≤ upperEdge t := fun t ht => by
    have h1 := hsub hsm
    have h2 := hsub ht
    exact hk'.trans (upperEdge_monotoneOn ⟨(primal_late_mem h1).1.le, h1.2⟩
      ⟨(primal_late_mem h2).1.le, h2.2⟩ ht.1)
  have hNd := fun t (ht : t ∈ Set.Icc s v) => (primal_N_deriv hq (hsub ht) k).mono hsub
  have hGd := fun t (ht : t ∈ Set.Icc s v) =>
    primal_gauss_call_deriv (primal_late_mem (hsub ht)).1 k (Set.Icc s v)
  have m1 : MonotoneOn (primalN q k) (Set.Icc s v) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hNd t ht).continuousWithinAt)
      (fun t ht => (hNd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have ht' := interior_subset ht
    have ht0 := (primal_late_mem (hsub ht')).1
    have hp := (gaussDensity_pos ht0 (upperEdge t)).le
    have h1 : 0 ≤ upperEdge t - k := sub_nonneg.2 (hR t ht')
    have h2 := (hk0.trans (hR t ht'))
    positivity
  have m2 : MonotoneOn (fun t : ℝ => call (gaussianReal 0 t.toNNReal) k - primalN q k t)
      (Set.Icc s v) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => ((hGd t ht).sub (hNd t ht)).continuousWithinAt)
      (fun t ht => ((hGd t (interior_subset ht)).sub
        (hNd t (interior_subset ht))).mono interior_subset) fun t ht => ?_
    have ht' := interior_subset ht
    have := primal_tangent_le (hsub ht') (hL t ht') (hR t ht')
    linarith
  have e1 := primal_U_mid hAB hq (hsub hsm) hk0 (hL s hsm) (hR s hsm)
  have e2 := primal_U_mid hAB hq (hsub hvm) hk0 (hL v hvm) (hR v hvm)
  have h1 := m1 hsm hvm hv
  have h2 := m2 hsm hvm hv
  dsimp only at h2
  exact ⟨by rw [e1, e2]; exact h2, by rw [e1, e2]; linarith⟩

theorem primal_step_late (hAB : Redistribution A B) (hq : PrimalFrozen q) {s v k : ℝ}
    (hs : 1 ≤ s) (hv : s ≤ v) (hS : v ≤ lateHorizon) (hk0 : 0 ≤ k) :
    PrimalStep A B q k s v := by
  have hsm : s ∈ Set.Icc 1 lateHorizon := ⟨hs, hv.trans hS⟩
  have hvm : v ∈ Set.Icc 1 lateHorizon := ⟨hs.trans hv, hS⟩
  have hsub : Set.Icc s v ⊆ Set.Icc 1 lateHorizon := Set.Icc_subset_Icc hs hS
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  rcases le_or_gt k (lowerEdge s) with h | h
  · have us := primal_U_below hAB hq hsm hk0 h
    rcases le_or_gt k (lowerEdge v) with h' | h'
    · exact primal_step_zero hs0 hv us (primal_U_below hAB hq hvm hk0 h')
    · obtain ⟨z, hz, hzk⟩ := intermediate_value_Icc' hv (lowerEdge_continuousOn.mono hsub)
        ⟨h'.le, h⟩
      refine primal_step_trans (primal_step_zero hs0 hz.1 us
        (primal_U_below hAB hq (hsub hz) hk0 hzk.ge)) ?_
      exact primal_step_mid hAB hq (hs.trans hz.1) hz.2 hS hk0 hzk.le
        (hzk ▸ (primal_edge_order (hsub hz)).le)
  rcases le_or_gt k (upperEdge s) with h2 | h2
  · exact primal_step_mid hAB hq hs hv hS hk0 h.le h2
  · have us := primal_U_above hAB hq hsm h2.le
    rcases le_or_gt (upperEdge v) k with h' | h'
    · exact primal_step_zero hs0 hv us (primal_U_above hAB hq hvm h')
    · obtain ⟨z, hz, hzk⟩ := primal_edge_ivt hs0 hv hS h2.le h'.le
      refine primal_step_trans (primal_step_zero hs0 hz.1 us
        (primal_U_above hAB hq (hsub hz) hzk.le)) ?_
      exact primal_step_mid hAB hq (hs.trans hz.1) hz.2 hS hk0
        (hzk ▸ (primal_edge_order (hsub hz)).le) hzk.ge

theorem primal_U_zero (k : ℝ) {t : ℝ} (ht : t ≤ 0) : primalU A B q k t = 0 := by
  have h1 : primalAlpha A B q t = fun _ => 0 := funext fun y => primal_alpha_time_nonpos ht y
  have h2 : primalBeta q t = fun _ => 0 := funext fun y => primal_beta_time_nonpos ht y
  rw [primalU, h1, h2, sub_self]

theorem primal_U_small (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 0.45) (k : ℝ) : primalU A B q k t = 0 := by
  rw [primal_U_early hAB hq ⟨ht.1, ht.2.trans (by norm_num)⟩, redistributed,
    ite_eq_right]
  rw [hAB.trivial_early t ht, Set.Ioo_self]
  exact Set.notMem_empty k

theorem primal_step_early_pos (hAB : Redistribution A B) (hq : PrimalFrozen q) {s v : ℝ} (k : ℝ)
    (hs : 0 < s) (hv : s ≤ v) (h1 : v ≤ 1) : PrimalStep A B q k s v := by
  rw [PrimalStep, primal_U_early hAB hq ⟨hs, hv.trans h1⟩,
    primal_U_early hAB hq ⟨hs.trans_le hv, h1⟩, call_gauss_sub hs.le hv]
  exact ⟨hAB.moved_mono s v hs hv h1 k, hAB.moved_le s v hs hv h1 k⟩

theorem primal_step_early (hAB : Redistribution A B) (hq : PrimalFrozen q) {s v : ℝ} (k : ℝ)
    (hs : 0 ≤ s) (hv : s ≤ v) (h1 : v ≤ 1) : PrimalStep A B q k s v := by
  rcases hs.eq_or_lt with rfl | hs0
  · rcases hv.eq_or_lt with rfl | hv0
    · exact ⟨le_rfl, by simp⟩
    · have hm : min v 0.45 ∈ Set.Ioc (0 : ℝ) 0.45 :=
        ⟨lt_min hv0 (by norm_num), min_le_right _ _⟩
      exact primal_step_trans (primal_step_zero le_rfl hm.1.le (primal_U_zero k le_rfl)
        (primal_U_small hAB hq hm k)) (primal_step_early_pos hAB hq k hm.1 (min_le_left _ _) h1)
  · exact primal_step_early_pos hAB hq k hs0 hv h1

theorem primal_step (hAB : Redistribution A B) (hq : PrimalFrozen q) {s v k : ℝ} (hs : 0 ≤ s)
    (hv : s ≤ v) (hS : v ≤ lateHorizon) (hk0 : 0 ≤ k) : PrimalStep A B q k s v := by
  rcases le_total v 1 with h1 | h1
  · exact primal_step_early hAB hq k hs hv h1
  rcases le_total s 1 with h2 | h2
  · exact primal_step_trans (primal_step_early hAB hq k hs h2 le_rfl)
      (primal_step_late hAB hq le_rfl h1 hS hk0)
  · exact primal_step_late hAB hq h2 hv hS hk0

/-- The potential vanishes at the strike `0`: `α_t` and `β_t` have the same first moment. -/
theorem primal_U_strike_zero (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ≤ lateHorizon) : primalU A B q 0 t = 0 := by
  rcases le_or_gt t 0 with h | h
  · exact primal_U_zero 0 h
  rcases le_total t 1 with h1 | h1
  · rw [primal_U_early hAB hq ⟨h, h1⟩, redistributed, ite_eq_right]
    exact fun hm => not_lt.2 (hAB.nonneg t ⟨h, h1⟩) hm.1
  · exact primal_U_below hAB hq ⟨h1, ht⟩ le_rfl (lowerEdge_nonneg ⟨h1, ht⟩)

/-! ### Masses -/

theorem primal_beta_mass_late (hq : PrimalFrozen q) {v : ℝ} (hv : v ∈ Set.Icc 1 lateHorizon) :
    (primalDens (primalBeta q v)).real Set.univ = massLaw v := by
  obtain ⟨R', -, -, -, -, hder⟩ := exists_edgeSlope
  set f : ℝ → ℝ := fun t => (∫ y in (0 : ℝ)..upperEdge t, q y) + stdCdf (-(upperEdge t / √t))
    with hf
  have hd : ∀ t ∈ Set.Icc 1 lateHorizon, HasDerivWithinAt f
      (upperEdge t / (2 * t) * gaussDensity t (upperEdge t)) (Set.Icc 1 lateHorizon) t := by
    intro t ht
    have hm := primal_late_mem ht
    have hs := Real.sqrt_pos.2 hm.1
    have h1 := primal_integral_deriv hq.cont (hder t ht) 0
    have h2 := (hasDerivAt_stdCdf (-(upperEdge t / √t))).comp_hasDerivWithinAt t
      (primal_ratio_deriv hm.1 (hder t ht)).neg
    refine (h1.add h2).congr_deriv ?_
    have ht0 := hm.1
    rw [hq.edge t hm, stdPdf_neg, gaussDensity]
    field_simp
    ring
  have hsub : Set.Icc 1 v ⊆ Set.Icc 1 lateHorizon := Set.Icc_subset_Icc le_rfl hv.2
  have hc := constant_of_has_deriv_right_zero (a := 1) (b := v) (f := fun t => f t - massLaw t)
    (fun t ht => ((hd t (hsub ht)).continuousWithinAt.sub
      ((massLaw_continuousOn t ⟨(primal_late_mem (hsub ht)).1.le, (hsub ht).2⟩).mono
        (Set.Icc_subset_Icc zero_le_one le_rfl))).mono hsub)
    (fun t ht => by
      have hS := ht.2.trans_le hv.2
      have h1 := (hd t (hsub ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht.1, hS⟩)
      have h2 := (hasDerivAt_massLaw ⟨one_pos.trans_le ht.1, hS⟩).hasDerivWithinAt
        (s := Set.Ici t)
      exact (h1.sub h2).congr_deriv (sub_self _))
    v ⟨hv.1, le_rfl⟩
  have h1m : (1 : ℝ) ∈ Set.Icc 1 lateHorizon := ⟨le_rfl, lateHorizon_gt.le⟩
  have e1 : f 1 = massLaw 1 := by
    have := primal_beta_mass hq (primal_late_mem h1m)
    rw [primal_beta_mass_early hq ⟨one_pos, le_rfl⟩] at this
    simp only [hf]
    rw [← this, massLaw, ite_eq_right (not_le.2 one_pos), ite_eq_left le_rfl]
  rw [primal_beta_mass hq (primal_late_mem hv)]
  change f v = _
  linarith

theorem primal_beta_mass_eq (hq : PrimalFrozen q) {t : ℝ} (ht : t ∈ Set.Icc 0 lateHorizon) :
    (primalDens (primalBeta q t)).real Set.univ = massLaw t := by
  rcases ht.1.eq_or_lt with rfl | h
  · have h2 : primalBeta q 0 = fun _ => 0 := funext fun y => primal_beta_time_nonpos le_rfl y
    rw [h2, primal_dens_zero, massLaw_zero]
    simp
  rcases le_total t 1 with h1 | h1
  · rw [primal_beta_mass_early hq ⟨h, h1⟩, massLaw, ite_eq_right (not_le.2 h), ite_eq_left h1]
  · exact primal_beta_mass_late hq ⟨h1, ht.2⟩

theorem primal_alpha_mass_eq (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Icc 0 lateHorizon) :
    (primalDens (primalAlpha A B q t)).real Set.univ = massLaw t := by
  rcases ht.1.eq_or_lt with rfl | h
  · have h2 : primalAlpha A B q 0 = fun _ => 0 :=
      funext fun y => primal_alpha_time_nonpos le_rfl y
    rw [h2, primal_dens_zero, massLaw_zero]
    simp
  rcases le_or_gt t 1 with h1 | h1
  · rw [primal_alpha_mass_early hAB hq ⟨h, h1⟩, massLaw, ite_eq_right (not_le.2 h),
      ite_eq_left h1]
  · rw [primal_alpha_mass_late hAB hq ⟨h1.le, ht.2⟩, massLaw, ite_eq_right (not_le.2 h),
      ite_eq_right (not_le.2 h1)]

end

end AmericanPutPremiumCalibratedNearExpiry
