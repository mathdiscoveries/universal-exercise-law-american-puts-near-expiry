/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.LateAux2
public import AmericanPutPremiumCalibratedNearExpiry.Gauss
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The two edges

The edge `R` runs along `c + d t` up to time `1` and equals `√t η(u(t))` on `[1, S]`. It increases,
and its slope on `[1, S]` is positive, nonincreasing and below `d`. The lower edge `L = √t u(t)`
decreases strictly on `[1, S]`, and the tangent to `p_t` at `R(t)` meets `p_t` at `L(t)`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Values -/

theorem upperEdge_early {t : ℝ} (ht : t ≤ 1) : upperEdge t = switchC + switchD * t := by
  rw [upperEdge, ite_eq_left ht]

theorem upperEdge_one : upperEdge 1 = switchB := by
  rw [upperEdge_early le_rfl, mul_one, switchC_add_switchD]

/-- `R(t) = √t η(u(t))` on `[1, S]`, also at `t = 1`. -/
theorem late_upperEdge {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    upperEdge t = √t * tangencyRoot (lateBoundary t) := by
  rcases ht.1.eq_or_lt with rfl | h
  · rw [upperEdge_one, lateBoundary_one, late_root_switchA, Real.sqrt_one, one_mul]
  · rw [upperEdge, ite_eq_right h.not_ge]

theorem lowerEdge_one : lowerEdge 1 = switchA := by
  rw [lowerEdge, lateBoundary_one, Real.sqrt_one, one_mul]

theorem lowerEdge_horizon : lowerEdge lateHorizon = 0 := by
  rw [lowerEdge, lateBoundary_horizon, mul_zero]

theorem sqrt_lt_upperEdge {t : ℝ} (ht : t ∈ Set.Icc 0 lateHorizon) : √t < upperEdge t := by
  rcases le_total t 1 with h | h
  · rw [upperEdge_early h]
    have hc := switchC_bounds.1
    have hd := switchD_bounds.1
    norm_num at hc hd
    have hs := Real.sq_sqrt ht.1
    nlinarith [sq_nonneg (√t - 1 / 2), Real.sqrt_nonneg t, sq_nonneg (√t)]
  · have ht' : t ∈ Set.Icc 1 lateHorizon := ⟨h, ht.2⟩
    rw [late_upperEdge ht']
    exact lt_mul_of_one_lt_right (Real.sqrt_pos.2 (by linarith))
      (late_root_gt (late_lt_one (lateBoundary_mem ht')))

theorem lowerEdge_nonneg {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) : 0 ≤ lowerEdge t :=
  mul_nonneg (Real.sqrt_nonneg t) (lateBoundary_mem ht).1

theorem lowerEdge_lt_sqrt {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) : lowerEdge t < √t :=
  mul_lt_of_lt_one_right (Real.sqrt_pos.2 (one_pos.trans_le ht.1))
    (late_lt_one (lateBoundary_mem ht))

theorem lowerEdge_continuousOn : ContinuousOn lowerEdge (Set.Icc 1 lateHorizon) :=
  Real.continuous_sqrt.continuousOn.mul late_boundary_continuousOn

/-! ### The tangent -/

/-- `p_t(√t w) = φ(w) / √t`. -/
theorem late_gaussDensity_scaled {t : ℝ} (ht : 0 < t) (w : ℝ) :
    gaussDensity t (√t * w) = stdPdf w / √t := by
  rw [gaussDensity, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 ht).ne']

/-- `φ(u) = φ(v) (1 + v (v - u))` with `v = η(u)`. -/
theorem late_pdf_eq {u : ℝ} (hu : u < 1) :
    stdPdf u = stdPdf (tangencyRoot u) * (1 + tangencyRoot u * (tangencyRoot u - u)) := by
  rw [← late_root_exp hu, stdPdf_eq, stdPdf_eq, div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  ring

/-- The tangent to `p_t` at `R(t)` passes through `(L(t), p_t(L(t)))`. -/
theorem tangent_lowerEdge {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    gaussDensity t (lowerEdge t) = gaussDensity t (upperEdge t) +
      upperEdge t / t * gaussDensity t (upperEdge t) * (upperEdge t - lowerEdge t) := by
  have ht0 : 0 < t := one_pos.trans_le ht.1
  have hs := Real.sqrt_pos.2 ht0
  rw [late_upperEdge ht, lowerEdge, late_gaussDensity_scaled ht0, late_gaussDensity_scaled ht0,
    late_pdf_eq (late_lt_one (lateBoundary_mem ht))]
  have hq := Real.sq_sqrt ht0.le
  set s := √t
  rw [← hq]
  field_simp

/-! ### The slope of the lower edge -/

/-- `L' = (p'(R) - p'(L)) / (2 p(L))`. -/
theorem hasDerivWithinAt_lowerEdge {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    HasDerivWithinAt lowerEdge ((lowerEdge t / t * gaussDensity t (lowerEdge t) -
      upperEdge t / t * gaussDensity t (upperEdge t)) / (2 * gaussDensity t (lowerEdge t)))
      (Set.Icc 1 lateHorizon) t := by
  have ht0 : 0 < t := one_pos.trans_le ht.1
  have hs := Real.sqrt_pos.2 ht0
  have hu := late_lt_one (lateBoundary_mem ht)
  have hv := late_root_gt hu
  have hm := late_root_mul_rate hu
  have hh := late_rate_pos hu
  have hp := stdPdf_pos (tangencyRoot (lateBoundary t))
  have h1 := (Real.hasDerivAt_sqrt ht0.ne').hasDerivWithinAt.mul (late_hasDerivWithinAt_boundary ht)
  refine h1.congr_deriv ?_
  rw [late_upperEdge ht, lowerEdge, late_gaussDensity_scaled ht0, late_gaussDensity_scaled ht0,
    late_pdf_eq hu]
  have hq := Real.sq_sqrt ht0.le
  set s := √t
  set u := lateBoundary t
  set v := tangencyRoot u
  set p := stdPdf v
  have hK : 0 < 1 + v * (v - u) := by
    have := mul_pos (show 0 < v by linarith) (show 0 < v - u by linarith)
    linarith
  have hh' : lateRate u = 2 * (1 + v * (v - u)) / v := by
    rw [eq_div_iff (by linarith)]
    linarith
  rw [hh', ← hq]
  have hv0 : v ≠ 0 := by linarith
  generalize 1 + v * (v - u) = K at *
  field_simp
  ring

theorem late_lowerEdge_slope_neg {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    (lowerEdge t / t * gaussDensity t (lowerEdge t) -
      upperEdge t / t * gaussDensity t (upperEdge t)) / (2 * gaussDensity t (lowerEdge t)) < 0 := by
  have ht0 : 0 < t := one_pos.trans_le ht.1
  have hs := Real.sqrt_pos.2 ht0
  have hu := late_lt_one (lateBoundary_mem ht)
  have hv := late_root_gt hu
  have huv := late_mul_root_lt hu
  have hp := stdPdf_pos (tangencyRoot (lateBoundary t))
  refine div_neg_of_neg_of_pos ?_ (by linarith [gaussDensity_pos ht0 (lowerEdge t)])
  rw [late_upperEdge ht, lowerEdge, late_gaussDensity_scaled ht0, late_gaussDensity_scaled ht0,
    late_pdf_eq hu]
  set s := √t
  set u := lateBoundary t
  set v := tangencyRoot u
  set p := stdPdf v
  have : s * u / t * (p * (1 + v * (v - u)) / s) - s * v / t * (p / s) =
      -(p / t * ((v - u) * (1 - u * v))) := by
    field_simp
    ring
  rw [this, neg_lt_zero]
  exact mul_pos (by positivity) (mul_pos (by linarith) (by linarith))

theorem lowerEdge_strictAntiOn : StrictAntiOn lowerEdge (Set.Icc 1 lateHorizon) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) lowerEdge_continuousOn
    (fun _ ht => (hasDerivWithinAt_lowerEdge (interior_subset ht)).mono interior_subset)
    fun _ ht => late_lowerEdge_slope_neg (interior_subset ht)

/-! ### The slope of the upper edge -/

/-- `j(u) = (u v - 1) / (v² - 1)` with `v = η(u)`, the derivative of `η` at `u < 1`. -/
noncomputable def lateRootSlope (u : ℝ) : ℝ :=
  (u * tangencyRoot u - 1) / (tangencyRoot u ^ 2 - 1)

/-- `(v / 2 - j / h) / √t(u)` with `v = η(u)`: the slope of `R` at the time `t(u)`. -/
noncomputable def lateEdgeSlope (u : ℝ) : ℝ :=
  (tangencyRoot u / 2 - lateRootSlope u / lateRate u) / √(lateTime u)

/-- `j' = (v + u j - 2 v j²) / (v² - 1)`. -/
theorem late_hasDerivAt_rootSlope {u : ℝ} (hu : u < 1) : HasDerivAt lateRootSlope
    ((tangencyRoot u + u * lateRootSlope u - 2 * tangencyRoot u * lateRootSlope u ^ 2) /
      (tangencyRoot u ^ 2 - 1)) u := by
  have hv := late_root_gt hu
  have hd : HasDerivAt tangencyRoot (lateRootSlope u) u := late_hasDerivAt_root hu
  have hne : tangencyRoot u ^ 2 - 1 ≠ 0 := by nlinarith
  have hj : u * tangencyRoot u - 1 = lateRootSlope u * (tangencyRoot u ^ 2 - 1) := by
    rw [lateRootSlope, div_mul_cancel₀ _ hne]
  have h1 := (((hasDerivAt_id u).mul hd).sub_const 1).div ((hd.pow 2).sub_const 1) hne
  refine h1.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  rw [hj]
  generalize lateRootSlope u = j at *
  field_simp
  push_cast
  ring

theorem late_edgeSlope_monotoneOn : ContinuousOn lateEdgeSlope (Set.Icc 0 switchA) ∧
    MonotoneOn lateEdgeSlope (Set.Icc 0 switchA) := by
  have key : ∀ u ∈ Set.Icc 0 switchA, ∃ y, 0 ≤ y ∧ HasDerivAt lateEdgeSlope y u := by
    intro u hu
    have hu1 := late_lt_one hu
    have hd : HasDerivAt tangencyRoot (lateRootSlope u) u := late_hasDerivAt_root hu1
    have hT := late_time_pos u
    have hs := Real.sqrt_pos.2 hT
    obtain ⟨hv, hv'⟩ := late_root_bounds hu
    have hh := (late_rate_bounds hu).1
    have hh0 := late_rate_pos hu1
    have hj : lateRootSlope u < 0 := late_root_deriv_neg hu1
    have hr : HasDerivAt lateRate (2 * (lateRootSlope u +
        -(lateRootSlope u) / tangencyRoot u ^ 2 - 1)) u := late_hasDerivAt_rate hu1
    have h1 := (((hd.div_const 2).sub ((late_hasDerivAt_rootSlope hu1).div hr hh0.ne')).div
      ((late_hasDerivAt_time hu1).sqrt hT.ne') hs.ne')
    refine ⟨_, ?_, h1⟩
    have hq := Real.sq_sqrt hT.le
    set s := √(lateTime u)
    rw [← hq]
    set v := tangencyRoot u
    set j := lateRootSlope u
    set h := lateRate u
    set j' := (v + u * j - 2 * v * j ^ 2) / (v ^ 2 - 1) with hj'
    set h' := 2 * (j + -j / v ^ 2 - 1) with hh'
    norm_num at hv hv' hh
    have hj2 : j' ≤ 1.6 := by
      rw [hj', div_le_iff₀ (by nlinarith)]
      have : u * j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.1 hj.le
      have : 0 ≤ 2 * v * j ^ 2 := by positivity
      norm_num
      nlinarith
    have hh2 : h' ≤ 0 := by
      have : j + -j / v ^ 2 = j * (1 - 1 / v ^ 2) := by ring
      have h3 : 1 / v ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      rw [hh', this]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hj.le (show -(1 - 1 / v ^ 2) ≤ 0 by linarith)]
    have hjh : 0 ≤ j * h' := mul_nonneg_of_nonpos_of_nonpos hj.le hh2
    simp only [Pi.sub_apply, Pi.div_apply]
    have e : ((j / 2 - (j' * h - j * h') / h ^ 2) * s -
        (v / 2 - j / h) * (-h * s ^ 2 / (2 * s))) / s ^ 2 =
        ((h * v / 4 - j' / h) + j * h' / h ^ 2) / s := by
      field_simp
      ring
    rw [e]
    refine div_nonneg (add_nonneg ?_ (by positivity)) hs.le
    rw [sub_nonneg, div_le_iff₀ hh0]
    norm_num at hj2
    have : (3.3 : ℝ) * 3.3 ≤ h * h := by norm_num; nlinarith
    norm_num at this
    nlinarith
  choose! g hg0 hg using key
  have hc : ContinuousOn lateEdgeSlope (Set.Icc 0 switchA) :=
    fun u hu => (hg u hu).continuousAt.continuousWithinAt
  exact ⟨hc, monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc
    (fun u hu => (hg u (interior_subset hu)).hasDerivWithinAt)
    fun u hu => hg0 u (interior_subset hu)⟩

theorem late_edgeSlope_pos {u : ℝ} (hu : u ∈ Set.Icc 0 switchA) : 0 < lateEdgeSlope u := by
  have hu1 := late_lt_one hu
  have hj : lateRootSlope u < 0 := late_root_deriv_neg hu1
  have h1 := div_neg_of_neg_of_pos hj (late_rate_pos hu1)
  exact div_pos (by linarith [late_root_gt hu1]) (Real.sqrt_pos.2 (late_time_pos u))

theorem late_edgeSlope_switchA : lateEdgeSlope switchA < switchD := by
  have ha := switchA_bounds
  have hb := switchB_bounds
  have hd := switchD_bounds.1
  have hh := (late_rate_bounds late_switchA_mem).1
  norm_num at ha hb hd hh
  rw [lateEdgeSlope, late_time_switchA, Real.sqrt_one, div_one, lateRootSlope, late_root_switchA]
  have h1 : -0.63 ≤ (switchA * switchB - 1) / (switchB ^ 2 - 1) := by
    rw [le_div_iff₀ (by nlinarith)]
    norm_num
    nlinarith
  have h2 : -0.2 ≤ (switchA * switchB - 1) / (switchB ^ 2 - 1) / lateRate switchA := by
    rw [le_div_iff₀ (by linarith)]
    norm_num at h1 ⊢
    linarith
  norm_num at h2
  linarith

theorem late_hasDerivWithinAt_upperEdge {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    HasDerivWithinAt upperEdge (lateEdgeSlope (lateBoundary t)) (Set.Icc 1 lateHorizon) t := by
  have ht0 : 0 < t := one_pos.trans_le ht.1
  have hs := Real.sqrt_pos.2 ht0
  have hu := late_lt_one (lateBoundary_mem ht)
  have hh := late_rate_pos hu
  have hd : HasDerivAt tangencyRoot (lateRootSlope (lateBoundary t)) (lateBoundary t) :=
    late_hasDerivAt_root hu
  have h1 := (Real.hasDerivAt_sqrt ht0.ne').hasDerivWithinAt.mul
    (hd.comp_hasDerivWithinAt t (late_hasDerivWithinAt_boundary ht))
  refine (h1.congr (fun x hx => late_upperEdge hx) (late_upperEdge ht)).congr_deriv ?_
  rw [lateEdgeSlope, late_time_boundary ht]
  have hq := Real.sq_sqrt ht0.le
  simp only [Function.comp_apply]
  set s := √t
  rw [← hq]
  field_simp
  ring

/-- The slope of `R` on the late phase: positive, nonincreasing and below `d`. -/
theorem exists_edgeSlope : ∃ R' : ℝ → ℝ, ContinuousOn R' (Set.Icc 1 lateHorizon) ∧
    AntitoneOn R' (Set.Icc 1 lateHorizon) ∧ (∀ t ∈ Set.Icc 1 lateHorizon, 0 < R' t) ∧
    R' 1 < switchD ∧ ∀ t ∈ Set.Icc 1 lateHorizon,
      HasDerivWithinAt upperEdge (R' t) (Set.Icc 1 lateHorizon) t := by
  refine ⟨fun t => lateEdgeSlope (lateBoundary t),
    late_edgeSlope_monotoneOn.1.comp late_boundary_continuousOn fun _ => lateBoundary_mem,
    fun s hs t ht hst => late_edgeSlope_monotoneOn.2 (lateBoundary_mem ht) (lateBoundary_mem hs)
      (lateBoundary_strictAntiOn.antitoneOn hs ht hst),
    fun t ht => late_edgeSlope_pos (lateBoundary_mem ht), ?_,
    fun t => late_hasDerivWithinAt_upperEdge⟩
  simp only [lateBoundary_one]
  exact late_edgeSlope_switchA

theorem late_switchD_pos : 0 < switchD := by
  have := switchD_bounds.1
  norm_num at this
  linarith

theorem late_switchC_pos : 0 < switchC := by
  have := switchC_bounds.1
  norm_num at this
  linarith

/-- `0 ≤ R(v) - R(s) ≤ d (v - s)` for `s ≤ v ≤ S`. -/
theorem late_upperEdge_sub {s v : ℝ} (hv : s ≤ v) (hS : v ≤ lateHorizon) :
    0 ≤ upperEdge v - upperEdge s ∧ upperEdge v - upperEdge s ≤ switchD * (v - s) := by
  obtain ⟨R', -, hanti, hpos, h1, hd⟩ := exists_edgeSlope
  have hd0 := late_switchD_pos
  have early : ∀ s v : ℝ, s ≤ v → v ≤ 1 →
      0 ≤ upperEdge v - upperEdge s ∧ upperEdge v - upperEdge s ≤ switchD * (v - s) := by
    intro s v hv h
    rw [upperEdge_early h, upperEdge_early (hv.trans h)]
    constructor <;> nlinarith
  have hc : ContinuousOn upperEdge (Set.Icc 1 lateHorizon) :=
    fun t ht => (hd t ht).continuousWithinAt
  have hmono : MonotoneOn upperEdge (Set.Icc 1 lateHorizon) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
      fun t ht => (hpos t (interior_subset ht)).le
  have hmono' : MonotoneOn (fun t => switchD * t - upperEdge t) (Set.Icc 1 lateHorizon) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((continuous_const_mul switchD).continuousOn.sub hc)
      (fun t ht => ((hasDerivAt_const_mul switchD).hasDerivWithinAt).sub
        ((hd t (interior_subset ht)).mono interior_subset))
      fun t ht => by
        have ht := interior_subset ht
        have := hanti (Set.left_mem_Icc.2 lateHorizon_gt.le) ht ht.1
        linarith
  have late : ∀ s v : ℝ, 1 ≤ s → s ≤ v → v ≤ lateHorizon →
      0 ≤ upperEdge v - upperEdge s ∧ upperEdge v - upperEdge s ≤ switchD * (v - s) := by
    intro s v h1 h2 h3
    have a1 := hmono ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
    have a2 := hmono' ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2
    simp only at a2
    constructor <;> linarith
  rcases le_total v 1 with h | h
  · exact early s v hv h
  rcases le_total 1 s with h' | h'
  · exact late s v h' hv hS
  have a := early s 1 h' le_rfl
  have b := late 1 v le_rfl h hS
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem upperEdge_monotoneOn : MonotoneOn upperEdge (Set.Icc 0 lateHorizon) :=
  fun _ _ _ hv h => sub_nonneg.1 (late_upperEdge_sub h hv.2).1

/-- A function whose increments over `s ≤ v` have size at most `K (v - s)` is `K`-Lipschitz. -/
theorem late_lipschitz_of_le {f : ℝ → ℝ} {I : Set ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ s ∈ I, ∀ v ∈ I, s ≤ v → |f v - f s| ≤ K * (v - s)) :
    LipschitzOnWith (NNReal.mk K hK) f I := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs v hv => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mk]
  rcases le_total s v with h' | h'
  · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 h')]
    exact h s hs v hv h'
  · rw [abs_of_nonneg (sub_nonneg.2 h')]
    exact h v hv s hs h'

theorem upperEdge_lipschitz :
    ∃ Kr : NNReal, LipschitzOnWith Kr upperEdge (Set.Icc 0 lateHorizon) :=
  ⟨NNReal.mk switchD late_switchD_pos.le, late_lipschitz_of_le _ fun s _ v hv h => by
    obtain ⟨h1, h2⟩ := late_upperEdge_sub h hv.2
    rwa [abs_of_nonneg h1]⟩

theorem late_switchC_le_upperEdge {t : ℝ} (ht : t ∈ Set.Icc 0 lateHorizon) :
    switchC ≤ upperEdge t := by
  have := upperEdge_monotoneOn (Set.left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  rwa [upperEdge_early zero_le_one, mul_zero, add_zero] at this

end AmericanPutPremiumCalibratedNearExpiry
