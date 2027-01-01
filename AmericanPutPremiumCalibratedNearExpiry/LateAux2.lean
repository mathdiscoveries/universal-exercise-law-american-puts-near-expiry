/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.LateAux
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The late clock and its inverse

The rate `h` satisfies `3.3 < h < 4.5` on `[0, a]`. The function `t(u) = exp (∫_u^a h)` satisfies
`t' = -h t`. It is a strictly decreasing bijection from `[0, a]` onto `[1, S]`, and `S ≤ 5`. Its
inverse `lateBoundary` is continuous on `[1, S]`, with derivative `-1 / (t h(u(t)))`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem late_rate_pos {u : ℝ} (hu : u < 1) : 0 < lateRate u := by
  have h1 := late_root_gt hu
  have h2 : 0 < 1 / tangencyRoot u := by positivity
  rw [lateRate]
  linarith

/-- `v h(u) = 2 (1 + v (v - u))` with `v = η(u)`. -/
theorem late_root_mul_rate {u : ℝ} (hu : u < 1) :
    tangencyRoot u * lateRate u = 2 * (1 + tangencyRoot u * (tangencyRoot u - u)) := by
  have h1 : tangencyRoot u ≠ 0 := by linarith [late_root_gt hu]
  rw [lateRate]
  field_simp
  ring

theorem late_hasDerivAt_rate {u : ℝ} (hu : u < 1) :
    HasDerivAt lateRate (2 * ((u * tangencyRoot u - 1) / (tangencyRoot u ^ 2 - 1) +
      -((u * tangencyRoot u - 1) / (tangencyRoot u ^ 2 - 1)) / tangencyRoot u ^ 2 - 1)) u := by
  have h1 : tangencyRoot u ≠ 0 := by linarith [late_root_gt hu]
  have h2 := late_hasDerivAt_root hu
  have h3 := ((h2.add (h2.inv h1)).sub (hasDerivAt_id u)).const_mul 2
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp [lateRate]

theorem late_rate_continuousOn : ContinuousOn lateRate (Set.Iio 1) :=
  fun _ hu => (late_hasDerivAt_rate hu).continuousAt.continuousWithinAt

/-- `3.3 < h(u) < 4.5` for `0 ≤ u ≤ a`. -/
theorem late_rate_bounds {u : ℝ} (hu : u ∈ Set.Icc 0 switchA) :
    3.3 < lateRate u ∧ lateRate u < 4.5 := by
  obtain ⟨h1, h2⟩ := late_root_bounds hu
  have h3 := switchA_bounds.2
  have h4 := late_root_mul_rate (late_lt_one hu)
  obtain ⟨h5, h6⟩ := hu
  norm_num at h1 h2 h3 ⊢
  set v := tangencyRoot u
  constructor
  · by_contra! hc
    nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ v by linarith),
      mul_nonneg (show 0 ≤ v by linarith) (show 0 ≤ switchA - u by linarith)]
  · by_contra! hc
    nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ v by linarith),
      mul_nonneg (show 0 ≤ v by linarith) h5]

theorem late_rate_intervalIntegrable {u w : ℝ} (hu : u < 1) (hw : w < 1) :
    IntervalIntegrable lateRate volume u w :=
  (late_rate_continuousOn.mono fun _ hx => hx.2.trans_lt (max_lt hu hw)).intervalIntegrable

theorem late_time_pos (u : ℝ) : 0 < lateTime u := Real.exp_pos _

/-- `t' = -h t`. -/
theorem late_hasDerivAt_time {u : ℝ} (hu : u < 1) :
    HasDerivAt lateTime (-lateRate u * lateTime u) u := by
  have h1 := intervalIntegral.integral_hasDerivAt_left
    (late_rate_intervalIntegrable hu (late_lt_one late_switchA_mem))
    (late_rate_continuousOn.stronglyMeasurableAtFilter isOpen_Iio u hu)
    (late_hasDerivAt_rate hu).continuousAt
  rw [mul_comm]
  exact h1.exp

theorem late_time_strictAntiOn : StrictAntiOn lateTime (Set.Iio 1) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Iio 1)
    (fun _ hu => (late_hasDerivAt_time hu).continuousAt.continuousWithinAt)
    (fun _ hu => (late_hasDerivAt_time
      (interior_subset (s := Set.Iio (1 : ℝ)) hu)).hasDerivWithinAt)
    fun u hu => by
      have := mul_pos (late_rate_pos (interior_subset (s := Set.Iio (1 : ℝ)) hu)) (late_time_pos u)
      linarith

theorem late_time_strictAntiOn_Icc : StrictAntiOn lateTime (Set.Icc 0 switchA) :=
  late_time_strictAntiOn.mono fun _ hu => late_lt_one hu

theorem late_time_continuousOn : ContinuousOn lateTime (Set.Icc 0 switchA) :=
  fun _ hu => (late_hasDerivAt_time (late_lt_one hu)).continuousAt.continuousWithinAt

theorem late_time_switchA : lateTime switchA = 1 := by simp [lateTime]

theorem lateHorizon_gt : 1 < lateHorizon := by
  have h := switchA_bounds.1
  norm_num at h
  have := late_time_strictAntiOn_Icc late_zero_mem late_switchA_mem (by linarith)
  rwa [late_time_switchA] at this

theorem lateHorizon_le : lateHorizon ≤ 5 := by
  have ha := switchA_bounds.2
  have hle : ∫ z in (0 : ℝ)..switchA, lateRate z ≤ ∫ _ in (0 : ℝ)..switchA, (4.5 : ℝ) :=
    intervalIntegral.integral_mono_on late_switchA_mem.1
      (late_rate_intervalIntegrable one_pos (late_lt_one late_switchA_mem))
      intervalIntegrable_const fun x hx => (late_rate_bounds hx).2.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have h2 : ∫ z in (0 : ℝ)..switchA, lateRate z ≤ 3 / 2 := by
    norm_num at ha hle ⊢
    linarith
  have h3 : lateHorizon ≤ Real.exp (3 / 2) := Real.exp_le_exp.2 h2
  have h4 : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have h5 := Real.exp_one_lt_d9
  have h6 : Real.exp 1 ^ 3 ≤ 2.72 ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h5 ⊢; linarith) 3
  refine h3.trans (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
  rw [h4]
  norm_num at h6 ⊢
  linarith

theorem late_time_mem {u : ℝ} (hu : u ∈ Set.Icc 0 switchA) :
    lateTime u ∈ Set.Icc 1 lateHorizon := by
  constructor
  · rw [← late_time_switchA]
    exact late_time_strictAntiOn_Icc.antitoneOn hu late_switchA_mem hu.2
  · exact late_time_strictAntiOn_Icc.antitoneOn late_zero_mem hu hu.1

theorem late_time_bijOn : Set.BijOn lateTime (Set.Icc 0 switchA) (Set.Icc 1 lateHorizon) := by
  refine ⟨fun _ => late_time_mem, late_time_strictAntiOn_Icc.injOn, ?_⟩
  have := intermediate_value_Icc' late_switchA_mem.1 late_time_continuousOn
  rwa [late_time_switchA] at this

theorem late_boundary_time {u : ℝ} (hu : u ∈ Set.Icc 0 switchA) :
    lateBoundary (lateTime u) = u := by
  have : {w | w ∈ Set.Icc 0 switchA ∧ lateTime u ≤ lateTime w} = Set.Icc 0 u := by
    ext w
    constructor
    · exact fun h => ⟨h.1.1, (late_time_strictAntiOn_Icc.le_iff_ge hu h.1).1 h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.trans hu.2⟩,
        late_time_strictAntiOn_Icc.antitoneOn ⟨h.1, h.2.trans hu.2⟩ hu h.2⟩
  rw [lateBoundary, this, csSup_Icc hu.1]

theorem lateBoundary_mem {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    lateBoundary t ∈ Set.Icc 0 switchA := by
  obtain ⟨u, hu, rfl⟩ := late_time_bijOn.surjOn ht
  rwa [late_boundary_time hu]

theorem late_time_boundary {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    lateTime (lateBoundary t) = t := by
  obtain ⟨u, hu, rfl⟩ := late_time_bijOn.surjOn ht
  rw [late_boundary_time hu]

theorem lateBoundary_one : lateBoundary 1 = switchA := by
  rw [← late_time_switchA, late_boundary_time late_switchA_mem]

theorem lateBoundary_horizon : lateBoundary lateHorizon = 0 := late_boundary_time late_zero_mem

theorem lateBoundary_strictAntiOn : StrictAntiOn lateBoundary (Set.Icc 1 lateHorizon) := by
  intro s hs t ht hst
  rw [← late_time_boundary hs, ← late_time_boundary ht] at hst
  exact (late_time_strictAntiOn_Icc.lt_iff_gt (lateBoundary_mem hs) (lateBoundary_mem ht)).1 hst

/-- `lateBoundary` is `1`-Lipschitz on `[1, S]`. -/
theorem late_boundary_lipschitz : LipschitzOnWith 1 lateBoundary (Set.Icc 1 lateHorizon) := by
  have hanti : AntitoneOn (fun u => lateTime u + u) (Set.Icc 0 switchA) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (late_time_continuousOn.add continuousOn_id) (fun u hu => ?_) fun u hu => ?_
    · exact ((late_hasDerivAt_time (late_lt_one (interior_subset hu))).add
        (hasDerivAt_id u)).differentiableAt.differentiableWithinAt
    · have hu := interior_subset hu
      have hd : HasDerivAt (fun u => lateTime u + u) (-lateRate u * lateTime u + 1) u :=
        (late_hasDerivAt_time (late_lt_one hu)).add (hasDerivAt_id u)
      rw [hd.deriv]
      have h1 := (late_rate_bounds hu).1
      have h2 := (late_time_mem hu).1
      norm_num at h1
      nlinarith
  have key : ∀ s ∈ Set.Icc 1 lateHorizon, ∀ t ∈ Set.Icc 1 lateHorizon, s ≤ t →
      |lateBoundary s - lateBoundary t| ≤ |s - t| := by
    intro s hs t ht hst
    have h1 := lateBoundary_strictAntiOn.antitoneOn hs ht hst
    have h2 := hanti (lateBoundary_mem ht) (lateBoundary_mem hs) h1
    simp only [late_time_boundary hs, late_time_boundary ht] at h2
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total s t with h | h
  · exact key s hs t ht h
  · rw [abs_sub_comm, abs_sub_comm s]
    exact key t ht s hs h

theorem late_boundary_continuousOn : ContinuousOn lateBoundary (Set.Icc 1 lateHorizon) :=
  late_boundary_lipschitz.continuousOn

/-- `u'(t) = -1 / (t h(u(t)))` on `[1, S]`. -/
theorem late_hasDerivWithinAt_boundary {t : ℝ} (ht : t ∈ Set.Icc 1 lateHorizon) :
    HasDerivWithinAt lateBoundary (-1 / (t * lateRate (lateBoundary t)))
      (Set.Icc 1 lateHorizon) t := by
  have hu := late_lt_one (lateBoundary_mem ht)
  have hd := late_hasDerivAt_time hu
  rw [late_time_boundary ht] at hd
  have hh := late_rate_pos hu
  have ht0 : 0 < t := one_pos.trans_le ht.1
  have hne : -lateRate (lateBoundary t) * t ≠ 0 := by
    have := mul_pos hh ht0
    linarith
  have h1 : HasFDerivWithinAt lateTime
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne) : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ)
      Set.univ (lateBoundary t) := by
    rw [hasFDerivWithinAt_univ]
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  have h2 : Tendsto lateBoundary (𝓝[Set.Icc 1 lateHorizon] t) (𝓝[Set.univ] (lateBoundary t)) := by
    rw [nhdsWithin_univ]
    exact late_boundary_continuousOn t ht
  have h3 := HasFDerivWithinAt.of_local_left_inverse h2 h1 ht
    (eventually_nhdsWithin_of_forall fun x hx => late_time_boundary hx)
  convert h3.hasDerivWithinAt using 1
  simp [ContinuousLinearEquiv.unitsEquivAut]
  field_simp

end AmericanPutPremiumCalibratedNearExpiry
