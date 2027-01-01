/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.EarlyChecksAux6

/-!
# The potential is nonnegative

`earlyQ t x ≥ 0` for `0.45 ≤ t ≤ 1` and `0 ≤ x ≤ c + d t`. For `x ≤ a` the potential decreases in
time to a nonnegative value at time `1`. For `x ≥ 0.43` it increases in time from a nonnegative
value, at time `0.45` or at the time when the edge reaches `x`. Between `a` and `0.43` it is bounded
below by interval arithmetic and, near `(1, a)`, by a second-order expansion.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- `earlyQ 1 x ≥ 0` for `x ≤ a`. -/
theorem ck_earlyQ_one_nonneg_left {x : ℝ} (hx : x ≤ switchA) : 0 ≤ earlyQ 1 x := by
  have hac : switchA < switchC := by
    have h1 := switchA_bounds.2
    have h2 := switchC_bounds.1
    norm_num at h1 h2
    linarith
  have hM : ∀ y ≤ switchA, 0 ≤ earlyM 1 y := fun y hy => by
    have hanti : AntitoneOn (earlyM 1) (Set.Iic switchA) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun y _ => (hasDerivAt_earlyM one_pos y).continuousAt.continuousWithinAt)
        (fun y _ => (hasDerivAt_earlyM one_pos y).differentiableAt.differentiableWithinAt)
        fun y hy => ?_
      have hy' : y ∈ Set.Iic switchA := interior_subset hy
      rw [(hasDerivAt_earlyM one_pos y).deriv, earlyGap, frozenDensity,
        ite_eq_left ((Set.mem_Iic.1 hy').trans hac.le), sub_zero]
      exact neg_nonpos.2 (gaussDensity_pos one_pos y).le
    have := hanti hy (Set.mem_Iic.2 le_rfl) hy
    rwa [ck_earlyM_one] at this
  have hanti : AntitoneOn (earlyQ 1) (Set.Iic switchA) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic _)
      (fun y _ => (hasDerivAt_earlyQ one_pos y).continuousAt.continuousWithinAt)
      (fun y _ => (hasDerivAt_earlyQ one_pos y).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [(hasDerivAt_earlyQ one_pos y).deriv]
    have hy' : y ∈ Set.Iic switchA := interior_subset hy
    exact neg_nonpos.2 (hM y hy')
  have := hanti hx (Set.mem_Iic.2 le_rfl) hx
  rwa [ck_earlyQ_one] at this

/-- `earlyQ 0.45 x ≥ 0` for `c ≤ x ≤ c + 0.45 d`. -/
theorem ck_earlyQ_start_nonneg {x : ℝ} (hx : switchC ≤ x) (hxR : x ≤ switchC + switchD * 0.45) :
    0 ≤ earlyQ 0.45 x := by
  have ht : (0 : ℝ) < 0.45 := by norm_num
  have m1 : AntitoneOn (earlyM 0.45) (Set.Icc switchC (switchC + switchD * 0.45)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y _ => (hasDerivAt_earlyM ht y).continuousAt.continuousWithinAt)
      (fun y _ => (hasDerivAt_earlyM ht y).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hasDerivAt_earlyM ht y).deriv]
    exact neg_nonpos.2 (check_no_deficit y hy)
  have m2 : AntitoneOn (earlyQ 0.45) (Set.Icc switchC (switchC + switchD * 0.45)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y _ => (hasDerivAt_earlyQ ht y).continuousAt.continuousWithinAt)
      (fun y _ => (hasDerivAt_earlyQ ht y).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hasDerivAt_earlyQ ht y).deriv]
    have := m1 ⟨hy.1.le, hy.2.le⟩ ⟨hx.trans hxR, le_rfl⟩ hy.2.le
    rw [earlyM_edge ht] at this
    exact neg_nonpos.2 this
  have := m2 ⟨hx, hxR⟩ ⟨hx.trans hxR, le_rfl⟩ hxR
  rwa [earlyQ_edge ht] at this

/-- `earlyQ s x ≤ earlyQ t x` for `0.45 ≤ s ≤ t ≤ 1` and `0.43 ≤ x ≤ c + d s`. -/
theorem ck_earlyQ_mono_right {s t x : ℝ} (hs : 0.45 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hx : 0.43 ≤ x)
    (hxR : x ≤ switchC + switchD * s) : earlyQ s x ≤ earlyQ t x := by
  have hpos : ∀ z, 0.45 ≤ z → (0 : ℝ) < z := fun z hz => lt_of_lt_of_le (by norm_num) hz
  have m : MonotoneOn (fun z => earlyQ z x) (Set.Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hz => (hasDerivAt_earlyQ_time
        (hpos z (hs.trans hz.1)) x).continuousAt.continuousWithinAt)
      (fun z hz => (hasDerivAt_earlyQ_time
        (hpos z (hs.trans (interior_subset hz).1)) x).differentiableAt.differentiableWithinAt)
      fun z hz => ?_
    have hz' := interior_subset hz
    rw [(hasDerivAt_earlyQ_time (hpos z (hs.trans hz'.1)) x).deriv]
    refine neg_nonneg.2 (ck_earlyE_nonpos_right (hs.trans hz'.1) (hz'.2.trans ht) hx (hxR.trans ?_))
    have := mul_le_mul_of_nonneg_left hz'.1 switchD_pos.le
    linarith
  exact m ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst

theorem check_Q_nonneg : ∀ t ∈ Set.Icc (0.45 : ℝ) 1, ∀ x ∈ Set.Icc 0 (switchC + switchD * t),
    0 ≤ earlyQ t x := by
  intro t ht x hx
  have hd := switchD_pos
  have hpos : ∀ z, 0.45 ≤ z → (0 : ℝ) < z := fun z hz => lt_of_lt_of_le (by norm_num) hz
  rcases le_total x switchA with hxa | hxa
  · have m : AntitoneOn (fun z => earlyQ z x) (Set.Icc t 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun z hz => (hasDerivAt_earlyQ_time
          (hpos z (ht.1.trans hz.1)) x).continuousAt.continuousWithinAt)
        (fun z hz => (hasDerivAt_earlyQ_time
          (hpos z (ht.1.trans (interior_subset hz).1)) x).differentiableAt.differentiableWithinAt)
        fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(hasDerivAt_earlyQ_time (hpos z (ht.1.trans hz.1.le)) x).deriv]
      exact neg_nonpos.2 (ck_earlyE_nonneg_left (ht.1.trans hz.1.le) hz.2 hx.1 hxa)
    exact (ck_earlyQ_one_nonneg_left hxa).trans (m ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2)
  rcases le_total x 0.43 with hx1 | hx1
  · have ha := switchA_bounds.1
    norm_num at ha
    rcases le_total t 0.9 with h | h
    · exact (ck_earlyQ_pos_box ht.1 h (by norm_num; linarith) hx1).le
    · rcases le_total x 0.36 with h2 | h2
      · exact ck_earlyQ_nonneg_corner h ht.2 hxa h2
      · exact (ck_earlyQ_pos_box_late h ht.2 h2 hx1).le
  · rcases le_total x (switchC + switchD * 0.45) with h | h
    · refine (ck_earlyQ_start_nonneg ?_ h).trans (ck_earlyQ_mono_right le_rfl ht.1 ht.2 hx1 h)
      have h2 := switchC_bounds.2
      norm_num at h2 hx1
      linarith
    · have h2 : 0.45 ≤ (x - switchC) / switchD := by
        rw [le_div_iff₀ hd]
        linarith
      have h3 : (x - switchC) / switchD ≤ t := by
        rw [div_le_iff₀ hd]
        linarith [hx.2]
      have e : switchC + switchD * ((x - switchC) / switchD) = x := by
        rw [mul_div_cancel₀ _ hd.ne']
        ring
      have h4 := ck_earlyQ_mono_right h2 h3 ht.2 hx1 e.ge
      have h5 := earlyQ_edge (hpos _ h2)
      rw [e] at h5
      rwa [h5] at h4

end AmericanPutPremiumCalibratedNearExpiry
