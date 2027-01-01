/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.EarlyChecksAux3

/-!
# The potential near time `1`

At `(1, a)` both `earlyQ` and `earlyM` vanish. Lower bounds for `earlyQ t a`, for the slope and for
the second derivative give `earlyQ t x ≥ 0` for `0.9 ≤ t ≤ 1` and `a ≤ x ≤ 0.36`, and
`earlyQ t a < earlyQ t (a + 0.28 (1 - t))` for `0.94 ≤ t < 1`. For `0.76 ≤ t ≤ 0.94` the last
inequality is a direct interval computation.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem ck_frozenS_left : (switchA - switchC) / switchD ≤ 0 := by
  have h1 := switchA_bounds.2
  have h2 := switchC_bounds.1
  norm_num at h1 h2
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) switchD_pos.le

theorem ck_earlyM_one : earlyM 1 switchA = 0 := by
  have h := lineMass_one
  have h0 : frozenMass ((switchA - switchC) / switchD) = 0 := by
    rw [frozenMass, ite_eq_left ck_frozenS_left]
  rw [earlyM, h0, frozenMass, ite_eq_right (not_le.2 one_pos), Real.sqrt_one, div_one, div_one,
    mul_one, switchC_add_switchD, h, stdCdf_neg, stdCdf_neg]
  ring

theorem ck_earlyQ_one : earlyQ 1 switchA = 0 := by
  have h := frozenMoment_one
  have h0 : frozenMoment ((switchA - switchC) / switchD) = 0 := by
    rw [frozenMoment, ite_eq_left ck_frozenS_left]
  rw [earlyQ, h0, h, ck_earlyM_one, Real.sqrt_one, div_one, div_one, mul_one, switchC_add_switchD]
  ring

/-! ### Mean values -/

/-- The mean value theorem in `x` and then in `t`. -/
theorem ck_early_two_step {T X : Iv} (hT : 0 < T.lo) {t x t₀ x₀ : ℝ} (ht : T.Has t) (hx : X.Has x)
    (ht₀ : T.Has t₀) (hx₀ : X.Has x₀) : ∃ s z, T.Has s ∧ X.Has z ∧
      earlyQ t x = earlyQ t₀ x₀ - earlyE s x₀ * (t - t₀) - earlyM t z * (x - x₀) := by
  obtain ⟨z, hz, e1⟩ := Iv.ck_mean_value (f := earlyQ t) (f' := fun z => -earlyM t z)
    (fun y _ => hasDerivAt_earlyQ (ht.pos hT) y) hx hx₀
  obtain ⟨s, hs, e2⟩ := Iv.ck_mean_value (f := fun s => earlyQ s x₀) (f' := fun s => -earlyE s x₀)
    (fun y hy => hasDerivAt_earlyQ_time (hy.pos hT) x₀) ht ht₀
  refine ⟨s, z, hs, hz, ?_⟩
  rw [e1, e2]
  ring

/-- Second-order lower bound for `earlyQ t x` at `x ≥ a` if `earlyGap t ≥ δ` on `[a, x]`. -/
theorem ck_earlyQ_taylor {t x δ : ℝ} (ht : 0 < t) (hx : switchA ≤ x)
    (hD : ∀ y ∈ Set.Icc switchA x, δ ≤ earlyGap t y) :
    earlyQ t switchA - earlyM t switchA * (x - switchA) + δ / 2 * (x - switchA) ^ 2 ≤
      earlyQ t x := by
  have hs : ∀ y, HasDerivAt (fun y => y - switchA) 1 y := fun y => (hasDerivAt_id y).sub_const _
  have h1 : ∀ y, HasDerivAt (fun y => earlyM t switchA - earlyM t y - δ * (y - switchA))
      (earlyGap t y - δ) y := fun y => by
    refine (((hasDerivAt_earlyM ht y).const_sub _).fun_sub ((hs y).const_mul δ)).congr_deriv ?_
    ring
  have h2 : ∀ y, HasDerivAt (fun y => earlyQ t y + earlyM t switchA * (y - switchA) -
      δ / 2 * (y - switchA) ^ 2) (earlyM t switchA - earlyM t y - δ * (y - switchA)) y :=
    fun y => by
      refine (((hasDerivAt_earlyQ ht y).fun_add ((hs y).const_mul _)).fun_sub
        (((hs y).fun_pow 2).const_mul _)).congr_deriv ?_
      push_cast
      ring
  have m1 : MonotoneOn (fun y => earlyM t switchA - earlyM t y - δ * (y - switchA))
      (Set.Icc switchA x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ => (h1 y).continuousAt.continuousWithinAt)
      (fun y _ => (h1 y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(h1 y).deriv, sub_nonneg]
    exact hD y (interior_subset hy)
  have m2 : MonotoneOn (fun y => earlyQ t y + earlyM t switchA * (y - switchA) -
      δ / 2 * (y - switchA) ^ 2) (Set.Icc switchA x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ => (h2 y).continuousAt.continuousWithinAt)
      (fun y _ => (h2 y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    have hy' := interior_subset hy
    rw [(h2 y).deriv]
    have := m1 ⟨le_rfl, hx⟩ hy' hy'.1
    simp only [sub_self, mul_zero] at this
    exact this
  have := m2 ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  linarith

/-- For `y ≤ c + d s₁` with `0 < s₁ ≤ c²` the frozen density at `y` is at most the normal density
with variance `s₁` at `c`. -/
theorem ck_frozenDensity_le {y s₁ : ℝ} (h0 : 0 < s₁) (h1 : s₁ ≤ switchC ^ 2)
    (hy : y ≤ switchC + switchD * s₁) : frozenDensity y ≤ gaussDensity s₁ switchC := by
  rcases le_or_gt y switchC with h | h
  · rw [frozenDensity, ite_eq_left h]
    exact (gaussDensity_pos h0 _).le
  · rw [ck_frozenDensity_of_lt h]
    have hs : 0 < (y - switchC) / switchD := div_pos (by linarith) switchD_pos
    have h2 : (y - switchC) / switchD ≤ s₁ := by
      rw [div_le_iff₀ switchD_pos]
      linarith
    refine le_trans ?_ (ck_density_mono_time hs h2 h1)
    rw [gaussDensity_exp hs, gaussDensity_exp hs]
    have := switchC_pos
    gcongr

/-! ### Interval versions -/

namespace Iv

/-- Enclosure of `earlyE t x`. -/
def ckEI (T X : Iv) : Iv := ((ckDensI T (ckEdgeR T)).mul (ckGI T X)).mul (rat 1 2)

theorem ck_has_eI {T X : Iv} {t x : ℝ} (ht : T.Has t) (hx : X.Has x) (h1 : ckPosB T = true)
    (h2 : ckGB T X = true) : (ckEI T X).Has (earlyE t x) := by
  rw [ck_earlyE_eq (ht.ck_pos_of h1)]
  exact ((ck_has_densI ht (ck_has_edgeR ht) h1).mul (ck_has_gI ht hx h2)).mul ck_has_half

/-- `K < p_t(R(t))` is verified on the cell. -/
def ckEdgeOk (K T : Iv) : Bool := ckPosB T && decide (K.hi < (ckDensI T (ckEdgeR T)).lo)

/-- `K` is verified to be less than the time derivative of `earlyM t a` on the cell. -/
def ckSlopeOk (K T : Iv) : Bool := (ckPosB T && decide (0 < ((rat 2 1).mul T).lo)) &&
  decide (K.hi < (((ckCA.mul (ckDensI T ckCA)).sub ((ckEdgeR T).mul (ckDensI T (ckEdgeR T)))).div
    ((rat 2 1).mul T)).lo)

theorem ck_edgeOk_sound {K : Iv} {k : ℝ} (hk : K.Has k) (T : Iv) (h : ckEdgeOk K T = true) (t : ℝ)
    (ht : T.Has t) : k < gaussDensity t (switchC + switchD * t) := by
  simp only [ckEdgeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact hk.lt (ck_has_densI ht (ck_has_edgeR ht) h.1) h.2

theorem ck_slopeOk_sound {K : Iv} {k : ℝ} (hk : K.Has k) (T : Iv) (h : ckSlopeOk K T = true) (t : ℝ)
    (ht : T.Has t) : k < (switchA * gaussDensity t switchA -
      (switchC + switchD * t) * gaussDensity t (switchC + switchD * t)) / (2 * t) := by
  simp only [ckSlopeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact hk.lt (((ck_has_cA.mul (ck_has_densI ht ck_has_cA h1)).sub ((ck_has_edgeR ht).mul
    (ck_has_densI ht (ck_has_edgeR ht) h1))).div (ck_has_two.mul ht) h2) h3

theorem ck_comp_edge : ckGrid (ckBisect (ckEdgeOk (rat 155 1000)) 5) 20 18 1 = true := by
  decide +kernel
theorem ck_comp_slope : ckGrid (ckBisect (ckSlopeOk (rat (-49) 1000)) 5) 20 18 1 = true := by
  decide +kernel
theorem ck_comp_slope_late : ckGrid (ckBisect (ckSlopeOk (rat (-475) 10000)) 5) 50 47 2 = true := by
  decide +kernel

/-- The gap is verified to exceed `K` on a cell to the left of `c + d s₁`. -/
def ckGapGt (K T Y S : Iv) : Bool := (ckPosB T && ckPosB S) &&
    ((decide (S.hi ≤ (ckCC.mul ckCC).lo) &&
  decide (Y.hi ≤ (ckEdgeR S).lo)) && decide (K.hi < ((ckDensI T Y).sub (ckDensI S ckCC)).lo))

theorem ck_gapGt_sound {K T Y S : Iv} {k t y s₁ : ℝ} (hk : K.Has k) (hs : S.Has s₁)
    (h : ckGapGt K T Y S = true) (ht : T.Has t) (hy : Y.Has y) : k < earlyGap t y := by
  simp only [ckGapGt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  have h6 := hk.lt ((ck_has_densI ht hy h1).sub (ck_has_densI hs ck_has_cC h2)) h5
  have h7 := ck_frozenDensity_le (hs.ck_pos_of h2)
    (by rw [pow_two]; exact hs.le (ck_has_cC.mul ck_has_cC) h3) (hy.le (ck_has_edgeR hs) h4)
  rw [earlyGap]
  linarith

theorem ck_comp_gap_corner : ckGapGt (rat 32 100) ⟨(rat 90 100).lo, (rat 100 100).hi⟩
    ⟨(rat 333 1000).lo, (rat 360 1000).hi⟩ (rat 137 10000) = true := by decide +kernel
theorem ck_comp_gap_late : ckGapGt (rat 37 100) ⟨(rat 94 100).lo, (rat 100 100).hi⟩
    ⟨(rat 333 1000).lo, (rat 350 1000).hi⟩ (rat 4 1000) = true := by decide +kernel

end Iv

/-! ### Bounds along `x = a` -/

theorem ck_hasDerivAt_one_sub_sq (k t : ℝ) :
    HasDerivAt (fun t : ℝ => k * (1 - t) ^ 2) (-(2 * k * (1 - t))) t := by
  refine ((((hasDerivAt_id t).const_sub 1).fun_pow 2).const_mul k).congr_deriv ?_
  simp only [id]
  push_cast
  ring

/-- `earlyQ t a ≥ 0.0054 (1 - t)²` for `0.9 ≤ t ≤ 1`. -/
theorem ck_earlyQ_left_ge {t : ℝ} (h0 : 0.9 ≤ t) (h1 : t ≤ 1) :
    0.0054 * (1 - t) ^ 2 ≤ earlyQ t switchA := by
  have hpos : ∀ s, 0.9 ≤ s → (0 : ℝ) < s := fun s hs => lt_of_lt_of_le (by norm_num) hs
  have hd : ∀ s, 0.9 ≤ s → HasDerivAt (fun s => earlyQ s switchA - 0.0054 * (1 - s) ^ 2)
      (-earlyE s switchA - -(2 * 0.0054 * (1 - s))) s := fun s hs =>
    (hasDerivAt_earlyQ_time (hpos s hs) switchA).fun_sub (ck_hasDerivAt_one_sub_sq _ s)
  have hanti : AntitoneOn (fun s => earlyQ s switchA - 0.0054 * (1 - s) ^ 2) (Set.Icc 0.9 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s hs.1.le).deriv, ck_earlyE_eq (hpos s hs.1.le)]
    have hs1 := hs.1
    norm_num at hs1
    have h2 := Iv.ck_grid_sound (Iv.ck_bisect_sound (Iv.ck_edgeOk_sound
      (Iv.has_rat 155 (q := 1000) (by norm_num))) 5) (by norm_num) _ _ Iv.ck_comp_edge s
        (by norm_num; linarith) (by norm_num; linarith [hs.2])
    have h3 := ck_earlyG_left_ge hs.1.le hs.2
    have h4 : (0 : ℝ) < 1 - s := by linarith [hs.2]
    have h5 := mul_le_mul h2.le h3.le (by positivity) (gaussDensity_pos (hpos s hs.1.le) _).le
    norm_num at h5 ⊢
    linarith
  have := hanti ⟨h0, h1⟩ ⟨by norm_num, le_rfl⟩ h1
  simp only [ck_earlyQ_one, sub_self] at this
  norm_num at this ⊢
  linarith

/-- If the time derivative of `earlyM s a` exceeds `-k` for `t ≤ s ≤ 1`, with `0 < t`, then
`earlyM t a ≤ k (1 - t)`. -/
theorem ck_earlyM_left_le {t k : ℝ} (ht : 0 < t) (h1 : t ≤ 1)
    (hd : ∀ s, t ≤ s → s ≤ 1 → -k < (switchA * gaussDensity s switchA -
      (switchC + switchD * s) * gaussDensity s (switchC + switchD * s)) / (2 * s)) :
    earlyM t switchA ≤ k * (1 - t) := by
  rcases h1.eq_or_lt with rfl | h1
  · simp [ck_earlyM_one]
  obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope (fun s => earlyM s switchA) (fun s =>
      (switchA * gaussDensity s switchA -
        (switchC + switchD * s) * gaussDensity s (switchC + switchD * s)) / (2 * s)) h1
    (fun y hy => (hasDerivAt_earlyM_time (ht.trans_le hy.1) _).continuousAt.continuousWithinAt)
    (fun y hy => hasDerivAt_earlyM_time (ht.trans hy.1) _)
  have h2 := hd z hz.1.le hz.2.le
  simp only [ck_earlyM_one] at e
  rw [e, lt_div_iff₀ (by linarith)] at h2
  linarith

/-- `earlyQ t x ≥ 0` for `0.9 ≤ t ≤ 1` and `a ≤ x ≤ 0.36`. -/
theorem ck_earlyQ_nonneg_corner {t x : ℝ} (h0 : 0.9 ≤ t) (h1 : t ≤ 1) (hx : switchA ≤ x)
    (hx1 : x ≤ 0.36) : 0 ≤ earlyQ t x := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) h0
  have ha := switchA_bounds.1
  have hQ := ck_earlyQ_left_ge h0 h1
  norm_num at ha h0 hx1
  have hM := ck_earlyM_left_le (k := 0.049) ht h1 fun s hs hs1 =>
    lt_of_eq_of_lt (by norm_num) (Iv.ck_grid_sound (Iv.ck_bisect_sound (Iv.ck_slopeOk_sound
      (Iv.has_rat (-49) (q := 1000) (by norm_num))) 5) (by norm_num) _ _ Iv.ck_comp_slope s
        (by norm_num; linarith) (by norm_num; linarith))
  have hT := ck_earlyQ_taylor (δ := 0.32) ht hx fun y hy => by
    refine le_trans (le_of_eq ?_) (Iv.ck_gapGt_sound (Iv.has_rat 32 (q := 100) (by norm_num))
      (Iv.has_rat 137 (q := 10000) (by norm_num)) Iv.ck_comp_gap_corner
      (Iv.ck_has_of_bounds (p₁ := 90) (p₂ := 100) (q := 100) (by norm_num)
        (by norm_num; linarith) (by norm_num; linarith))
      (Iv.ck_has_of_bounds (p₁ := 333) (p₂ := 360) (q := 1000) (by norm_num)
        (by norm_num; linarith [hy.1]) (by norm_num; linarith [hy.2]))).le
    norm_num
  have h3 := mul_le_mul_of_nonneg_right hM (sub_nonneg.2 hx)
  norm_num at hT h3 hQ
  nlinarith [sq_nonneg ((1 - t) - 9 / 2 * (x - switchA)), sq_nonneg (x - switchA),
    sq_nonneg (1 - t)]

/-! ### Two points at the same time -/

namespace Iv

/-- Enclosure of `a + 0.28 (1 - t)`. -/
def ckXiI (T : Iv) : Iv := ckCA.add ((rat 28 100).mul ((rat 1 1).sub T))

theorem ck_has_xiI {T : Iv} {t : ℝ} (ht : T.Has t) :
    (ckXiI T).Has (switchA + 0.28 * (1 - t)) := by
  have h := ck_has_cA.add ((has_rat 28 (q := 100) (by norm_num)).mul (ck_has_one.sub ht))
  norm_num at h ⊢
  exact h

/-- Enclosure of `earlyQ t (a + 0.28 (1 - t)) - earlyQ t a` on a cell. -/
def ckRiseI (T : Iv) : Iv := ((ckEarlyQI T.ckMid (ckXiI T.ckMid)).sub (ckEarlyQI T.ckMid ckCA)).add
  ((((ckEI T ckCA).sub (ckEI T (ckXiI T.ckMid))).add ((rat 28 100).mul (ckEarlyMI T (ckXiI T)))).mul
    (T.sub T.ckMid))

/-- `earlyQ t (a + 0.28 (1 - t)) > earlyQ t a` is verified on a cell. -/
def ckRiseOk (T : Iv) : Bool := (ckPosB T && (ckGB T ckCA && ckGB T (ckXiI T.ckMid))) &&
  ((ckEarlyB T.ckMid (ckXiI T.ckMid) && (ckEarlyB T.ckMid ckCA && ckEarlyB T (ckXiI T))) &&
    decide (0 < (ckRiseI T).lo))

theorem ck_riseOk_sound (T : Iv) (h : ckRiseOk T = true) (t : ℝ) (ht : T.Has t) :
    earlyQ t switchA < earlyQ t (switchA + 0.28 * (1 - t)) := by
  simp only [ckRiseOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ := h
  have h0 : 0 < T.lo := by
    simp only [ckPosB, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1
  have hm := ck_has_mid T
  obtain ⟨s, z, hs, hz, e⟩ := ck_early_two_step h0 ht (ck_has_xiI ht) ht.ck_mem_midR
      (ck_has_xiI ht.ck_mem_midR)
  obtain ⟨s', z', hs', _, e'⟩ := ck_early_two_step h0 ht ck_has_cA ht.ck_mem_midR ck_has_cA
  have h8 := (((ck_has_earlyQI hm (ck_has_xiI hm) h4).sub (ck_has_earlyQI hm ck_has_cA h5)).add
    ((((ck_has_eI hs' ck_has_cA h1 h2).sub (ck_has_eI hs (ck_has_xiI hm) h1 h3)).add
      ((has_rat 28 (q := 100) (by norm_num)).mul (ck_has_earlyMI ht hz h6))).mul (ht.sub hm))).pos
        h7
  rw [e, e']
  norm_num at h8 ⊢
  linarith

theorem ck_comp_rise : ckGrid (ckBisect ckRiseOk 2) 200 152 35 = true := by decide +kernel

end Iv

theorem check_value_near_one : ∀ t ∈ Set.Ico (0.76 : ℝ) 1,
    earlyQ t switchA < earlyQ t (switchA + 0.28 * (1 - t)) := by
  intro t ht
  have h0 := ht.1
  have h1 := ht.2
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) h0
  norm_num at h0
  rcases le_total t 0.94 with h | h
  · norm_num at h
    exact Iv.ck_grid_sound (Iv.ck_bisect_sound Iv.ck_riseOk_sound 2) (by norm_num) _ _
        Iv.ck_comp_rise t
      (by norm_num; linarith) (by norm_num; linarith)
  · norm_num at h
    have ha := switchA_bounds
    norm_num at ha
    have hM := ck_earlyM_left_le (k := 0.0475) ht0 h1.le fun s hs hs1 =>
      lt_of_eq_of_lt (by norm_num) (Iv.ck_grid_sound (Iv.ck_bisect_sound (Iv.ck_slopeOk_sound
        (Iv.has_rat (-475) (q := 10000) (by norm_num))) 5) (by norm_num) _ _ Iv.ck_comp_slope_late s
          (by norm_num; linarith) (by norm_num; linarith))
    have hT := ck_earlyQ_taylor (δ := 0.37) (x := switchA + 0.28 * (1 - t)) ht0
      (by norm_num; linarith) fun y hy => by
        have hy2 := hy.2
        norm_num at hy2
        refine le_trans (le_of_eq ?_) (Iv.ck_gapGt_sound (Iv.has_rat 37 (q := 100) (by norm_num))
          (Iv.has_rat 4 (q := 1000) (by norm_num)) Iv.ck_comp_gap_late
          (Iv.ck_has_of_bounds (p₁ := 94) (p₂ := 100) (q := 100) (by norm_num)
            (by norm_num; linarith) (by norm_num; linarith))
          (Iv.ck_has_of_bounds (p₁ := 333) (p₂ := 350) (q := 1000) (by norm_num)
            (by norm_num; linarith [hy.1]) (by norm_num; linarith))).le
        norm_num
    refine lt_of_lt_of_le ?_ hT
    rw [add_sub_cancel_left]
    have h3 : 0 < 1 - t := by linarith
    have h4 := mul_le_mul_of_nonneg_right hM h3.le
    norm_num at h4 ⊢
    nlinarith [mul_pos h3 h3]

end AmericanPutPremiumCalibratedNearExpiry
