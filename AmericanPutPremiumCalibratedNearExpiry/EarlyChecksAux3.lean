/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.EarlyChecksAux2

/-!
# Checks at fixed times

The gap `earlyGap 0.45` is nonnegative between `c` and the edge `c + 0.45 d`. On `[0, c + 0.52 d]`
the function `earlyQ 0.52` is at least its tangent at `√0.45`. At each of the times `0.52` and `0.6`
the graph of `earlyQ t` lies above one of its chords at one point. For `0 ≤ x ≤ b` the frozen mass
below `x` is at most `Φ(x) - 1/2`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Comparison of densities with different variances -/

/-- `p_s(y) ≤ p_t(y)` for `s, t > 0` with `t ≤ s exp (y² (1/s - 1/t))`. -/
theorem ck_density_le_of_exp {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : t ≤ s * Real.exp (y * y * (s⁻¹ - t⁻¹))) : gaussDensity s y ≤ gaussDensity t y := by
  have hs' := Real.sqrt_pos.2 hs
  have ht' := Real.sqrt_pos.2 ht
  have h2 : 0 < √(2 * Real.pi) := by positivity
  rw [gaussDensity_exp hs, gaussDensity_exp ht, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : Real.exp (-y ^ 2 / (2 * s)) * √t ≤ Real.exp (-y ^ 2 / (2 * t)) * √s := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt ht.le, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul]
    have e : Real.exp (((2 : ℕ) : ℝ) * (-y ^ 2 / (2 * t))) =
        Real.exp (((2 : ℕ) : ℝ) * (-y ^ 2 / (2 * s))) * Real.exp (y * y * (s⁻¹ - t⁻¹)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith
  calc Real.exp (-y ^ 2 / (2 * s)) * (√(2 * Real.pi) * √t)
      = √(2 * Real.pi) * (Real.exp (-y ^ 2 / (2 * s)) * √t) := by ring
    _ ≤ √(2 * Real.pi) * (Real.exp (-y ^ 2 / (2 * t)) * √s) := by gcongr
    _ = Real.exp (-y ^ 2 / (2 * t)) * (√(2 * Real.pi) * √s) := by ring

/-- `t ↦ p_t(y)` is nondecreasing for `0 < t ≤ y²`. -/
theorem ck_density_mono_time {s t y : ℝ} (hs : 0 < s) (hst : s ≤ t) (hy : t ≤ y ^ 2) :
    gaussDensity s y ≤ gaussDensity t y := by
  have h : MonotoneOn (fun t => gaussDensity t y) (Set.Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hz => (hasDerivAt_gaussDensity_time
        (hs.trans_le hz.1) y).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun z hz => (hasDerivAt_gaussDensity_time
        (hs.trans hz.1) y).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro z hz
      have hz0 := hs.trans hz.1
      rw [(hasDerivAt_gaussDensity_time hz0 y).deriv]
      have h1 : 1 ≤ y ^ 2 / z := by
        rw [one_le_div hz0]
        exact hz.2.le.trans hy
      have := gaussDensity_pos hz0 y
      have h2 : 0 ≤ (y ^ 2 / z - 1) / z := div_nonneg (by linarith) hz0.le
      positivity
  exact h ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst

theorem ck_frozenDensity_of_lt {y : ℝ} (hy : switchC < y) :
    frozenDensity y = gaussDensity ((y - switchC) / switchD) y := by
  rw [frozenDensity, ite_eq_right (not_le.2 hy)]

/-- `earlyGap t y ≥ 0` for `c < y ≤ c + d t` with `t ≤ y²`. -/
theorem ck_earlyGap_nonneg_outer {t y : ℝ} (hc : switchC < y) (h1 : t ≤ y ^ 2)
    (h2 : y ≤ switchC + switchD * t) : 0 ≤ earlyGap t y := by
  rw [earlyGap, ck_frozenDensity_of_lt hc, sub_nonneg]
  refine ck_density_mono_time (div_pos (by linarith) switchD_pos) ?_ h1
  rw [div_le_iff₀ switchD_pos]
  linarith

namespace Iv

/-- Enclosure of `y² (1/s - 1/t)` with `y = c + d s`. -/
def ckGapArg (T S : Iv) : Iv := ((ckEdgeR S).mul (ckEdgeR S)).mul (S.inv.sub T.inv)

/-- The inequality `t ≤ s exp (y² (1/s - 1/t))`, with `y = c + d s`, is verified on the cell. -/
def ckGapOk (T S : Iv) : Bool := (decide (0 < T.lo) && decide (0 < S.lo)) &&
  (decide ((ckGapArg T S).hi ≤ 2361183241434822606848) &&
    decide (T.hi ≤ (S.mul (ckGapArg T S).exp).lo))

theorem ck_gapOk_sound {T : Iv} {t : ℝ} (ht : T.Has t) (S : Iv) (h : ckGapOk T S = true) (s : ℝ)
    (hs : S.Has s) : gaussDensity s (switchC + switchD * s) ≤
      gaussDensity t (switchC + switchD * s) := by
  simp only [ckGapOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ck_density_le_of_exp (hs.pos h2) (ht.pos h1) ?_
  exact ht.le (hs.mul (((ck_has_edgeR hs).mul (ck_has_edgeR hs)).mul
    ((hs.inv h2).sub (ht.inv h1)) |>.exp h3)) h4

theorem ck_comp_gap_early : ckGrid (ckGapOk (rat 45 100)) 1000 10 309 = true := by decide +kernel
theorem ck_comp_gap_mid : ckGrid (ckGapOk (rat 52 100)) 1000 250 119 = true := by decide +kernel

end Iv

theorem check_no_deficit : ∀ y ∈ Set.Ioo switchC (switchC + switchD * 0.45),
    0 ≤ earlyGap 0.45 y := by
  intro y hy
  have hd := switchD_pos
  rcases le_total 0.45 (y ^ 2) with h | h
  · exact ck_earlyGap_nonneg_outer hy.1 h hy.2.le
  obtain ⟨s, rfl⟩ : ∃ s, y = switchC + switchD * s :=
    ⟨(y - switchC) / switchD, by rw [mul_div_cancel₀ _ hd.ne']; ring⟩
  have hs : 0 < s := by
    have := hy.1
    by_contra hs
    nlinarith [not_lt.1 hs]
  rw [earlyGap, frozenDensity_edge hs, sub_nonneg]
  have hc1 := switchC_bounds.1
  have hd1 := switchD_bounds.1
  norm_num at hc1 hd1 h
  rcases le_total s 0.01 with h1 | h1
  · refine ck_density_le_of_exp hs (by norm_num) ?_
    norm_num at h1
    have hi : 100 ≤ s⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hs]
      linarith
    have hy2 : 0.1196 ≤ (switchC + switchD * s) * (switchC + switchD * s) := by
      have := mul_pos hd hs
      norm_num
      nlinarith
    have hz : 0.11 * s⁻¹ ≤ (switchC + switchD * s) * (switchC + switchD * s) *
        (s⁻¹ - (0.45 : ℝ)⁻¹) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hy2 (by norm_num; linarith))
      norm_num
      linarith
    have h2 := Real.quadratic_le_exp_of_nonneg (le_trans (by positivity) hz)
    have h3 := pow_le_pow_left₀ (by positivity) hz 2
    have h4 : (0.11 * s⁻¹) ^ 2 / 2 ≤ Real.exp ((switchC + switchD * s) * (switchC + switchD * s) *
        (s⁻¹ - (0.45 : ℝ)⁻¹)) := by
      have : 0 ≤ (switchC + switchD * s) * (switchC + switchD * s) * (s⁻¹ - (0.45 : ℝ)⁻¹) :=
        le_trans (by positivity) hz
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hs.le)
    have e : s * ((0.11 * s⁻¹) ^ 2 / 2) = 0.11 ^ 2 / 2 * s⁻¹ := by
      field_simp
    rw [e]
    norm_num
    linarith
  · norm_num at h1
    have hs1 : s ≤ 8 / 25 := by
      by_contra hs1
      have h5 : 0.6744 ≤ switchC + switchD * s := by
        have := mul_le_mul hd1.le (not_le.1 hs1).le (by norm_num) hd.le
        norm_num at this ⊢
        linarith
      have h6 := pow_le_pow_left₀ (by norm_num) h5 2
      norm_num at h6
      linarith
    have h2 := Iv.ck_grid_sound (Iv.ck_gapOk_sound (Iv.has_rat 45 (q := 100) (by norm_num)))
      (by norm_num) _ _ Iv.ck_comp_gap_early s (by norm_num; linarith) (by norm_num; linarith)
    norm_num at h2 ⊢
    exact h2

/-- At time `0.52` the gap is nonnegative from `0.605` to the edge. -/
theorem ck_earlyGap_mid {y : ℝ} (h0 : 0.605 ≤ y) (h1 : y ≤ switchC + switchD * 0.52) :
    0 ≤ earlyGap 0.52 y := by
  have hd := switchD_pos
  have hc1 := switchC_bounds
  have hd1 := switchD_bounds
  norm_num at hc1 hd1 h0
  rcases le_total 0.52 (y ^ 2) with h | h
  · exact ck_earlyGap_nonneg_outer (by linarith) h h1
  obtain ⟨s, rfl⟩ : ∃ s, y = switchC + switchD * s :=
    ⟨(y - switchC) / switchD, by rw [mul_div_cancel₀ _ hd.ne']; ring⟩
  have hs : 0.25 ≤ s := by
    norm_num
    by_contra hs
    nlinarith [not_le.1 hs]
  norm_num at hs h
  have hs1 : s ≤ 37 / 100 := by
    by_contra hs1
    have h5 : 0.7257 ≤ switchC + switchD * s := by
      have := mul_le_mul hd1.1.le (not_le.1 hs1).le (by norm_num) hd.le
      norm_num at this ⊢
      linarith
    have h6 := pow_le_pow_left₀ (by norm_num) h5 2
    norm_num at h6
    linarith
  rw [earlyGap, frozenDensity_edge (by linarith), sub_nonneg]
  have h2 := Iv.ck_grid_sound (Iv.ck_gapOk_sound (Iv.has_rat 52 (q := 100) (by norm_num)))
    (by norm_num) _ _ Iv.ck_comp_gap_mid s (by norm_num; linarith) (by norm_num; linarith)
  norm_num at h2 ⊢
  exact h2

/-! ### The tangent at `√0.45` -/

namespace Iv

/-- Enclosure of `√0.45`. -/
def ckXT : Iv := (rat 45 100).sqrt

theorem ck_has_xT : ckXT.Has √0.45 := by
  have h := (has_rat 45 (q := 100) (by norm_num)).sqrt (by norm_num)
  norm_num at h ⊢
  exact h

/-- Enclosure of the difference between `earlyQ 0.52` and its tangent at `√0.45` on a cell. -/
def ckTanI (X : Iv) : Iv := ckCentre X
  (((ckEarlyQI (rat 52 100) X.ckMid).sub (ckEarlyQI (rat 52 100) ckXT)).sub
    ((ckEarlyMI (rat 52 100) ckXT).mul (ckXT.sub X.ckMid)))
  ((ckEarlyMI (rat 52 100) ckXT).sub (ckEarlyMI (rat 52 100) X))

/-- `earlyQ 0.52` is verified to lie above its tangent at `√0.45` on a cell. -/
def ckTanOk (X : Iv) : Bool := (ckEarlyB (rat 52 100) X.ckMid && ckEarlyB (rat 52 100) X) &&
  decide (0 < (ckTanI X).lo)

theorem ck_comp_xT : ckEarlyB (rat 52 100) ckXT = true := by decide +kernel
theorem ck_comp_tangent_left : ckGrid (ckBisect ckTanOk 2) 100 0 29 = true := by decide +kernel
theorem ck_comp_tangent_mid : ckGrid (ckBisect ckTanOk 2) 100 30 30 = true := by decide +kernel

theorem ck_has_52 : (rat 52 100).Has 0.52 := by
  have h := has_rat 52 (q := 100) (by norm_num)
  norm_num at h ⊢
  exact h

theorem ck_tanOk_sound (X : Iv) (h : ckTanOk X = true) (x : ℝ) (hx : X.Has x) :
    earlyQ 0.52 √0.45 + earlyM 0.52 √0.45 * (√0.45 - x) ≤ earlyQ 0.52 x := by
  simp only [ckTanOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hd : ∀ y, X.Has y → HasDerivAt (fun y => earlyQ 0.52 y - earlyQ 0.52 √0.45 -
      earlyM 0.52 √0.45 * (√0.45 - y)) (earlyM 0.52 √0.45 - earlyM 0.52 y) y := fun y _ => by
    refine (((hasDerivAt_earlyQ (by norm_num) y).sub_const _).sub
      (((hasDerivAt_id y).const_sub √0.45).const_mul _)).congr_deriv ?_
    ring
  have h4 := (ck_has_centre hd
    (fun y hy => (ck_has_earlyMI ck_has_52 ck_has_xT ck_comp_xT).sub
      (ck_has_earlyMI ck_has_52 hy h2))
    (((ck_has_earlyQI ck_has_52 (ck_has_mid X) h1).sub
      (ck_has_earlyQI ck_has_52 ck_has_xT ck_comp_xT)).sub
      ((ck_has_earlyMI ck_has_52 ck_has_xT ck_comp_xT).mul (ck_has_xT.sub (ck_has_mid X)))) hx).pos
        h3
  linarith

end Iv

theorem check_tangent : ∀ x ∈ Set.Icc 0 (switchC + switchD * 0.52),
    earlyQ 0.52 √0.45 + earlyM 0.52 √0.45 * (√0.45 - x) ≤ earlyQ 0.52 x := by
  intro x hx
  have ht : (0 : ℝ) < 0.52 := by norm_num
  rcases le_total x 0.605 with h | h
  · norm_num at h
    rcases le_total x 0.3 with h2 | h2
    · norm_num at h2
      exact Iv.ck_grid_sound (Iv.ck_bisect_sound Iv.ck_tanOk_sound 2) (by norm_num) _ _
        Iv.ck_comp_tangent_left x (by norm_num; exact hx.1) (by norm_num; linarith)
    · norm_num at h2
      exact Iv.ck_grid_sound (Iv.ck_bisect_sound Iv.ck_tanOk_sound 2) (by norm_num) _ _
        Iv.ck_comp_tangent_mid x (by norm_num; linarith) (by norm_num; linarith)
  · have hs1 : 0.605 < √0.45 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs2 : √0.45 ≤ switchC + switchD * 0.52 := by
      have hc1 := switchC_bounds.1
      have hd1 := switchD_bounds.1
      have : √0.45 ≤ 0.68 := Real.sqrt_le_iff.2 (by norm_num)
      norm_num at hc1 hd1 this ⊢
      linarith
    have hanti : AntitoneOn (earlyM 0.52) (Set.Icc 0.605 (switchC + switchD * 0.52)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun y _ => (hasDerivAt_earlyM ht y).continuousAt.continuousWithinAt)
        (fun y _ => (hasDerivAt_earlyM ht y).differentiableAt.differentiableWithinAt)
        fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(hasDerivAt_earlyM ht y).deriv]
      exact neg_nonpos.2 (ck_earlyGap_mid hy.1.le hy.2.le)
    have hm : √0.45 ∈ Set.Icc 0.605 (switchC + switchD * 0.52) := ⟨hs1.le, hs2⟩
    rcases lt_trichotomy x √0.45 with h2 | h2 | h2
    · obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope (earlyQ 0.52) (fun z => -earlyM 0.52 z) h2
        (fun y _ => (hasDerivAt_earlyQ ht y).continuousAt.continuousWithinAt)
        (fun y _ => hasDerivAt_earlyQ ht y)
      have h3 := hanti ⟨h.trans hz.1.le, hz.2.le.trans hs2⟩ hm hz.2.le
      rw [eq_div_iff (by linarith)] at e
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ √0.45 - x by linarith)
      linarith
    · rw [h2]
      simp
    · obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope (earlyQ 0.52) (fun z => -earlyM 0.52 z) h2
        (fun y _ => (hasDerivAt_earlyQ ht y).continuousAt.continuousWithinAt)
        (fun y _ => hasDerivAt_earlyQ ht y)
      have h3 := hanti hm ⟨hs1.le.trans hz.1.le, hz.2.le.trans hx.2⟩ hz.1.le
      rw [eq_div_iff (by linarith)] at e
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ x - √0.45 by linarith)
      linarith

/-! ### Two chords -/

namespace Iv

/-- The inequality `(x₂ - x) Q(x₁) + (x - x₁) Q(x₂) < (x₂ - x₁) Q(x)` for `Q = earlyQ t` is
verified. -/
def ckChordOk (T X X₁ X₂ : Iv) : Bool := (ckEarlyB T X && (ckEarlyB T X₁ && ckEarlyB T X₂)) &&
  decide ((((X₂.sub X).mul (ckEarlyQI T X₁)).add ((X.sub X₁).mul (ckEarlyQI T X₂))).hi <
    ((X₂.sub X₁).mul (ckEarlyQI T X)).lo)

theorem ck_chordOk_sound {T X X₁ X₂ : Iv} {t x x₁ x₂ : ℝ} (ht : T.Has t) (hx : X.Has x)
    (h1 : X₁.Has x₁) (h2 : X₂.Has x₂) (h : ckChordOk T X X₁ X₂ = true) :
    (x₂ - x) * earlyQ t x₁ + (x - x₁) * earlyQ t x₂ < (x₂ - x₁) * earlyQ t x := by
  simp only [ckChordOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨k, k1, k2⟩, h3⟩ := h
  exact (((h2.sub hx).mul (ck_has_earlyQI ht h1 k1)).add
      ((hx.sub h1).mul (ck_has_earlyQI ht h2 k2))).lt
    ((h2.sub h1).mul (ck_has_earlyQI ht hx k)) h3

theorem ck_comp_chord_one : ckChordOk (rat 52 100) (rat 42 100) (rat 409 1000) (rat 674 1000) =
    true := by
  decide +kernel
theorem ck_comp_chord_two : ckChordOk (rat 6 10) (rat 403 1000) (rat 384 1000) (rat 857 1000) =
    true := by
  decide +kernel

end Iv

theorem check_noncontact_one : ∃ x₁ x₂ : ℝ, 0 ≤ x₁ ∧ x₁ < 0.42 ∧ 0.42 < x₂ ∧
    x₂ ≤ switchC + switchD * 0.52 ∧
    (x₂ - 0.42) * earlyQ 0.52 x₁ + (0.42 - x₁) * earlyQ 0.52 x₂ <
      (x₂ - x₁) * earlyQ 0.52 0.42 := by
  refine ⟨409 / 1000, 674 / 1000, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hc1 := switchC_bounds.1
    have hd1 := switchD_bounds.1
    norm_num at hc1 hd1 ⊢
    linarith
  · have h := Iv.ck_chordOk_sound Iv.ck_has_52 (Iv.has_rat 42 (by norm_num))
      (Iv.has_rat 409 (by norm_num)) (Iv.has_rat 674 (by norm_num)) Iv.ck_comp_chord_one
    norm_num at h ⊢
    exact h

theorem check_noncontact_two : ∃ x₁ x₂ : ℝ, 0 ≤ x₁ ∧ x₁ < 0.403 ∧ 0.403 < x₂ ∧
    x₂ ≤ switchC + switchD * 0.6 ∧
    (x₂ - 0.403) * earlyQ 0.6 x₁ + (0.403 - x₁) * earlyQ 0.6 x₂ <
      (x₂ - x₁) * earlyQ 0.6 0.403 := by
  refine ⟨384 / 1000, 857 / 1000, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hc1 := switchC_bounds.1
    have hd1 := switchD_bounds.1
    norm_num at hc1 hd1 ⊢
    linarith
  · have h := Iv.ck_chordOk_sound (Iv.has_rat 6 (q := 10) (by norm_num))
      (Iv.has_rat 403 (by norm_num))
      (Iv.has_rat 384 (by norm_num)) (Iv.has_rat 857 (by norm_num)) Iv.ck_comp_chord_two
    norm_num at h ⊢
    exact h

/-! ### Mass below `x` at time `1` -/

namespace Iv

/-- `Φ(x) - 1/2` is verified to exceed the frozen mass below `x`. -/
def ckMassOk (X : Iv) : Bool := ckMonoB (ckFrozenS X) &&
  decide (0 < ((X.cdf.sub (rat 1 2)).sub (ckMonoI ckMassI (ckFrozenS X))).lo)

theorem ck_massOk_sound (X : Iv) (h : ckMassOk X = true) (x : ℝ) (hx : X.Has x) :
    0 < stdCdf x - 1 / 2 - frozenMass ((x - switchC) / switchD) := by
  simp only [ckMassOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ((hx.cdf.sub ck_has_half).sub (ck_has_mono_mass (ck_has_frozenS hx) h.1)).pos h.2

theorem ck_comp_centre : ckGrid ckMassOk 10 3 10 = true := by decide +kernel

end Iv

theorem check_centre : ∀ x ∈ Set.Icc 0 switchB,
    0 ≤ stdCdf x - 1 / 2 - frozenMass ((x - switchC) / switchD) := by
  intro x hx
  have hc := switchC_bounds.1
  have hb := switchB_bounds.2
  norm_num at hc hb
  rcases le_total x (3 / 10) with h | h
  · have h1 : (x - switchC) / switchD ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) switchD_pos.le
    have h2 := stdCdf_mono hx.1
    rw [stdCdf_zero] at h2
    rw [frozenMass, ite_eq_left h1]
    linarith
  · exact (Iv.ck_grid_sound Iv.ck_massOk_sound (by norm_num) _ _ Iv.ck_comp_centre x
      (by norm_num; linarith) (by norm_num; linarith [hx.2])).le

end AmericanPutPremiumCalibratedNearExpiry
