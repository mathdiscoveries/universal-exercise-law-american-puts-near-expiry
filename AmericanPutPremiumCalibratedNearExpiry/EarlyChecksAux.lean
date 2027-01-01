/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.SwitchEq
public import AmericanPutPremiumCalibratedNearExpiry.EarlyCalc
public import AmericanPutPremiumCalibratedNearExpiry.Interval

/-!
# Interval versions of the early phase

Interval enclosures of the parameters `a, b, c, d` and of the closed forms `frozenMass`,
`frozenMoment`, `gaussDensity`, `earlyM`, `earlyQ`, together with two ways to verify a property on a
whole interval: subdivision into cells, and the mean value theorem on one cell.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

namespace Iv

/-! ### Cells -/

/-- The interval that contains only `n / 2⁶⁴`. -/
def ckPt (n : ℤ) : Iv := ⟨n, n⟩

/-- The rounded midpoint of an interval. -/
def ckMid (I : Iv) : Iv := ckPt ((I.lo + I.hi) / 2)

/-- The number in `ckMid I`. -/
noncomputable def ckMidR (I : Iv) : ℝ := (((I.lo + I.hi) / 2 : ℤ) : ℝ) / 2 ^ 64

/-- An enclosure of `[i / N, (i + 1) / N]`. -/
def ckCell (N i : ℕ) : Iv :=
  ⟨i * 18446744073709551616 / N, -(-((i + 1) * 18446744073709551616) / N)⟩

/-- `ok` holds on `I`, or on both halves of `I`, and so on, nested at most `n` deep. -/
def ckBisect (ok : Iv → Bool) : ℕ → Iv → Bool
  | 0, I => ok I
  | n + 1, I => ok I || (ckBisect ok n ⟨I.lo, (I.lo + I.hi) / 2⟩ &&
      ckBisect ok n ⟨(I.lo + I.hi) / 2, I.hi⟩)

/-- `ok` holds on the `n + 1` cells of width `1 / N` that start at `i / N`. -/
def ckGrid (ok : Iv → Bool) (N : ℕ) : ℕ → ℕ → Bool
  | i, 0 => ok (ckCell N i)
  | i, n + 1 => ok (ckCell N i) && ckGrid ok N (i + 1) n

theorem ck_has_pt (n : ℤ) : (ckPt n).Has ((n : ℝ) / 2 ^ 64) := by
  have : (n : ℝ) / 2 ^ 64 * 2 ^ 64 = n := div_mul_cancel₀ _ (by positivity)
  exact ⟨this.ge, this.le⟩

theorem ck_has_mid (I : Iv) : I.ckMid.Has I.ckMidR := ck_has_pt _

theorem Has.ck_mem_midR {I : Iv} {x : ℝ} (hx : I.Has x) : I.Has I.ckMidR := by
  have h : I.lo ≤ I.hi := by exact_mod_cast hx.1.trans hx.2
  have e : I.ckMidR * 2 ^ 64 = (((I.lo + I.hi) / 2 : ℤ) : ℝ) :=
    div_mul_cancel₀ _ (by positivity)
  constructor
  · rw [e]; exact_mod_cast (show I.lo ≤ (I.lo + I.hi) / 2 by omega)
  · rw [e]; exact_mod_cast (show (I.lo + I.hi) / 2 ≤ I.hi by omega)

theorem ck_bisect_sound {ok : Iv → Bool} {P : ℝ → Prop}
    (hok : ∀ I, ok I = true → ∀ x, I.Has x → P x)
    (n : ℕ) (I : Iv) (h : ckBisect ok n I = true) (x : ℝ) (hx : I.Has x) : P x := by
  induction n generalizing I with
  | zero => exact hok I h x hx
  | succ n ih =>
    rw [ckBisect, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact hok I h x hx
    · rcases le_total (x * 2 ^ 64) (((I.lo + I.hi) / 2 : ℤ) : ℝ) with h | h
      · exact ih _ h1 ⟨hx.1, h⟩
      · exact ih _ h2 ⟨h, hx.2⟩

theorem ck_has_cell {N : ℕ} (hN : 0 < N) (i : ℕ) {x : ℝ} (h1 : (i : ℝ) / N ≤ x)
    (h2 : x ≤ ((i : ℝ) + 1) / N) : (ckCell N i).Has x := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  constructor
  · refine (floor_le _ hN').trans ?_
    push_cast
    rw [mul_div_right_comm]
    norm_num
    linarith
  · refine le_trans ?_ (le_ceil _ hN')
    push_cast
    rw [mul_div_right_comm]
    norm_num
    linarith

theorem ck_grid_sound {ok : Iv → Bool} {P : ℝ → Prop} (hok : ∀ I, ok I = true → ∀ x, I.Has x → P x)
    {N : ℕ} (hN : 0 < N) (n i : ℕ) (h : ckGrid ok N i n = true) (x : ℝ) (h1 : (i : ℝ) / N ≤ x)
    (h2 : x ≤ ((i : ℝ) + n + 1) / N) : P x := by
  induction n generalizing i with
  | zero => exact hok _ h x (ck_has_cell hN i h1 (by simpa using h2))
  | succ n ih =>
    rw [ckGrid, Bool.and_eq_true] at h
    rcases le_total x (((i : ℝ) + 1) / N) with h3 | h3
    · exact hok _ h.1 x (ck_has_cell hN i h1 h3)
    · refine ih (i + 1) h.2 (by push_cast; exact h3) (h2.trans (le_of_eq ?_))
      push_cast
      ring

/-- Mean value theorem on an interval. -/
theorem ck_mean_value {f f' : ℝ → ℝ} {I : Iv} (hf : ∀ x, I.Has x → HasDerivAt f (f' x) x) {x m : ℝ}
    (hx : I.Has x) (hm : I.Has m) : ∃ z, I.Has z ∧ f x = f m + f' z * (x - m) := by
  rcases lt_trichotomy x m with h | rfl | h
  · obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun y hy => (hf y (hx.between hm hy.1 hy.2)).continuousAt.continuousWithinAt)
      (fun y hy => hf y (hx.between hm hy.1.le hy.2.le))
    refine ⟨z, hx.between hm hz.1.le hz.2.le, ?_⟩
    rw [e]
    field_simp [sub_ne_zero.2 h.ne']
    ring
  · exact ⟨x, hx, by ring⟩
  · obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun y hy => (hf y (hm.between hx hy.1 hy.2)).continuousAt.continuousWithinAt)
      (fun y hy => hf y (hm.between hx hy.1.le hy.2.le))
    refine ⟨z, hm.between hx hz.1.le hz.2.le, ?_⟩
    rw [e]
    field_simp [sub_ne_zero.2 h.ne']
    ring

/-- Enclosure of `f` on `I` from the value at the midpoint and an enclosure of the derivative. -/
def ckCentre (I V W : Iv) : Iv := V.add (W.mul (I.sub I.ckMid))

theorem ck_has_centre {f f' : ℝ → ℝ} {I V W : Iv} (hf : ∀ x, I.Has x → HasDerivAt f (f' x) x)
    (hW : ∀ x, I.Has x → W.Has (f' x)) (hV : V.Has (f I.ckMidR)) {x : ℝ} (hx : I.Has x) :
    (ckCentre I V W).Has (f x) := by
  obtain ⟨z, hz, e⟩ := ck_mean_value hf hx hx.ck_mem_midR
  rw [e]
  exact hV.add ((hW z hz).mul (hx.sub (ck_has_mid I)))

theorem ck_has_of_bounds {p₁ p₂ q : ℤ} (hq : 0 < q) {x : ℝ} (h1 : (p₁ : ℝ) / q ≤ x)
    (h2 : x ≤ (p₂ : ℝ) / q) : (⟨(rat p₁ q).lo, (rat p₂ q).hi⟩ : Iv).Has x :=
  ⟨(has_rat p₁ hq).1.trans (by gcongr), le_trans (by gcongr) (has_rat p₂ hq).2⟩

/-! ### Parameters -/

/-- Enclosure of `a`. -/
def ckCA : Iv := ⟨(rat 333018772656695 1000000000000000).lo,
    (rat 333018772676695 1000000000000000).hi⟩
/-- Enclosure of `b`. -/
def ckCB : Iv :=
  ⟨(rat 1372764011329297 1000000000000000).lo, (rat 1372764011349297 1000000000000000).hi⟩
/-- Enclosure of `c`. -/
def ckCC : Iv := ⟨(rat 345949399955066 1000000000000000).lo,
    (rat 345949399975066 1000000000000000).hi⟩
/-- Enclosure of `d`. -/
def ckCD : Iv := ckCB.sub ckCC
/-- Enclosure of `e^{-2cd}`. -/
def ckCK : Iv := ((((rat 2 1).mul ckCC).mul ckCD).neg).exp

theorem ck_has_cA : ckCA.Has switchA := by
  have h := abs_le.1 switchPoint_mem.1
  norm_num [switchCentre] at h
  refine ck_has_of_bounds (by norm_num) ?_ ?_ <;> norm_num [switchA] <;> linarith

theorem ck_has_cB : ckCB.Has switchB := by
  have h := abs_le.1 switchPoint_mem.2.1
  norm_num [switchCentre] at h
  refine ck_has_of_bounds (by norm_num) ?_ ?_ <;> norm_num [switchB] <;> linarith

theorem ck_has_cC : ckCC.Has switchC := by
  have h := abs_le.1 switchPoint_mem.2.2
  norm_num [switchCentre] at h
  refine ck_has_of_bounds (by norm_num) ?_ ?_ <;> norm_num [switchC] <;> linarith

theorem ck_has_cD : ckCD.Has switchD := ck_has_cB.sub ck_has_cC

theorem ck_cD_pos : 0 < ckCD.lo := by decide +kernel

theorem ck_has_cK : ckCK.Has (Real.exp (-2 * switchC * switchD)) := by
  have h := ((((has_rat 2 one_pos).mul ck_has_cC).mul ck_has_cD).neg).exp (by decide +kernel)
  have e : -2 * switchC * switchD = -(((2 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) * switchC * switchD) := by
    push_cast
    ring
  rw [e]
  exact h

/-! ### Frozen mass and moment -/

/-- Both the lower end and the computed square root of the lower end are positive. -/
def ckPosB (T : Iv) : Bool := decide (0 < T.lo) && decide (0 < T.sqrt.lo)

theorem Has.ck_pos_of {T : Iv} {t : ℝ} (ht : T.Has t) (h : ckPosB T = true) : 0 < t := by
  simp only [ckPosB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ht.pos h.1

theorem ck_sqrt_lo_pos {T : Iv} (h : ckPosB T = true) : 0 < T.sqrt.lo := by
  simp only [ckPosB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem Has.ck_sqrt_of {T : Iv} {t : ℝ} (ht : T.Has t) (h : ckPosB T = true) : T.sqrt.Has √t :=
  ht.sqrt (ht.ck_pos_of h).le

/-- Enclosure of `(c + d t) / √t`. -/
def ckEdgeZ (T : Iv) : Iv := (ckCC.div T.sqrt).add (ckCD.mul T.sqrt)

/-- Enclosure of `lineMass`. -/
def ckLineI (T : Iv) : Iv := ckCK.mul ((ckCD.mul T.sqrt).sub (ckCC.div T.sqrt)).cdf

/-- Enclosure of `frozenMass`. -/
def ckMassI (T : Iv) : Iv := (ckLineI T).sub (ckEdgeZ T).neg.cdf

/-- Enclosure of `frozenMoment`. -/
def ckMomentI (T : Iv) : Iv := ((ckMassI T).div ckCD).add
  ((rat 2 1).mul ((ckCC.mul (ckLineI T)).sub (T.sqrt.mul (ckEdgeZ T).phi)))

theorem ck_edge_eq (t : ℝ) :
    (switchC + switchD * t) / √t = switchC / √t + switchD * √t := by
  rw [add_div, mul_div_assoc, Real.div_sqrt]

theorem ck_has_edgeZ {T : Iv} {t : ℝ} (ht : T.Has t) (h : ckPosB T = true) :
    (ckEdgeZ T).Has ((switchC + switchD * t) / √t) := by
  rw [ck_edge_eq]
  have hr := ht.ck_sqrt_of h
  exact (ck_has_cC.div hr (ck_sqrt_lo_pos h)).add (ck_has_cD.mul hr)

theorem ck_has_lineI {T : Iv} {t : ℝ} (ht : T.Has t) (h : ckPosB T = true) :
    (ckLineI T).Has (lineMass t) := by
  have hr := ht.ck_sqrt_of h
  exact ck_has_cK.mul ((ck_has_cD.mul hr).sub (ck_has_cC.div hr (ck_sqrt_lo_pos h))).cdf

theorem ck_has_massI {T : Iv} {t : ℝ} (ht : T.Has t) (h : ckPosB T = true) :
    (ckMassI T).Has (frozenMass t) := by
  rw [frozenMass, ite_eq_right (not_le.2 (ht.ck_pos_of h))]
  exact (ck_has_lineI ht h).sub (ck_has_edgeZ ht h).neg.cdf

theorem ck_has_momentI {T : Iv} {t : ℝ} (ht : T.Has t) (h : ckPosB T = true) :
    (ckMomentI T).Has (frozenMoment t) := by
  rw [frozenMoment, ite_eq_right (not_le.2 (ht.ck_pos_of h))]
  have h2 := has_rat 2 one_pos
  norm_num at h2
  exact ((ck_has_massI ht h).div ck_has_cD ck_cD_pos).add
    (h2.mul ((ck_has_cC.mul (ck_has_lineI ht h)).sub
      ((ht.ck_sqrt_of h).mul (ck_has_edgeZ ht h).phi)))

theorem ck_frozenMass_mono : Monotone frozenMass := by
  have h : Monotone fun x => frozenMass ((x - switchC) / switchD) :=
    monotone_of_deriv_nonneg (fun x => (hasDerivAt_frozenMass x).differentiableAt) fun x => by
      rw [(hasDerivAt_frozenMass x).deriv]
      exact frozenDensity_nonneg x
  intro s t hst
  have := h (show switchC + switchD * s ≤ switchC + switchD * t by
    have := mul_le_mul_of_nonneg_left hst switchD_pos.le
    linarith)
  simpa [switchD_pos.ne'] using this

theorem ck_frozenMoment_mono : Monotone frozenMoment := by
  have h : Monotone fun x => frozenMoment ((x - switchC) / switchD) :=
    monotone_of_deriv_nonneg (fun x => (hasDerivAt_frozenMoment x).differentiableAt) fun x => by
      rw [(hasDerivAt_frozenMoment x).deriv]
      by_cases hx : x ≤ switchC
      · simp [frozenDensity, hx]
      · exact mul_nonneg (switchC_pos.trans (not_le.1 hx)).le (frozenDensity_nonneg x)
  intro s t hst
  have := h (show switchC + switchD * s ≤ switchC + switchD * t by
    have := mul_le_mul_of_nonneg_left hst switchD_pos.le
    linarith)
  simpa [switchD_pos.ne'] using this

/-- Enclosure on `T` of a nondecreasing function that vanishes on `(-∞, 0]`, from an enclosure `F`
at points. If `T.hi ≤ 0`, the upper bound is `0`. Otherwise it is the upper bound of `F` at
`max T.hi 92233720368547758`, a point in units of `2⁻⁶⁴`. -/
def ckMonoI (F : Iv → Iv) (T : Iv) : Iv :=
  ⟨if 92233720368547758 < T.lo ∧ 0 < (ckPt T.lo).sqrt.lo then (F (ckPt T.lo)).lo else 0,
    if T.hi ≤ 0 then 0 else (F (ckPt (max T.hi 92233720368547758))).hi⟩

/-- The condition under which `ckMonoI` is an enclosure. -/
def ckMonoB (T : Iv) : Bool := decide (T.hi ≤ 0) || ckPosB (ckPt (max T.hi 92233720368547758))

theorem ck_has_monoI {F : Iv → Iv} {f : ℝ → ℝ} (hf : Monotone f) (h0 : ∀ t ≤ 0, f t = 0)
    (hF : ∀ T t, T.Has t → ckPosB T = true → (F T).Has (f t)) {T : Iv} {t : ℝ} (ht : T.Has t)
    (h : ckMonoB T = true) : (ckMonoI F T).Has (f t) := by
  have hnn : 0 ≤ f t := by
    rcases le_total t 0 with h | h
    · rw [h0 t h]
    · rw [← h0 0 le_rfl]; exact hf h
  have h64 : (0 : ℝ) < 2 ^ 64 := by positivity
  constructor
  · simp only [ckMonoI]
    split_ifs with h1
    · refine (hF _ _ (ck_has_pt T.lo) ?_).1.trans ?_
      · simp only [ckPosB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨lt_trans (by norm_num) h1.1, h1.2⟩
      · gcongr
        refine hf ?_
        rw [div_le_iff₀ h64]
        exact ht.1
    · simpa using hnn
  · simp only [ckMonoI]
    split_ifs with h1
    · have : t ≤ 0 := by
        have h2 : (T.hi : ℝ) ≤ 0 := by exact_mod_cast h1
        have := ht.2.trans h2
        by_contra h3
        nlinarith [not_le.1 h3]
      rw [h0 t this]
      simp
    · simp only [ckMonoB, Bool.or_eq_true, decide_eq_true_eq, h1, false_or] at h
      refine le_trans ?_ (hF _ _ (ck_has_pt _) h).2
      gcongr
      refine hf ?_
      rw [le_div_iff₀ h64]
      exact ht.2.trans (by exact_mod_cast le_max_left _ _)

theorem ck_has_mono_mass {T : Iv} {t : ℝ} (ht : T.Has t) (h : ckMonoB T = true) :
    (ckMonoI ckMassI T).Has (frozenMass t) :=
  ck_has_monoI ck_frozenMass_mono (fun t ht => by simp [frozenMass, ht]) (fun _ _ => ck_has_massI)
    ht h

theorem ck_has_mono_moment {T : Iv} {t : ℝ} (ht : T.Has t) (h : ckMonoB T = true) :
    (ckMonoI ckMomentI T).Has (frozenMoment t) :=
  ck_has_monoI ck_frozenMoment_mono (fun t ht => by simp [frozenMoment, ht])
    (fun _ _ => ck_has_momentI)
    ht h

/-! ### Density, first and second integral -/

/-- Enclosure of `gaussDensity t y`. -/
def ckDensI (T Y : Iv) : Iv := (Y.div T.sqrt).phi.div T.sqrt

theorem ck_has_densI {T Y : Iv} {t y : ℝ} (ht : T.Has t) (hy : Y.Has y) (h : ckPosB T = true) :
    (ckDensI T Y).Has (gaussDensity t y) :=
  (hy.div (ht.ck_sqrt_of h) (ck_sqrt_lo_pos h)).phi.div (ht.ck_sqrt_of h) (ck_sqrt_lo_pos h)

/-- Enclosure of `(x - c) / d`. -/
def ckFrozenS (X : Iv) : Iv := (X.sub ckCC).div ckCD

theorem ck_has_frozenS {X : Iv} {x : ℝ} (hx : X.Has x) :
    (ckFrozenS X).Has ((x - switchC) / switchD) := (hx.sub ck_has_cC).div ck_has_cD ck_cD_pos

/-- The conditions under which `ckEarlyMI` and `ckEarlyQI` are enclosures. -/
def ckEarlyB (T X : Iv) : Bool := ckPosB T && (ckMonoB T && ckMonoB (ckFrozenS X))

/-- Enclosure of `earlyM t x`. -/
def ckEarlyMI (T X : Iv) : Iv :=
  (((ckEdgeZ T).cdf.sub (X.div T.sqrt).cdf).sub (ckMonoI ckMassI T)).add
    (ckMonoI ckMassI (ckFrozenS X))

/-- Enclosure of `earlyQ t x`. -/
def ckEarlyQI (T X : Iv) : Iv :=
  (((T.sqrt.mul ((X.div T.sqrt).phi.sub (ckEdgeZ T).phi)).sub (ckMonoI ckMomentI T)).add
    (ckMonoI ckMomentI (ckFrozenS X))).sub (X.mul (ckEarlyMI T X))

theorem ck_has_earlyMI {T X : Iv} {t x : ℝ} (ht : T.Has t) (hx : X.Has x)
    (h : ckEarlyB T X = true) :
    (ckEarlyMI T X).Has (earlyM t x) := by
  simp only [ckEarlyB, Bool.and_eq_true] at h
  exact ((((ck_has_edgeZ ht h.1).cdf.sub (hx.div (ht.ck_sqrt_of h.1) (ck_sqrt_lo_pos h.1)).cdf).sub
    (ck_has_mono_mass ht h.2.1)).add (ck_has_mono_mass (ck_has_frozenS hx) h.2.2))

theorem ck_has_earlyQI {T X : Iv} {t x : ℝ} (ht : T.Has t) (hx : X.Has x)
    (h : ckEarlyB T X = true) :
    (ckEarlyQI T X).Has (earlyQ t x) := by
  have hM := ck_has_earlyMI ht hx h
  simp only [ckEarlyB, Bool.and_eq_true] at h
  exact ((((ht.ck_sqrt_of h.1).mul ((hx.div (ht.ck_sqrt_of h.1) (ck_sqrt_lo_pos h.1)).phi.sub
    (ck_has_edgeZ ht h.1).phi)).sub (ck_has_mono_moment ht h.2.1)).add
      (ck_has_mono_moment (ck_has_frozenS hx) h.2.2)).sub (hx.mul hM)

end Iv

end AmericanPutPremiumCalibratedNearExpiry
