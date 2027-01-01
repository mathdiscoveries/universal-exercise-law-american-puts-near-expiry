/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.EarlyChecksAux
public import Mathlib.Analysis.Convex.Deriv

/-!
# The sign of the time derivative

For `t > 0` the sign of `earlyE t x` is the sign of the elementary function `checksG t x`. It is
determined along five lines, each on its own time interval within `[0.45, 1]`: `x = 0.42`,
`x = 0.403`, `x = 0.43`, `x = a` and `x = a + 0.28 (1 - t)`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- `1 + R (R - x) / t - exp ((R² - x²) / (2 t))` with `R = c + d t`. -/
noncomputable def checksG (t x : ℝ) : ℝ :=
  1 + (switchC + switchD * t) * (switchC + switchD * t - x) * t⁻¹ -
    Real.exp (((switchC + switchD * t) * (switchC + switchD * t) - x * x) * t⁻¹ * (1 / 2))

/-- The derivative of `checksG` in time at `(t, x)` along a line `x = α + σ t`. -/
noncomputable def checksGd (σ t x : ℝ) : ℝ :=
  (switchD * (switchC + switchD * t - x) + (switchC + switchD * t) * (switchD - σ) -
      (switchC + switchD * t) * (switchC + switchD * t - x) * t⁻¹) * t⁻¹ -
    Real.exp (((switchC + switchD * t) * (switchC + switchD * t) - x * x) * t⁻¹ * (1 / 2)) *
      ((2 * ((switchC + switchD * t) * switchD - x * σ) -
        ((switchC + switchD * t) * (switchC + switchD * t) - x * x) * t⁻¹) * t⁻¹ * (1 / 2))

theorem ck_earlyE_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    earlyE t x = gaussDensity t (switchC + switchD * t) * checksG t x * (1 / 2) := by
  have h : gaussDensity t x = gaussDensity t (switchC + switchD * t) *
      Real.exp (((switchC + switchD * t) * (switchC + switchD * t) - x * x) * t⁻¹ * (1 / 2)) := by
    rw [gaussDensity_exp ht, gaussDensity_exp ht, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    field_simp
    ring
  rw [earlyE, h, checksG]
  ring

theorem ck_hasDerivAt_earlyG_line (α σ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => checksG t (α + σ * t)) (checksGd σ t (α + σ * t)) t := by
  have hR : HasDerivAt (fun t : ℝ => switchC + switchD * t) switchD t := by
    simpa using ((hasDerivAt_id t).const_mul switchD).const_add switchC
  have hX : HasDerivAt (fun t : ℝ => α + σ * t) σ t := by
    simpa using ((hasDerivAt_id t).const_mul σ).const_add α
  have hi := hasDerivAt_inv ht.ne'
  have h1 := (hR.fun_mul (hR.fun_sub hX)).fun_mul hi
  have h2 := ((((hR.fun_mul hR).fun_sub (hX.fun_mul hX)).fun_mul hi).mul_const (1 / 2)).exp
  refine ((h1.const_add 1).fun_sub h2).congr_deriv ?_
  simp only [checksGd]
  field_simp
  ring

theorem ck_earlyG_one : checksG 1 switchA = 0 := by
  have h := tangency_at_switch
  have e : ((switchC + switchD * 1) * (switchC + switchD * 1) - switchA * switchA) * 1⁻¹ * (1 / 2) =
      (switchB ^ 2 - switchA ^ 2) / 2 := by
    rw [mul_one, switchC_add_switchD]
    ring
  rw [checksG, e, h, mul_one, switchC_add_switchD]
  ring

namespace Iv

theorem ck_has_one : (rat 1 1).Has 1 := by simpa using has_rat 1 one_pos
theorem ck_has_two : (rat 2 1).Has 2 := by simpa using has_rat 2 one_pos
theorem ck_has_half : (rat 1 2).Has (1 / 2) := by simpa using has_rat 1 two_pos

/-- Enclosure of `c + d t`. -/
def ckEdgeR (T : Iv) : Iv := ckCC.add (ckCD.mul T)

theorem ck_has_edgeR {T : Iv} {t : ℝ} (ht : T.Has t) : (ckEdgeR T).Has (switchC + switchD * t) :=
  ck_has_cC.add (ck_has_cD.mul ht)

/-- Enclosure of `(R² - x²) / (2 t)`. -/
def ckGArg (T X : Iv) : Iv :=
  ((((ckEdgeR T).mul (ckEdgeR T)).sub (X.mul X)).mul T.inv).mul (rat 1 2)

/-- The condition under which `ckGI` and `ckGdI` are enclosures. -/
def ckGB (T X : Iv) : Bool :=
  decide (0 < T.lo) && decide ((ckGArg T X).hi ≤ 2361183241434822606848)

/-- Enclosure of `checksG t x`. -/
def ckGI (T X : Iv) : Iv :=
  ((rat 1 1).add (((ckEdgeR T).mul ((ckEdgeR T).sub X)).mul T.inv)).sub (ckGArg T X).exp

/-- Enclosure of `checksGd σ t x`. -/
def ckGdI (σ T X : Iv) : Iv :=
  ((((ckCD.mul ((ckEdgeR T).sub X)).add ((ckEdgeR T).mul (ckCD.sub σ))).sub
      (((ckEdgeR T).mul ((ckEdgeR T).sub X)).mul T.inv)).mul T.inv).sub
    ((ckGArg T X).exp.mul (((((rat 2 1).mul (((ckEdgeR T).mul ckCD).sub (X.mul σ))).sub
      ((((ckEdgeR T).mul (ckEdgeR T)).sub (X.mul X)).mul T.inv)).mul T.inv).mul (rat 1 2)))

theorem ck_has_gArg {T X : Iv} {t x : ℝ} (ht : T.Has t) (hx : X.Has x) (h : 0 < T.lo) :
    (ckGArg T X).Has (((switchC + switchD * t) * (switchC + switchD * t) - x * x) * t⁻¹ *
      (1 / 2)) :=
  ((((ck_has_edgeR ht).mul (ck_has_edgeR ht)).sub (hx.mul hx)).mul (ht.inv h)).mul ck_has_half

theorem ck_has_gI {T X : Iv} {t x : ℝ} (ht : T.Has t) (hx : X.Has x) (h : ckGB T X = true) :
    (ckGI T X).Has (checksG t x) := by
  simp only [ckGB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hR := ck_has_edgeR ht
  exact (ck_has_one.add ((hR.mul (hR.sub hx)).mul (ht.inv h.1))).sub
      ((ck_has_gArg ht hx h.1).exp h.2)

theorem ck_has_gdI {S T X : Iv} {σ t x : ℝ} (hs : S.Has σ) (ht : T.Has t) (hx : X.Has x)
    (h : ckGB T X = true) : (ckGdI S T X).Has (checksGd σ t x) := by
  simp only [ckGB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hR := ck_has_edgeR ht
  have hi := ht.inv h.1
  exact ((((ck_has_cD.mul (hR.sub hx)).add (hR.mul (ck_has_cD.sub hs))).sub
    ((hR.mul (hR.sub hx)).mul hi)).mul hi).sub (((ck_has_gArg ht hx h.1).exp h.2).mul
      ((((ck_has_two.mul ((hR.mul ck_has_cD).sub (hx.mul hs))).sub
        (((hR.mul hR).sub (hx.mul hx)).mul hi)).mul hi).mul ck_has_half))

/-- Enclosure of `α + σ t`. -/
def ckLineX (A S T : Iv) : Iv := A.add (S.mul T)

/-- Enclosure of `checksG t (α + σ t)` on a cell, from the mean value theorem. -/
def ckGCell (A S T : Iv) : Iv := ckCentre T (ckGI T.ckMid (ckLineX A S T.ckMid))
    (ckGdI S T (ckLineX A S T))

/-- The condition under which `ckGCell` is an enclosure. -/
def ckGCellB (A S T : Iv) : Bool := ckGB T (ckLineX A S T) && ckGB T.ckMid (ckLineX A S T.ckMid)

theorem ck_has_gCell {A S T : Iv} {α σ t : ℝ} (hα : A.Has α) (hσ : S.Has σ) (ht : T.Has t)
    (h : ckGCellB A S T = true) : (ckGCell A S T).Has (checksG t (α + σ * t)) := by
  simp only [ckGCellB, Bool.and_eq_true] at h
  have h0 : 0 < T.lo := by
    have := h.1
    simp only [ckGB, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  exact ck_has_centre (fun s hs => ck_hasDerivAt_earlyG_line α σ (hs.pos h0))
    (fun s hs => ck_has_gdI hσ hs (hα.add (hσ.mul hs)) h.1)
    (ck_has_gI (ck_has_mid T) (hα.add (hσ.mul (ck_has_mid T))) h.2) ht

/-- `checksG t (α + σ t) > 0` is verified on the cell. -/
def ckGPos (A S T : Iv) : Bool := ckGCellB A S T && decide (0 < (ckGCell A S T).lo)

/-- `checksG t (α + σ t) < 0` is verified on the cell. -/
def ckGNeg (A S T : Iv) : Bool := ckGCellB A S T && decide ((ckGCell A S T).hi < 0)

/-- `checksGd σ t (α + σ t) < k` is verified on the cell. -/
def ckGdLt (k A S T : Iv) : Bool :=
  ckGB T (ckLineX A S T) && decide ((ckGdI S T (ckLineX A S T)).hi < k.lo)

theorem ck_gPos_sound {A S : Iv} {α σ : ℝ} (hα : A.Has α) (hσ : S.Has σ) (T : Iv)
    (h : ckGPos A S T = true) (t : ℝ) (ht : T.Has t) : 0 < checksG t (α + σ * t) := by
  simp only [ckGPos, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (ck_has_gCell hα hσ ht h.1).pos h.2

theorem ck_gNeg_sound {A S : Iv} {α σ : ℝ} (hα : A.Has α) (hσ : S.Has σ) (T : Iv)
    (h : ckGNeg A S T = true) (t : ℝ) (ht : T.Has t) : checksG t (α + σ * t) < 0 := by
  simp only [ckGNeg, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (ck_has_gCell hα hσ ht h.1).neg_of_hi h.2

theorem ck_gdLt_sound {K A S : Iv} {k α σ : ℝ} (hk : K.Has k) (hα : A.Has α) (hσ : S.Has σ) (T : Iv)
    (h : ckGdLt K A S T = true) (t : ℝ) (ht : T.Has t) : checksGd σ t (α + σ * t) < k := by
  simp only [ckGdLt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (ck_has_gdI hσ ht (hα.add (hσ.mul ht)) h.1).lt hk h.2

/-- The interval `{0}`. -/
def ckZero : Iv := ckPt 0

theorem ck_has_zero : ckZero.Has 0 := by simpa [ckZero] using ck_has_pt 0

/-! ### Computations -/

theorem ck_comp_one : ckGrid (ckGPos (rat 42 100) ckZero) 100 52 7 = true := by decide +kernel
theorem ck_comp_two : ckGrid (ckGPos (rat 403 1000) ckZero) 100 60 15 = true := by decide +kernel
theorem ck_comp_three : ckGrid
    (ckGPos (ckCA.add (rat 28 100)) (rat (-28) 100)) 100 76 15 = true := by
  decide +kernel
theorem ck_comp_three_deriv : ckGrid
    (ckBisect (ckGdLt ckZero (ckCA.add (rat 28 100)) (rat (-28) 100)) 4)
    100 92 7 = true := by decide +kernel
theorem ck_comp_right : ckGrid (ckBisect (ckGNeg (rat 43 100) ckZero) 4) 20 9 10 = true := by
  decide +kernel
theorem ck_comp_left : ckGrid (ckBisect (ckGPos ckCA ckZero) 3) 20 9 8 = true := by decide +kernel
theorem ck_comp_left_deriv : ckGrid (ckBisect (ckGdLt (rat (-14) 100) ckCA ckZero) 5) 40 36 3 =
    true := by
  decide +kernel

end Iv

theorem ck_earlyE_pos {t x : ℝ} (ht : 0 < t) (h : 0 < checksG t x) : 0 < earlyE t x := by
  rw [ck_earlyE_eq ht]
  have := gaussDensity_pos ht (switchC + switchD * t)
  positivity

theorem ck_earlyE_neg {t x : ℝ} (ht : 0 < t) (h : checksG t x < 0) : earlyE t x < 0 := by
  rw [ck_earlyE_eq ht]
  have := mul_neg_of_pos_of_neg (gaussDensity_pos ht (switchC + switchD * t)) h
  linarith

/-- If `checksG` vanishes at time `1` on a line and its derivative along the line is below `-k` on
`[t₀, 1]`, with `t₀ > 0`, then it exceeds `k (1 - t)` for `t₀ ≤ t < 1`. -/
theorem ck_earlyG_ge_of_deriv {α σ k t₀ : ℝ} (ht₀ : 0 < t₀) (h1 : checksG 1 (α + σ * 1) = 0)
    (hd : ∀ t, t₀ ≤ t → t ≤ 1 → checksGd σ t (α + σ * t) < -k) {t : ℝ} (h : t₀ ≤ t) (ht : t < 1) :
    k * (1 - t) < checksG t (α + σ * t) := by
  obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope (fun t => checksG t (α + σ * t))
    (fun t => checksGd σ t (α + σ * t)) ht
    (fun y hy => (ck_hasDerivAt_earlyG_line α σ
      (ht₀.trans_le (h.trans hy.1))).continuousAt.continuousWithinAt)
    (fun y hy => ck_hasDerivAt_earlyG_line α σ (ht₀.trans_le (h.trans hy.1.le)))
  have h2 := hd z (h.trans hz.1.le) hz.2.le
  simp only [h1] at e
  rw [e, div_lt_iff₀ (by linarith)] at h2
  linarith

theorem check_tangent_one : ∀ t ∈ Set.Icc (0.52 : ℝ) 0.6, 0 < earlyE t 0.42 := by
  intro t ht
  norm_num at ht
  have h := Iv.ck_grid_sound (Iv.ck_gPos_sound (Iv.has_rat 42 (by norm_num)) Iv.ck_has_zero)
      (by norm_num)
    _ _ Iv.ck_comp_one t (by norm_num; linarith) (by norm_num; linarith)
  refine ck_earlyE_pos (by linarith) ?_
  norm_num at h ⊢
  exact h

theorem check_tangent_two : ∀ t ∈ Set.Icc (0.6 : ℝ) 0.76, 0 < earlyE t 0.403 := by
  intro t ht
  norm_num at ht
  have h := Iv.ck_grid_sound (Iv.ck_gPos_sound (Iv.has_rat 403 (by norm_num)) Iv.ck_has_zero)
      (by norm_num)
    _ _ Iv.ck_comp_two t (by norm_num; linarith) (by norm_num; linarith)
  refine ck_earlyE_pos (by linarith) ?_
  norm_num at h ⊢
  exact h

theorem check_tangent_three : ∀ t ∈ Set.Ico (0.76 : ℝ) 1,
    0 < earlyE t (switchA + 0.28 * (1 - t)) := by
  intro t ht
  norm_num at ht
  have hA := Iv.ck_has_cA.add (Iv.has_rat 28 (q := 100) (by norm_num))
  have hS := Iv.has_rat (-28) (q := 100) (by norm_num)
  refine ck_earlyE_pos (by linarith) ?_
  have e : switchA + 0.28 * (1 - t) = switchA + ((28 : ℤ) : ℝ) / ((100 : ℤ) : ℝ) +
      ((-28 : ℤ) : ℝ) / ((100 : ℤ) : ℝ) * t := by
    push_cast
    ring
  rw [e]
  rcases le_total t 0.92 with h | h
  · norm_num at h
    exact Iv.ck_grid_sound (Iv.ck_gPos_sound hA hS) (by norm_num) _ _ Iv.ck_comp_three t
      (by norm_num; linarith) (by norm_num; linarith)
  · have h0 := ck_earlyG_ge_of_deriv (k := 0) (t₀ := 0.92) (by norm_num)
      (α := switchA + ((28 : ℤ) : ℝ) / ((100 : ℤ) : ℝ)) (σ := ((-28 : ℤ) : ℝ) / ((100 : ℤ) : ℝ))
      (by
        rw [← ck_earlyG_one]
        congr 1
        push_cast
        ring)
      (fun s hs hs1 => by
        norm_num at hs
        rw [neg_zero]
        exact Iv.ck_grid_sound (Iv.ck_bisect_sound (Iv.ck_gdLt_sound Iv.ck_has_zero hA hS) 4)
            (by norm_num) _ _
          Iv.ck_comp_three_deriv s (by norm_num; linarith) (by norm_num; linarith)) h ht.2
    linarith

/-- `earlyE t 0.43 < 0` for `0.45 ≤ t ≤ 1`. -/
theorem ck_earlyE_right {t : ℝ} (h0 : 0.45 ≤ t) (h1 : t ≤ 1) : earlyE t 0.43 < 0 := by
  norm_num at h0
  have h := Iv.ck_grid_sound (Iv.ck_bisect_sound
      (Iv.ck_gNeg_sound (Iv.has_rat 43 (q := 100) (by norm_num))
    Iv.ck_has_zero) 4) (by norm_num) _ _ Iv.ck_comp_right t (by norm_num; linarith)
      (by norm_num; linarith)
  refine ck_earlyE_neg (by linarith) ?_
  norm_num at h ⊢
  exact h

/-- `checksG t a > 0.14 (1 - t)` for `0.9 ≤ t < 1`. -/
theorem ck_earlyG_left_ge {t : ℝ} (h0 : 0.9 ≤ t) (h1 : t < 1) :
    0.14 * (1 - t) < checksG t switchA := by
  have h := ck_earlyG_ge_of_deriv (k := 0.14) (t₀ := 0.9) (α := switchA) (σ := 0) (by norm_num)
    (by rw [zero_mul, add_zero, ck_earlyG_one])
    (fun s hs hs1 => by
      norm_num at hs
      refine lt_of_lt_of_eq (Iv.ck_grid_sound (Iv.ck_bisect_sound (Iv.ck_gdLt_sound
        (Iv.has_rat (-14) (q := 100) (by norm_num)) Iv.ck_has_cA Iv.ck_has_zero) 5) (by norm_num)
          _ _
          Iv.ck_comp_left_deriv s (by norm_num; linarith) (by norm_num; linarith)) ?_
      norm_num) h0 h1
  rwa [zero_mul, add_zero] at h

/-- `earlyE t a > 0` for `0.45 ≤ t < 1`. -/
theorem ck_earlyE_left {t : ℝ} (h0 : 0.45 ≤ t) (h1 : t < 1) : 0 < earlyE t switchA := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) h0
  refine ck_earlyE_pos ht ?_
  rcases le_total t 0.9 with h | h
  · norm_num at h h0
    have h := Iv.ck_grid_sound (Iv.ck_bisect_sound (Iv.ck_gPos_sound Iv.ck_has_cA Iv.ck_has_zero) 3)
      (by norm_num) _ _ Iv.ck_comp_left t (by norm_num; linarith) (by norm_num; linarith)
    rwa [zero_mul, add_zero] at h
  · refine lt_trans ?_ (ck_earlyG_left_ge h h1)
    have : 0 < 1 - t := by linarith
    positivity

/-! ### The sign for other values of `x` -/

theorem ck_hasDerivAt_earlyE {t : ℝ} (ht : 0 < t) (x : ℝ) : HasDerivAt (earlyE t)
    ((x * gaussDensity t x -
      (switchC + switchD * t) * gaussDensity t (switchC + switchD * t)) / (2 * t)) x := by
  have h1 := (((hasDerivAt_id x).sub_const (switchC + switchD * t)).const_mul
    ((switchC + switchD * t) / t * gaussDensity t (switchC + switchD * t))).const_sub
      (gaussDensity t (switchC + switchD * t))
  refine ((h1.sub (hasDerivAt_gaussDensity ht x)).div_const 2).congr_deriv ?_
  field_simp
  ring

theorem ck_hasDerivAt_mul_gaussDensity {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun x => x * gaussDensity t x) (gaussDensity t x * (1 - x ^ 2 / t)) x := by
  refine ((hasDerivAt_id x).fun_mul (hasDerivAt_gaussDensity ht x)).congr_deriv ?_
  simp only [id]
  ring

theorem ck_sqrt_le_edge {t : ℝ} (ht : 0 < t) : √t ≤ switchC + switchD * t := by
  have h1 := switchC_bounds.1
  have h2 := switchD_bounds.1
  have hs := Real.sq_sqrt ht.le
  norm_num at h1 h2
  nlinarith [sq_nonneg (√t - 1 / 2)]

/-- `earlyE t x ≤ 0` for `t > 0` and `√t ≤ x ≤ c + d t`. -/
theorem ck_earlyE_nonpos_outer {t x : ℝ} (ht : 0 < t) (h1 : √t ≤ x)
    (h2 : x ≤ switchC + switchD * t) :
    earlyE t x ≤ 0 := by
  set R := switchC + switchD * t with hR
  have hanti : AntitoneOn (fun x => x * gaussDensity t x) (Set.Icc (√t) R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y _ => (ck_hasDerivAt_mul_gaussDensity ht y).continuousAt.continuousWithinAt)
      (fun y _ => (ck_hasDerivAt_mul_gaussDensity ht y).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(ck_hasDerivAt_mul_gaussDensity ht y).deriv]
    have h3 : 1 ≤ y ^ 2 / t := by
      rw [one_le_div ht]
      calc t = √t ^ 2 := (Real.sq_sqrt ht.le).symm
        _ ≤ y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy.1.le 2
    exact mul_nonpos_of_nonneg_of_nonpos (gaussDensity_pos ht y).le (by linarith)
  have hmono : MonotoneOn (earlyE t) (Set.Icc (√t) R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ => (ck_hasDerivAt_earlyE ht y).continuousAt.continuousWithinAt)
      (fun y _ => (ck_hasDerivAt_earlyE ht y).differentiableAt.differentiableWithinAt)
      fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(ck_hasDerivAt_earlyE ht y).deriv]
    have := hanti ⟨hy.1.le, hy.2.le⟩ ⟨ck_sqrt_le_edge ht, le_rfl⟩ hy.2.le
    exact div_nonneg (sub_nonneg.2 this) (by positivity)
  refine (hmono ⟨h1, h2⟩ ⟨ck_sqrt_le_edge ht, le_rfl⟩ h2).trans (le_of_eq ?_)
  rw [earlyE, ← hR]
  ring

theorem ck_convexOn_earlyE {t : ℝ} (ht : 0 < t) : ConvexOn ℝ (Set.Icc 0 (√t)) (earlyE t) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f'' := fun x => gaussDensity t x * (1 - x ^ 2 / t) / (2 * t))
    (fun y _ => (ck_hasDerivAt_earlyE ht y).continuousAt.continuousWithinAt)
    (fun y _ => (ck_hasDerivAt_earlyE ht y).hasDerivWithinAt)
    (fun y _ => (((ck_hasDerivAt_mul_gaussDensity ht y).sub_const _).div_const _).hasDerivWithinAt)
    fun y hy => ?_
  rw [interior_Icc] at hy
  have h3 : y ^ 2 / t ≤ 1 := by
    rw [div_le_one ht]
    calc y ^ 2 ≤ √t ^ 2 := pow_le_pow_left₀ hy.1.le hy.2.le 2
      _ = t := Real.sq_sqrt ht.le
  exact div_nonneg (mul_nonneg (gaussDensity_pos ht y).le (by linarith)) (by positivity)

/-- `earlyE t x ≥ 0` for `0.45 ≤ t < 1` and `0 ≤ x ≤ a`. -/
theorem ck_earlyE_nonneg_left {t x : ℝ} (h0 : 0.45 ≤ t) (h1 : t < 1) (hx : 0 ≤ x)
    (hxa : x ≤ switchA) : 0 ≤ earlyE t x := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) h0
  have ha : switchA < √t := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have h2 := switchA_bounds.2
    norm_num at h2 h0
    nlinarith
  by_contra hneg
  have hneg := not_le.1 hneg
  have h2 := (ck_convexOn_earlyE ht).le_max_of_mem_Icc ⟨hx, hxa.trans ha.le⟩
    ⟨Real.sqrt_nonneg t, le_rfl⟩ ⟨hxa, ha.le⟩
  have h3 := ck_earlyE_left h0 h1
  have h4 := ck_earlyE_nonpos_outer ht le_rfl (ck_sqrt_le_edge ht)
  exact absurd (h2.trans (max_le hneg.le h4)) (not_le.2 h3)

/-- `earlyE t x ≤ 0` for `0.45 ≤ t ≤ 1` and `0.43 ≤ x ≤ c + d t`. -/
theorem ck_earlyE_nonpos_right {t x : ℝ} (h0 : 0.45 ≤ t) (h1 : t ≤ 1) (hx : 0.43 ≤ x)
    (hxR : x ≤ switchC + switchD * t) : earlyE t x ≤ 0 := by
  have ht : 0 < t := lt_of_lt_of_le (by norm_num) h0
  rcases le_total (√t) x with h | h
  · exact ck_earlyE_nonpos_outer ht h hxR
  · have h2 := (ck_convexOn_earlyE ht).le_max_of_mem_Icc (x := 0.43)
      ⟨by norm_num, hx.trans h⟩ ⟨Real.sqrt_nonneg t, le_rfl⟩ ⟨hx, h⟩
    exact h2.trans (max_le (ck_earlyE_right h0 h1).le
      (ck_earlyE_nonpos_outer ht le_rfl (ck_sqrt_le_edge ht)))

end AmericanPutPremiumCalibratedNearExpiry
