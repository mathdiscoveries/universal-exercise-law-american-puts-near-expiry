/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.ValueAux2
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The value of the constant

With `J = ∫_{-1}^1 t(u) φ(u) / φ(a) dx` for `u = a (1 - x) / 2`, and `z = t(0) φ(0) / φ(a)`, the
constant equals `1/2 - ((1 - φ(b)/φ(a)) / (2d) + a J / 2) / (√(2π) z)`. The tangency equation gives
`φ(b)/φ(a) = 1 / (1 + b (b - a))`. The polynomial approximations bound `J` and `z`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem value_pdf_eq (x : ℝ) : stdPdf x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [stdPdf, gaussianPDFReal_def]

theorem value_pdf_ratio (u : ℝ) :
    stdPdf u = stdPdf switchA * Real.exp ((switchA ^ 2 - u ^ 2) / 2) := by
  rw [value_pdf_eq, value_pdf_eq, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem value_pdf_b : stdPdf switchB =
    stdPdf switchA * (1 / (1 + switchB * (switchB - switchA))) := by
  rw [value_pdf_ratio switchB, ← tangency_at_switch, one_div, ← Real.exp_neg]
  congr 2
  ring

/-- `S = z φ(a) √(2π)`. -/
theorem value_horizon : lateHorizon * (√(2 * Real.pi))⁻¹ = valueZ 1 * stdPdf switchA := by
  have e : valueU 1 = 0 := by simp [valueU]
  rw [valueZ, e, value_pdf_eq, lateHorizon]
  have h : Real.exp ((switchA ^ 2 - 0 ^ 2) / 2) * Real.exp (-switchA ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  linear_combination -(lateTime 0 * (√(2 * Real.pi))⁻¹) * h

/-- The integral in the variable `x`. -/
theorem value_integral : ∫ u in (0 : ℝ)..switchA, lateTime u * stdPdf u =
    stdPdf switchA * (switchA / 2 * ∫ x in (-1 : ℝ)..1, valueZ x) := by
  have h := intervalIntegral.smul_integral_comp_sub_mul (a := -1) (b := 1)
    (fun u : ℝ => lateTime u * stdPdf u) (switchA / 2) (switchA / 2)
  rw [show switchA / 2 - switchA / 2 * 1 = 0 by ring,
    show switchA / 2 - switchA / 2 * -1 = switchA by ring] at h
  rw [← h, smul_eq_mul, mul_left_comm]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have e : switchA / 2 - switchA / 2 * x = valueU x := by unfold valueU; ring
  simp only [e, valueZ]
  rw [value_pdf_ratio (valueU x)]
  ring

/-- Bounds for the integral `J`. -/
theorem value_J_bounds : 4.247199490 ≤ ∫ x in (-1 : ℝ)..1, valueZ x ∧
    ∫ x in (-1 : ℝ)..1, valueZ x ≤ 4.247199533 := by
  have hI : ∀ y ∈ Set.uIcc (-1 : ℝ) 1, |y| ≤ 1 := fun y hy => by
    rw [Set.uIcc_of_le (by norm_num)] at hy
    exact abs_le.2 hy
  have hZ : IntervalIntegrable valueZ volume (-1) 1 := ContinuousOn.intervalIntegrable
    fun y hy => (value_Z_deriv (hI y hy)).continuousAt.continuousWithinAt
  have hD : IntervalIntegrable valueDen volume (-1) 1 := ContinuousOn.intervalIntegrable
    fun y _ => (value_den_deriv y).continuousAt.continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => value_int_deriv y) hD
  have hI' : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |y| ≤ 1 := fun y hy => abs_le.2 hy
  have h1 := intervalIntegral.integral_mono_on (by norm_num) hD
    (hZ.const_mul (1 + 5 / 10 ^ 9)) fun y hy => by
      have := (abs_le.1 (value_den_err (hI' y hy))).2
      show valueDen y ≤ (1 + 5 / 10 ^ 9) * valueZ y
      linarith
  have h2 := intervalIntegral.integral_mono_on (by norm_num)
    (hZ.const_mul (1 - 5 / 10 ^ 9)) hD fun y hy => by
      have := (abs_le.1 (value_den_err (hI' y hy))).1
      show (1 - 5 / 10 ^ 9) * valueZ y ≤ valueDen y
      linarith
  rw [intervalIntegral.integral_const_mul, hi] at h1 h2
  have h3 := value_int_diff
  norm_num at h1 h2 h3 ⊢
  constructor <;> linarith [h3.1, h3.2]

/-- Bounds for `z`. -/
theorem value_z_bounds : 3.975881958 ≤ valueZ 1 ∧ valueZ 1 ≤ 3.975881999 := by
  have h := abs_le.1 (value_den_err (x := 1) (by norm_num))
  have h3 := value_den_right
  norm_num at h h3 ⊢
  constructor <;> linarith [h3.1, h3.2, h.1, h.2]

theorem value_kappa_bounds :
    0.39894228039 ≤ (√(2 * Real.pi))⁻¹ ∧ (√(2 * Real.pi))⁻¹ ≤ 0.39894228041 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  norm_num at h1 h2
  have hs : 0 < √(2 * Real.pi) := by positivity
  constructor
  · rw [le_inv_comm₀ (by norm_num) hs]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    norm_num
    linarith
  · rw [inv_le_comm₀ hs (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    norm_num
    linarith

/-- Bounds for `(1 - φ(b)/φ(a)) / (2d)`. -/
theorem value_early_bounds :
    0.28633397910 ≤ (1 - 1 / (1 + switchB * (switchB - switchA))) / (2 * switchD) ∧
    (1 - 1 / (1 + switchB * (switchB - switchA))) / (2 * switchD) ≤ 0.28633397920 := by
  have ha := abs_le.1 value_a
  have hb := abs_le.1 value_b
  have hc := abs_le.1 value_c
  rw [switchD]
  norm_num at ha hb hc
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  have hw : 1.42732484457 ≤ switchB * (switchB - switchA) ∧
      switchB * (switchB - switchA) ≤ 1.42732484466 := by
    norm_num
    constructor <;> nlinarith
  norm_num at hw
  set w := switchB * (switchB - switchA)
  have hw0 : 0 < 1 + w := by linarith [hw.1]
  have h1 : 0.58802382703 ≤ 1 - 1 / (1 + w) ∧ 1 - 1 / (1 + w) ≤ 0.58802382706 := by
    have e : 1 - 1 / (1 + w) = w / (1 + w) := by field_simp; ring
    rw [e, le_div_iff₀ hw0, div_le_iff₀ hw0]
    norm_num
    constructor <;> linarith [hw.1, hw.2]
  norm_num at h1 ⊢
  have hd : 0 < 2 * (switchB - switchC) := by linarith
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> linarith [h1.1, h1.2]

theorem value_eq : exerciseValue = 1 / 2 - (√(2 * Real.pi))⁻¹ *
    ((1 - 1 / (1 + switchB * (switchB - switchA))) / (2 * switchD) +
      switchA / 2 * ∫ x in (-1 : ℝ)..1, valueZ x) / valueZ 1 := by
  have hz : 0 < valueZ 1 := one_pos.trans_le (value_Z_one_le (by norm_num))
  have hS : 0 < lateHorizon := Real.exp_pos _
  have h := value_horizon
  rw [exerciseValue, value_integral, value_pdf_b]
  set κ := (√(2 * Real.pi))⁻¹
  set p := stdPdf switchA
  set g := 1 / (1 + switchB * (switchB - switchA))
  set J := ∫ x in (-1 : ℝ)..1, valueZ x
  have h1 : 1 / lateHorizon * p = κ / valueZ 1 := by
    field_simp
    linarith
  have e : 1 / lateHorizon * ((p - p * g) / (2 * switchD) + p * (switchA / 2 * J)) =
      1 / lateHorizon * p * ((1 - g) / (2 * switchD) + switchA / 2 * J) := by ring
  rw [e, h1]
  ring

/-- The constant `C` lies strictly between `0.40030837` and `0.40030838`. -/
theorem exerciseValue_bounds : 0.40030837 < exerciseValue ∧ exerciseValue < 0.40030838 := by
  have hz := value_z_bounds
  have hJ := value_J_bounds
  have hk := value_kappa_bounds
  have hg := value_early_bounds
  have ha := abs_le.1 value_half
  rw [value_eq]
  set κ := (√(2 * Real.pi))⁻¹
  set g := (1 - 1 / (1 + switchB * (switchB - switchA))) / (2 * switchD)
  set J := ∫ x in (-1 : ℝ)..1, valueZ x
  set A := switchA / 2
  norm_num at hz hJ hk hg ha
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hJ1, hJ2⟩ := hJ
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hg1, hg2⟩ := hg
  have hA1 : 0.16650938632 ≤ A := by norm_num; linarith [ha.1]
  have hA2 : A ≤ 0.16650938634 := by norm_num; linarith [ha.2]
  norm_num at hA1 hA2
  have hz0 : 0 < valueZ 1 := by linarith
  have h1 := mul_le_mul hA1 hJ1 (by norm_num) (by linarith)
  have h2 := mul_le_mul hA2 hJ2 (by linarith) (by norm_num)
  have h3 := mul_le_mul hk1 (add_le_add hg1 h1) (by norm_num) (by linarith)
  have h4 := mul_le_mul hk2 (add_le_add hg2 h2)
    (add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))) (by norm_num)
  have h5 : κ * (g + A * J) / valueZ 1 < 0.09969163 := by
    rw [div_lt_iff₀ hz0]
    norm_num at h4 ⊢
    linarith
  have h6 : 0.09969162 < κ * (g + A * J) / valueZ 1 := by
    rw [lt_div_iff₀ hz0]
    norm_num at h3 ⊢
    linarith
  norm_num at h5 h6 ⊢
  constructor <;> linarith

end AmericanPutPremiumCalibratedNearExpiry
