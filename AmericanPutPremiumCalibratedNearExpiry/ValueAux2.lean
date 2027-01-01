/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.LateAux
public import AmericanPutPremiumCalibratedNearExpiry.ValueAux
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The error of the polynomial approximations

With `u = a (1 - x) / 2`, the functions `x ↦ η(u)` and `x ↦ t(u) φ(u) / φ(a)` on `[-1, 1]` solve
differential equations with known values at `x = -1`. The polynomials `valueRoot` and `valueDen`
solve them up to small residuals. So they are close to the two functions.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- The point `u = a (1 - x) / 2`. -/
noncomputable def valueU (x : ℝ) : ℝ := switchA / 2 * (1 - x)

/-- The function `x ↦ t(u) φ(u) / φ(a)` with `u = a (1 - x) / 2`. -/
noncomputable def valueZ (x : ℝ) : ℝ :=
  lateTime (valueU x) * Real.exp ((switchA ^ 2 - valueU x ^ 2) / 2)

theorem value_a : |switchA - 0.333018772666695| ≤ 1 / 10 ^ 11 := switchPoint_mem.1
theorem value_b : |switchB - 1.372764011339297| ≤ 1 / 10 ^ 11 := switchPoint_mem.2.1
theorem value_c : |switchC - 0.345949399965066| ≤ 1 / 10 ^ 11 := switchPoint_mem.2.2

theorem value_half : |switchA / 2 - 0.1665093863333475| ≤ 5 / 10 ^ 12 := by
  have h := abs_le.1 value_a
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem value_U_mem {x : ℝ} (hx : |x| ≤ 1) : valueU x ∈ Set.Icc 0 switchA := by
  have h := abs_le.1 hx
  have ha := late_switchA_mem.1
  constructor <;> unfold valueU <;> nlinarith [h.1, h.2]

theorem value_U_deriv (x : ℝ) : HasDerivAt valueU (-(switchA / 2)) x := by
  have h : HasDerivAt valueU (switchA / 2 * -1) x :=
    ((hasDerivAt_id x).const_sub 1).const_mul (switchA / 2)
  rwa [mul_neg_one] at h

theorem value_V_deriv {x : ℝ} (hx : |x| ≤ 1) :
    HasDerivAt (fun x => tangencyRoot (valueU x)) (switchA / 2 *
      (1 - valueU x * tangencyRoot (valueU x)) / (tangencyRoot (valueU x) ^ 2 - 1)) x := by
  have h := (late_hasDerivAt_root (late_lt_one (value_U_mem hx))).comp x (value_U_deriv x)
  convert h using 1
  · rfl
  · ring

/-- `A²` is close to the square of the centre, for `A = a / 2`. -/
theorem value_half_sq : |(switchA / 2) ^ 2 - 0.1665093863333475 ^ 2| ≤ 2 / 10 ^ 12 := by
  have h := abs_le.1 value_half
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2]

/-- The algebra behind the first differential inequality. -/
theorem value_root_step {A A₀ s V P P' : ℝ} (hA : |A - A₀| ≤ 5 / 10 ^ 12)
    (hA2 : |A ^ 2 - A₀ ^ 2| ≤ 2 / 10 ^ 12) (hA0 : 0 ≤ A) (hA1 : A ≤ 0.1666) (hs0 : 0 ≤ s)
    (hs2 : s ≤ 2) (hV : 1.37 < V) (hV' : V < 1.59) (hP : 1.36 ≤ P) (hP' : P ≤ 1.59)
    (hr : |P' * (P ^ 2 - 1) - A₀ * (1 - A₀ * s * P)| ≤ 1 / 10 ^ 15) :
    |A * (1 - A * s * V) / (V ^ 2 - 1) - P'| ≤ 1 * |V - P| + 2 / 10 ^ 11 := by
  norm_num at hA1 hV hV' hP hP'
  have h1 : 0.87 < V ^ 2 - 1 := by norm_num; nlinarith
  have h2 : 0.84 < P ^ 2 - 1 := by norm_num; nlinarith
  norm_num at h1 h2
  have h1' : 0 < V ^ 2 - 1 := by linarith
  have h2' : 0 < P ^ 2 - 1 := by linarith
  have e : A * (1 - A * s * V) / (V ^ 2 - 1) - P' =
      A * (P + V - A * s * (1 + P * V)) / ((V ^ 2 - 1) * (P ^ 2 - 1)) * (P - V) +
      ((A - A₀) - (A ^ 2 - A₀ ^ 2) * (s * P) - (P' * (P ^ 2 - 1) - A₀ * (1 - A₀ * s * P))) /
        (P ^ 2 - 1) := by
    field_simp
    ring
  have hAs0 : 0 ≤ A * s := mul_nonneg hA0 hs0
  have hAs : A * s ≤ 0.34 := by norm_num; nlinarith
  norm_num at hAs
  have hPV : 1 + P * V ≤ 3.6 := by norm_num; nlinarith
  have hPV0 : 0 < 1 + P * V := by nlinarith
  norm_num at hPV
  have hq0 : 0 ≤ P + V - A * s * (1 + P * V) := by nlinarith
  have hq1 : P + V - A * s * (1 + P * V) ≤ 3.18 := by norm_num; nlinarith [mul_nonneg hAs0 hPV0.le]
  norm_num at hq1
  have hd : 0.7 < (V ^ 2 - 1) * (P ^ 2 - 1) := by norm_num; nlinarith
  norm_num at hd
  have hk : |A * (P + V - A * s * (1 + P * V)) / ((V ^ 2 - 1) * (P ^ 2 - 1))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    nlinarith
  have hsP : |s * P| ≤ 3.18 := by
    rw [abs_of_nonneg (by positivity)]
    norm_num
    nlinarith
  norm_num at hsP
  have hm : |(A ^ 2 - A₀ ^ 2) * (s * P)| ≤ 2 / 10 ^ 12 * 3.18 := by
    rw [abs_mul]
    refine mul_le_mul hA2 ?_ (abs_nonneg _) (by positivity)
    norm_num
    exact hsP
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_sub_comm P V]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  · rw [abs_div, abs_of_pos h2', div_le_iff₀ h2']
    have h3 := abs_le.1 hA
    have h4 := abs_le.1 hm
    have h5 := abs_le.1 hr
    norm_num at h3 h4 h5 ⊢
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

theorem value_half_le : 0 ≤ switchA / 2 ∧ switchA / 2 ≤ 0.1666 := by
  have h := switchA_bounds
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem value_root_err {x : ℝ} (hx : |x| ≤ 1) :
    |tangencyRoot (valueU x) - valueRoot x| ≤ 1 / 10 ^ 9 := by
  have hI : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |y| ≤ 1 := fun y hy => abs_le.2 hy
  have hd : ∀ y, |y| ≤ 1 → HasDerivAt (fun y => tangencyRoot (valueU y) - valueRoot y) _ y :=
    fun y hy => (value_V_deriv hy).sub (value_root_deriv y)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 11 / 10 ^ 12) (K := 1)
    (ε := 2 / 10 ^ 11) (a := -1) (b := 1)
    (fun y hy => (hd y (hI y hy)).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (hI y ⟨hy.1, hy.2.le⟩)).hasDerivWithinAt) ?_ ?_ x (abs_le.1 hx)
  · rw [gronwallBound_of_K_ne_0 one_ne_zero, Real.norm_eq_abs] at h
    refine h.trans ?_
    have h1 : Real.exp (1 * (x - -1)) ≤ 9 := by
      have h2 : Real.exp (1 * (x - -1)) ≤ Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hx).2])
      have h3 := Real.exp_one_lt_d9
      have h4 := Real.exp_pos 1
      norm_num at h3
      nlinarith
    norm_num at h1 ⊢
    linarith
  · have e : valueU (-1) = switchA := by unfold valueU; ring
    have h1 := abs_le.1 value_b
    have h2 := abs_le.1 value_root_left
    rw [Real.norm_eq_abs, e, late_root_switchA, abs_le]
    norm_num at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro y hy
    have hy1 := hI y ⟨hy.1, hy.2.le⟩
    have hb := late_root_bounds (value_U_mem hy1)
    have hP := value_root_mem hy1
    exact value_root_step value_half value_half_sq value_half_le.1 value_half_le.2
      (by linarith [hy.2]) (by linarith [hy.1]) hb.1 hb.2 hP.1 hP.2 (value_root_residual hy1)

/-! ### The time -/

theorem value_rate_continuousOn : ContinuousOn lateRate (Set.Iio 1) := by
  have h : ContinuousOn tangencyRoot (Set.Iio 1) :=
    fun u hu => (late_hasDerivAt_root hu).continuousAt.continuousWithinAt
  unfold lateRate
  exact continuousOn_const.mul ((h.add (continuousOn_const.div h
    fun u hu => (zero_lt_one.trans (late_root_gt hu)).ne')).sub continuousOn_id)

theorem value_time_deriv {u : ℝ} (hu : u ∈ Set.Icc 0 switchA) :
    HasDerivAt lateTime (-lateRate u * lateTime u) u := by
  have hsub : Set.uIcc u switchA ⊆ Set.Iio 1 := by
    rw [Set.uIcc_of_le hu.2]
    exact fun y hy => hy.2.trans_lt (late_lt_one late_switchA_mem)
  have h := intervalIntegral.integral_hasDerivAt_left
    ((value_rate_continuousOn.mono hsub).intervalIntegrable)
    (value_rate_continuousOn.stronglyMeasurableAtFilter isOpen_Iio u (late_lt_one hu))
    (value_rate_continuousOn.continuousAt (Iio_mem_nhds (late_lt_one hu)))
  have h2 := h.exp
  rw [mul_comm] at h2
  exact h2

theorem value_time_one_le {u : ℝ} (hu : u ∈ Set.Icc 0 switchA) : 1 ≤ lateTime u := by
  refine Real.one_le_exp (intervalIntegral.integral_nonneg hu.2 fun z hz => ?_)
  have hz1 := late_lt_one ⟨hu.1.trans hz.1, hz.2⟩
  have hz2 := late_root_gt hz1
  have : 0 < 1 / tangencyRoot z := by positivity
  unfold lateRate
  linarith

theorem value_Z_deriv {x : ℝ} (hx : |x| ≤ 1) :
    HasDerivAt valueZ (switchA / 2 * (2 * (tangencyRoot (valueU x) + 1 / tangencyRoot (valueU x)) -
      switchA / 2 * (1 - x)) * valueZ x) x := by
  have h1 := (value_time_deriv (value_U_mem hx)).comp x (value_U_deriv x)
  have h2 := (((value_U_deriv x).pow 2).const_sub (switchA ^ 2)).div_const 2
  have h3 := h1.mul h2.exp
  convert h3 using 1
  · rfl
  · simp only [valueZ, lateRate, Function.comp_apply, Pi.pow_apply]
    rw [show switchA / 2 * (1 - x) = valueU x from rfl]
    push_cast
    ring

theorem value_Z_one_le {x : ℝ} (hx : |x| ≤ 1) : 1 ≤ valueZ x := by
  have h := value_U_mem hx
  have h1 : 1 ≤ Real.exp ((switchA ^ 2 - valueU x ^ 2) / 2) := by
    refine Real.one_le_exp (div_nonneg (sub_nonneg.2 ?_) zero_le_two)
    exact pow_le_pow_left₀ h.1 h.2 2
  have h2 := value_time_one_le h
  unfold valueZ
  nlinarith

theorem value_Z_left : valueZ (-1) = 1 := by
  have e : valueU (-1) = switchA := by unfold valueU; ring
  simp [valueZ, e, lateTime]

/-- The algebra behind the second differential inequality. -/
theorem value_den_step {A A₀ s V P q q' : ℝ} (hA : |A - A₀| ≤ 5 / 10 ^ 12)
    (hA2 : |A ^ 2 - A₀ ^ 2| ≤ 2 / 10 ^ 12) (hA0 : 0 ≤ A₀) (hA1 : A₀ ≤ 0.1666) (hs0 : 0 ≤ s)
    (hs2 : s ≤ 2) (hV : 1.37 < V) (hV' : V < 1.59) (hP : 1.36 ≤ P)
    (hq : |q| ≤ 4) (hPV : |V - P| ≤ 1 / 10 ^ 9)
    (hr : |P * q' - A₀ * (2 * (P ^ 2 + 1) - A₀ * s * P) * q| ≤ 1 / 10 ^ 10) :
    |q' - A * (2 * (V + 1 / V) - A * s) * q| ≤ 2 / 10 ^ 9 := by
  norm_num at hA1 hV hV' hP
  have hP0 : 0 < P := by linarith
  have hV0 : 0 < V := by linarith
  have hPV1 : 1 < P * V := by nlinarith
  have e : q' - A * (2 * (V + 1 / V) - A * s) * q =
      (P * q' - A₀ * (2 * (P ^ 2 + 1) - A₀ * s * P) * q) / P +
        (-(2 * A₀ * (1 - 1 / (P * V)) * (V - P)) - (A - A₀) * (2 * (V + 1 / V)) +
          (A ^ 2 - A₀ ^ 2) * s) * q := by
    field_simp
    ring
  have h1 : |2 * A₀ * (1 - 1 / (P * V)) * (V - P)| ≤ 0.3332 * (1 / 10 ^ 9) := by
    have h0 : 0 < 1 / (P * V) := by positivity
    have h0' : 1 / (P * V) < 1 := (div_lt_one (by positivity)).2 hPV1
    rw [abs_mul]
    refine mul_le_mul ?_ hPV (abs_nonneg _) (by norm_num)
    rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    have h6 := mul_nonneg hA0 h0.le
    norm_num at h6 ⊢
    linarith
  have h2 : |(A - A₀) * (2 * (V + 1 / V))| ≤ 5 / 10 ^ 12 * 6 := by
    have h0 : 0 < 1 / V := by positivity
    have h0' : 1 / V < 1 := (div_lt_one hV0).2 (by linarith)
    rw [abs_mul]
    refine mul_le_mul hA ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h3 : |(A ^ 2 - A₀ ^ 2) * s| ≤ 2 / 10 ^ 12 * 2 := by
    rw [abs_mul, abs_of_nonneg hs0]
    exact mul_le_mul hA2 hs2 hs0 (by positivity)
  have h4 : |(P * q' - A₀ * (2 * (P ^ 2 + 1) - A₀ * s * P) * q) / P| ≤ 1 / 10 ^ 10 := by
    rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
    refine hr.trans ?_
    norm_num
    linarith
  have h5 : |(-(2 * A₀ * (1 - 1 / (P * V)) * (V - P)) - (A - A₀) * (2 * (V + 1 / V)) +
      (A ^ 2 - A₀ ^ 2) * s)| ≤ 4 / 10 ^ 10 := by
    have h1 := abs_le.1 h1
    have h2 := abs_le.1 h2
    have h3 := abs_le.1 h3
    norm_num at h1 h2 h3 ⊢
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h4 ((abs_mul _ _).trans_le
    (mul_le_mul h5 hq (abs_nonneg _) (by positivity)))).trans ?_)
  norm_num

/-- The relative error of `valueDen` is at most `5 · 10⁻⁹`. -/
theorem value_den_err {x : ℝ} (hx : |x| ≤ 1) :
    |valueDen x - valueZ x| ≤ 5 / 10 ^ 9 * valueZ x := by
  have hI : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |y| ≤ 1 := fun y hy => abs_le.2 hy
  have hZ : ∀ y, |y| ≤ 1 → 0 < valueZ y := fun y hy => one_pos.trans_le (value_Z_one_le hy)
  have hd : ∀ y, |y| ≤ 1 → HasDerivAt (fun y => valueDen y / valueZ y) _ y :=
    fun y hy => (value_den_deriv y).div (value_Z_deriv hy) (hZ y hy).ne'
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 2 / 10 ^ 9) (fun y hy => (hd y (hI y hy)).hasDerivWithinAt) ?_
    (Set.left_mem_Icc.2 (by norm_num)) (abs_le.1 hx)
  · rw [value_Z_left, Real.norm_eq_abs, Real.norm_eq_abs, div_one,
      abs_of_nonneg (show 0 ≤ x - -1 by linarith [(abs_le.1 hx).1])] at h
    have h1 := abs_le.1 value_den_left
    have h2 : 2 / 10 ^ 9 * (x - -1) ≤ 2 / 10 ^ 9 * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hx).2]) (by positivity)
    have h3 := abs_le.1 (h.trans h2)
    have h4 : |valueDen x / valueZ x - 1| ≤ 5 / 10 ^ 9 := by
      rw [abs_le]
      norm_num at h1 h3 ⊢
      constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
    have hz := hZ x hx
    have e : valueDen x - valueZ x = (valueDen x / valueZ x - 1) * valueZ x := by
      field_simp
    rw [e, abs_mul, abs_of_pos hz]
    exact mul_le_mul_of_nonneg_right h4 hz.le
  · intro y hy
    have hy1 := hI y hy
    have hz := hZ y hy1
    have hz1 := value_Z_one_le hy1
    have hb := late_root_bounds (value_U_mem hy1)
    have hs := value_den_step value_half value_half_sq (by norm_num) (by norm_num)
      (by linarith [hy.2]) (by linarith [hy.1]) hb.1 hb.2 (value_root_mem hy1).1 (value_den_abs hy1)
      (value_root_err hy1) (value_den_residual hy1)
    rw [Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) ((div_le_self (abs_nonneg _) hz1).trans hs)
    rw [← abs_of_pos hz, ← abs_div, abs_of_pos hz]
    congr 1
    field_simp

end AmericanPutPremiumCalibratedNearExpiry
