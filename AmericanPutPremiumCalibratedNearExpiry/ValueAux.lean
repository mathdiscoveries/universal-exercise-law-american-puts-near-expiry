/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Real.Sqrt

/-!
# Two polynomials with integer coefficients

A list `[c₀, c₁, …]` of integers stands for the polynomial `c₀ + c₁ x + ⋯`. The kernel computes
sums, products, derivatives and the sum of the absolute values of the coefficients. The two lists
`valueP` and `valueQ` are in units of `10⁻²⁰`. The first approximates the tangency root on
`[0, a]`, the second an antiderivative of `t(u) φ(u) / φ(a)`, in the variable `x ∈ [-1, 1]` with
`u = a (1 - x) / 2`. The estimates bound their residuals in the two differential equations.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

/-- The value at `x` of the polynomial with the given coefficients. -/
def valueEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: l, x => c + x * valueEval l x

/-- The value at an integer. -/
def valueAt : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: l, x => c + x * valueAt l x

/-- Sum of two polynomials. -/
def valueAdd : List ℤ → List ℤ → List ℤ
  | [], m => m
  | c :: l, [] => c :: l
  | c :: l, e :: m => (c + e) :: valueAdd l m

/-- Product of a polynomial and an integer. -/
def valueSmul (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => k * c :: valueSmul k l

/-- Product of two polynomials. -/
def valueMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: l, m => valueAdd (valueSmul c m) (0 :: valueMul l m)

/-- Derivative of a polynomial. -/
def valueDer : List ℤ → List ℤ
  | [] => []
  | _ :: l => valueAdd l (0 :: valueDer l)

/-- Sum of the absolute values of the coefficients. -/
def valueAbs : List ℤ → ℕ
  | [] => 0
  | c :: l => c.natAbs + valueAbs l

theorem value_eval_at (l : List ℤ) (n : ℤ) : valueEval l n = valueAt l n := by
  induction l with
  | nil => simp [valueEval, valueAt]
  | cons c l ih => simp [valueEval, valueAt, ih]

theorem value_eval_add (l m : List ℤ) (x : ℝ) :
    valueEval (valueAdd l m) x = valueEval l x + valueEval m x := by
  induction l generalizing m with
  | nil => simp [valueEval, valueAdd]
  | cons c l ih =>
    cases m with
    | nil => simp [valueEval, valueAdd]
    | cons e m =>
      simp only [valueEval, valueAdd, ih]
      push_cast
      ring

theorem value_eval_smul (k : ℤ) (l : List ℤ) (x : ℝ) :
    valueEval (valueSmul k l) x = k * valueEval l x := by
  induction l with
  | nil => simp [valueEval, valueSmul]
  | cons c l ih =>
    simp only [valueEval, valueSmul, ih]
    push_cast
    ring

theorem value_eval_mul (l m : List ℤ) (x : ℝ) :
    valueEval (valueMul l m) x = valueEval l x * valueEval m x := by
  induction l with
  | nil => simp [valueEval, valueMul]
  | cons c l ih =>
    simp only [valueEval, valueMul, value_eval_add, value_eval_smul, ih]
    push_cast
    ring

theorem value_hasDerivAt (l : List ℤ) (x : ℝ) :
    HasDerivAt (valueEval l) (valueEval (valueDer l) x) x := by
  induction l with
  | nil => exact hasDerivAt_const x 0
  | cons c l ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add (c : ℝ)
    simp only [valueDer, value_eval_add, valueEval]
    convert h using 1
    · rfl
    · simp

theorem value_abs_le (l : List ℤ) {x : ℝ} (hx : |x| ≤ 1) : |valueEval l x| ≤ valueAbs l := by
  induction l with
  | nil => simp [valueEval, valueAbs]
  | cons c l ih =>
    simp only [valueEval, valueAbs]
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
    have := mul_le_mul hx ih (abs_nonneg _) zero_le_one
    linarith

/-- The coefficients of the approximation to the tangency root. -/
def valueP : List ℤ :=
  [147701558877039696588, 10626373180557701651, 196675921809267923, -4524752384510680,
    19252615253485, 4262906946796, -222436548776, 4196614673, 162295327, -15946654, 548632]

/-- The coefficients of the approximation to an antiderivative of `t(u) φ(u) / φ(a)`. -/
def valueQ : List ℤ :=
  [0, 194777860083380650984, 67160952754272359460, 16960672764573378523, 3473672883237725634,
    608141821345976572, 93982992309550069, 13100676352325242, 1672777900108565,
    197924385819593, 21896029730588, 2281047112622, 225075787067, 21136893481, 1896850551,
    163232788]

/-- `10⁶⁰` times the residual of the first differential equation. -/
def valueResP : List ℤ :=
  valueAdd (valueMul (valueDer valueP) (valueAdd (valueMul valueP valueP) [-10 ^ 40]))
    (valueAdd [-16650938633334750000 * 10 ^ 40]
      (valueSmul (16650938633334750000 ^ 2) (valueMul [1, -1] valueP)))

/-- `10⁸⁰` times the residual of the second differential equation. -/
def valueResQ : List ℤ :=
  valueAdd (valueSmul (10 ^ 40) (valueMul valueP (valueDer (valueDer valueQ))))
    (valueAdd (valueSmul (-2 * 16650938633334750000)
        (valueMul (valueAdd (valueMul valueP valueP) [10 ^ 40]) (valueDer valueQ)))
      (valueSmul (16650938633334750000 ^ 2)
        (valueMul [1, -1] (valueMul valueP (valueDer valueQ)))))

theorem value_check_resP : valueAbs valueResP ≤ 10 ^ 45 := by decide +kernel
theorem value_check_resQ : valueAbs valueResQ ≤ 10 ^ 70 := by decide +kernel
theorem value_check_size : valueAbs (valueP.tail) ≤ 11 * 10 ^ 18 := by decide +kernel
theorem value_check_sizeQ : valueAbs (valueDer valueQ) ≤ 4 * 10 ^ 20 := by decide +kernel
theorem value_check_left : (valueAt valueP (-1) - 137276401133929700000).natAbs ≤ 10 ^ 6 ∧
    (valueAt (valueDer valueQ) (-1) - 10 ^ 20).natAbs ≤ 10 ^ 9 := by decide +kernel
theorem value_check_right : 397588197810000000000 ≤ valueAt (valueDer valueQ) 1 ∧
    valueAt (valueDer valueQ) 1 ≤ 397588197820000000000 := by decide +kernel
theorem value_check_int : 424719951140000000000 ≤ valueAt valueQ 1 - valueAt valueQ (-1) ∧
    valueAt valueQ 1 - valueAt valueQ (-1) ≤ 424719951150000000000 := by decide +kernel

/-- The approximation to the tangency root. -/
noncomputable def valueRoot (x : ℝ) : ℝ := valueEval valueP x / 10 ^ 20
/-- The derivative of `valueRoot`. -/
noncomputable def valueRoot' (x : ℝ) : ℝ := valueEval (valueDer valueP) x / 10 ^ 20
/-- The approximation to an antiderivative of `t(u) φ(u) / φ(a)`. -/
noncomputable def valueInt (x : ℝ) : ℝ := valueEval valueQ x / 10 ^ 20
/-- The approximation to `t(u) φ(u) / φ(a)`, the derivative of `valueInt`. -/
noncomputable def valueDen (x : ℝ) : ℝ := valueEval (valueDer valueQ) x / 10 ^ 20
/-- The derivative of `valueDen`. -/
noncomputable def valueDen' (x : ℝ) : ℝ := valueEval (valueDer (valueDer valueQ)) x / 10 ^ 20

theorem value_root_deriv (x : ℝ) : HasDerivAt valueRoot (valueRoot' x) x :=
  (value_hasDerivAt _ x).div_const _
theorem value_int_deriv (x : ℝ) : HasDerivAt valueInt (valueDen x) x :=
  (value_hasDerivAt _ x).div_const _
theorem value_den_deriv (x : ℝ) : HasDerivAt valueDen (valueDen' x) x :=
  (value_hasDerivAt _ x).div_const _

/-- The first differential equation with residual at most `10⁻¹⁵`. -/
theorem value_root_residual {x : ℝ} (hx : |x| ≤ 1) :
    |valueRoot' x * (valueRoot x ^ 2 - 1) - 0.1665093863333475 *
      (1 - 0.1665093863333475 * (1 - x) * valueRoot x)| ≤ 1 / 10 ^ 15 := by
  have h := (value_abs_le valueResP hx).trans (Nat.cast_le.2 value_check_resP)
  have e : valueRoot' x * (valueRoot x ^ 2 - 1) - 0.1665093863333475 *
      (1 - 0.1665093863333475 * (1 - x) * valueRoot x) = valueEval valueResP x / 10 ^ 60 := by
    simp only [valueResP, value_eval_add, value_eval_mul, value_eval_smul, valueRoot, valueRoot']
    simp only [valueEval]
    push_cast
    ring
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 10 ^ 60 by positivity), div_le_iff₀ (by positivity)]
  refine h.trans ?_
  norm_num

/-- The second differential equation with residual at most `10⁻¹⁰`. -/
theorem value_den_residual {x : ℝ} (hx : |x| ≤ 1) :
    |valueRoot x * valueDen' x - 0.1665093863333475 * (2 * (valueRoot x ^ 2 + 1) -
      0.1665093863333475 * (1 - x) * valueRoot x) * valueDen x| ≤ 1 / 10 ^ 10 := by
  have h := (value_abs_le valueResQ hx).trans (Nat.cast_le.2 value_check_resQ)
  have e : valueRoot x * valueDen' x - 0.1665093863333475 * (2 * (valueRoot x ^ 2 + 1) -
      0.1665093863333475 * (1 - x) * valueRoot x) * valueDen x =
        valueEval valueResQ x / 10 ^ 80 := by
    simp only [valueResQ, value_eval_add, value_eval_mul, value_eval_smul, valueRoot, valueDen,
      valueDen']
    simp only [valueEval]
    push_cast
    ring
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 10 ^ 80 by positivity), div_le_iff₀ (by positivity)]
  refine h.trans ?_
  norm_num

/-- `1.36 ≤ valueRoot x ≤ 1.59` for `|x| ≤ 1`. -/
theorem value_root_mem {x : ℝ} (hx : |x| ≤ 1) : 1.36 ≤ valueRoot x ∧ valueRoot x ≤ 1.59 := by
  have h := (value_abs_le valueP.tail hx).trans (Nat.cast_le.2 value_check_size)
  have e : valueEval valueP x = 147701558877039696588 + x * valueEval valueP.tail x := by
    rw [show valueP = 147701558877039696588 :: valueP.tail from rfl, valueEval]
    simp
  have h1 := mul_le_mul hx h (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at h1
  have h2 := abs_le.1 h1
  push_cast at h2
  rw [valueRoot, e, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> norm_num at h2 ⊢ <;> linarith [h2.1, h2.2]

theorem value_den_abs {x : ℝ} (hx : |x| ≤ 1) : |valueDen x| ≤ 4 := by
  have h := (value_abs_le (valueDer valueQ) hx).trans (Nat.cast_le.2 value_check_sizeQ)
  rw [valueDen, abs_div, abs_of_pos (show (0 : ℝ) < 10 ^ 20 by positivity),
    div_le_iff₀ (by positivity)]
  exact h.trans_eq (by push_cast; ring)

theorem value_root_left : |valueRoot (-1) - 1.372764011339297| ≤ 1 / 10 ^ 14 := by
  have h : ((valueAt valueP (-1) - 137276401133929700000).natAbs : ℝ) ≤ ((10 ^ 6 : ℕ) : ℝ) :=
    Nat.cast_le.2 value_check_left.1
  rw [Nat.cast_natAbs] at h
  push_cast at h
  rw [← value_eval_at] at h
  have h := abs_le.1 h
  push_cast at h
  rw [valueRoot, abs_le]
  constructor <;> linarith [h.1, h.2]

theorem value_den_left : |valueDen (-1) - 1| ≤ 1 / 10 ^ 11 := by
  have h : ((valueAt (valueDer valueQ) (-1) - 10 ^ 20).natAbs : ℝ) ≤ ((10 ^ 9 : ℕ) : ℝ) :=
    Nat.cast_le.2 value_check_left.2
  rw [Nat.cast_natAbs] at h
  push_cast at h
  rw [← value_eval_at] at h
  have h := abs_le.1 h
  push_cast at h
  rw [valueDen, abs_le]
  constructor <;> linarith [h.1, h.2]

theorem value_den_right : 3.9758819781 ≤ valueDen 1 ∧ valueDen 1 ≤ 3.9758819782 := by
  have h1 : ((397588197810000000000 : ℤ) : ℝ) ≤ _ := Int.cast_le.2 value_check_right.1
  have h2 : _ ≤ ((397588197820000000000 : ℤ) : ℝ) := Int.cast_le.2 value_check_right.2
  rw [← value_eval_at] at h1 h2
  push_cast at h1 h2
  rw [valueDen]
  constructor <;> linarith

theorem value_int_diff : 4.2471995114 ≤ valueInt 1 - valueInt (-1) ∧
    valueInt 1 - valueInt (-1) ≤ 4.2471995115 := by
  have h1 : ((424719951140000000000 : ℤ) : ℝ) ≤ _ := Int.cast_le.2 value_check_int.1
  have h2 : _ ≤ ((424719951150000000000 : ℤ) : ℝ) := Int.cast_le.2 value_check_int.2
  push_cast at h1 h2
  rw [← value_eval_at, ← value_eval_at] at h1 h2
  push_cast at h1 h2
  rw [valueInt, valueInt]
  constructor <;> linarith

end AmericanPutPremiumCalibratedNearExpiry
