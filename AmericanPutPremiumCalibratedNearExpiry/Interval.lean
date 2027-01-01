/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Gauss
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fixed-point interval arithmetic

An interval is a pair of integers in units of `2⁻⁶⁴`. Every operation rounds outwards. The result
contains the exact value, provided that divisors have a positive lower end, exponents are at most
`128`, and square roots are taken of nonnegative numbers. The kernel evaluates the operations on
integer literals. The functions covered are the field operations, the square root, the exponential,
and the normal density `φ` and distribution function `Φ`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- An interval with integer endpoints in units of `2⁻⁶⁴`. -/
structure Iv where
  lo : ℤ
  hi : ℤ

namespace Iv

/-- The real number `x` lies in the interval `I`. -/
def Has (I : Iv) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x * 2 ^ 64 ∧ x * 2 ^ 64 ≤ I.hi

/-! ### Rounding -/

theorem floor_le (n : ℤ) {d : ℤ} (hd : 0 < d) : ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / d := by
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ h]
  exact_mod_cast Int.ediv_mul_le n hd.ne'

theorem le_ceil (n : ℤ) {d : ℤ} (hd : 0 < d) : (n : ℝ) / d ≤ ((-(-n / d) : ℤ) : ℝ) := by
  have h := floor_le (-n) hd
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

/-! ### Field operations -/

/-- Sum. -/
def add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
/-- Difference. -/
def sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo⟩
/-- Negation. -/
def neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩
/-- Product. -/
def mul (I J : Iv) : Iv :=
  let p := I.lo * J.lo
  let q := I.lo * J.hi
  let r := I.hi * J.lo
  let s := I.hi * J.hi
  ⟨min (min p q) (min r s) / 18446744073709551616,
    -(-max (max p q) (max r s) / 18446744073709551616)⟩
/-- Reciprocal of an interval with positive lower end. -/
def inv (I : Iv) : Iv :=
  ⟨340282366920938463463374607431768211456 / I.hi,
    -(-340282366920938463463374607431768211456 / I.lo)⟩
/-- Quotient by an interval with positive lower end. -/
def div (I J : Iv) : Iv := mul I (inv J)
/-- The rational number `p / q` for `q > 0`. -/
def rat (p q : ℤ) : Iv := ⟨p * 18446744073709551616 / q, -(-(p * 18446744073709551616) / q)⟩
/-- Convex hull. -/
def hull (I J : Iv) : Iv := ⟨min I.lo J.lo, max I.hi J.hi⟩

theorem Has.add {I J : Iv} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) : (I.add J).Has (x + y) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor <;> simp only [Iv.add] <;> push_cast <;> linarith

theorem Has.neg {I : Iv} {x : ℝ} (hx : I.Has x) : I.neg.Has (-x) := by
  obtain ⟨h1, h2⟩ := hx
  constructor <;> simp only [Iv.neg] <;> push_cast <;> linarith

theorem Has.sub {I J : Iv} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) : (I.sub J).Has (x - y) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor <;> simp only [Iv.sub] <;> push_cast <;> linarith

theorem mul_bounds {a b c d x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y) (h4 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  constructor
  · rcases le_total 0 y with hy | hy
    · have : a * y ≤ x * y := mul_le_mul_of_nonneg_right h1 hy
      refine le_trans ?_ this
      rcases le_total 0 a with ha | ha
      · exact (min_le_left _ _).trans ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 ha))
      · exact (min_le_left _ _).trans ((min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 ha))
    · have : b * y ≤ x * y := mul_le_mul_of_nonpos_right h2 hy
      refine le_trans ?_ this
      rcases le_total 0 b with ha | ha
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 ha))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 ha))
  · rcases le_total 0 y with hy | hy
    · have : x * y ≤ b * y := mul_le_mul_of_nonneg_right h2 hy
      refine le_trans this ?_
      rcases le_total 0 b with ha | ha
      · exact (mul_le_mul_of_nonneg_left h4 ha).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (mul_le_mul_of_nonpos_left h3 ha).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have : x * y ≤ a * y := mul_le_mul_of_nonpos_right h1 hy
      refine le_trans this ?_
      rcases le_total 0 a with ha | ha
      · exact (mul_le_mul_of_nonneg_left h4 ha).trans ((le_max_right _ _).trans (le_max_left _ _))
      · exact (mul_le_mul_of_nonpos_left h3 ha).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem Has.mul {I J : Iv} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) : (I.mul J).Has (x * y) := by
  obtain ⟨h1, h2⟩ := mul_bounds hx.1 hx.2 hy.1 hy.2
  have e : x * y * 2 ^ 64 = x * 2 ^ 64 * (y * 2 ^ 64) / ((18446744073709551616 : ℤ) : ℝ) := by
    push_cast; ring
  have hp : (0 : ℝ) < ((18446744073709551616 : ℤ) : ℝ) := by norm_num
  constructor
  · rw [e]
    refine (floor_le _ (by norm_num)).trans (div_le_div_of_nonneg_right ?_ hp.le)
    push_cast
    exact h1
  · rw [e]
    refine le_trans (div_le_div_of_nonneg_right ?_ hp.le) (le_ceil _ (by norm_num))
    push_cast
    exact h2

theorem Has.inv {I : Iv} {x : ℝ} (hx : I.Has x) (h : 0 < I.lo) : I.inv.Has x⁻¹ := by
  obtain ⟨h1, h2⟩ := hx
  have hl : (0 : ℝ) < I.lo := by exact_mod_cast h
  have hX : 0 < x * 2 ^ 64 := hl.trans_le h1
  have hx0 : 0 < x := by
    by_contra hx
    nlinarith [not_lt.1 hx]
  have hhi : (0 : ℝ) < I.hi := hX.trans_le h2
  have hhi' : 0 < I.hi := by exact_mod_cast hhi
  have e : x⁻¹ * 2 ^ 64 =
      ((340282366920938463463374607431768211456 : ℤ) : ℝ) / (x * 2 ^ 64) := by
    push_cast; field_simp; norm_num
  constructor
  · rw [e]
    refine (floor_le _ hhi').trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hX h2
  · rw [e]
    refine le_trans ?_ (le_ceil _ h)
    exact div_le_div_of_nonneg_left (by norm_num) hl h1

theorem Has.div {I J : Iv} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) (h : 0 < J.lo) :
    (I.div J).Has (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv h)

theorem has_rat (p : ℤ) {q : ℤ} (hq : 0 < q) : (rat p q).Has ((p : ℝ) / q) := by
  have e : (p : ℝ) / q * 2 ^ 64 = ((p * 18446744073709551616 : ℤ) : ℝ) / q := by
    push_cast; ring
  exact ⟨e ▸ floor_le _ hq, e ▸ le_ceil _ hq⟩

theorem Has.hull_left {I J : Iv} {x : ℝ} (hx : I.Has x) : (I.hull J).Has x :=
  ⟨le_trans (by exact_mod_cast min_le_left _ _) hx.1,
    hx.2.trans (by exact_mod_cast le_max_left _ _)⟩

theorem Has.hull_right {I J : Iv} {x : ℝ} (hx : J.Has x) : (I.hull J).Has x :=
  ⟨le_trans (by exact_mod_cast min_le_right _ _) hx.1,
    hx.2.trans (by exact_mod_cast le_max_right _ _)⟩

/-- A number between two members of an interval is a member. -/
theorem Has.between {I : Iv} {x y z : ℝ} (hx : I.Has x) (hy : I.Has y) (h1 : x ≤ z) (h2 : z ≤ y) :
    I.Has z :=
  ⟨hx.1.trans (by gcongr), le_trans (by gcongr) hy.2⟩

theorem Has.pos {I : Iv} {x : ℝ} (hx : I.Has x) (h : 0 < I.lo) : 0 < x := by
  have hl : (0 : ℝ) < I.lo := by exact_mod_cast h
  have := hl.trans_le hx.1
  by_contra hx
  nlinarith [not_lt.1 hx]

theorem Has.nonneg {I : Iv} {x : ℝ} (hx : I.Has x) (h : 0 ≤ I.lo) : 0 ≤ x := by
  have hl : (0 : ℝ) ≤ I.lo := by exact_mod_cast h
  have := hl.trans hx.1
  by_contra hx
  nlinarith [not_le.1 hx]

theorem Has.neg_of_hi {I : Iv} {x : ℝ} (hx : I.Has x) (h : I.hi < 0) : x < 0 := by
  have := hx.neg.pos (by simpa [Iv.neg] using h)
  linarith

theorem Has.lt {I J : Iv} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) (h : I.hi < J.lo) : x < y := by
  have hl : (I.hi : ℝ) < J.lo := by exact_mod_cast h
  have := hx.2.trans_lt (hl.trans_le hy.1)
  by_contra hx
  nlinarith [not_lt.1 hx]

theorem Has.le {I J : Iv} {x y : ℝ} (hx : I.Has x) (hy : J.Has y) (h : I.hi ≤ J.lo) : x ≤ y := by
  have hl : (I.hi : ℝ) ≤ J.lo := by exact_mod_cast h
  have := hx.2.trans (hl.trans hy.1)
  by_contra hx
  nlinarith [not_le.1 hx]

/-! ### Square root -/

/-- Newton steps for the integer square root, with no claim about the result. -/
def newton (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => newton n k ((r + n / r) / 2)

/-- A number whose square is at most `n`. -/
def sqrtLo (n : ℕ) : ℕ :=
  let r := newton n 8 (2 ^ (n.log2 / 2 + 1))
  if r * r ≤ n then r else if (r - 1) * (r - 1) ≤ n then r - 1 else 0

/-- A number whose square is at least `n`. -/
def sqrtHi (n : ℕ) : ℕ :=
  let r := newton n 8 (2 ^ (n.log2 / 2 + 1))
  if n ≤ r * r then r else if n ≤ (r + 1) * (r + 1) then r + 1 else n

theorem sqrtLo_sq (n : ℕ) : sqrtLo n * sqrtLo n ≤ n := by
  simp only [sqrtLo]
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · simp

theorem sqrtHi_sq (n : ℕ) : n ≤ sqrtHi n * sqrtHi n := by
  simp only [sqrtHi]
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · exact Nat.le_mul_self n

/-- Square root. -/
def sqrt (I : Iv) : Iv :=
  ⟨sqrtLo (I.lo.toNat * 18446744073709551616), sqrtHi (I.hi.toNat * 18446744073709551616)⟩

theorem Has.sqrt {I : Iv} {x : ℝ} (hx : I.Has x) (hx0 : 0 ≤ x) : I.sqrt.Has √x := by
  obtain ⟨h1, h2⟩ := hx
  have hs := Real.mul_self_sqrt hx0
  have hs0 := Real.sqrt_nonneg x
  constructor
  · have h := sqrtLo_sq (I.lo.toNat * 18446744073709551616)
    have h' : ((sqrtLo (I.lo.toNat * 18446744073709551616) : ℕ) : ℝ) *
        (sqrtLo (I.lo.toNat * 18446744073709551616) : ℕ) ≤
          (I.lo.toNat : ℝ) * 18446744073709551616 := by exact_mod_cast h
    have h3 : (I.lo.toNat : ℝ) ≤ x * 2 ^ 64 := by
      rcases le_total 0 I.lo with h0 | h0
      · have : ((I.lo.toNat : ℤ) : ℝ) = I.lo := by rw [Int.toNat_of_nonneg h0]
        push_cast at this
        rw [this]; exact h1
      · rw [Int.toNat_of_nonpos h0, Nat.cast_zero]
        positivity
    simp only [Iv.sqrt, Int.cast_natCast]
    refine le_of_not_gt fun hlt => ?_
    have := mul_self_lt_mul_self (by positivity) hlt
    nlinarith
  · have h := sqrtHi_sq (I.hi.toNat * 18446744073709551616)
    have h' : (I.hi.toNat : ℝ) * 18446744073709551616 ≤
        ((sqrtHi (I.hi.toNat * 18446744073709551616) : ℕ) : ℝ) *
        (sqrtHi (I.hi.toNat * 18446744073709551616) : ℕ) := by exact_mod_cast h
    have h3 : x * 2 ^ 64 ≤ (I.hi.toNat : ℝ) :=
      h2.trans (by exact_mod_cast Int.self_le_toNat I.hi)
    simp only [Iv.sqrt, Int.cast_natCast]
    refine le_of_not_gt fun hlt => ?_
    have := mul_self_lt_mul_self (Nat.cast_nonneg _) hlt
    nlinarith

/-! ### Exponential -/

/-- Horner steps for `∑ x ^ i / i!`, rounded down, with `x` and the result in units of `1 / U`. -/
def hornLo (U X : ℕ) : ℕ → ℕ → ℕ
  | 0, h => h
  | k + 1, h => hornLo U X k (U + X * h / (U * (k + 1)))

/-- Horner steps for `∑ x ^ i / i!`, rounded up, with `x` and the result in units of `1 / U`. -/
def hornHi (U X : ℕ) : ℕ → ℕ → ℕ
  | 0, h => h
  | k + 1, h => hornHi U X k (U + X * h / (U * (k + 1)) + 1)

/-- The exact Horner steps. -/
noncomputable def horn (x : ℝ) : ℕ → ℝ → ℝ
  | 0, h => h
  | k + 1, h => horn x k (1 + x * h / (k + 1))

theorem horn_eq (x : ℝ) (n : ℕ) (r : ℝ) :
    horn x n r = (∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) + r * x ^ n / n.factorial := by
  induction n generalizing r with
  | zero => simp [horn]
  | succ n ih =>
    rw [horn, ih, Finset.sum_range_succ, Nat.factorial_succ]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem natDiv_le (m d : ℕ) : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / d := Nat.cast_div_le

theorem le_natDiv (m : ℕ) {d : ℕ} (hd : 0 < d) : (m : ℝ) / d ≤ ((m / d : ℕ) : ℝ) + 1 := by
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ h]
  have := Nat.lt_div_mul_add hd (a := m)
  have h2 : (m : ℝ) < (m / d : ℕ) * d + d := by exact_mod_cast this
  linarith

theorem hornLo_le {U X : ℕ} {x : ℝ} (hU : 0 < U) (hX : (X : ℝ) = x * U) (hx : 0 ≤ x) (n h : ℕ)
    (r : ℝ) (hr : (h : ℝ) ≤ r * U) : (hornLo U X n h : ℝ) ≤ horn x n r * U := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  induction n generalizing h r with
  | zero => exact hr
  | succ n ih =>
    rw [hornLo, horn]
    refine ih _ _ ?_
    push_cast
    have h1 := natDiv_le (X * h) (U * (n + 1))
    push_cast at h1
    have h2 : (X : ℝ) * h / (U * (n + 1)) ≤ x * r / (n + 1) * U := by
      rw [hX, div_le_iff₀ (by positivity)]
      have h3 : x * r / (n + 1) * U * (U * ((n : ℝ) + 1)) = x * U * (r * U) := by field_simp
      rw [h3]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    linarith

theorem le_hornHi {U X : ℕ} {x : ℝ} (hU : 0 < U) (hX : (X : ℝ) = x * U) (hx : 0 ≤ x) (n h : ℕ)
    (r : ℝ) (hr : r * U ≤ (h : ℝ)) : horn x n r * U ≤ (hornHi U X n h : ℝ) := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  induction n generalizing h r with
  | zero => exact hr
  | succ n ih =>
    rw [hornHi, horn]
    refine ih _ _ ?_
    push_cast
    have h1 := le_natDiv (X * h) (d := U * (n + 1)) (by positivity)
    push_cast at h1
    have h2 : x * r / (n + 1) * U ≤ (X : ℝ) * h / (U * (n + 1)) := by
      rw [hX, le_div_iff₀ (by positivity)]
      have h3 : x * r / (n + 1) * U * (U * ((n : ℝ) + 1)) = x * U * (r * U) := by field_simp
      rw [h3]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    linarith

/-- Repeated squaring in units of `1 / U`, rounded down. -/
def sqLo (U : ℕ) : ℕ → ℕ → ℕ
  | 0, h => h
  | k + 1, h => sqLo U k (h * h / U)

/-- Repeated squaring in units of `1 / U`, rounded up. -/
def sqHi (U : ℕ) : ℕ → ℕ → ℕ
  | 0, h => h
  | k + 1, h => sqHi U k (h * h / U + 1)

theorem sqLo_le {U : ℕ} (hU : 0 < U) (n h : ℕ) (r : ℝ) (hr : (h : ℝ) ≤ r * U) :
    (sqLo U n h : ℝ) ≤ r ^ 2 ^ n * U := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  induction n generalizing h r with
  | zero => simpa [sqLo] using hr
  | succ n ih =>
    rw [pow_succ', pow_mul, sqLo]
    refine ih _ _ ((natDiv_le _ _).trans ?_)
    push_cast
    rw [div_le_iff₀ hU']
    have := mul_self_le_mul_self (Nat.cast_nonneg h) hr
    nlinarith

theorem le_sqHi {U : ℕ} (hU : 0 < U) (n h : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr : r * U ≤ (h : ℝ)) :
    r ^ 2 ^ n * U ≤ (sqHi U n h : ℝ) := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  induction n generalizing h r with
  | zero => simpa [sqHi] using hr
  | succ n ih =>
    rw [pow_succ', pow_mul, sqHi]
    refine ih _ _ (sq_nonneg r) ?_
    have h1 := le_natDiv (h * h) hU
    push_cast at h1 ⊢
    refine le_trans ?_ h1
    rw [le_div_iff₀ hU']
    have := mul_self_le_mul_self (by positivity) hr
    nlinarith

/-- The unit `2⁹⁶` of the inner computations. -/
abbrev unit : ℕ := 79228162514264337593543950336

theorem unit_pos : 0 < unit := by norm_num [unit]

theorem unit_cast : ((unit : ℕ) : ℝ) = 2 ^ 96 := by norm_num [unit]

/-- A lower bound for `exp (z / 2⁶⁴)` in units of `2⁻⁹⁶`. -/
def expLo (z : ℕ) : ℕ := sqLo unit 7 (hornLo unit (z * 33554432) 12 unit)

/-- An upper bound for `exp (z / 2⁶⁴)` in units of `2⁻⁹⁶`, for `z ≤ 2⁷¹`. -/
def expHi (z : ℕ) : ℕ := sqHi unit 7 (hornHi unit (z * 33554432) 12 (2 * unit))

theorem exp_eq_pow (z : ℕ) : Real.exp ((z : ℝ) / 2 ^ 64) = Real.exp ((z : ℝ) / 2 ^ 71) ^ 2 ^ 7 := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem reduced_cast (z : ℕ) : ((z * 33554432 : ℕ) : ℝ) = (z : ℝ) / 2 ^ 71 * (unit : ℕ) := by
  rw [unit_cast]
  push_cast
  ring

theorem expLo_le (z : ℕ) : (expLo z : ℝ) ≤ Real.exp ((z : ℝ) / 2 ^ 64) * 2 ^ 96 := by
  rw [exp_eq_pow, ← unit_cast]
  refine sqLo_le unit_pos _ _ _ ((hornLo_le unit_pos (reduced_cast z) (by positivity)
    12 _ 1 (by rw [one_mul])).trans ?_)
  gcongr
  rw [horn_eq, one_mul, ← Finset.sum_range_succ]
  exact Real.sum_le_exp_of_nonneg (by positivity) 13

theorem le_expHi {z : ℕ} (hz : z ≤ 2361183241434822606848) :
    Real.exp ((z : ℝ) / 2 ^ 64) * 2 ^ 96 ≤ (expHi z : ℝ) := by
  rw [exp_eq_pow, ← unit_cast]
  refine le_sqHi unit_pos _ _ _ (Real.exp_pos _).le (le_trans ?_ (le_hornHi unit_pos
    (reduced_cast z) (by positivity) 12 _ 2 (by push_cast; exact le_rfl)))
  gcongr
  have hz' : (z : ℝ) / 2 ^ 71 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (z : ℝ) ≤ 2361183241434822606848 := by exact_mod_cast hz
    norm_num at this ⊢
    exact this
  have h := Real.exp_bound' (by positivity) hz' (n := 12) (by norm_num)
  refine h.trans ?_
  rw [horn_eq]
  have h0 : (0 : ℝ) ≤ ((z : ℝ) / 2 ^ 71) ^ 12 / (Nat.factorial 12 : ℝ) := by positivity
  have e : ((z : ℝ) / 2 ^ 71) ^ 12 * ((12 : ℕ) + 1) / ((Nat.factorial 12 : ℝ) * (12 : ℕ)) =
      ((z : ℝ) / 2 ^ 71) ^ 12 / (Nat.factorial 12 : ℝ) * (13 / 12) := by
    push_cast
    ring
  rw [e, mul_div_assoc]
  linarith

/-- A lower bound for `exp (-z / 2⁶⁴)` in units of `2⁻⁶⁴`. -/
def expNegLo (z : ℕ) : ℕ :=
  if z ≤ 2361183241434822606848 then
    1461501637330902918203684832716283019655932542976 / expHi z else 0

/-- An upper bound for `exp (-z / 2⁶⁴)` in units of `2⁻⁶⁴`. -/
def expNegHi (z : ℕ) : ℕ := 1461501637330902918203684832716283019655932542976 / expLo z + 1

theorem expNegLo_le (z : ℕ) : (expNegLo z : ℝ) ≤ Real.exp (-((z : ℝ) / 2 ^ 64)) * 2 ^ 64 := by
  unfold expNegLo
  split_ifs with hz
  · have h := le_expHi hz
    have hE := Real.exp_pos ((z : ℝ) / 2 ^ 64)
    refine (natDiv_le _ _).trans ?_
    rw [Real.exp_neg, div_le_iff₀ (lt_of_lt_of_le (by positivity) h)]
    push_cast
    have h2 : (1461501637330902918203684832716283019655932542976 : ℝ) =
      (Real.exp ((z : ℝ) / 2 ^ 64))⁻¹ * 2 ^ 64 * (Real.exp ((z : ℝ) / 2 ^ 64) * 2 ^ 96) := by
      field_simp; norm_num
    rw [h2]
    gcongr
  · simpa using (Real.exp_pos _).le

theorem hornLo_pos (U X n h : ℕ) (hh : U ≤ h) : U ≤ hornLo U X n h := by
  induction n generalizing h with
  | zero => exact hh
  | succ n ih => exact ih _ (Nat.le_add_right _ _)

theorem sqLo_pos {U : ℕ} (hU : 0 < U) (n h : ℕ) (hh : U ≤ h) : U ≤ sqLo U n h := by
  induction n generalizing h with
  | zero => exact hh
  | succ n ih => exact ih _ ((Nat.le_div_iff_mul_le hU).2 (Nat.mul_le_mul hh hh))

theorem le_expNegHi (z : ℕ) : Real.exp (-((z : ℝ) / 2 ^ 64)) * 2 ^ 64 ≤ (expNegHi z : ℝ) := by
  have h := expLo_le z
  have hE := Real.exp_pos ((z : ℝ) / 2 ^ 64)
  have h0 : 0 < expLo z :=
    unit_pos.trans_le (sqLo_pos unit_pos 7 _ (hornLo_pos _ _ 12 _ le_rfl))
  have h0' : (0 : ℝ) < expLo z := by exact_mod_cast h0
  have h1 := le_natDiv 1461501637330902918203684832716283019655932542976 h0
  unfold expNegHi
  push_cast at h1 ⊢
  refine le_trans ?_ h1
  rw [Real.exp_neg, le_div_iff₀ h0']
  have h2 : (1461501637330902918203684832716283019655932542976 : ℝ) =
      (Real.exp ((z : ℝ) / 2 ^ 64))⁻¹ * 2 ^ 64 * (Real.exp ((z : ℝ) / 2 ^ 64) * 2 ^ 96) := by
    field_simp; norm_num
  rw [h2]
  gcongr

/-- A lower bound for `exp (n / 2⁶⁴)` in units of `2⁻⁶⁴`. -/
def expPtLo : ℤ → ℤ
  | .ofNat z => (expLo z / 4294967296 : ℕ)
  | .negSucc m => (expNegLo (m + 1) : ℕ)

/-- An upper bound for `exp (n / 2⁶⁴)` in units of `2⁻⁶⁴`, for `n ≤ 2⁷¹`. -/
def expPtHi : ℤ → ℤ
  | .ofNat z => (expHi z / 4294967296 + 1 : ℕ)
  | .negSucc m => (expNegHi (m + 1) : ℕ)

theorem expPtLo_le (n : ℤ) : (expPtLo n : ℝ) ≤ Real.exp ((n : ℝ) / 2 ^ 64) * 2 ^ 64 := by
  cases n with
  | ofNat z =>
    simp only [expPtLo, Int.cast_natCast, Int.ofNat_eq_natCast]
    refine (natDiv_le _ _).trans ?_
    push_cast
    rw [div_le_iff₀ (by norm_num)]
    refine (expLo_le z).trans (le_of_eq ?_)
    norm_num [mul_assoc]
  | negSucc m =>
    simp only [expPtLo, Int.cast_natCast, Int.cast_negSucc]
    have := expNegLo_le (m + 1)
    rwa [← neg_div] at this

theorem le_expPtHi {n : ℤ} (hn : n ≤ 2361183241434822606848) :
    Real.exp ((n : ℝ) / 2 ^ 64) * 2 ^ 64 ≤ (expPtHi n : ℝ) := by
  cases n with
  | ofNat z =>
    have hz : z ≤ 2361183241434822606848 := by
      have : (z : ℤ) ≤ 2361183241434822606848 := hn
      omega
    simp only [expPtHi, Int.cast_natCast, Int.ofNat_eq_natCast]
    have h1 := le_natDiv (expHi z) (d := 4294967296) (by norm_num)
    push_cast at h1 ⊢
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans (le_of_eq ?_) (le_expHi hz)
    norm_num [mul_assoc]
  | negSucc m =>
    simp only [expPtHi, Int.cast_natCast, Int.cast_negSucc]
    have := le_expNegHi (m + 1)
    rwa [← neg_div] at this

/-- Exponential of an interval whose upper end is at most `128`. -/
def exp (I : Iv) : Iv := ⟨expPtLo I.lo, expPtHi I.hi⟩

theorem Has.exp {I : Iv} {x : ℝ} (hx : I.Has x) (h : I.hi ≤ 2361183241434822606848) :
    I.exp.Has (Real.exp x) := by
  obtain ⟨h1, h2⟩ := hx
  constructor
  · refine (expPtLo_le I.lo).trans ?_
    gcongr
    rwa [div_le_iff₀ (by positivity)]
  · refine le_trans ?_ (le_expPtHi h)
    gcongr
    rwa [le_div_iff₀ (by positivity)]

/-! ### The normal density -/

/-- An interval that contains `1 / √(2 π)`. -/
def kappa : Iv := ⟨7359186146747302440, 7359186146747302460⟩

theorem has_kappa : kappa.Has (1 / √(2 * Real.pi)) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hs : 0 < √(2 * Real.pi) := by positivity
  have hsq : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi := Real.mul_self_sqrt (by positivity)
  constructor
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ hs]
    refine le_of_not_gt fun hlt => ?_
    have := mul_self_lt_mul_self (by positivity) hlt
    have e : ((kappa.lo : ℝ) * √(2 * Real.pi)) * ((kappa.lo : ℝ) * √(2 * Real.pi)) =
        (kappa.lo : ℝ) * kappa.lo * (2 * Real.pi) := by
      linear_combination (kappa.lo : ℝ) * kappa.lo * hsq
    rw [e] at this
    norm_num [kappa] at this h2
    linarith
  · rw [one_div, inv_mul_eq_div, div_le_iff₀ hs]
    refine le_of_not_gt fun hlt => ?_
    have := mul_self_lt_mul_self (by norm_num [kappa]) hlt
    have e : ((kappa.hi : ℝ) * √(2 * Real.pi)) * ((kappa.hi : ℝ) * √(2 * Real.pi)) =
        (kappa.hi : ℝ) * kappa.hi * (2 * Real.pi) := by
      linear_combination (kappa.hi : ℝ) * kappa.hi * hsq
    rw [e] at this
    norm_num [kappa] at this h1
    linarith

/-- Density at an interval. -/
def phi (I : Iv) : Iv :=
  let m : ℕ := if 0 ≤ I.lo then I.lo.toNat else if I.hi ≤ 0 then (-I.hi).toNat else 0
  let M : ℕ := max I.hi.toNat (-I.lo).toNat
  mul kappa ⟨(expNegLo (M * M / 36893488147419103232 + 1) : ℕ),
    (expNegHi (m * m / 36893488147419103232) : ℕ)⟩

theorem expNeg_has {m M : ℕ} {x : ℝ} (h1 : (m : ℝ) ≤ |x| * 2 ^ 64) (h2 : |x| * 2 ^ 64 ≤ M) :
    Has ⟨(expNegLo (M * M / 36893488147419103232 + 1) : ℕ),
      (expNegHi (m * m / 36893488147419103232) : ℕ)⟩ (Real.exp (-x ^ 2 / 2)) := by
  have hx := abs_nonneg x
  have e : -x ^ 2 / 2 = -(|x| ^ 2 / 2) := by rw [sq_abs]; ring
  constructor
  · simp only [Int.cast_natCast]
    refine (expNegLo_le _).trans ?_
    gcongr
    rw [e]
    refine neg_le_neg ?_
    rw [le_div_iff₀ (by positivity)]
    have h := le_natDiv (M * M) (d := 36893488147419103232) (by norm_num)
    push_cast at h ⊢
    refine le_trans ?_ h
    rw [le_div_iff₀ (by norm_num)]
    have := mul_self_le_mul_self (by positivity) h2
    nlinarith
  · simp only [Int.cast_natCast]
    refine le_trans ?_ (le_expNegHi _)
    gcongr
    rw [e]
    refine neg_le_neg ?_
    rw [div_le_iff₀ (by positivity)]
    have h := natDiv_le (m * m) 36893488147419103232
    push_cast at h ⊢
    refine h.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have := mul_self_le_mul_self (by positivity) h1
    nlinarith

theorem Has.phi {I : Iv} {x : ℝ} (hx : I.Has x) : I.phi.Has (stdPdf x) := by
  obtain ⟨h1, h2⟩ := hx
  rw [stdPdf_eq, div_eq_mul_one_div, mul_comm]
  refine has_kappa.mul (expNeg_has ?_ ?_)
  · split_ifs with h h'
    · have : ((I.lo.toNat : ℤ) : ℝ) = I.lo := by rw [Int.toNat_of_nonneg h]
      push_cast at this
      rw [this]
      exact h1.trans (by gcongr; exact le_abs_self x)
    · have : (((-I.hi).toNat : ℤ) : ℝ) = -I.hi := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      push_cast at this
      rw [this]
      have := mul_le_mul_of_nonneg_right (neg_abs_le x) (show (0 : ℝ) ≤ 2 ^ 64 by positivity)
      linarith
    · rw [Nat.cast_zero]; positivity
  · rw [Nat.cast_max]
    rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      refine le_trans h2 (le_trans ?_ (le_max_left _ _))
      exact_mod_cast Int.self_le_toNat I.hi
    · rw [h]
      refine le_trans ?_ (le_max_right _ _)
      have h3 : (((-I.lo : ℤ)) : ℝ) ≤ ((-I.lo).toNat : ℝ) := by
        exact_mod_cast Int.self_le_toNat (-I.lo)
      push_cast at h3
      linarith

/-! ### The normal distribution function -/

/-- `1 · 3 ⋯ (2 n + 1)`. -/
def oddFactorial : ℕ → ℕ
  | 0 => 1
  | n + 1 => oddFactorial n * (2 * n + 3)

theorem oddFactorial_pos (n : ℕ) : 0 < oddFactorial n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact Nat.mul_pos ih (by omega)

/-- `∑_{k < n} x ^ (2k + 1) / (1 · 3 ⋯ (2k + 1))`. -/
noncomputable def oddSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, x ^ (2 * k + 1) / (oddFactorial k : ℝ)

theorem hasDerivAt_oddSum (n : ℕ) (x : ℝ) : HasDerivAt (oddSum n)
    (1 + x * oddSum n x - x ^ (2 * n) * (2 * n + 1) / (oddFactorial n : ℝ)) x := by
  induction n with
  | zero =>
    have : oddSum 0 = fun _ => 0 := by ext; simp [oddSum]
    rw [this]
    simpa [oddFactorial] using hasDerivAt_const x (0 : ℝ)
  | succ n ih =>
    have h0 : (oddFactorial n : ℝ) ≠ 0 := by exact_mod_cast (oddFactorial_pos n).ne'
    have e : oddSum (n + 1) =
        fun x => oddSum n x + x ^ (2 * n + 1) / (oddFactorial n : ℝ) := by
      ext y; rw [oddSum, Finset.sum_range_succ]; rfl
    have h1 := ih.add ((hasDerivAt_pow (2 * n + 1) x).div_const (oddFactorial n : ℝ))
    rw [e]
    refine h1.congr_deriv ?_
    simp only [oddFactorial]
    push_cast
    have h3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    field_simp
    ring

theorem hasDerivAt_cdf_series (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x => stdCdf x - 1 / 2 - stdPdf x * oddSum n x)
      (stdPdf x * (x ^ (2 * n) * (2 * n + 1) / (oddFactorial n : ℝ))) x := by
  refine (((hasDerivAt_stdCdf x).sub_const (1 / 2)).sub
    ((hasDerivAt_stdPdf x).fun_mul (hasDerivAt_oddSum n x))).congr_deriv ?_
  ring

theorem oddSum_zero (n : ℕ) : oddSum n 0 = 0 := by simp [oddSum]

/-- The series for `Φ - 1/2` with its remainder. -/
theorem cdf_series (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    stdPdf x * oddSum n x ≤ stdCdf x - 1 / 2 ∧
      stdCdf x - 1 / 2 ≤ stdPdf x * oddSum n x +
        2 / 5 * (x ^ (2 * n + 1) / (oddFactorial n : ℝ)) := by
  have hf : (0 : ℝ) < oddFactorial n := by exact_mod_cast oddFactorial_pos n
  constructor
  · have hm : MonotoneOn (fun x => stdCdf x - 1 / 2 - stdPdf x * oddSum n x) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hasDerivAt_cdf_series n y).continuousAt.continuousWithinAt)
        (fun y _ => (hasDerivAt_cdf_series n y).differentiableAt.differentiableWithinAt)
        fun y hy => ?_
      rw [interior_Ici] at hy
      rw [(hasDerivAt_cdf_series n y).deriv]
      have : 0 < y := hy
      have := stdPdf_pos y
      positivity
    have := hm Set.self_mem_Ici hx hx
    simp only [oddSum_zero, stdCdf_zero, mul_zero] at this
    linarith
  · have hd : ∀ y, HasDerivAt (fun x => 2 / 5 * (x ^ (2 * n + 1) / (oddFactorial n : ℝ)) -
        (stdCdf x - 1 / 2 - stdPdf x * oddSum n x))
        ((2 / 5 - stdPdf y) * (y ^ (2 * n) * (2 * n + 1) / (oddFactorial n : ℝ))) y := fun y => by
      refine ((((hasDerivAt_pow (2 * n + 1) y).div_const _).const_mul (2 / 5)).sub
        (hasDerivAt_cdf_series n y)).congr_deriv ?_
      rw [Nat.add_sub_cancel]
      push_cast
      ring
    have hm : MonotoneOn (fun x => 2 / 5 * (x ^ (2 * n + 1) / (oddFactorial n : ℝ)) -
        (stdCdf x - 1 / 2 - stdPdf x * oddSum n x)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [interior_Ici] at hy
      rw [(hd y).deriv]
      have : 0 < y := hy
      have := stdPdf_le y
      exact mul_nonneg (by linarith) (by positivity)
    have := hm Set.self_mem_Ici hx hx
    simp only [oddSum_zero, stdCdf_zero, mul_zero] at this
    rw [zero_pow (by omega), zero_div] at this
    linarith

/-- Horner steps for `∑ y ^ k / (1 · 3 ⋯ (2k + 1))`, rounded down. -/
def oddLo (U Y : ℕ) : ℕ → ℕ → ℕ
  | 0, h => h
  | k + 1, h => oddLo U Y k (U + Y * h / (U * (2 * k + 3)))

/-- Horner steps for `∑ y ^ k / (1 · 3 ⋯ (2k + 1))`, rounded up. -/
def oddHi (U Y : ℕ) : ℕ → ℕ → ℕ
  | 0, h => h
  | k + 1, h => oddHi U Y k (U + Y * h / (U * (2 * k + 3)) + 1)

/-- The exact Horner steps. -/
noncomputable def oddHorn (y : ℝ) : ℕ → ℝ → ℝ
  | 0, h => h
  | k + 1, h => oddHorn y k (1 + y * h / (2 * k + 3))

theorem oddHorn_eq (x : ℝ) (n : ℕ) (r : ℝ) : x * oddHorn (x ^ 2) n r =
    oddSum n x + r * (x ^ (2 * n + 1) / (oddFactorial n : ℝ)) := by
  induction n generalizing r with
  | zero => simp [oddHorn, oddSum, oddFactorial]; ring
  | succ n ih =>
    have h0 : (oddFactorial n : ℝ) ≠ 0 := by exact_mod_cast (oddFactorial_pos n).ne'
    have h3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    rw [oddHorn, ih, oddSum, oddSum, Finset.sum_range_succ]
    simp only [oddFactorial]
    push_cast
    field_simp
    ring

theorem oddLo_le {U Y : ℕ} {y : ℝ} (hU : 0 < U) (hY : (Y : ℝ) ≤ y * U) (hy : 0 ≤ y) (n h : ℕ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr : (h : ℝ) ≤ r * U) : (oddLo U Y n h : ℝ) ≤ oddHorn y n r * U := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  induction n generalizing h r with
  | zero => exact hr
  | succ n ih =>
    rw [oddLo, oddHorn]
    refine ih _ _ (by positivity) ?_
    push_cast
    have h1 := natDiv_le (Y * h) (U * (2 * n + 3))
    push_cast at h1
    have h2 : (Y : ℝ) * h / (U * (2 * n + 3)) ≤ y * r / (2 * n + 3) * U := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : y * r / (2 * n + 3) * U * (U * (2 * (n : ℝ) + 3)) = y * U * (r * U) := by
        field_simp
      rw [h3]
      exact mul_le_mul hY hr (Nat.cast_nonneg _) (by positivity)
    linarith

theorem le_oddHi {U Y : ℕ} {y : ℝ} (hU : 0 < U) (hY : y * U ≤ (Y : ℝ)) (hy : 0 ≤ y) (n h : ℕ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr : r * U ≤ (h : ℝ)) : oddHorn y n r * U ≤ (oddHi U Y n h : ℝ) := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  induction n generalizing h r with
  | zero => exact hr
  | succ n ih =>
    rw [oddHi, oddHorn]
    refine ih _ _ (by positivity) ?_
    push_cast
    have h1 := le_natDiv (Y * h) (d := U * (2 * n + 3)) (by positivity)
    push_cast at h1
    have h2 : y * r / (2 * n + 3) * U ≤ (Y : ℝ) * h / (U * (2 * n + 3)) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : y * r / (2 * n + 3) * U * (U * (2 * (n : ℝ) + 3)) = y * U * (r * U) := by
        field_simp
      rw [h3]
      exact mul_le_mul hY hr (by positivity) (by positivity)
    linarith

/-- The number of terms used at `X / 2⁶⁴`. -/
def cdfTerms (X : ℕ) : ℕ := 22 + 3 * (X * X / 340282366920938463463374607431768211456)

/-- The number `2¹⁶⁰`. -/
abbrev big : ℕ := 1461501637330902918203684832716283019655932542976

/-- A lower bound for `Φ (X / 2⁶⁴) - 1/2` in units of `2⁻⁶⁴`. -/
def cdfHalfLo (X : ℕ) : ℕ :=
  7359186146747302440 * expNegLo (X * X / 36893488147419103232 + 1) / 18446744073709551616 *
    (X * oddLo unit (X * X / 4294967296) (cdfTerms X) 0) / big

/-- An upper bound for `Φ (X / 2⁶⁴) - 1/2` in units of `2⁻⁶⁴`, for `X ≤ 2⁶⁷`. -/
def cdfHalfHi (X : ℕ) : ℕ :=
  (7359186146747302460 * expNegHi (X * X / 36893488147419103232) / 18446744073709551616 + 1) *
    (X * oddHi unit (X * X / 4294967296 + 1) (cdfTerms X)
      (2 * expHi (X * X / 36893488147419103232 + 1))) / big + 1

theorem big_cast : ((big : ℕ) : ℝ) = 2 ^ 160 := by norm_num [big]

theorem big_pos : 0 < big := by norm_num [big]

theorem square_cast (X : ℕ) : (X : ℝ) * X / 4294967296 = ((X : ℝ) / 2 ^ 64) ^ 2 * (unit : ℕ) := by
  rw [unit_cast]
  ring

theorem phi_factor (X : ℕ) :
    ((7359186146747302440 * expNegLo (X * X / 36893488147419103232 + 1) /
      18446744073709551616 : ℕ) : ℝ) ≤ stdPdf ((X : ℝ) / 2 ^ 64) * 2 ^ 64 ∧
    stdPdf ((X : ℝ) / 2 ^ 64) * 2 ^ 64 ≤
      ((7359186146747302460 * expNegHi (X * X / 36893488147419103232) /
        18446744073709551616 + 1 : ℕ) : ℝ) := by
  have hx : (0 : ℝ) ≤ (X : ℝ) / 2 ^ 64 := by positivity
  have e : |(X : ℝ) / 2 ^ 64| * 2 ^ 64 = (X : ℝ) := by
    rw [abs_of_nonneg hx, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨h1, h2⟩ := expNeg_has (m := X) (M := X) (x := (X : ℝ) / 2 ^ 64) e.ge e.le
  obtain ⟨k1, k2⟩ := has_kappa
  simp only [kappa, Int.cast_natCast] at h1 h2 k1 k2
  rw [stdPdf_eq, div_eq_mul_one_div]
  have hE := Real.exp_pos (-((X : ℝ) / 2 ^ 64) ^ 2 / 2)
  have hK : 0 < 1 / √(2 * Real.pi) := by positivity
  constructor
  · refine (natDiv_le _ _).trans ?_
    push_cast at k1 ⊢
    rw [div_le_iff₀ (by norm_num)]
    have := mul_le_mul k1 h1 (Nat.cast_nonneg _) (by positivity)
    nlinarith
  · have h := le_natDiv (7359186146747302460 * expNegHi (X * X / 36893488147419103232))
      (d := 18446744073709551616) (by norm_num)
    push_cast at k2 h ⊢
    refine le_trans ?_ h
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul k2 h2 (by positivity) (by norm_num)
    nlinarith

theorem cdfHalfLo_le (X : ℕ) :
    (cdfHalfLo X : ℝ) ≤ (stdCdf ((X : ℝ) / 2 ^ 64) - 1 / 2) * 2 ^ 64 := by
  have hx : (0 : ℝ) ≤ (X : ℝ) / 2 ^ 64 := by positivity
  have h1 := (phi_factor X).1
  have h2 := oddLo_le (U := unit) (Y := X * X / 4294967296) (y := ((X : ℝ) / 2 ^ 64) ^ 2) unit_pos
    (by rw [← square_cast]; exact_mod_cast natDiv_le (X * X) 4294967296) (sq_nonneg _)
    (cdfTerms X) 0 0 le_rfl (by simp)
  have h3 := oddHorn_eq ((X : ℝ) / 2 ^ 64) (cdfTerms X) 0
  have h4 := (cdf_series (cdfTerms X) hx).1
  rw [zero_mul, add_zero] at h3
  refine (natDiv_le _ _).trans ?_
  rw [big_cast, div_le_iff₀ (by positivity)]
  rw [Nat.cast_mul, Nat.cast_mul X]
  have h5 : (X : ℝ) * (oddLo unit (X * X / 4294967296) (cdfTerms X) 0 : ℕ) ≤
      oddSum (cdfTerms X) ((X : ℝ) / 2 ^ 64) * 2 ^ 160 := by
    rw [← h3]
    refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg X)).trans (le_of_eq ?_)
    rw [unit_cast]
    ring
  have hP := stdPdf_pos ((X : ℝ) / 2 ^ 64)
  refine (mul_le_mul h1 h5 (by positivity) (by positivity)).trans ?_
  have := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 2 ^ 224 by positivity)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

theorem le_cdfHalfHi {X : ℕ} (hX : X ≤ 147573952589676412928) :
    (stdCdf ((X : ℝ) / 2 ^ 64) - 1 / 2) * 2 ^ 64 ≤ (cdfHalfHi X : ℝ) := by
  set x : ℝ := (X : ℝ) / 2 ^ 64 with hxdef
  have hx : (0 : ℝ) ≤ x := by positivity
  have h1 := (phi_factor X).2
  have hz : X * X / 36893488147419103232 + 1 ≤ 2361183241434822606848 := by
    have := Nat.mul_le_mul hX hX
    omega
  have hE : Real.exp (x ^ 2 / 2) * 2 ^ 96 ≤
      (expHi (X * X / 36893488147419103232 + 1) : ℝ) := by
    refine le_trans ?_ (le_expHi hz)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)]
    have h := le_natDiv (X * X) (d := 36893488147419103232) (by norm_num)
    push_cast at h ⊢
    refine le_trans (le_of_eq ?_) h
    rw [hxdef]
    ring
  have h2 := le_oddHi (U := unit) (Y := X * X / 4294967296 + 1) (y := x ^ 2) unit_pos
    (by
      rw [hxdef, ← square_cast]
      have := le_natDiv (X * X) (d := 4294967296) (by norm_num)
      push_cast at this ⊢
      exact this) (sq_nonneg _)
    (cdfTerms X) (2 * expHi (X * X / 36893488147419103232 + 1)) (2 * Real.exp (x ^ 2 / 2))
    (by positivity) (by rw [unit_cast]; push_cast; linarith)
  have h3 := oddHorn_eq x (cdfTerms X) (2 * Real.exp (x ^ 2 / 2))
  have h4 := (cdf_series (cdfTerms X) hx).2
  have hT : 0 ≤ x ^ (2 * cdfTerms X + 1) / (oddFactorial (cdfTerms X) : ℝ) := by positivity
  have hk : 2 / 5 ≤ stdPdf x * (2 * Real.exp (x ^ 2 / 2)) := by
    have e : stdPdf x * (2 * Real.exp (x ^ 2 / 2)) = 2 * (1 / √(2 * Real.pi)) := by
      have : Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]; simp [neg_div]
      rw [stdPdf_eq]
      linear_combination 2 / √(2 * Real.pi) * this
    have h : ((7359186146747302440 : ℤ) : ℝ) ≤ 1 / √(2 * Real.pi) * 2 ^ 64 := has_kappa.1
    rw [e]
    generalize 1 / √(2 * Real.pi) = w at h
    norm_num at h
    linarith
  have h5 : (stdCdf x - 1 / 2) ≤ stdPdf x * (x * oddHorn (x ^ 2) (cdfTerms X)
      (2 * Real.exp (x ^ 2 / 2))) := by
    rw [h3]
    have := mul_le_mul_of_nonneg_right hk hT
    linarith
  have h6 : x * oddHorn (x ^ 2) (cdfTerms X) (2 * Real.exp (x ^ 2 / 2)) * 2 ^ 160 ≤
      (X : ℝ) * (oddHi unit (X * X / 4294967296 + 1) (cdfTerms X)
        (2 * expHi (X * X / 36893488147419103232 + 1)) : ℕ) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg X))
    rw [unit_cast, hxdef]
    ring
  have hP := stdPdf_pos x
  have hO : 0 ≤ x * oddHorn (x ^ 2) (cdfTerms X) (2 * Real.exp (x ^ 2 / 2)) := by
    rw [h3]
    have : 0 ≤ oddSum (cdfTerms X) x := Finset.sum_nonneg fun k _ => by positivity
    positivity
  have h7 := mul_le_mul h1 h6 (by positivity) (Nat.cast_nonneg _)
  have h8 := le_natDiv ((7359186146747302460 * expNegHi (X * X / 36893488147419103232) /
      18446744073709551616 + 1) * (X * oddHi unit (X * X / 4294967296 + 1) (cdfTerms X)
      (2 * expHi (X * X / 36893488147419103232 + 1)))) big_pos
  rw [cdfHalfHi, Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ h8
  rw [big_cast, le_div_iff₀ (by positivity), Nat.cast_mul, Nat.cast_mul X]
  refine le_trans ?_ h7
  have := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ 2 ^ 224 by positivity)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

/-- A lower bound for `Φ (n / 2⁶⁴)` in units of `2⁻⁶⁴`. -/
def cdfPtLo : ℤ → ℤ
  | .ofNat X => 9223372036854775808 + (cdfHalfLo X : ℤ)
  | .negSucc m => if m + 1 ≤ 147573952589676412928 then
      9223372036854775808 - (cdfHalfHi (m + 1) : ℤ) else 0

/-- An upper bound for `Φ (n / 2⁶⁴)` in units of `2⁻⁶⁴`. -/
def cdfPtHi : ℤ → ℤ
  | .ofNat X => if X ≤ 147573952589676412928 then
      9223372036854775808 + (cdfHalfHi X : ℤ) else 18446744073709551616
  | .negSucc m => 9223372036854775808 - (cdfHalfLo (m + 1) : ℤ)

theorem cdfPtLo_le (n : ℤ) : (cdfPtLo n : ℝ) ≤ stdCdf ((n : ℝ) / 2 ^ 64) * 2 ^ 64 := by
  cases n with
  | ofNat X =>
    have := cdfHalfLo_le X
    simp only [cdfPtLo, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_add]
    push_cast
    linarith
  | negSucc m =>
    simp only [cdfPtLo, Int.cast_negSucc, neg_div, stdCdf_neg]
    split_ifs with h
    · have := le_cdfHalfHi h
      push_cast at this ⊢
      linarith
    · have := stdCdf_lt_one (((m + 1 : ℕ) : ℝ) / 2 ^ 64)
      rw [Int.cast_zero]
      refine mul_nonneg ?_ (by positivity)
      push_cast at this ⊢
      linarith

theorem le_cdfPtHi (n : ℤ) : stdCdf ((n : ℝ) / 2 ^ 64) * 2 ^ 64 ≤ (cdfPtHi n : ℝ) := by
  cases n with
  | ofNat X =>
    simp only [cdfPtHi, Int.ofNat_eq_natCast, Int.cast_natCast]
    split_ifs with h
    · have := le_cdfHalfHi h
      push_cast at this ⊢
      linarith
    · have := stdCdf_lt_one ((X : ℝ) / 2 ^ 64)
      push_cast
      nlinarith
  | negSucc m =>
    have := cdfHalfLo_le (m + 1)
    simp only [cdfPtHi, Int.cast_negSucc, neg_div, stdCdf_neg]
    push_cast at this ⊢
    linarith

/-- Distribution function at an interval. -/
def cdf (I : Iv) : Iv := ⟨cdfPtLo I.lo, cdfPtHi I.hi⟩

theorem Has.cdf {I : Iv} {x : ℝ} (hx : I.Has x) : I.cdf.Has (stdCdf x) := by
  obtain ⟨h1, h2⟩ := hx
  constructor
  · refine (cdfPtLo_le I.lo).trans (mul_le_mul_of_nonneg_right (stdCdf_mono ?_) (by positivity))
    rwa [div_le_iff₀ (by positivity)]
  · refine le_trans (mul_le_mul_of_nonneg_right (stdCdf_mono ?_) (by positivity)) (le_cdfPtHi I.hi)
    rwa [le_div_iff₀ (by positivity)]

end Iv

end AmericanPutPremiumCalibratedNearExpiry
