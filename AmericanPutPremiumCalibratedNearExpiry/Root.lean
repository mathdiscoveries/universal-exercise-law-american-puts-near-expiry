/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Interval
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The switch equations have exactly one root in the cube

With a fixed rational matrix `W` the map `p ↦ p - W f(p)`, where `f = switchResidual`, is a
contraction of the cube with constant `1/100`. Its fixed points are the zeros of `f`, because `W` is
invertible. The bounds on the derivative and on `W f` at the centre are interval computations.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### The residual along a path -/

/-- `e^{-2c(b-c)} φ(b - 2c) = φ(b)`. -/
theorem root_tilt (b c : ℝ) :
    Real.exp (-2 * c * (b - c)) * stdPdf (b - c - c) = stdPdf b := by
  rw [stdPdf_eq, stdPdf_eq, mul_div_assoc', ← Real.exp_add]
  congr 2
  ring

theorem root_deriv_mass {b c : ℝ → ℝ} {b' c' s : ℝ} (hb : HasDerivAt b b' s)
    (hc : HasDerivAt c c' s) : HasDerivAt (fun s => switchMass (b s) (c s))
      ((stdPdf (b s) - 2 * c s * switchMass (b s) (c s)) * b' +
        ((4 * c s - 2 * b s) * switchMass (b s) (c s) - 2 * stdPdf (b s)) * c') s := by
  have h1 := ((hc.const_mul (-2)).fun_mul (hb.fun_sub hc)).exp.fun_mul
    ((hasDerivAt_stdCdf (b s - c s - c s)).comp s ((hb.fun_sub hc).fun_sub hc))
  refine h1.congr_deriv ?_
  rw [← root_tilt (b s) (c s), switchMass]
  simp only [Function.comp]
  ring

theorem root_deriv_one {a b c : ℝ → ℝ} {a' b' c' s : ℝ} (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) (hc : HasDerivAt c c' s) :
    HasDerivAt (fun s => (switchResidual (a s, b s, c s)).1)
      (-stdPdf (a s) * a' - ((stdPdf (b s) - 2 * c s * switchMass (b s) (c s)) * b' +
        ((4 * c s - 2 * b s) * switchMass (b s) (c s) - 2 * stdPdf (b s)) * c')) s := by
  refine (((hasDerivAt_stdCdf (-a s)).comp s ha.neg).sub (root_deriv_mass hb hc)).congr_deriv ?_
  rw [stdPdf_neg]
  ring

/-- The `b`-derivative of the second residual, with `m = switchMass b c`, `p = φ(b)` and
`e = Φ(-b)`. -/
noncomputable def rootTwoB (b c m p e : ℝ) : ℝ :=
  (m - e) / ((b - c) * (b - c)) - b * p - ((p - 2 * c * m) + p) / (b - c) -
    2 * (c * (p - 2 * c * m))

/-- The `c`-derivative of the second residual, with `m = switchMass b c`, `p = φ(b)` and
`e = Φ(-b)`. -/
noncomputable def rootTwoC (b c m p e : ℝ) : ℝ :=
  -((m - e) / ((b - c) * (b - c)) + ((4 * c - 2 * b) * m - 2 * p) / (b - c) +
    2 * (m + c * ((4 * c - 2 * b) * m - 2 * p)))

theorem root_deriv_two {a b c : ℝ → ℝ} {a' b' c' s : ℝ} (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) (hc : HasDerivAt c c' s) (hd : b s - c s ≠ 0) :
    HasDerivAt (fun s => (switchResidual (a s, b s, c s)).2.1)
      (-(a s * stdPdf (a s)) * a' +
        rootTwoB (b s) (c s) (switchMass (b s) (c s)) (stdPdf (b s)) (stdCdf (-b s)) * b' +
        rootTwoC (b s) (c s) (switchMass (b s) (c s)) (stdPdf (b s)) (stdCdf (-b s)) * c') s := by
  have hm := root_deriv_mass hb hc
  have hpa := (hasDerivAt_stdPdf (a s)).comp s ha
  have hpb := (hasDerivAt_stdPdf (b s)).comp s hb
  have hcb := (hasDerivAt_stdCdf (-b s)).comp s hb.neg
  have h := (hpa.sub hpb).sub (((hm.sub hcb).fun_div (hb.fun_sub hc) hd).add
    (((hc.fun_mul hm).sub hpb).const_mul 2))
  refine h.congr_deriv ?_
  simp only [stdPdf_neg, Pi.sub_apply, Pi.neg_apply, Function.comp, rootTwoB, rootTwoC]
  field_simp
  ring

theorem root_deriv_three {a b c : ℝ → ℝ} {a' b' s : ℝ} (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) :
    HasDerivAt (fun s => (switchResidual (a s, b s, c s)).2.2)
      ((b s - a s * Real.exp ((b s ^ 2 - a s ^ 2) / 2)) * a' +
        (b s * Real.exp ((b s ^ 2 - a s ^ 2) / 2) - (2 * b s - a s)) * b') s := by
  have h := (((hb.fun_pow 2).fun_sub (ha.fun_pow 2)).div_const 2).exp.fun_sub
    ((hb.fun_mul (hb.fun_sub ha)).const_add 1)
  refine h.congr_deriv ?_
  push_cast
  ring

/-! ### Interval evaluation -/

/-- The range of the first coordinate over the cube. -/
def rootA : Iv :=
  (Iv.rat 33301877266669500 100000000000000000).add ⟨-184467441, 184467441⟩
/-- The range of the second coordinate over the cube. -/
def rootB : Iv :=
  (Iv.rat 137276401133929700 100000000000000000).add ⟨-184467441, 184467441⟩
/-- The range of the third coordinate over the cube. -/
def rootC : Iv :=
  (Iv.rat 34594939996506600 100000000000000000).add ⟨-184467441, 184467441⟩

theorem root_has_small {x : ℝ} (hx : |x| ≤ 1 / 10 ^ 11) : Iv.Has ⟨-184467441, 184467441⟩ x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  constructor
  · push_cast; linarith
  · push_cast; linarith

theorem root_has {p : ℝ × ℝ × ℝ} (hp : p ∈ switchCube) :
    rootA.Has p.1 ∧ rootB.Has p.2.1 ∧ rootC.Has p.2.2 := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · have h := (Iv.has_rat 33301877266669500 (q := 100000000000000000) (by norm_num)).add
      (root_has_small h1)
    have e : ((33301877266669500 : ℤ) : ℝ) / ((100000000000000000 : ℤ) : ℝ) = switchCentre.1 := by
      norm_num [switchCentre]
    rwa [e, add_sub_cancel] at h
  · have h := (Iv.has_rat 137276401133929700 (q := 100000000000000000) (by norm_num)).add
      (root_has_small h2)
    have e : ((137276401133929700 : ℤ) : ℝ) / ((100000000000000000 : ℤ) : ℝ) =
        switchCentre.2.1 := by
      norm_num [switchCentre]
    rwa [e, add_sub_cancel] at h
  · have h := (Iv.has_rat 34594939996506600 (q := 100000000000000000) (by norm_num)).add
      (root_has_small h3)
    have e : ((34594939996506600 : ℤ) : ℝ) / ((100000000000000000 : ℤ) : ℝ) = switchCentre.2.2 := by
      norm_num [switchCentre]
    rwa [e, add_sub_cancel] at h

/-- Interval for `switchMass`. -/
def ivMass (b c : Iv) : Iv :=
  (Iv.exp (((Iv.rat (-2) 1).mul c).mul (b.sub c))).mul (Iv.cdf ((b.sub c).sub c))

theorem has_ivMass {b c : Iv} {x y : ℝ} (hb : b.Has x) (hc : c.Has y)
    (h : (((Iv.rat (-2) 1).mul c).mul (b.sub c)).hi ≤ 2361183241434822606848) :
    (ivMass b c).Has (switchMass x y) := by
  have h2 := Iv.has_rat (-2) (q := 1) (by norm_num)
  norm_num at h2
  exact (((h2.mul hc).mul (hb.sub hc)).exp h).mul ((hb.sub hc).sub hc).cdf

/-- Intervals for the partial derivatives of the three residuals, listed as
`(f₁)_a, (f₁)_b, (f₁)_c, (f₂)_a, (f₂)_b, (f₂)_c, (f₃)_a, (f₃)_b`, over a box. -/
structure RootEntries where
  oneA : Iv
  oneB : Iv
  oneC : Iv
  twoA : Iv
  twoB : Iv
  twoC : Iv
  threeA : Iv
  threeB : Iv

/-- The number `2`. -/
def ivTwo : Iv := Iv.rat 2 1

theorem has_ivTwo : ivTwo.Has 2 := by
  have h2 := Iv.has_rat 2 (q := 1) (by norm_num)
  norm_num at h2
  exact h2

/-- Evaluation of the partial derivatives over the box `a × b × c`. -/
def rootEntries (a b c : Iv) : RootEntries :=
  let m := ivMass b c
  let p := b.phi
  let e := (b.neg).cdf
  let d := b.sub c
  let mb := p.sub ((ivTwo.mul c).mul m)
  let mc := ((((ivTwo.add ivTwo).mul c).sub (ivTwo.mul b)).mul m).sub (ivTwo.mul p)
  let k := (m.sub e).div (d.mul d)
  let x := Iv.exp (((b.mul b).sub (a.mul a)).div ivTwo)
  { oneA := a.phi.neg
    oneB := mb.neg
    oneC := mc.neg
    twoA := (a.mul a.phi).neg
    twoB := ((k.sub (b.mul p)).sub ((mb.add p).div d)).sub (ivTwo.mul (c.mul mb))
    twoC := ((k.add (mc.div d)).add (ivTwo.mul (m.add (c.mul mc)))).neg
    threeA := b.sub (a.mul x)
    threeB := (b.mul x).sub ((ivTwo.mul b).sub a) }

/-- The side conditions under which `rootEntries` is sound. -/
def rootSide (a b c : Iv) : Bool :=
  decide ((((Iv.rat (-2) 1).mul c).mul (b.sub c)).hi ≤ 2361183241434822606848) &&
  decide (0 < ((b.sub c).mul (b.sub c)).lo) && decide (0 < (b.sub c).lo) &&
  decide ((((b.mul b).sub (a.mul a)).div ivTwo).hi ≤ 2361183241434822606848)

theorem rootSide_cube : rootSide rootA rootB rootC = true := by decide +kernel

/-- `x - (m₁ f₁ + m₂ (f₂ - a_c f₁) + m₃ f₃)`, one row of `x - W f`. -/
noncomputable def rootRow (m₁ m₂ m₃ : ℝ) (x : ℝ) (f : ℝ × ℝ × ℝ) : ℝ :=
  x - (m₁ * f.1 + m₂ * (f.2.1 - 0.333018772666695 * f.1) + m₃ * f.2.2)

/-- `δ - (m₁ u + m₂ (v - a_c u) + m₃ w)` on intervals, with `m₁, m₂, m₃` in units
of `10⁻³`. -/
def ivEntry (m₁ m₂ m₃ δ : ℤ) (u v w : Iv) : Iv :=
  (Iv.rat δ 1).sub ((((Iv.rat m₁ 1000).mul u).add ((Iv.rat m₂ 1000).mul
    (v.sub ((Iv.rat 333018772666695 1000000000000000).mul u)))).add ((Iv.rat m₃ 1000).mul w))

theorem has_ivEntry (m₁ m₂ m₃ δ : ℤ) {u v w : Iv} {x y z : ℝ} (hx : u.Has x) (hy : v.Has y)
    (hz : w.Has z) : (ivEntry m₁ m₂ m₃ δ u v w).Has ((δ : ℝ) -
      ((m₁ : ℝ) / 1000 * x + (m₂ : ℝ) / 1000 * (y - 0.333018772666695 * x) +
        (m₃ : ℝ) / 1000 * z)) := by
  have h0 := Iv.has_rat δ (q := 1) (by norm_num)
  have h1 := Iv.has_rat m₁ (q := 1000) (by norm_num)
  have h2 := Iv.has_rat m₂ (q := 1000) (by norm_num)
  have h3 := Iv.has_rat m₃ (q := 1000) (by norm_num)
  have h4 := Iv.has_rat 333018772666695 (q := 1000000000000000) (by norm_num)
  have e4 : ((333018772666695 : ℤ) : ℝ) / ((1000000000000000 : ℤ) : ℝ) = 0.333018772666695 := by
    norm_num
  rw [e4] at h4
  have e0 : (δ : ℝ) / ((1 : ℤ) : ℝ) = δ := by norm_num
  rw [e0] at h0
  have := h0.sub (((h1.mul hx).add (h2.mul (hy.sub (h4.mul hx)))).add (h3.mul hz))
  exact_mod_cast this

/-- The larger modulus of the two ends. -/
def ivMag (I : Iv) : ℤ := max I.hi (-I.lo)

theorem abs_le_ivMag {I : Iv} {x : ℝ} (hx : I.Has x) : |x| * 2 ^ 64 ≤ ivMag I := by
  obtain ⟨h1, h2⟩ := hx
  have h3 : (I.hi : ℝ) ≤ ivMag I := by exact_mod_cast le_max_left _ _
  have h4 : -(I.lo : ℝ) ≤ ivMag I := by exact_mod_cast le_max_right I.hi (-I.lo)
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

theorem root_name {x M : ℝ} (h : |x| * 2 ^ 64 ≤ M) : ∃ X, X = x ∧ |X| * 2 ^ 64 ≤ M := ⟨x, rfl, h⟩

/-- The check that the moduli in one row of the derivative of `x - W f` sum to at most `1/100`. -/
def rootRowCheck (m₁ m₂ m₃ δa δb δc : ℤ) : Bool :=
  let r := rootEntries rootA rootB rootC
  decide ((ivMag (ivEntry m₁ m₂ m₃ δa r.oneA r.twoA r.threeA) +
    ivMag (ivEntry m₁ m₂ m₃ δb r.oneB r.twoB r.threeB) +
    ivMag (ivEntry m₁ m₂ m₃ δc r.oneC r.twoC (Iv.rat 0 1))) * 100 ≤ 18446744073709551616)

theorem rootRow_one : rootRowCheck (-5405) 57853 (-1843) 1 0 0 = true := by decide +kernel
theorem rootRow_two : rootRowCheck 3317 (-35507) 2218 0 1 0 = true := by decide +kernel
theorem rootRow_three : rootRowCheck (-1686) 31187 (-1127) 0 0 1 = true := by decide +kernel

/-- One row of `x - W f` varies by at most `1/100` of the distance in the maximum norm. -/
theorem root_row_lipschitz {m₁ m₂ m₃ δa δb δc : ℤ}
    (hcheck : rootRowCheck m₁ m₂ m₃ δa δb δc = true) {p q : ℝ × ℝ × ℝ} (hp : p ∈ switchCube)
    (hq : q ∈ switchCube) :
    |rootRow (m₁ / 1000) (m₂ / 1000) (m₃ / 1000) (δa * p.1 + δb * p.2.1 + δc * p.2.2)
        (switchResidual p) -
      rootRow (m₁ / 1000) (m₂ / 1000) (m₃ / 1000) (δa * q.1 + δb * q.2.1 + δc * q.2.2)
        (switchResidual q)| ≤ 1 / 100 * dist p q := by
  have d1 : |p.1 - q.1| ≤ dist p q := by
    rw [Prod.dist_eq]; exact le_max_left _ _
  have d2 : |p.2.1 - q.2.1| ≤ dist p q := by
    rw [Prod.dist_eq, Prod.dist_eq (x := p.2)]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have d3 : |p.2.2 - q.2.2| ≤ dist p q := by
    rw [Prod.dist_eq, Prod.dist_eq (x := p.2)]
    exact (le_max_right _ _).trans (le_max_right _ _)
  let a : ℝ → ℝ := fun s => q.1 + s * (p.1 - q.1)
  let b : ℝ → ℝ := fun s => q.2.1 + s * (p.2.1 - q.2.1)
  let c : ℝ → ℝ := fun s => q.2.2 + s * (p.2.2 - q.2.2)
  have ha : ∀ s, HasDerivAt a (p.1 - q.1) s := fun s => by
    have h := ((hasDerivAt_id s).mul_const (p.1 - q.1)).const_add q.1
    rw [one_mul] at h
    exact h
  have hb : ∀ s, HasDerivAt b (p.2.1 - q.2.1) s := fun s => by
    have h := ((hasDerivAt_id s).mul_const (p.2.1 - q.2.1)).const_add q.2.1
    rw [one_mul] at h
    exact h
  have hc : ∀ s, HasDerivAt c (p.2.2 - q.2.2) s := fun s => by
    have h := ((hasDerivAt_id s).mul_const (p.2.2 - q.2.2)).const_add q.2.2
    rw [one_mul] at h
    exact h
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, (a s, b s, c s) ∈ switchCube := fun s hs => by
    have key : ∀ x y z r : ℝ, |x - z| ≤ r → |y - z| ≤ r → |y + s * (x - y) - z| ≤ r :=
      fun x y z r h1 h2 => by
        rw [show y + s * (x - y) - z = s * (x - z) + (1 - s) * (y - z) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.2 hs.2)]
        have := mul_le_mul_of_nonneg_left h1 hs.1
        have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hs.2)
        linarith
    exact ⟨key _ _ _ _ hp.1 hq.1, key _ _ _ _ hp.2.1 hq.2.1, key _ _ _ _ hp.2.2 hq.2.2⟩
  have hside := rootSide_cube
  simp only [rootSide, Bool.and_eq_true, decide_eq_true_eq] at hside
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := hside
  let φ : ℝ → ℝ := fun s => rootRow (m₁ / 1000) (m₂ / 1000) (m₃ / 1000)
    (δa * a s + δb * b s + δc * c s) (switchResidual (a s, b s, c s))
  have hφ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ φ', HasDerivAt φ φ' s ∧ ‖φ'‖ ≤ 1 / 100 * dist p q := by
    intro s hs
    obtain ⟨hA, hB, hC⟩ := root_has (hmem s hs)
    simp only at hA hB hC
    have hD := hB.sub hC
    have hd : b s - c s ≠ 0 := (hD.pos s3).ne'
    have hm := has_ivMass hB hC s1
    have hP := hB.phi
    have hE := hB.neg.cdf
    have h2 := has_ivTwo
    have h4 : (ivTwo.add ivTwo).Has 4 := by
      have := h2.add h2
      norm_num at this
      exact this
    have hmb := hP.sub ((h2.mul hC).mul hm)
    have hmc := (((h4.mul hC).sub (h2.mul hB)).mul hm).sub (h2.mul hP)
    have hk := (hm.sub hE).div (hD.mul hD) s2
    have hX := (((hB.mul hB).sub (hA.mul hA)).div h2 (by decide +kernel)).exp s4
    rw [← pow_two, ← pow_two] at hX
    have e1 := hA.phi.neg
    have e2 := hmb.neg
    have e3 := hmc.neg
    have e4 := (hA.mul hA.phi).neg
    have e5 := ((hk.sub (hB.mul hP)).sub ((hmb.add hP).div hD s3)).sub (h2.mul (hC.mul hmb))
    have e6 := ((hk.add (hmc.div hD s3)).add (h2.mul (hm.add (hC.mul hmc)))).neg
    have e7 := hB.sub (hA.mul hX)
    have e8 := (hB.mul hX).sub ((h2.mul hB).sub hA)
    have e9 : (Iv.rat 0 1).Has 0 := by
      have := Iv.has_rat 0 (q := 1) (by norm_num)
      norm_num at this
      exact this
    have g1 := abs_le_ivMag (I := ivEntry m₁ m₂ m₃ δa (rootEntries rootA rootB rootC).oneA
      (rootEntries rootA rootB rootC).twoA (rootEntries rootA rootB rootC).threeA)
      (has_ivEntry m₁ m₂ m₃ δa e1 e4 e7)
    have g2 := abs_le_ivMag (I := ivEntry m₁ m₂ m₃ δb (rootEntries rootA rootB rootC).oneB
      (rootEntries rootA rootB rootC).twoB (rootEntries rootA rootB rootC).threeB)
      (has_ivEntry m₁ m₂ m₃ δb e2 e5 e8)
    have g3 := abs_le_ivMag (I := ivEntry m₁ m₂ m₃ δc (rootEntries rootA rootB rootC).oneC
      (rootEntries rootA rootB rootC).twoC (Iv.rat 0 1))
      (has_ivEntry m₁ m₂ m₃ δc e3 e6 e9)
    simp only [rootRowCheck, decide_eq_true_eq] at hcheck
    have hcheck' : ((ivMag (ivEntry m₁ m₂ m₃ δa (rootEntries rootA rootB rootC).oneA
        (rootEntries rootA rootB rootC).twoA (rootEntries rootA rootB rootC).threeA) : ℝ) +
        ivMag (ivEntry m₁ m₂ m₃ δb (rootEntries rootA rootB rootC).oneB
          (rootEntries rootA rootB rootC).twoB (rootEntries rootA rootB rootC).threeB) +
        ivMag (ivEntry m₁ m₂ m₃ δc (rootEntries rootA rootB rootC).oneC
          (rootEntries rootA rootB rootC).twoC (Iv.rat 0 1))) * 100 ≤ 18446744073709551616 := by
      exact_mod_cast hcheck
    obtain ⟨X1, hX1, k1⟩ := root_name g1
    obtain ⟨X2, hX2, k2⟩ := root_name g2
    obtain ⟨X3, hX3, k3⟩ := root_name g3
    have r1 := root_deriv_one (ha s) (hb s) (hc s)
    have r2 := root_deriv_two (ha s) (hb s) (hc s) hd
    have r3 := root_deriv_three (c := c) (ha s) (hb s)
    have hder := ((((ha s).const_mul (δa : ℝ)).fun_add ((hb s).const_mul (δb : ℝ))).fun_add
      ((hc s).const_mul (δc : ℝ))).fun_sub (((r1.const_mul ((m₁ : ℝ) / 1000)).fun_add
        ((r2.fun_sub (r1.const_mul 0.333018772666695)).const_mul ((m₂ : ℝ) / 1000))).fun_add
          (r3.const_mul ((m₃ : ℝ) / 1000)))
    refine ⟨X1 * (p.1 - q.1) + X2 * (p.2.1 - q.2.1) + X3 * (p.2.2 - q.2.2),
      hder.congr_deriv ?_, ?_⟩
    · rw [hX1, hX2, hX3, rootTwoB, rootTwoC]
      generalize stdPdf (a s) = z₁
      generalize stdPdf (b s) = z₂
      generalize stdCdf (-b s) = z₃
      generalize switchMass (b s) (c s) = z₄
      generalize Real.exp ((b s ^ 2 - a s ^ 2) / 2) = z₅
      generalize a s = x₁
      generalize b s = x₂
      generalize c s = x₃
      generalize p.1 - q.1 = w₁
      generalize p.2.1 - q.2.1 = w₂
      generalize p.2.2 - q.2.2 = w₃
      ring
    · have hD0 : 0 ≤ dist p q := dist_nonneg
      have n1 := mul_le_mul_of_nonneg_left d1 (abs_nonneg X1)
      have n2 := mul_le_mul_of_nonneg_left d2 (abs_nonneg X2)
      have n3 := mul_le_mul_of_nonneg_left d3 (abs_nonneg X3)
      have hsum : |X1| + |X2| + |X3| ≤ 1 / 100 := by linarith
      rw [Real.norm_eq_abs]
      refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_right hsum hD0]
  choose! φ' h1 h2 using hφ
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s hs => (h1 s hs).hasDerivWithinAt) (fun s hs => h2 s (Set.Ico_subset_Icc_self hs))
  have e1 : φ 1 = rootRow (m₁ / 1000) (m₂ / 1000) (m₃ / 1000)
      (δa * p.1 + δb * p.2.1 + δc * p.2.2) (switchResidual p) := by
    simp only [φ, a, b, c, one_mul, add_sub_cancel]
  have e0 : φ 0 = rootRow (m₁ / 1000) (m₂ / 1000) (m₃ / 1000)
      (δa * q.1 + δb * q.2.1 + δc * q.2.2) (switchResidual q) := by
    simp only [φ, a, b, c, zero_mul, add_zero]
  rw [e1, e0, Real.norm_eq_abs] at h
  exact h

/-! ### The contraction -/

/-- The map `p ↦ p - W f(p)`. -/
noncomputable def rootMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (rootRow (-5.405) 57.853 (-1.843) p.1 (switchResidual p),
    rootRow 3.317 (-35.507) 2.218 p.2.1 (switchResidual p),
    rootRow (-1.686) 31.187 (-1.127) p.2.2 (switchResidual p))

theorem rootMap_lipschitz {p q : ℝ × ℝ × ℝ} (hp : p ∈ switchCube) (hq : q ∈ switchCube) :
    dist (rootMap p) (rootMap q) ≤ 1 / 100 * dist p q := by
  have h1 := root_row_lipschitz rootRow_one hp hq
  have h2 := root_row_lipschitz rootRow_two hp hq
  have h3 := root_row_lipschitz rootRow_three hp hq
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  refine ⟨?_, ?_, ?_⟩
  · convert h1 using 3 <;> simp only [rootMap] <;> norm_num
  · convert h2 using 3 <;> simp only [rootMap] <;> norm_num
  · convert h3 using 3 <;> simp only [rootMap] <;> norm_num

theorem rootMap_fixed_iff (p : ℝ × ℝ × ℝ) : rootMap p = p ↔ switchResidual p = 0 := by
  constructor
  · intro h
    have h1 : rootRow (-5.405) 57.853 (-1.843) p.1 (switchResidual p) = p.1 :=
      congrArg (fun q : ℝ × ℝ × ℝ => q.1) h
    have h2 : rootRow 3.317 (-35.507) 2.218 p.2.1 (switchResidual p) = p.2.1 :=
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
    have h3 : rootRow (-1.686) 31.187 (-1.127) p.2.2 (switchResidual p) = p.2.2 :=
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    simp only [rootRow] at h1 h2 h3
    norm_num at h1 h2 h3
    have k1 : (switchResidual p).1 = 0 := by linarith
    have k2 : (switchResidual p).2.1 = 0 := by linarith
    have k3 : (switchResidual p).2.2 = 0 := by linarith
    exact Prod.ext k1 (Prod.ext k2 k3)
  · intro h
    simp only [rootMap, h, rootRow, Prod.fst_zero, Prod.snd_zero]
    simp

/-! ### The centre -/

/-- An interval for one row of `-W f` at the centre. -/
def rootCentreRow (m₁ m₂ m₃ : ℤ) : Iv :=
  let a := Iv.rat 333018772666695 1000000000000000
  let b := Iv.rat 1372764011339297 1000000000000000
  let c := Iv.rat 345949399965066 1000000000000000
  let m := ivMass b c
  let e := (b.neg).cdf
  let f1 := (a.neg).cdf.sub m
  let f2 := (a.phi.sub b.phi).sub (((m.sub e).div (b.sub c)).add
    (ivTwo.mul ((c.mul m).sub b.phi)))
  let f3 := (Iv.exp (((b.mul b).sub (a.mul a)).div ivTwo)).sub
    ((Iv.rat 1 1).add (b.mul (b.sub a)))
  ivEntry m₁ m₂ m₃ 0 f1 f2 f3

theorem rootCentre_check :
    (decide (ivMag (rootCentreRow (-5405) 57853 (-1843)) ≤ 18446744) &&
      decide (ivMag (rootCentreRow 3317 (-35507) 2218) ≤ 18446744) &&
      decide (ivMag (rootCentreRow (-1686) 31187 (-1127)) ≤ 18446744)) = true := by
  decide +kernel

theorem has_rootCentreRow (m₁ m₂ m₃ : ℤ) : (rootCentreRow m₁ m₂ m₃).Has
    (rootRow (m₁ / 1000) (m₂ / 1000) (m₃ / 1000) 0 (switchResidual switchCentre)) := by
  have hA := Iv.has_rat 333018772666695 (q := 1000000000000000) (by norm_num)
  have hB := Iv.has_rat 1372764011339297 (q := 1000000000000000) (by norm_num)
  have hC := Iv.has_rat 345949399965066 (q := 1000000000000000) (by norm_num)
  have h1 := Iv.has_rat 1 (q := 1) (by norm_num)
  have ea : ((333018772666695 : ℤ) : ℝ) / ((1000000000000000 : ℤ) : ℝ) = switchCentre.1 := by
    norm_num [switchCentre]
  have eb : ((1372764011339297 : ℤ) : ℝ) / ((1000000000000000 : ℤ) : ℝ) = switchCentre.2.1 := by
    norm_num [switchCentre]
  have ec : ((345949399965066 : ℤ) : ℝ) / ((1000000000000000 : ℤ) : ℝ) = switchCentre.2.2 := by
    norm_num [switchCentre]
  have e1 : ((1 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) = 1 := by norm_num
  rw [ea] at hA
  rw [eb] at hB
  rw [ec] at hC
  rw [e1] at h1
  have hm := has_ivMass hB hC (by decide +kernel)
  have hE := hB.neg.cdf
  have f1 := hA.neg.cdf.sub hm
  have f2 := (hA.phi.sub hB.phi).sub (((hm.sub hE).div (hB.sub hC) (by decide +kernel)).add
    (has_ivTwo.mul ((hC.mul hm).sub hB.phi)))
  have f3 := ((((hB.mul hB).sub (hA.mul hA)).div has_ivTwo (by decide +kernel)).exp
    (by decide +kernel)).sub (h1.add (hB.mul (hB.sub hA)))
  rw [← pow_two, ← pow_two] at f3
  have h := has_ivEntry m₁ m₂ m₃ 0 f1 f2 f3
  rw [Int.cast_zero] at h
  exact h

theorem rootMap_centre : dist (rootMap switchCentre) switchCentre ≤ 1 / 10 ^ 12 := by
  have h := rootCentre_check
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have key : ∀ (I : Iv) (x y z : ℝ), I.Has x → ivMag I ≤ 18446744 → y - z = x →
      |y - z| ≤ 1 / 10 ^ 12 := by
    intro I x y z hx hI hy
    have h1 := abs_le_ivMag hx
    have h2 : (ivMag I : ℝ) ≤ 18446744 := by exact_mod_cast hI
    rw [hy]
    linarith
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  refine ⟨key _ _ _ _ (has_rootCentreRow _ _ _) h1 ?_,
    key _ _ _ _ (has_rootCentreRow _ _ _) h2 ?_, key _ _ _ _ (has_rootCentreRow _ _ _) h3 ?_⟩ <;>
  · simp only [rootMap, rootRow]
    push_cast
    ring

theorem switchCube_eq : switchCube = Metric.closedBall switchCentre (1 / 10 ^ 11) := by
  ext p
  rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff, Real.dist_eq,
    Real.dist_eq, Real.dist_eq]
  rfl

theorem rootMap_mapsTo : Set.MapsTo rootMap switchCube switchCube := by
  intro p hp
  have h1 := rootMap_lipschitz hp switchCentre_mem
  have h2 := rootMap_centre
  rw [switchCube_eq, Metric.mem_closedBall] at hp ⊢
  have h3 := dist_triangle (rootMap p) (rootMap switchCentre) switchCentre
  refine h3.trans ?_
  refine (add_le_add (h1.trans (mul_le_mul_of_nonneg_left hp (by norm_num))) h2).trans ?_
  norm_num

/-- **The switch equations.** Exactly one triple `(a, b, c)` in the closed cube `switchCube` solves
the three equations, and `switchPoint` is that triple. -/
theorem switch_equations_unique_root :
    (∃! p : ℝ × ℝ × ℝ, p ∈ switchCube ∧ switchResidual p = 0) ∧
      switchPoint ∈ switchCube ∧ switchResidual switchPoint = 0 := by
  have hc : IsComplete switchCube := by
    rw [switchCube_eq]
    exact Metric.isClosed_closedBall.isComplete
  have hK : ContractingWith (1 / 100 : NNReal) (rootMap_mapsTo.restrict rootMap switchCube
      switchCube) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    exact_mod_cast rootMap_lipschitz p.2 q.2
  obtain ⟨p, hp, hfix, -⟩ := hK.exists_fixedPoint' hc rootMap_mapsTo switchCentre_mem
    (edist_ne_top _ _)
  have hp0 : switchResidual p = 0 := (rootMap_fixed_iff p).1 hfix
  have hex : ∃ p : ℝ × ℝ × ℝ, p ∈ switchCube ∧ switchResidual p = 0 := ⟨p, hp, hp0⟩
  refine ⟨⟨p, ⟨hp, hp0⟩, fun q hq => ?_⟩, ?_⟩
  · have h := rootMap_lipschitz hq.1 hp
    rw [(rootMap_fixed_iff q).2 hq.2, (rootMap_fixed_iff p).2 hp0] at h
    have := dist_nonneg (x := q) (y := p)
    exact dist_le_zero.1 (by linarith)
  · have e : switchPoint = hex.choose := by
      rw [switchPoint, dite_eq_left hex]
    rw [e]
    exact hex.choose_spec

end AmericanPutPremiumCalibratedNearExpiry
