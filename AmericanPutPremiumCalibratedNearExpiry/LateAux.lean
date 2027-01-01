/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.SwitchEq
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The tangency root

For every `u < 1` the equation `e^{(v² - u²)/2} = 1 + v (v - u)` has exactly one root
`v = η(u) > 1`. The function `η` is differentiable, with `η' = (u v - 1) / (v² - 1)`.
On `[0, a]` it decreases, from a value below `1.59` to `η(a) = b`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- The left side minus the right side of the tangency equation. -/
noncomputable def lateGap (u v : ℝ) : ℝ := Real.exp ((v ^ 2 - u ^ 2) / 2) - (1 + v * (v - u))

theorem late_gap_eq_zero {u v : ℝ} :
    lateGap u v = 0 ↔ Real.exp ((v ^ 2 - u ^ 2) / 2) = 1 + v * (v - u) := sub_eq_zero

/-- `log (1 + v (v - u))` minus `(v² - u²) / 2` is strictly decreasing in `v ≥ 1`, for `u < 1`. -/
theorem late_log_strictAntiOn {u : ℝ} (hu : u < 1) :
    StrictAntiOn (fun v => Real.log (1 + v * (v - u)) - (v ^ 2 - u ^ 2) / 2) (Set.Ici 1) := by
  have hpos : ∀ v ∈ Set.Ici (1 : ℝ), 0 < 1 + v * (v - u) := fun v hv => by
    have hv : 1 ≤ v := hv
    nlinarith [mul_pos (show 0 < v by linarith) (show 0 < v - u by linarith)]
  have hd : ∀ v ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun v => Real.log (1 + v * (v - u)) - (v ^ 2 - u ^ 2) / 2)
        ((1 * (v - u) + v * 1) / (1 + v * (v - u)) - (2 * v) / 2) v := fun v hv => by
    have h1 : HasDerivAt (fun v : ℝ => 1 + v * (v - u)) (1 * (v - u) + v * 1) v :=
      ((hasDerivAt_id v).mul ((hasDerivAt_id v).sub_const u)).const_add 1
    have h2 : HasDerivAt (fun v : ℝ => (v ^ 2 - u ^ 2) / 2) ((2 * v) / 2) v := by
      simpa using ((hasDerivAt_pow 2 v).sub_const (u ^ 2)).div_const 2
    exact (h1.log (hpos v hv).ne').sub h2
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 1)
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hd v (interior_subset hv)).hasDerivWithinAt) fun v hv => ?_
  rw [interior_Ici] at hv
  have hv : 1 < v := hv
  have hp := hpos v hv.le
  rw [sub_neg, div_lt_iff₀ hp]
  nlinarith [mul_pos (show 0 < v - u by linarith) (show 0 < v ^ 2 - 1 by nlinarith)]

/-- The sign of the gap for `v ≥ 1` in logarithmic form. -/
theorem late_gap_pos_iff {u v : ℝ} (hu : u < 1) (hv : 1 ≤ v) :
    0 < lateGap u v ↔ Real.log (1 + v * (v - u)) - (v ^ 2 - u ^ 2) / 2 < 0 := by
  have hp : 0 < 1 + v * (v - u) := by
    nlinarith [mul_pos (show 0 < v by linarith) (show 0 < v - u by linarith)]
  rw [lateGap, sub_pos, sub_neg, Real.log_lt_iff_lt_exp hp]

theorem late_gap_zero_iff {u v : ℝ} (hu : u < 1) (hv : 1 ≤ v) :
    lateGap u v = 0 ↔ Real.log (1 + v * (v - u)) - (v ^ 2 - u ^ 2) / 2 = 0 := by
  have hp : 0 < 1 + v * (v - u) := by
    nlinarith [mul_pos (show 0 < v by linarith) (show 0 < v - u by linarith)]
  rw [late_gap_eq_zero, sub_eq_zero]
  exact ⟨fun h => by rw [← h, Real.log_exp], fun h => by rw [← h, Real.exp_log hp]⟩

theorem late_gap_one_neg {u : ℝ} (hu : u < 1) : lateGap u 1 < 0 := by
  have hlog := Real.le_log_one_add_of_nonneg (x := 1 - u) (by linarith)
  have hx : (1 ^ 2 - u ^ 2) / 2 < 2 * (1 - u) / (1 - u + 2) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [pow_pos (show 0 < 1 - u by linarith) 3]
  have := Real.exp_lt_exp.2 (hx.trans_le hlog)
  rw [Real.exp_log (by linarith)] at this
  rw [lateGap]
  linarith

theorem late_continuous_gap (u : ℝ) : Continuous (lateGap u) := by
  unfold lateGap
  fun_prop

/-- For `u < 1` there is a root greater than `1`. -/
theorem late_exists_root {u : ℝ} (hu : u < 1) : ∃ v, 1 < v ∧ lateGap u v = 0 := by
  have h1 := late_gap_one_neg hu
  have h2 : 0 < lateGap u (|u| + 4) := by
    have h0 := abs_nonneg u
    have hy : 0 ≤ ((|u| + 4) ^ 2 - u ^ 2) / 2 := by rw [← sq_abs u]; nlinarith
    have hq := Real.quadratic_le_exp_of_nonneg hy
    rw [lateGap]
    have hs : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have hle : -|u| ≤ u := neg_abs_le u
    rw [hs] at hq ⊢
    nlinarith [mul_nonneg h0 h0, mul_nonneg (show 0 ≤ |u| + 4 by linarith)
      (show 0 ≤ u + |u| by linarith)]
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Ioo (show (1 : ℝ) ≤ |u| + 4 by
    linarith [abs_nonneg u]) (late_continuous_gap u).continuousOn ⟨h1, h2⟩
  exact ⟨v, hv.1, hv0⟩

theorem late_root_unique {u v w : ℝ} (hu : u < 1) (hv : 1 < v) (hw : 1 < w)
    (hv0 : lateGap u v = 0) (hw0 : lateGap u w = 0) : v = w := by
  rw [late_gap_zero_iff hu hv.le] at hv0
  rw [late_gap_zero_iff hu hw.le] at hw0
  exact (late_log_strictAntiOn hu).injOn hv.le hw.le (hv0.trans hw0.symm)

/-- A root greater than `1` is `η(u)`. -/
theorem late_root_eq {u v : ℝ} (hu : u < 1) (hv : 1 < v) (hv0 : lateGap u v = 0) :
    tangencyRoot u = v := by
  have : {v | 1 < v ∧ Real.exp ((v ^ 2 - u ^ 2) / 2) = 1 + v * (v - u)} = {v} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · exact fun h => late_root_unique hu h.1 hv (late_gap_eq_zero.2 h.2) hv0
    · rintro rfl
      exact ⟨hv, late_gap_eq_zero.1 hv0⟩
  rw [tangencyRoot, this, csInf_singleton]

theorem late_root_gt {u : ℝ} (hu : u < 1) : 1 < tangencyRoot u := by
  obtain ⟨v, hv, hv0⟩ := late_exists_root hu
  rwa [late_root_eq hu hv hv0]

theorem late_root_gap {u : ℝ} (hu : u < 1) : lateGap u (tangencyRoot u) = 0 := by
  obtain ⟨v, hv, hv0⟩ := late_exists_root hu
  rwa [late_root_eq hu hv hv0]

theorem late_root_exp {u : ℝ} (hu : u < 1) :
    Real.exp ((tangencyRoot u ^ 2 - u ^ 2) / 2) = 1 + tangencyRoot u * (tangencyRoot u - u) :=
  late_gap_eq_zero.1 (late_root_gap hu)

/-- A point `v ≥ 1` with a positive gap lies to the right of the root. -/
theorem late_root_lt {u v : ℝ} (hu : u < 1) (hv : 1 ≤ v) (h : 0 < lateGap u v) :
    tangencyRoot u < v := by
  have h1 := (late_gap_pos_iff hu hv).1 h
  have h2 := (late_gap_zero_iff hu (late_root_gt hu).le).1 (late_root_gap hu)
  refine ((late_log_strictAntiOn hu).lt_iff_gt hv (late_root_gt hu).le).1 ?_
  exact h1.trans_eq h2.symm

/-- `u η(u) < 1`. -/
theorem late_mul_root_lt {u : ℝ} (hu : u < 1) : u * tangencyRoot u < 1 := by
  rcases le_or_gt u 0 with h0 | h0
  · nlinarith [late_root_gt hu]
  have h1 : 1 < u⁻¹ := (one_lt_inv₀ h0).2 hu
  have h2 : tangencyRoot u < u⁻¹ := by
    refine late_root_lt hu h1.le ?_
    have hw : 1 < (u ^ 2)⁻¹ := (one_lt_inv₀ (by positivity)).2 (by nlinarith)
    have hs := Real.self_lt_sinh_iff.2 (Real.log_pos hw)
    rw [Real.sinh_log (by positivity), Real.log_lt_iff_lt_exp (by positivity)] at hs
    rw [lateGap, sub_pos]
    convert hs using 1
    · field_simp
      ring
    · congr 1
      simp
  calc u * tangencyRoot u < u * u⁻¹ := mul_lt_mul_of_pos_left h2 h0
    _ = 1 := mul_inv_cancel₀ h0.ne'

theorem late_isInvertible {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L 1) h), ?_⟩
  ext
  simp

/-- `η' = (u v - 1) / (v² - 1)` with `v = η(u)`, at every `u < 1`. -/
theorem late_hasDerivAt_root {u : ℝ} (hu : u < 1) :
    HasDerivAt tangencyRoot ((u * tangencyRoot u - 1) / (tangencyRoot u ^ 2 - 1)) u := by
  set v := tangencyRoot u with hv
  have hv1 : 1 < v := late_root_gt hu
  have hg : lateGap u v = 0 := late_root_gap hu
  have hE := late_root_exp hu
  rw [← hv] at hE
  set F : ℝ × ℝ → ℝ := fun p => lateGap p.1 p.2 with hF
  have hcd : ContDiff ℝ 1 F := by
    simp only [hF, lateGap]
    fun_prop
  have hs : HasStrictFDerivAt F (fderiv ℝ F (u, v)) (u, v) :=
    hcd.contDiffAt.hasStrictFDerivAt one_ne_zero
  -- the derivative along a differentiable curve through the point
  have hcurve : ∀ (x y : ℝ → ℝ) (x' y' s : ℝ), x s = u → y s = v → HasDerivAt x x' s →
      HasDerivAt y y' s →
      fderiv ℝ F (u, v) (x', y') = (v - u) * (1 - u * v) * x' + (v - u) * (v ^ 2 - 1) * y' := by
    intro x y x' y' s hx hy hx' hy'
    have h1 : HasDerivAt (fun r => F (x r, y r)) (fderiv ℝ F (u, v) (x', y')) s := by
      have := hs.hasFDerivAt
      rw [← hx, ← hy] at this
      have := this.comp_hasDerivAt s (hx'.prodMk hy')
      rwa [hx, hy] at this
    have h2 := (((hy'.pow 2).sub (hx'.pow 2)).div_const 2).exp.sub
      ((hy'.mul (hy'.sub hx')).const_add 1)
    have h3 := h1.unique h2
    rw [h3]
    simp only [Pi.sub_apply, Pi.pow_apply, hx, hy, hE]
    push_cast
    ring
  have hpos : 0 < (v - u) * (v ^ 2 - 1) := mul_pos (by linarith) (by nlinarith)
  have hinv : (fderiv ℝ F (u, v) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine late_isInvertible ?_
    have := hcurve (fun _ => u) (fun r => r) 0 1 v rfl rfl (hasDerivAt_const _ _) (hasDerivAt_id v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, this]
    simpa using hpos.ne'
  set ψ := hs.implicitFunctionOfProdDomain hinv with hψ
  obtain ⟨j, hψd⟩ : ∃ j, HasDerivAt ψ j u :=
    ⟨_, (hs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.hasDerivAt⟩
  have hψt : Tendsto ψ (𝓝 u) (𝓝 v) := hs.tendsto_implicitFunctionOfProdDomain hinv
  have hψ0 : ∀ᶠ x in 𝓝 u, F (x, ψ x) = F (u, v) :=
    hs.eventually_apply_implicitFunctionOfProdDomain hinv
  have heq : tangencyRoot =ᶠ[𝓝 u] ψ := by
    filter_upwards [hψ0, hψt.eventually (lt_mem_nhds hv1), gt_mem_nhds hu] with x h1 h2 h3
    exact late_root_eq h3 h2 (h1.trans hg)
  have hd := hψd.congr_of_eventuallyEq heq
  have hψu : ψ u = v := heq.self_of_nhds.symm
  have hzero : HasDerivAt (fun x => F (x, ψ x)) 0 u :=
    (hasDerivAt_const u (F (u, v))).congr_of_eventuallyEq hψ0
  have h4 := hcurve (fun x => x) ψ 1 j u rfl hψu (hasDerivAt_id u) hψd
  have h5 : HasDerivAt (fun x => F (x, ψ x)) (fderiv ℝ F (u, v) (1, j)) u := by
    have := hs.hasFDerivAt
    rw [← hψu] at this
    have := this.comp_hasDerivAt u ((hasDerivAt_id u).prodMk hψd)
    rwa [hψu] at this
  have h6 := h5.unique hzero
  rw [h4] at h6
  convert hd using 1
  rw [div_eq_iff (by nlinarith)]
  have h7 : (v - u) ≠ 0 := by linarith
  refine mul_left_cancel₀ h7 ?_
  linear_combination -h6

theorem late_root_deriv_neg {u : ℝ} (hu : u < 1) :
    (u * tangencyRoot u - 1) / (tangencyRoot u ^ 2 - 1) < 0 :=
  div_neg_of_neg_of_pos (by linarith [late_mul_root_lt hu]) (by nlinarith [late_root_gt hu])

theorem late_root_strictAntiOn : StrictAntiOn tangencyRoot (Set.Iio 1) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Iio 1)
    (fun _ hu => (late_hasDerivAt_root hu).continuousAt.continuousWithinAt)
    (fun _ hu => (late_hasDerivAt_root
      (interior_subset (s := Set.Iio (1 : ℝ)) hu)).hasDerivWithinAt)
    fun _ hu => late_root_deriv_neg (interior_subset (s := Set.Iio (1 : ℝ)) hu)

theorem late_lt_one {u : ℝ} (hu : u ∈ Set.Icc 0 switchA) : u < 1 := by
  have := switchA_bounds.2
  norm_num at this
  linarith [hu.2]

theorem late_switchA_mem : switchA ∈ Set.Icc 0 switchA := by
  have := switchA_bounds.1
  norm_num at this
  exact ⟨by linarith, le_rfl⟩

theorem late_zero_mem : (0 : ℝ) ∈ Set.Icc 0 switchA := ⟨le_rfl, late_switchA_mem.1⟩

/-- `η(a) = b`. -/
theorem late_root_switchA : tangencyRoot switchA = switchB := by
  refine late_root_eq (late_lt_one late_switchA_mem) ?_ (late_gap_eq_zero.2 tangency_at_switch)
  have := switchB_bounds.1
  norm_num at this
  linarith

theorem late_root_zero_lt : tangencyRoot 0 < 1.59 := by
  refine late_root_lt one_pos (by norm_num) ?_
  have h1 := Real.exp_one_gt_d9
  have h2 : (1.3018 : ℝ) ≤ Real.exp 0.264 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h3 : Real.exp 1 * Real.exp 0.264 ≤ Real.exp ((1.59 ^ 2 - 0 ^ 2) / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by norm_num)
  rw [lateGap]
  norm_num at h1 h2 h3 ⊢
  nlinarith

/-- `1.37 < η(u) < 1.59` for `0 ≤ u ≤ a`. -/
theorem late_root_bounds {u : ℝ} (hu : u ∈ Set.Icc 0 switchA) :
    1.37 < tangencyRoot u ∧ tangencyRoot u < 1.59 := by
  have hb := switchB_bounds.1
  have h1 := late_root_strictAntiOn.antitoneOn (late_lt_one hu)
    (late_lt_one late_switchA_mem) hu.2
  have h2 := late_root_strictAntiOn.antitoneOn (late_lt_one late_zero_mem) (late_lt_one hu) hu.1
  rw [late_root_switchA] at h1
  have h3 := late_root_zero_lt
  norm_num at hb h3 ⊢
  constructor <;> linarith

end AmericanPutPremiumCalibratedNearExpiry
