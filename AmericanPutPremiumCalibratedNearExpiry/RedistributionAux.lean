/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Order.Monotone.Union
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Convexity tools on the line

Chords, supporting lines and a double tangent for functions of one real variable.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open Filter Topology

/-- A function whose derivative is nondecreasing on `[a, b]` is convex there. -/
theorem redist_convexOn {a b : ℝ} {f f' : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hm : MonotoneOn f' (Set.Icc a b)) : ConvexOn ℝ (Set.Icc a b) f := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    exact (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(hf x (interior_subset hx)).deriv, (hf y (interior_subset hy)).deriv]
    exact hm (interior_subset hx) (interior_subset hy) hxy

/-- A function with nonpositive derivative on `[a, b]` is nonincreasing there. -/
theorem redist_antitoneOn {a b : ℝ} {f f' : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hm : ∀ x ∈ Set.Icc a b, f' x ≤ 0) : AntitoneOn f (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    exact (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hf x (interior_subset hx)).deriv]
    exact hm x (interior_subset hx)

/-- A function differentiable on `[a, b]` with nonpositive derivative on `(a, b)` is nonincreasing
on `[a, b]`. -/
theorem redist_antitoneOn' {a b : ℝ} {f f' : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hm : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) : AntitoneOn f (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    exact (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hf x (interior_subset hx)).deriv]
    rw [interior_Icc] at hx
    exact hm x hx

/-- A function nonincreasing on `[a, b]`, `[b, c]` and `[c, d]` is nonincreasing on `[a, d]`. -/
theorem redist_antitone_paste {a b c d : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h1 : AntitoneOn f (Set.Icc a b)) (h2 : AntitoneOn f (Set.Icc b c))
    (h3 : AntitoneOn f (Set.Icc c d)) : AntitoneOn f (Set.Icc a d) := by
  have h12 := h1.union_right h2 (isGreatest_Icc hab) (isLeast_Icc hbc)
  rw [Set.Icc_union_Icc_eq_Icc hab hbc] at h12
  have h := h12.union_right h3 (isGreatest_Icc (hab.trans hbc)) (isLeast_Icc hcd)
  rwa [Set.Icc_union_Icc_eq_Icc (hab.trans hbc) hcd] at h

/-- The chord inequality without denominators. -/
theorem redist_chord {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) {A x B : ℝ} (hA : A ∈ s)
    (hB : B ∈ s) (h1 : A ≤ x) (h2 : x ≤ B) :
    (B - A) * f x ≤ (B - x) * f A + (x - A) * f B := by
  rcases h1.eq_or_lt with rfl | h1
  · linarith
  rcases h2.eq_or_lt with rfl | h2
  · linarith
  have h := hf.2 hA hB
    (show 0 ≤ (B - x) / (B - A) from div_nonneg (by linarith) (by linarith))
    (show 0 ≤ (x - A) / (B - A) from div_nonneg (by linarith) (by linarith))
    (by rw [← add_div]; exact (div_eq_one_iff_eq (by linarith)).2 (by ring))
  have hBA : B - A ≠ 0 := by linarith
  have e : ((B - x) / (B - A)) • A + ((x - A) / (B - A)) • B = x := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ B - A by linarith)
  calc (B - A) * f x ≤ _ := this
    _ = _ := by field_simp

/-- Where the second derivative is negative, some short symmetric chord lies strictly below. -/
theorem redist_strict_chord {f g h : ℝ → ℝ} {x₀ η : ℝ} (hη : 0 < η)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x) (hh : Continuous h)
    (h0 : h x₀ < 0) : ∃ ε, 0 < ε ∧ ε < η ∧ f (x₀ - ε) + f (x₀ + ε) < 2 * f x₀ := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    ((hh.tendsto x₀).eventually (gt_mem_nhds h0))
  set ε := min (δ / 2) (η / 2) with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hεη : ε < η := (min_le_right _ _).trans_lt (by linarith)
  have hanti : StrictAntiOn g (Set.Icc (x₀ - ε) (x₀ + ε)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x _ => (hg x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [(hg x).deriv]
    have hx := interior_subset hx
    exact hδ' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  refine ⟨ε, hε0, hεη, ?_⟩
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope f g (show x₀ < x₀ + ε by linarith)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  obtain ⟨w, hw, hw'⟩ := exists_hasDerivAt_eq_slope f g (show x₀ - ε < x₀ by linarith)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have hwu : g u < g w := hanti ⟨by linarith [hw.1], by linarith [hw.2]⟩
    ⟨by linarith [hu.1], by linarith [hu.2]⟩ (hw.2.trans hu.1)
  rw [hu', hw', show x₀ + ε - x₀ = ε by ring, show x₀ - (x₀ - ε) = ε by ring,
    div_lt_div_iff_of_pos_right hε0] at hwu
  linarith

/-- If `f` has its minimum over `[x, b]` at `b`, then `f' b ≤ 0`. -/
theorem redist_deriv_nonpos {f : ℝ → ℝ} {f' x b : ℝ} (hf : HasDerivAt f f' b) (hxb : x < b)
    (h : ∀ y ∈ Set.Icc x b, f b ≤ f y) : f' ≤ 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono b (fun y (hy : y ∈ Set.Iio b) => ne_of_lt hy))
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hxb] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (by linarith [h y ⟨hy.1.le, hy.2.le⟩]) (by linarith [hy.2])

/-- If `f` has its minimum over `[b, x]` at `b`, then `0 ≤ f' b`. -/
theorem redist_deriv_nonneg {f : ℝ → ℝ} {f' x b : ℝ} (hf : HasDerivAt f f' b) (hxb : b < x)
    (h : ∀ y ∈ Set.Icc b x, f b ≤ f y) : 0 ≤ f' := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono b (fun y (hy : y ∈ Set.Ioi b) => ne_of_gt hy))
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hxb] with y hy
  rw [slope_def_field]
  exact div_nonneg (by linarith [h y ⟨hy.1.le, hy.2.le⟩]) (by linarith [hy.1])

/-- If some chord over `[0, R]` passes strictly below `(x₀, f x₀)`, then an affine function lies
below `f` on `[0, R]`, strictly at `x₀`, and touches `f` on both sides of `x₀`. -/
theorem redist_touching {f : ℝ → ℝ} {R x₀ u₁ v₁ : ℝ} (hf : Continuous f)
    (hu : u₁ ∈ Set.Ico 0 x₀) (hv : v₁ ∈ Set.Ioc x₀ R)
    (h : (v₁ - x₀) * f u₁ + (x₀ - u₁) * f v₁ < (v₁ - u₁) * f x₀) :
    ∃ μ κ : ℝ, (∀ y ∈ Set.Icc 0 R, μ * y + κ ≤ f y) ∧ μ * x₀ + κ < f x₀ ∧
      (∃ u ∈ Set.Ico 0 x₀, f u = μ * u + κ) ∧ ∃ v ∈ Set.Ioc x₀ R, f v = μ * v + κ := by
  set K : Set (ℝ × ℝ × ℝ) := (Set.Icc 0 x₀ ×ˢ Set.Icc x₀ R ×ˢ Set.Icc 0 1) ∩
    {p | (1 - p.2.2) * p.1 + p.2.2 * p.2.1 = x₀} with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
    exact isClosed_eq (by fun_prop) continuous_const
  have key : ∀ u v : ℝ, u ∈ Set.Icc 0 x₀ → v ∈ Set.Icc x₀ R → u < v →
      (u, v, (x₀ - u) / (v - u)) ∈ K := by
    intro u v hu hv huv
    have h0 : 0 < v - u := by linarith
    refine ⟨⟨hu, hv, div_nonneg (by linarith [hu.2]) h0.le,
      (div_le_one h0).2 (by linarith [hv.1])⟩, ?_⟩
    simp only [Set.mem_ofPred_eq]
    field_simp
    ring
  have hF : Continuous fun p : ℝ × ℝ × ℝ => (1 - p.2.2) * f p.1 + p.2.2 * f p.2.1 := by fun_prop
  have hK1 := key u₁ v₁ ⟨hu.1, hu.2.le⟩ ⟨hv.1.le, hv.2⟩ (hu.2.trans hv.1)
  obtain ⟨⟨u, v, l⟩, hp, hmin⟩ := hKc.exists_isMinOn ⟨_, hK1⟩ hF.continuousOn
  have hmin' : ∀ p ∈ K, (1 - l) * f u + l * f v ≤ (1 - p.2.2) * f p.1 + p.2.2 * f p.2.1 :=
    fun p hp => hmin hp
  set m := (1 - l) * f u + l * f v with hm
  have hmx : m < f x₀ := by
    refine (hmin' _ hK1).trans_lt ?_
    have h0 : 0 < v₁ - u₁ := by linarith [hu.2, hv.1]
    have e : (1 - (x₀ - u₁) / (v₁ - u₁)) * f u₁ + (x₀ - u₁) / (v₁ - u₁) * f v₁ =
      ((v₁ - x₀) * f u₁ + (x₀ - u₁) * f v₁) / (v₁ - u₁) := by field_simp; ring
    simp only
    rw [e, div_lt_iff₀ h0]
    linarith
  obtain ⟨⟨hu0, hv0, hl0⟩, hl⟩ := hp
  simp only [Set.mem_ofPred_eq] at hl hu0 hv0 hl0
  have hux : u < x₀ := by
    refine lt_of_le_of_ne hu0.2 ?_
    rintro rfl
    have : l * (v - u) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · rw [hm, h] at hmx; linarith
    · rw [hm, show v = u by linarith] at hmx; linarith
  have hxv : x₀ < v := by
    refine lt_of_le_of_ne hv0.1 ?_
    rintro rfl
    have : (1 - l) * (x₀ - u) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · rw [hm, h, show l = 1 by linarith] at hmx; linarith
    · linarith
  have hvu : 0 < v - u := by linarith
  have hl' : l = (x₀ - u) / (v - u) := by rw [eq_div_iff hvu.ne']; linarith
  have hmv : (v - u) * m = (v - x₀) * f u + (x₀ - u) * f v := by
    rw [hm, hl']; field_simp; ring
  set μ := (f v - f u) / (v - u) with hμ
  have hμ' : μ * (v - u) = f v - f u := by rw [hμ]; field_simp
  have hfu : f u = μ * u + (m - μ * x₀) := by
    have : (v - u) * (f u - (μ * u + (m - μ * x₀))) = 0 := by
      linear_combination -hmv + (x₀ - u) * hμ'
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have hfv : f v = μ * v + (m - μ * x₀) := by linarith
  refine ⟨μ, m - μ * x₀, fun y hy => ?_, by linarith, ⟨u, ⟨hu0.1, hux⟩, hfu⟩,
    ⟨v, ⟨hxv, hv0.2⟩, hfv⟩⟩
  rcases lt_trichotomy y x₀ with hyx | rfl | hyx
  · have h1 := hmin' _ (key y v ⟨hy.1, hyx.le⟩ hv0 (hyx.trans hxv))
    have h0 : 0 < v - y := by linarith
    have e : (1 - (x₀ - y) / (v - y)) * f y + (x₀ - y) / (v - y) * f v =
      ((v - x₀) * f y + (x₀ - y) * f v) / (v - y) := by field_simp; ring
    simp only at h1
    rw [e, le_div_iff₀ h0, hfv] at h1
    have : 0 ≤ (v - x₀) * (f y - (μ * y + (m - μ * x₀))) := by linarith
    have := nonneg_of_mul_nonneg_right this (by linarith)
    linarith
  · linarith
  · have h1 := hmin' _ (key u y hu0 ⟨hyx.le, hy.2⟩ (hux.trans hyx))
    have h0 : 0 < y - u := by linarith
    have e : (1 - (x₀ - u) / (y - u)) * f u + (x₀ - u) / (y - u) * f y =
      ((y - x₀) * f u + (x₀ - u) * f y) / (y - u) := by field_simp; ring
    simp only at h1
    rw [e, le_div_iff₀ h0, hfu] at h1
    have : 0 ≤ (x₀ - u) * (f y - (μ * y + (m - μ * x₀))) := by linarith
    have := nonneg_of_mul_nonneg_right this (by linarith)
    linarith

/-- If `F ≥ 0` on `[0, R]` is positive at `x₀` and has zeros on both sides of `x₀`, then `F` has
zeros `A < x₀ < B` with `F > 0` on `(A, B)`. -/
theorem redist_nearest {F : ℝ → ℝ} {R x₀ : ℝ} (hF : Continuous F) (h0 : 0 < F x₀)
    (hpos : ∀ y ∈ Set.Icc 0 R, 0 ≤ F y) (hu : ∃ u ∈ Set.Ico 0 x₀, F u = 0)
    (hv : ∃ v ∈ Set.Ioc x₀ R, F v = 0) :
    ∃ A B : ℝ, 0 ≤ A ∧ A < x₀ ∧ x₀ < B ∧ B ≤ R ∧ F A = 0 ∧ F B = 0 ∧
      ∀ x ∈ Set.Ioo A B, 0 < F x := by
  obtain ⟨u, hu, hu0⟩ := hu
  obtain ⟨v, hv, hv0⟩ := hv
  have hcl : IsClosed {x | F x = 0} := isClosed_eq hF continuous_const
  obtain ⟨A, hA, hA'⟩ := ((isCompact_Icc (a := 0) (b := x₀)).inter_right hcl).exists_isGreatest
    ⟨u, ⟨hu.1, hu.2.le⟩, hu0⟩
  obtain ⟨B, hB, hB'⟩ := ((isCompact_Icc (a := x₀) (b := R)).inter_right hcl).exists_isLeast
    ⟨v, ⟨hv.1.le, hv.2⟩, hv0⟩
  have hA0 : F A = 0 := hA.2
  have hB0 : F B = 0 := hB.2
  have hAx : A < x₀ := lt_of_le_of_ne hA.1.2 (by rintro rfl; linarith)
  have hxB : x₀ < B := lt_of_le_of_ne hB.1.1 (by rintro rfl; linarith)
  refine ⟨A, B, hA.1.1, hAx, hxB, hB.1.2, hA0, hB0, fun x hx => ?_⟩
  have hxR : x ∈ Set.Icc 0 R := ⟨hA.1.1.trans hx.1.le, hx.2.le.trans hB.1.2⟩
  refine lt_of_le_of_ne (hpos x hxR) fun h => ?_
  rcases le_total x x₀ with hxx | hxx
  · exact absurd (hA' ⟨⟨hxR.1, hxx⟩, h.symm⟩) (not_le.2 hx.1)
  · exact absurd (hB' ⟨⟨hxx, hxR.2⟩, h.symm⟩) (not_le.2 hx.2)

/-- A nonnegative convex function on `[0, R]` that vanishes at `R` is nonincreasing. -/
theorem redist_antitone_of_convex {f : ℝ → ℝ} {R : ℝ} (hf : ConvexOn ℝ (Set.Icc 0 R) f)
    (h0 : ∀ x ∈ Set.Icc 0 R, 0 ≤ f x) (hR : f R = 0) : AntitoneOn f (Set.Icc 0 R) := by
  intro x hx y hy hxy
  rcases hx.2.eq_or_lt with h | h
  · rw [show y = x by linarith [hy.2]]
  have hc := redist_chord hf hx (Set.right_mem_Icc.2 (hx.1.trans hx.2)) hxy hy.2
  rw [hR, mul_zero, add_zero] at hc
  have h1 : (R - y) * f x ≤ (R - x) * f x := mul_le_mul_of_nonneg_right (by linarith) (h0 x hx)
  exact le_of_mul_le_mul_left (hc.trans h1) (by linarith)

/-- A nonnegative convex function on `[0, R]` that vanishes at `R`, extended by `0` beyond `R`, is
convex on `[0, ∞)`. -/
theorem redist_convex_extend {f : ℝ → ℝ} {R : ℝ} (hR0 : 0 ≤ R)
    (hf : ConvexOn ℝ (Set.Icc 0 R) f)
    (h0 : ∀ x ∈ Set.Icc 0 R, 0 ≤ f x) (hR : f R = 0) :
    ConvexOn ℝ (Set.Ici 0) fun x => f (min x R) := by
  have himg : (fun x : ℝ => min x R) '' Set.Ici 0 = Set.Icc 0 R := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨le_min hx hR0, min_le_right _ _⟩
    · intro hy
      exact ⟨y, hy.1, min_eq_left hy.2⟩
  refine ConvexOn.comp_concaveOn (g := f) (f := fun x : ℝ => min x R) ?_ ?_ ?_
  · rwa [himg]
  · exact (concaveOn_id (convex_Ici 0)).inf (concaveOn_const R (convex_Ici 0))
  · rw [himg]
    exact redist_antitone_of_convex hf h0 hR

/-- `log t - log σ ≤ (t - σ) / √(σ t)` for `0 < σ ≤ t`. -/
theorem redist_log_le {σ t : ℝ} (hσ : 0 < σ) (ht : σ ≤ t) :
    Real.log t - Real.log σ ≤ (t - σ) / √(σ * t) := by
  have ht0 : 0 < t := hσ.trans_le ht
  have h1 : 0 < √σ := Real.sqrt_pos.2 hσ
  have h2 : 0 < √t := Real.sqrt_pos.2 ht0
  have h3 : √σ ≤ √t := Real.sqrt_le_sqrt ht
  have h := Real.self_le_sinh_iff.2 (Real.log_nonneg ((one_le_div h1).2 h3))
  rw [Real.sinh_log (by positivity), Real.log_div h2.ne' h1.ne', Real.log_sqrt ht0.le,
    Real.log_sqrt hσ.le] at h
  have e : (t - σ) / √(σ * t) = √t / √σ - (√t / √σ)⁻¹ := by
    rw [Real.sqrt_mul hσ.le]
    field_simp
    rw [Real.sq_sqrt ht0.le, Real.sq_sqrt hσ.le]
  rw [e]
  linarith

end AmericanPutPremiumCalibratedNearExpiry
