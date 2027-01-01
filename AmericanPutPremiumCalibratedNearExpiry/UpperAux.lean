/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Gauss
public import AmericanPutPremiumCalibratedNearExpiry.Late
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Comparison of laws by their upper tails

1. Two bounds for differences of normal tails.
2. Expectations of nondecreasing functions with values in `[0, 1]`, compared through upper tails.
3. Measurability of a Gaussian expectation in the variance.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem upper_stdPdf_le_inv {x : ℝ} (hx : 0 < x) : stdPdf x ≤ 1 / x := by
  rw [stdPdf_eq]
  have h1 : 1 ≤ √(2 * Real.pi) := Real.one_le_sqrt.2 (by nlinarith [Real.two_le_pi])
  have h2 : x ≤ Real.exp (x ^ 2 / 2) := by
    nlinarith [Real.add_one_le_exp (x ^ 2 / 2), sq_nonneg (x - 1)]
  have h3 : Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [div_le_div_iff₀ (by positivity) hx]
  nlinarith [Real.exp_pos (-x ^ 2 / 2)]

/-- `Φ(y) - Φ(x) ≤ (y - x) / x` for `0 < x ≤ y`. -/
theorem upper_stdCdf_sub_le {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    stdCdf y - stdCdf x ≤ (y - x) / x := by
  rcases hy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope stdCdf stdPdf hlt
    (fun z _ => (hasDerivAt_stdCdf z).continuousAt.continuousWithinAt)
    (fun z _ => hasDerivAt_stdCdf z)
  have hzx : stdPdf z ≤ 1 / x :=
    (upper_stdPdf_le_inv (hx.trans hz.1)).trans (one_div_le_one_div_of_le hx hz.1.le)
  rw [h, div_le_iff₀ (by linarith)] at hzx
  calc _ ≤ 1 / x * (y - x) := hzx
    _ = _ := by ring

/-- The normal mass between two positive levels. -/
theorem upper_tail_strip {v x y : ℝ} (hv : 0 < v) (hx : 0 < x) (hy : x ≤ y) :
    (gaussianReal 0 v.toNNReal).real (Set.Ioi x) ≤
      (gaussianReal 0 v.toNNReal).real (Set.Ioi y) + (y - x) / x := by
  have hq : 0 < √v := Real.sqrt_pos.2 hv
  rw [gaussianReal_Ioi hv, gaussianReal_Ioi hv, stdCdf_neg, stdCdf_neg]
  have h := upper_stdCdf_sub_le (div_pos hx hq) (div_le_div_of_nonneg_right hy hq.le)
  have e : (y / √v - x / √v) / (x / √v) = (y - x) / x := by field_simp
  rw [e] at h
  linarith

/-- The upper tails of centred normal laws with variances `z ≤ v`. -/
theorem upper_tail_time {z v y : ℝ} (hz : 0 < z) (hv : z ≤ v) (hy : 0 ≤ y) :
    (gaussianReal 0 v.toNNReal).real (Set.Ioi y) ≤
      (gaussianReal 0 z.toNNReal).real (Set.Ioi y) + (v - z) / z := by
  have hv0 := hz.trans_le hv
  have hq : 0 < √z := Real.sqrt_pos.2 hz
  have hq' : √z ≤ √v := Real.sqrt_le_sqrt hv
  have hq0 : 0 < √v := hq.trans_le hq'
  have hr : 0 ≤ (v - z) / z := div_nonneg (by linarith) hz.le
  rw [gaussianReal_Ioi hv0, gaussianReal_Ioi hz, stdCdf_neg, stdCdf_neg]
  rcases hy.eq_or_lt with rfl | hy
  · simpa using hr
  have h := upper_stdCdf_sub_le (div_pos hy hq0) (div_le_div_of_nonneg_left hy.le hq hq')
  have e : (y / √z - y / √v) / (y / √v) = (√v - √z) / √z := by field_simp
  have e' : (√v - √z) / √z ≤ (v - z) / z := by
    rw [div_le_div_iff₀ hq hz]
    have h1 := Real.sq_sqrt hz.le
    have h2 := Real.sq_sqrt hv0.le
    have h3 : (v - z) * √z - (√v - √z) * z = (√v - √z) * √z * √v := by
      linear_combination (-√z) * h2 + √v * h1
    have h4 : 0 ≤ (√v - √z) * √z * √v := by
      have := sub_nonneg.2 hq'
      positivity
    linarith
  rw [e] at h
  linarith

/-- A tail comparison at all levels `y ≥ 0` extends to upper sets of positive numbers. -/
theorem upper_upperSet {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {e : ℝ}
    (he : 0 ≤ e) (h : ∀ y : ℝ, 0 ≤ y → μ.real (Set.Ioi y) ≤ ν.real (Set.Ioi y) + e)
    {U : Set ℝ} (hU : IsUpperSet U) (h0 : U ⊆ Set.Ioi 0) : μ.real U ≤ ν.real U + e := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simpa using he
  have hb : BddBelow U := ⟨0, fun x hx => (h0 hx).le⟩
  have hy0 : 0 ≤ sInf U := le_csInf hne fun x hx => (h0 hx).le
  have hsub : Set.Ioi (sInf U) ⊆ U := fun x hx => by
    obtain ⟨w, hw, hwx⟩ := exists_lt_of_csInf_lt hne hx
    exact hU hwx.le hw
  by_cases hm : sInf U ∈ U
  · have hUe : U = Set.Ici (sInf U) :=
      Set.Subset.antisymm (fun x hx => csInf_le hb hx) fun x hx => hU hx hm
    have hpos : 0 < sInf U := h0 hm
    generalize sInf U = y at hUe hpos
    subst hUe
    have hinter : Set.Ici y = ⋂ n : ℕ, Set.Ioi (y - y / (n + 1)) := by
      ext x
      simp only [Set.mem_Ici, Set.mem_iInter, Set.mem_Ioi]
      refine ⟨fun hx n => (sub_lt_self y (by positivity)).trans_le hx, fun hx => ?_⟩
      have ht : Tendsto (fun n : ℕ => y - y / ((n : ℝ) + 1)) atTop (𝓝 (y - y * 0)) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul y |>.const_sub y
      rw [mul_zero, sub_zero] at ht
      exact le_of_tendsto' ht fun n => (hx n).le
    have hanti : Antitone fun n : ℕ => Set.Ioi (y - y / ((n : ℝ) + 1)) := by
      intro n k hnk
      refine Set.Ioi_subset_Ioi (sub_le_sub_left ?_ _)
      have : (n : ℝ) ≤ k := by exact_mod_cast hnk
      gcongr
    have hlim : Tendsto (fun n : ℕ => ν.real (Set.Ioi (y - y / ((n : ℝ) + 1)))) atTop
        (𝓝 (ν.real (Set.Ici y))) := by
      rw [hinter]
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (tendsto_measure_iInter_atTop (fun n => measurableSet_Ioi.nullMeasurableSet) hanti
          ⟨0, measure_ne_top _ _⟩)
    refine ge_of_tendsto' (hlim.add_const e) fun n => ?_
    have hle : y / ((n : ℝ) + 1) ≤ y := div_le_self hpos.le (by linarith [n.cast_nonneg (α := ℝ)])
    refine le_trans (measureReal_mono ?_) (h _ (sub_nonneg.2 hle))
    rw [hinter]
    exact Set.iInter_subset _ n
  · have hUe : U = Set.Ioi (sInf U) := by
      refine Set.Subset.antisymm (fun x hx => ?_) hsub
      refine lt_of_le_of_ne (csInf_le hb hx) ?_
      rintro h'
      exact hm (h' ▸ hx)
    rw [hUe]
    exact h _ hy0

/-- A nondecreasing function with values in `[0, 1]` is integrable for a finite measure. -/
theorem upper_integrable_mono {μ : Measure ℝ} [IsFiniteMeasure μ] {G : ℝ → ℝ} (hm : Monotone G)
    (h0 : ∀ y, 0 ≤ G y) (h1 : ∀ y, G y ≤ 1) : Integrable G μ :=
  Integrable.of_bound hm.measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]; exact h1 y)

/-- A tail comparison at all levels `y ≥ 0` passes to nondecreasing functions with values in
`[0, 1]` that vanish on `(-∞, 0]`. -/
theorem upper_layer {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {G : ℝ → ℝ}
    (hm : Monotone G) (h0 : ∀ y, 0 ≤ G y) (h1 : ∀ y, G y ≤ 1) (hz : ∀ y, y ≤ 0 → G y = 0) {e : ℝ}
    (he : 0 ≤ e) (h : ∀ y : ℝ, 0 ≤ y → μ.real (Set.Ioi y) ≤ ν.real (Set.Ioi y) + e) :
    ∫ y, G y ∂μ ≤ (∫ y, G y ∂ν) + e := by
  have key : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      ∫ y, G y ∂ρ = ∫ t in Set.Ioc (0 : ℝ) 1, ρ.real {a | t ≤ G a} := fun ρ _ =>
    (upper_integrable_mono hm h0 h1).integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall h0) (Eventually.of_forall h1)
  have hint : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      IntegrableOn (fun t : ℝ => ρ.real {a | t ≤ G a}) (Set.Ioc 0 1) := fun ρ _ => by
    refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
    exact AntitoneOn.integrableOn_isCompact isCompact_Icc
      (fun s _ t _ hst => measureReal_mono fun a ha => le_trans hst ha)
  rw [key μ, key ν]
  have hc : ∫ _ in Set.Ioc (0 : ℝ) 1, e = e := by simp
  calc _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (ν.real {a | t ≤ G a} + e) := by
        refine setIntegral_mono_on (hint μ) ((hint ν).add (integrable_const e)) measurableSet_Ioc
          fun t ht => upper_upperSet he h (fun a b hab ha => le_trans ha (hm hab)) fun a ha => ?_
        by_contra hna
        have := hz a (not_lt.1 hna)
        have h2 : t ≤ G a := ha
        linarith [ht.1]
    _ = _ := by rw [integral_add (hint ν) (integrable_const e), hc]

/-- The expectation of `g t`, for a jointly measurable `g`, under the centred normal law with
variance `t` is measurable in `t`. -/
theorem upper_measurable_gauss {g : ℝ → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable fun t : ℝ => ∫ y, g t y ∂gaussianReal 0 t.toNNReal := by
  have e : ∀ t : ℝ, ∫ y, g t y ∂gaussianReal 0 t.toNNReal =
      ∫ x, g t (√t * x) ∂gaussianReal 0 1 := fun t => by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√t)
    have h' : NNReal.mk (√t ^ 2) (sq_nonneg _) * 1 = t.toNNReal := by
      rw [mul_one]
      apply NNReal.eq
      rw [Real.coe_toNNReal', NNReal.coe_mk]
      rcases le_total 0 t with ht | ht
      · rw [Real.sq_sqrt ht, max_eq_left ht]
      · rw [Real.sqrt_eq_zero_of_nonpos ht, max_eq_right ht]
        norm_num
    rw [mul_zero, h'] at h
    rw [← h, integral_map (by fun_prop)]
    exact (hg.comp measurable_prodMk_left).aestronglyMeasurable
  simp_rw [e]
  have : StronglyMeasurable (Function.uncurry fun t x : ℝ => g t (√t * x)) :=
    (hg.comp (g := Function.uncurry g) (f := fun p : ℝ × ℝ => (p.1, √p.1 * p.2))
      (by fun_prop)).stronglyMeasurable
  exact this.integral_prod_right.measurable

/-- The means `(1 / n) ∑_{i < n} 1 / (i + 1)` tend to `0`. -/
theorem upper_harmonic : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
    ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cesaro

end AmericanPutPremiumCalibratedNearExpiry
