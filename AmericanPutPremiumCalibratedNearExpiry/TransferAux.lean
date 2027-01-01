/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.LossLaw
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The transfer map on measures of the half line

For `q, ε ≥ 0` the measure `trMap q ε ν` is the image of `q (1 + ε y) ν(dy)` under `y ↦ y / (1 + ε
y)`. This file computes its mass, mean and call function for finite `ν` on `[0, ∞)` with finite
mean, and compares the transferred normal laws with the rescaled lognormal laws.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- The image of the measure `q (1 + ε y) ν(dy)` under `y ↦ y / (1 + ε y)`. -/
noncomputable def trMap (q ε : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  (ν.withDensity fun y => ENNReal.ofReal (q * (1 + ε * y))).map fun y => y / (1 + ε * y)

theorem trMap_measurable_map (ε : ℝ) : Measurable fun y : ℝ => y / (1 + ε * y) := by fun_prop

theorem trMap_measurable_weight (q ε : ℝ) :
    Measurable fun y : ℝ => ENNReal.ofReal (q * (1 + ε * y)) := by fun_prop

theorem trMap_mono (q ε : ℝ) {ν ν' : Measure ℝ} (h : ν ≤ ν') : trMap q ε ν ≤ trMap q ε ν' := by
  refine Measure.map_mono ?_ (trMap_measurable_map ε)
  refine Measure.le_iff.2 fun s hs => ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono le_rfl h) le_rfl

theorem trMap_apply (q ε : ℝ) (ν : Measure ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    trMap q ε ν B = ∫⁻ y in (fun y : ℝ => y / (1 + ε * y)) ⁻¹' B,
      ENNReal.ofReal (q * (1 + ε * y)) ∂ν := by
  rw [trMap, Measure.map_apply (trMap_measurable_map ε) hB,
    withDensity_apply _ (trMap_measurable_map ε hB)]

theorem trMap_ae_nonneg {ν : Measure ℝ} (h : ν (Set.Iio 0) = 0) : ∀ᵐ y ∂ν, 0 ≤ y := by
  rw [ae_iff]
  simpa [Set.Iio] using h

theorem integral_moved {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε) {ν : Measure ℝ}
    (h : ν (Set.Iio 0) = 0) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂trMap q ε ν = ∫ y, q * (1 + ε * y) * f (y / (1 + ε * y)) ∂ν := by
  rw [trMap, integral_map (trMap_measurable_map ε).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (trMap_measurable_weight q ε)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [trMap_ae_nonneg h] with y hy
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem trMap_supp {q ε : ℝ} (hε : 0 ≤ ε) {ν : Measure ℝ}
    (h : ν (Set.Iio 0) = 0) : trMap q ε ν (Set.Iio 0) = 0 := by
  rw [trMap_apply _ _ _ measurableSet_Iio]
  refine setLIntegral_measure_zero _ _ ?_
  refine measure_mono_null (fun y hy => ?_) h
  by_contra hy'
  have hy' : 0 ≤ y := not_lt.1 hy'
  exact absurd hy (not_lt.2 (by positivity : 0 ≤ y / (1 + ε * y)))

theorem trMap_univ {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : ν (Set.Iio 0) = 0) (hi : Integrable (fun y : ℝ => y) ν) :
    (trMap q ε ν).real Set.univ = q * (ν.real Set.univ + ε * ∫ y, y ∂ν) := by
  have e : (trMap q ε ν).real Set.univ = ∫ _, (1 : ℝ) ∂trMap q ε ν := by simp
  rw [e, integral_moved hq hε h measurable_const]
  simp only [mul_one]
  rw [integral_const_mul, integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
  simp

theorem trMap_mean {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε) {ν : Measure ℝ}
    (h : ν (Set.Iio 0) = 0) : ∫ z, z ∂trMap q ε ν = q * ∫ y, y ∂ν := by
  rw [integral_moved hq hε h (f := fun z => z) measurable_id, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [trMap_ae_nonneg h] with y hy
  have : 0 < 1 + ε * y := by positivity
  field_simp

/-- The call at a strike `z = k / (1 + ε k)` with `k ≥ 0`. -/
theorem trMap_call {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε) {ν : Measure ℝ}
    (h : ν (Set.Iio 0) = 0) {k : ℝ} (hk : 0 ≤ k) :
    call (trMap q ε ν) (k / (1 + ε * k)) = q / (1 + ε * k) * call ν k := by
  rw [call, integral_moved hq hε h (f := fun y => max (y - k / (1 + ε * k)) 0) (by fun_prop), call,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [trMap_ae_nonneg h] with y hy
  have h1 : 0 < 1 + ε * y := by positivity
  have h2 : 0 < 1 + ε * k := by positivity
  have e : y / (1 + ε * y) - k / (1 + ε * k) = 1 / ((1 + ε * y) * (1 + ε * k)) * (y - k) := by
    field_simp
    ring
  have e' : max (y / (1 + ε * y) - k / (1 + ε * k)) 0 =
      1 / ((1 + ε * y) * (1 + ε * k)) * max (y - k) 0 := by
    rw [e, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  rw [e']
  field_simp

theorem trMap_call_top {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) {ν : Measure ℝ}
    (h : ν (Set.Iio 0) = 0) {z : ℝ} (hz : 1 / ε ≤ z) : call (trMap q ε ν) z = 0 := by
  rw [call, integral_moved hq hε.le h (f := fun y => max (y - z) 0) (by fun_prop)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [trMap_ae_nonneg h] with y hy
  have h1 : 0 < 1 + ε * y := by positivity
  have : y / (1 + ε * y) ≤ 1 / ε := by
    rw [div_le_div_iff₀ h1 hε]
    linarith
  simp only [Pi.zero_apply]
  rw [max_eq_right (by linarith), mul_zero]

theorem trMap_call_nonpos {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : ν (Set.Iio 0) = 0) (hi : Integrable (fun y : ℝ => y) ν) {z : ℝ} (hz : z ≤ 0) :
    call (trMap q ε ν) z =
      q * (∫ y, y ∂ν) - z * (q * (ν.real Set.univ + ε * ∫ y, y ∂ν)) := by
  rw [call, integral_moved hq hε h (f := fun y => max (y - z) 0) (by fun_prop)]
  have : ∫ y, q * (1 + ε * y) * max (y / (1 + ε * y) - z) 0 ∂ν =
      ∫ y, (q * y - z * q - z * q * ε * y) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [trMap_ae_nonneg h] with y hy
    have h1 : 0 < 1 + ε * y := by positivity
    have h2 : 0 ≤ y / (1 + ε * y) := by positivity
    rw [max_eq_left (by linarith)]
    field_simp
    ring
  have i1 : Integrable (fun y : ℝ => q * y) ν := hi.const_mul _
  have i2 : Integrable (fun y : ℝ => q * y - z * q) ν := i1.sub (integrable_const _)
  rw [this, integral_sub i2 (hi.const_mul _), integral_sub i1 (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
  ring

/-! ### Comparison of the densities -/

theorem trMap_log_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / (2 * (1 + x)) := by
  have h1 : 0 < 1 + x := by linarith
  have h := Real.self_le_sinh_iff.2 (Real.log_nonneg (by linarith : 1 ≤ 1 + x))
  rw [Real.sinh_log h1] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

theorem trMap_exponent {S ε t y : ℝ} (ht : 0 < t) (htS : t ≤ S) (hε : 0 < ε)
    (hεS : ε ≤ 1 / √S) (hy : 0 ≤ y) :
    -10 * √S * ε + 2 * Real.log (1 + ε * y) - y ^ 2 / (2 * t) ≤
      -(Real.log (1 + ε * y) / ε - ε * t / 2) ^ 2 / (2 * t) := by
  have hS : 0 < S := ht.trans_le htS
  set s := √S with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hS
  have hsS : s ^ 2 = S := Real.sq_sqrt hS.le
  have hεs : ε * s ≤ 1 := by rwa [le_div_iff₀ hs0] at hεS
  have h1 : 0 < 1 + ε * y := by positivity
  set l := Real.log (1 + ε * y) / ε with hl
  have hlog : Real.log (1 + ε * y) = ε * l := by rw [hl]; field_simp
  have hl0 : 0 ≤ l := div_nonneg (Real.log_nonneg (by nlinarith)) hε.le
  have hly : ε * l ≤ ε * y - (ε * y) ^ 2 / (2 * (1 + ε * y)) := by
    rw [← hlog]; exact trMap_log_le (by positivity)
  have hgap : ε * y ^ 2 / (2 * (1 + ε * y)) ≤ y - l := by
    have : ε * (ε * y ^ 2 / (2 * (1 + ε * y))) ≤ ε * (y - l) := by
      have e : ε * (ε * y ^ 2 / (2 * (1 + ε * y))) = (ε * y) ^ 2 / (2 * (1 + ε * y)) := by ring
      rw [e]; linarith
    exact le_of_mul_le_mul_left this hε
  have hly' : l ≤ y := by
    have : 0 ≤ ε * y ^ 2 / (2 * (1 + ε * y)) := by positivity
    linarith
  obtain ⟨Y, rfl⟩ : ∃ Y, y = s * Y := ⟨y / s, by field_simp⟩
  have hY : 0 ≤ Y := by
    by_contra hn
    exact absurd hy (not_le.2 (mul_neg_of_pos_of_neg hs0 (not_le.1 hn)))
  have hquad : ε * s * (Y ^ 3 / (4 * (1 + Y))) ≤ ((s * Y) ^ 2 - l ^ 2) / (2 * t) := by
    calc ε * s * (Y ^ 3 / (4 * (1 + Y)))
        ≤ ε * s * (Y ^ 3 / (4 * (1 + ε * (s * Y)))) := by
          gcongr
          nlinarith
      _ = (ε * (s * Y) ^ 2 / (2 * (1 + ε * (s * Y)))) * (s * Y) / (2 * s ^ 2) := by
          field_simp
          ring
      _ ≤ (s * Y - l) * (s * Y) / (2 * s ^ 2) := by gcongr
      _ ≤ (s * Y - l) * (s * Y + l) / (2 * s ^ 2) := by
          have : 0 ≤ s * Y - l := by linarith
          gcongr
          linarith
      _ ≤ (s * Y - l) * (s * Y + l) / (2 * t) := by
          have : 0 ≤ s * Y - l := by linarith
          have : 0 ≤ s * Y + l := by linarith
          gcongr
          linarith
      _ = _ := by ring
  have hpoly : 2 * Y - Y ^ 3 / (4 * (1 + Y)) + 1 / 8 ≤ 10 := by
    have : 2 * Y - 79 / 8 ≤ Y ^ 3 / (4 * (1 + Y)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hY (sq_nonneg (Y - 4))]
    linarith
  have h8 : ε ^ 2 * t / 8 ≤ ε * s / 8 := by
    have : ε ^ 2 * t ≤ ε * s * (ε * s) := by nlinarith [sq_nonneg ε]
    have : ε * s * (ε * s) ≤ ε * s * 1 := by gcongr
    linarith
  have hmain := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ ε * s)
  have hεl : ε * l ≤ ε * (s * Y) := by gcongr
  have hel : 0 ≤ ε * l := by positivity
  have e : -(l - ε * t / 2) ^ 2 / (2 * t) = -l ^ 2 / (2 * t) + ε * l / 2 - ε ^ 2 * t / 8 := by
    field_simp
    ring
  have e2 : ((s * Y) ^ 2 - l ^ 2) / (2 * t) = (s * Y) ^ 2 / (2 * t) + -l ^ 2 / (2 * t) := by ring
  rw [e, hlog]
  rw [e2] at hquad
  nlinarith

/-- The transferred normal density is at most the density of the rescaled lognormal law. -/
theorem trMap_density_le {S ε t y : ℝ} (ht : 0 < t) (htS : t ≤ S) (hε : 0 < ε)
    (hεS : ε ≤ 1 / √S) (hy : 0 ≤ y) :
    Real.exp (-10 * √S * ε) * (1 + ε * y) * gaussDensity t y ≤
      2 * lossRate ε t (y / (1 + ε * y)) := by
  have h1 : 0 < 1 + ε * y := by positivity
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht.le
  have e1 : 1 - ε * (y / (1 + ε * y)) = (1 + ε * y)⁻¹ := by field_simp; ring
  have hlt : ¬ 1 ≤ ε * (y / (1 + ε * y)) := by
    have : 0 < (1 + ε * y)⁻¹ := by positivity
    linarith
  rw [lossRate, ite_eq_right hlt, e1, Real.log_inv, neg_neg, gaussDensity, stdPdf_eq, stdPdf_eq]
  have hexp := Real.exp_le_exp.2 (trMap_exponent ht htS hε hεS hy)
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, two_mul, Real.exp_add, Real.exp_log h1] at hexp
  have a1 : -(y / √t) ^ 2 / 2 = -(y ^ 2 / (2 * t)) := by
    rw [div_pow, hsq]; ring
  have a2 : -((Real.log (1 + ε * y) / ε - ε * t / 2) / √t) ^ 2 / 2 =
      -(Real.log (1 + ε * y) / ε - ε * t / 2) ^ 2 / (2 * t) := by
    rw [div_pow, hsq]; ring
  rw [a1, a2]
  set A := Real.exp (-10 * √S * ε)
  set E := Real.exp (-(y ^ 2 / (2 * t)))
  set G := Real.exp (-(Real.log (1 + ε * y) / ε - ε * t / 2) ^ 2 / (2 * t))
  have hπ : 0 < √(2 * Real.pi) := by positivity
  have := div_le_div_of_nonneg_right hexp
    (by positivity : 0 ≤ (1 + ε * y) * (√(2 * Real.pi) * √t))
  calc A * (1 + ε * y) * (E / √(2 * Real.pi) / √t)
      = A * ((1 + ε * y) * (1 + ε * y)) * E / ((1 + ε * y) * (√(2 * Real.pi) * √t)) := by
        field_simp
    _ ≤ _ := this
    _ = _ := by field_simp

theorem trMap_rate_le {S ε t y : ℝ} (ht : 0 < t) (htS : t ≤ S) (hε : 0 < ε)
    (hεS : ε ≤ 1 / √S) (hy : 0 ≤ y) :
    Real.exp (-10 * √S * ε) / (1 + ε * y) * (gaussDensity t y / 2) ≤
      lossRate ε t (y / (1 + ε * y)) := by
  have h1 : 1 ≤ 1 + ε * y := by nlinarith
  have h := trMap_density_le ht htS hε hεS hy
  have hg := gaussDensity_pos ht y
  have h2 : Real.exp (-10 * √S * ε) / (1 + ε * y) ≤ Real.exp (-10 * √S * ε) * (1 + ε * y) := by
    rw [div_le_iff₀ (by linarith)]
    have := Real.exp_pos (-10 * √S * ε)
    nlinarith [mul_le_mul h1 h1 zero_le_one (by linarith)]
  have h3 := mul_le_mul_of_nonneg_right h2 hg.le
  linarith

/-- The transferred positive part of a normal law is below the rescaled lognormal law. -/
theorem trMap_gauss_le {S ε t : ℝ} (ht : 0 ≤ t) (htS : t ≤ S) (hS : 0 < S) (hε : 0 < ε)
    (hεS : ε ≤ 1 / √S) :
    trMap (Real.exp (-10 * √S * ε)) ε ((gaussianReal 0 t.toNNReal).restrict (Set.Ici 0)) ≤
      lossLaw ε t := by
  set q := Real.exp (-10 * √S * ε) with hq
  refine Measure.le_iff.2 fun B hB => ?_
  rw [trMap_apply _ _ _ hB]
  set g : ℝ → ℝ := fun y => y / (1 + ε * y) with hg
  have hgB : MeasurableSet (g ⁻¹' B) := trMap_measurable_map ε hB
  rcases ht.eq_or_lt with rfl | ht
  · refine (lintegral_mono' (Measure.restrict_mono le_rfl Measure.restrict_le_self)
      le_rfl).trans ?_
    rw [Real.toNNReal_zero, gaussianReal_zero_var, lossLaw_zero, ← lintegral_indicator hgB,
      lintegral_dirac, Measure.dirac_apply' _ hB]
    have q1 : q ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ √S * ε := by positivity
                                                 linarith)
    by_cases h0 : (0 : ℝ) ∈ B <;> simp [Set.indicator, hg, h0, q1]
  rw [lossLaw_eq_withDensity hε ht, withDensity_apply _ hB, Measure.restrict_restrict hgB,
    gaussianReal_eq_withDensity ht]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (by
      have : Measurable (gaussDensity t) := by
        have : gaussDensity t = gaussianPDFReal 0 t.toNNReal := funext (gaussDensity_eq ht)
        rw [this]; exact measurable_gaussianPDFReal _ _
      fun_prop) (trMap_measurable_weight q ε) (hgB.inter measurableSet_Ici)]
  set s : Set ℝ := g ⁻¹' B ∩ Set.Ici 0 with hs
  have hpos : ∀ y ∈ s, 0 < 1 + ε * y := fun y hy => by
    have : 0 ≤ y := hy.2
    positivity
  have hd : ∀ y ∈ s, HasDerivWithinAt g (1 / (1 + ε * y) ^ 2) s y := fun y hy => by
    have h := (hasDerivAt_id y).div (((hasDerivAt_id y).const_mul ε).const_add 1)
      (hpos y hy).ne'
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    congr 1
    ring
  have hinj : Set.InjOn g s := fun x hx y hy hxy => by
    have h1 := hpos x hx
    have h2 := hpos y hy
    simp only [hg] at hxy
    rw [div_eq_div_iff h1.ne' h2.ne'] at hxy
    linarith
  have himg : g '' s ⊆ B := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy.1
  refine le_trans ?_ (lintegral_mono_set himg)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (hgB.inter measurableSet_Ici) hd hinj]
  refine setLIntegral_mono' (hgB.inter measurableSet_Ici) fun y hy => ?_
  have h1 := hpos y hy
  have e1 : 1 - ε * g y = (1 + ε * y)⁻¹ := by simp only [hg]; field_simp; ring
  have hlt : ¬ 1 ≤ ε * g y := by
    have : 0 < (1 + ε * y)⁻¹ := by positivity
    linarith
  rw [Pi.mul_apply, ite_eq_right hlt, ← ENNReal.ofReal_mul (gaussDensity_pos ht y).le,
    ← ENNReal.ofReal_mul (abs_nonneg _), e1, abs_of_nonneg (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := trMap_density_le ht htS hε hεS hy.2
  calc gaussDensity t y * (q * (1 + ε * y)) = q * (1 + ε * y) * gaussDensity t y := by ring
    _ ≤ _ := h
    _ = _ := by
        change 2 * lossRate ε t (g y) = _
        field_simp

end AmericanPutPremiumCalibratedNearExpiry
