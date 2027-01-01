/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.LossLaw
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform bounds for normal densities and for the laws of the loss

1. For strikes `k ≥ c > 0`, the density `p_t`, its product with `1 / t` and the strike
   derivative of `k p_t(k) / (2 t)` are bounded uniformly in `t > 0`.
2. For `0 < t ≤ 5`, small `ε > 0` and strikes in a compact subset of `(0, ∞)`, the strike derivative
   of `lossRate ε t` is within order `ε` of that of `p_t / 2`.
3. For `0 < t ≤ 5` and `ε > 0` the upper tails of the loss at `y ≥ 0` are within order `ε` of those
   of the centred normal law.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- `k p_t(k) / (2 t)`. For `t > 0` the strike derivative of `p_t(k) / 2` is `-lawsSlope t k`. -/
noncomputable def lawsSlope (t k : ℝ) : ℝ := k / (2 * t) * gaussDensity t k

theorem laws_sqrt_two_pi : 2 ≤ √(2 * Real.pi) :=
  Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])

theorem laws_pow_mul_exp_le {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 ∧ u * Real.exp (-u) ≤ 1 ∧ u ^ 2 * Real.exp (-u) ≤ 2 ∧
      u ^ 3 * Real.exp (-u) ≤ 6 := by
  have h : ∀ n : ℕ, u ^ n * Real.exp (-u) ≤ n.factorial := fun n => by
    have h1 := Real.pow_div_factorial_le_exp u hu n
    rw [div_le_iff₀ (by positivity)] at h1
    calc u ^ n * Real.exp (-u) ≤ Real.exp u * n.factorial * Real.exp (-u) := by gcongr
      _ = n.factorial * (Real.exp u * Real.exp (-u)) := by ring
      _ = n.factorial := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [Nat.factorial] at h1 h2 h3
  exact ⟨Real.exp_le_one_iff.2 (by linarith), h1, h2, h3⟩

/-- Bounds for the normal density at strikes `y ≥ c > 0`, uniform in `t > 0`. -/
theorem laws_density_bounds {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ t y : ℝ, 0 < t → c ≤ y →
    gaussDensity t y ≤ C ∧ gaussDensity t y / t ≤ C ∧
      |(1 - y ^ 2 / t) / (2 * t) * gaussDensity t y| ≤ C := by
  set K : ℝ := 1 / c ^ 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨1 + 2 * K * (1 + 4 * K) + K * (1 + 2 * (2 + 2 * K) + 24 * K), by positivity,
    fun t y ht hy => ?_⟩
  have hy0 : 0 < y := hc.trans_le hy
  have hst := Real.sqrt_pos.2 ht
  set u : ℝ := y ^ 2 / (2 * t) with hu
  have hu0 : 0 ≤ u := by positivity
  obtain ⟨e0, e1, e2, e3⟩ := laws_pow_mul_exp_le hu0
  have hE : 0 < Real.exp (-u) := Real.exp_pos _
  have h1t : 1 / t ≤ 2 * K * u := by
    have h : 1 / t = 2 * (1 / y ^ 2) * u := by rw [hu]; field_simp
    rw [h, hK]
    gcongr
  have h1t0 : 0 < 1 / t := by positivity
  have hs : 1 / √t ≤ 1 + 1 / t := by
    have h : (1 / √t) ^ 2 = 1 / t := by rw [div_pow, Real.sq_sqrt ht.le, one_pow]
    nlinarith [sq_nonneg (1 / √t - 1)]
  have hp : gaussDensity t y ≤ Real.exp (-u) * (1 + 2 * K * u) := by
    rw [gaussDensity_exp ht, neg_div, ← hu]
    have h2 : (1 : ℝ) / √(2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by linarith [laws_sqrt_two_pi])]; linarith [laws_sqrt_two_pi]
    calc Real.exp (-u) / (√(2 * Real.pi) * √t)
        = Real.exp (-u) * (1 / √(2 * Real.pi) * (1 / √t)) := by field_simp
      _ ≤ Real.exp (-u) * (1 * (1 + 2 * K * u)) := by gcongr; linarith
      _ = _ := by ring
  have hp0 := gaussDensity_pos ht y
  have b1 : gaussDensity t y / t ≤ 2 * K * (1 + 4 * K) := by
    calc gaussDensity t y / t = 1 / t * gaussDensity t y := by ring
      _ ≤ 2 * K * u * (Real.exp (-u) * (1 + 2 * K * u)) := by gcongr
      _ = 2 * K * (u * Real.exp (-u) + 2 * K * (u ^ 2 * Real.exp (-u))) := by ring
      _ ≤ 2 * K * (1 + 2 * K * 2) := by gcongr
      _ = _ := by ring
  have b2 : |(1 - y ^ 2 / t) / (2 * t) * gaussDensity t y| ≤
      K * (1 + 2 * (2 + 2 * K) + 24 * K) := by
    have h3 : (1 - y ^ 2 / t) / (2 * t) = (1 - 2 * u) * (1 / t) / 2 := by rw [hu]; field_simp
    have h4 : |1 - 2 * u| ≤ 1 + 2 * u := by rw [abs_le]; constructor <;> linarith
    rw [h3, abs_mul, abs_div, abs_mul, abs_of_pos hp0, abs_of_pos h1t0, abs_two]
    calc |1 - 2 * u| * (1 / t) / 2 * gaussDensity t y
        ≤ (1 + 2 * u) * (2 * K * u) / 2 * (Real.exp (-u) * (1 + 2 * K * u)) := by gcongr
      _ = K * (u * Real.exp (-u) + (2 + 2 * K) * (u ^ 2 * Real.exp (-u)) +
          4 * K * (u ^ 3 * Real.exp (-u))) := by ring
      _ ≤ K * (1 + (2 + 2 * K) * 2 + 4 * K * 6) := by gcongr
      _ = _ := by ring
  have b0 : gaussDensity t y ≤ 1 + 2 * K * (1 + 4 * K) := by
    refine hp.trans ?_
    have : 0 < K * K := by positivity
    calc Real.exp (-u) * (1 + 2 * K * u) = Real.exp (-u) + 2 * K * (u * Real.exp (-u)) := by ring
      _ ≤ 1 + 2 * K * 1 := by gcongr
      _ ≤ _ := by nlinarith
  have p1 : 0 < 2 * K * (1 + 4 * K) := by positivity
  have p2 : 0 < K * (1 + 2 * (2 + 2 * K) + 24 * K) := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

theorem laws_hasDerivAt_slope {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (lawsSlope t) ((1 - y ^ 2 / t) / (2 * t) * gaussDensity t y) y := by
  have h := ((hasDerivAt_id y).div_const (2 * t)).mul (hasDerivAt_gaussDensity ht y)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- `lawsSlope t` is Lipschitz on `[c, ∞)`, uniformly in `t > 0`, when `c > 0`. -/
theorem laws_slope_lipschitz {c : ℝ} (hc : 0 < c) : ∃ L : ℝ, 0 < L ∧ ∀ t x y : ℝ, 0 < t →
    c ≤ x → c ≤ y → |lawsSlope t x - lawsSlope t y| ≤ L * |x - y| := by
  obtain ⟨C, hC, h⟩ := laws_density_bounds hc
  refine ⟨C, hC, fun t x y ht hx hy => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Ici c)
    (fun z _ => (laws_hasDerivAt_slope ht z).hasDerivWithinAt) (fun z hz => (h t z ht hz).2.2)
    (convex_Ici c) hy hx

/-! ### The loss law -/

/-- The point `-log (1 - ε k) / ε - ε t / 2` at which `lossRate` evaluates the normal density. -/
noncomputable def lossPoint (ε t k : ℝ) : ℝ := -Real.log (1 - ε * k) / ε - ε * t / 2

theorem lossInv_eq {ε t : ℝ} (k : ℝ) : lossInv ε t k = -(lossPoint ε t k / √t) := by
  rw [lossInv, lossPoint]; ring

theorem gaussDensity_lossPoint (ε t k : ℝ) :
    gaussDensity t (lossPoint ε t k) = stdPdf (lossInv ε t k) / √t := by
  rw [gaussDensity, lossInv_eq, stdPdf_neg]

theorem hasDerivAt_lossRate {ε t k : ℝ} (hε : 0 < ε) (ht : 0 < t) (hk : ε * k < 1) :
    HasDerivAt (lossRate ε t) (-(ε / 2 * gaussDensity t (lossPoint ε t k) +
      lawsSlope t (lossPoint ε t k))) k := by
  have hs := Real.sqrt_pos.2 ht
  have h0 : 1 - ε * k ≠ 0 := by linarith
  have h1 : HasDerivAt (fun k => (1 - ε * k) / 2) (-ε / 2) k := by
    have h := (((hasDerivAt_id k).const_mul ε).const_sub 1).div_const 2
    simpa using h
  have h2 := ((hasDerivAt_stdPdf _).comp k (hasDerivAt_lossInv (t := t) hε hk)).div_const √t
  have h3 := h1.mul h2
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hw : lossPoint ε t k = -lossInv ε t k * √t := by rw [lossInv_eq]; field_simp
    have ht2 : t = √t * √t := (Real.mul_self_sqrt ht.le).symm
    simp only [Function.comp]
    rw [lawsSlope, gaussDensity_lossPoint, hw]
    generalize lossInv ε t k = D
    generalize stdPdf D = p
    rw [show 2 * t = 2 * (√t * √t) by rw [← ht2]]
    field_simp
    ring
  · have hopen : IsOpen {k : ℝ | ε * k < 1} := isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [hopen.mem_nhds hk] with x hx
    exact lossRate_eq hx

theorem laws_log_bounds {x : ℝ} (h1 : x ≤ 1 / 2) :
    x ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hx : 0 < 1 - x := by linarith
  have a := Real.log_le_sub_one_of_pos hx
  have b := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at b
  refine ⟨by linarith, b.trans ?_⟩
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hx]
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 h1)]

/-- For strikes in `[c, K]` with `c > 0` and small `ε`, the strike derivative of `lossRate ε t` is
within `C ε` of that of `p_t / 2`, uniformly for `0 < t ≤ 5`. -/
theorem laws_lossSlope_close {c K : ℝ} (hc : 0 < c) (hK : 0 < K) : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ ε t k : ℝ, 0 < ε → ε < ε₀ → 0 < t → t ≤ 5 → c ≤ k → k ≤ K → ε * k < 1 ∧
      |ε / 2 * gaussDensity t (lossPoint ε t k) + lawsSlope t (lossPoint ε t k) -
        lawsSlope t k| ≤ C * ε := by
  obtain ⟨C, hC, h⟩ := laws_density_bounds (half_pos hc)
  obtain ⟨L, hL, hLip⟩ := laws_slope_lipschitz (half_pos hc)
  refine ⟨C / 2 + L * (2 * K ^ 2 + 5 / 2), min (c / 5) (1 / (2 * K)), by positivity,
    lt_min (by positivity) (by positivity), fun ε t k hε hε₀ ht ht5 hk hkK => ?_⟩
  have h1 : ε < c / 5 := hε₀.trans_le (min_le_left _ _)
  have h2 : ε * K < 1 / 2 := by
    have := hε₀.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hk0 : 0 < k := hc.trans_le hk
  have h3 : ε * k ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hkK hε.le).trans h2.le
  obtain ⟨l1, l2⟩ := laws_log_bounds h3
  have m1 : k ≤ -Real.log (1 - ε * k) / ε := by rw [le_div_iff₀ hε]; linarith
  have m2 : -Real.log (1 - ε * k) / ε ≤ k + 2 * ε * k ^ 2 := by
    rw [div_le_iff₀ hε]; linarith
  have m3 : ε * t / 2 ≤ 5 / 2 * ε := by nlinarith
  have m4 : 0 < ε * t / 2 := by positivity
  have m5 : 2 * ε * k ^ 2 ≤ 2 * ε * K ^ 2 := by gcongr
  have hw : c / 2 ≤ lossPoint ε t k := by rw [lossPoint]; linarith
  have hw' : |lossPoint ε t k - k| ≤ (2 * K ^ 2 + 5 / 2) * ε := by
    have : 0 ≤ 2 * ε * K ^ 2 := by positivity
    rw [lossPoint, abs_le]
    constructor <;> linarith
  refine ⟨by linarith, ?_⟩
  have a1 := (h t _ ht hw).1
  have a2 := hLip t _ k ht hw (by linarith)
  have a0 := gaussDensity_pos ht (lossPoint ε t k)
  calc |ε / 2 * gaussDensity t (lossPoint ε t k) + lawsSlope t (lossPoint ε t k) -
        lawsSlope t k|
      ≤ |ε / 2 * gaussDensity t (lossPoint ε t k)| +
        |lawsSlope t (lossPoint ε t k) - lawsSlope t k| := by
        rw [add_sub_assoc]; exact abs_add_le _ _
    _ ≤ ε / 2 * C + L * ((2 * K ^ 2 + 5 / 2) * ε) := by
        rw [abs_of_pos (by positivity)]
        gcongr
        exact a2.trans (by gcongr)
    _ = _ := by ring

/-! ### Tails -/

theorem laws_cdf_sub_le {x y : ℝ} (h : x ≤ y) : stdCdf y - stdCdf x ≤ 2 / 5 * (y - x) := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 / 5) (s := Set.univ)
    (fun z _ => (hasDerivAt_stdCdf z).hasDerivWithinAt)
    (fun z _ => by rw [Real.norm_of_nonneg (stdPdf_pos z).le]; exact stdPdf_le z)
    convex_univ (Set.mem_univ x) (Set.mem_univ y)
  rw [Real.norm_of_nonneg (sub_nonneg.2 h)] at h1
  exact (le_abs_self _).trans h1

theorem laws_pdf_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : stdPdf y ≤ stdPdf x := by
  rw [stdPdf_eq, stdPdf_eq]
  gcongr

theorem laws_cdf_tail_sub_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    stdCdf (-x) - stdCdf (-y) ≤ stdPdf x * (y - x) := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := stdPdf x) (s := Set.Ici x)
    (fun z _ => (hasDerivAt_stdCdf z).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_of_nonneg (stdPdf_pos z).le]; exact laws_pdf_anti hx hz)
    (convex_Ici x) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h)
  rw [Real.norm_of_nonneg (sub_nonneg.2 h)] at h1
  rw [stdCdf_neg, stdCdf_neg]
  linarith [(le_abs_self _).trans h1]

theorem laws_sq_mul_pdf_le (x : ℝ) : x ^ 2 * stdPdf x ≤ 1 := by
  have h := (laws_pow_mul_exp_le (u := x ^ 2 / 2) (by positivity)).2.1
  have h2 := laws_sqrt_two_pi
  rw [stdPdf_eq, neg_div, ← mul_div_assoc, div_le_one (by linarith)]
  linarith

theorem laws_mul_cdf_neg_le (x : ℝ) : x * stdCdf (-x) ≤ 2 / 5 := by
  have h := call_gauss one_pos x
  have h0 : 0 ≤ call (gaussianReal 0 (1 : ℝ).toNNReal) x :=
    integral_nonneg fun y => le_max_right _ _
  rw [h, Real.sqrt_one, div_one, one_mul] at h0
  linarith [stdPdf_le x]

/-- For `ε > 0` and `0 < t ≤ 5` the upper tails of the loss at `y ≥ 0` differ from those of the
centred normal law with variance `t` by at most `7 ε`. -/
theorem laws_loss_tail {ε t y : ℝ} (hε : 0 < ε) (ht : 0 < t) (ht5 : t ≤ 5) (hy : 0 ≤ y) :
    |(lossLaw ε t).real (Set.Ioi y) - (gaussianReal 0 t.toNNReal).real (Set.Ioi y)| ≤ 7 * ε := by
  have hs := Real.sqrt_pos.2 ht
  have hs5 : √t ≤ 5 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  rw [gaussianReal_Ioi ht]
  have hbig : 1 / 2 < ε * y → stdCdf (-(y / √t)) ≤ 2 * ε := fun h => by
    have hy0 : 0 < y := by
      rcases hy.eq_or_lt with h5 | h0
      · rw [← h5] at h; norm_num at h
      · exact h0
    have h1 := laws_mul_cdf_neg_le (y / √t)
    have h2 : stdCdf (-(y / √t)) * y ≤ 2 / 5 * √t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs] at h1
      linarith
    have h3 : stdCdf (-(y / √t)) * y ≤ 1 := by linarith
    have h4 := (stdCdf_pos (-(y / √t))).le
    nlinarith
  rcases le_or_gt 1 (ε * y) with h1 | h1
  · have h0 : (lossLaw ε t).real (Set.Ioi y) = 0 := by
      rw [measureReal_def, measure_mono_null (t := Set.Ici (1 / ε)) (fun z hz => ?_)
        (lossLaw_Ici_top hε), ENNReal.toReal_zero]
      refine le_trans ?_ (le_of_lt hz)
      rw [div_le_iff₀ hε]; linarith
    rw [h0, zero_sub, abs_neg, abs_of_pos (stdCdf_pos _)]
    linarith [hbig (by linarith)]
  · rw [lossLaw_Ioi hε ht h1]
    set l : ℝ := -Real.log (1 - ε * y) / ε with hl
    have e : (Real.log (1 - ε * y) / ε + ε * t / 2) / √t = -(l / √t) + ε * √t / 2 := by
      have ht2 : t = √t * √t := (Real.mul_self_sqrt ht.le).symm
      rw [hl]
      nth_rw 1 [ht2]
      field_simp
    have hyl : y ≤ l := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 - ε * y by linarith)
      rw [hl, le_div_iff₀ hε]; linarith
    have hyl' : y / √t ≤ l / √t := by gcongr
    have a1 := stdCdf_mono (show -(l / √t) ≤ -(l / √t) + ε * √t / 2 by
      have : 0 < ε * √t / 2 := by positivity
      linarith)
    have a2 := laws_cdf_sub_le (show -(l / √t) ≤ -(l / √t) + ε * √t / 2 by
      have : 0 < ε * √t / 2 := by positivity
      linarith)
    have a3 := stdCdf_mono (neg_le_neg hyl')
    have a4 : stdCdf (-(y / √t)) - stdCdf (-(l / √t)) ≤ 5 * ε := by
      rcases le_or_gt (ε * y) (1 / 2) with h2 | h2
      · obtain ⟨-, l2⟩ := laws_log_bounds h2
        have m2 : l - y ≤ 2 * ε * y ^ 2 := by
          rw [hl, sub_le_iff_le_add, div_le_iff₀ hε]; linarith
        have b1 := laws_cdf_tail_sub_le (x := y / √t) (by positivity) hyl'
        have b2 := laws_sq_mul_pdf_le (y / √t)
        have b3 := (stdPdf_pos (y / √t)).le
        calc _ ≤ stdPdf (y / √t) * (l / √t - y / √t) := b1
          _ = stdPdf (y / √t) * ((l - y) / √t) := by ring
          _ ≤ stdPdf (y / √t) * (2 * ε * y ^ 2 / √t) := by gcongr
          _ = 2 * ε * √t * ((y / √t) ^ 2 * stdPdf (y / √t)) := by field_simp
          _ ≤ 2 * ε * √t * 1 := by gcongr
          _ ≤ 5 * ε := by nlinarith
      · linarith [hbig h2, stdCdf_pos (-(l / √t))]
    have a5 : ε * √t ≤ ε * (5 / 2) := by gcongr
    rw [e, abs_le]
    constructor <;> linarith

/-- A measure with density at most `1` on `(-∞, 0]` gives mass at most `θ` to `[-θ, 0]`, for
`θ ≥ 0`. -/
theorem laws_near_zero {f : ℝ → ℝ} (hf : ∀ y ≤ 0, f y ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ) :
    (volume.withDensity fun y => ENNReal.ofReal (f y)).real (Set.Icc (-θ) 0) ≤ θ := by
  refine ENNReal.toReal_le_of_le_ofReal hθ ?_
  rw [withDensity_apply _ measurableSet_Icc]
  calc ∫⁻ y in Set.Icc (-θ) 0, ENNReal.ofReal (f y)
      ≤ ∫⁻ _ in Set.Icc (-θ) 0, 1 :=
        setLIntegral_mono measurable_const fun y hy => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hf y hy.2)
    _ = ENNReal.ofReal θ := by simp

end AmericanPutPremiumCalibratedNearExpiry
