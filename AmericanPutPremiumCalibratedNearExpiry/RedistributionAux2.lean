/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Late
public import AmericanPutPremiumCalibratedNearExpiry.EarlyChecks
public import AmericanPutPremiumCalibratedNearExpiry.RedistributionAux

/-!
# Signs of the early gap

For `0 < t ≤ 1` the set where `D_t < 0` inside `(0, c + d t)` is order connected, lies in
`(c, √t)` and grows with `t`. It is empty for `t ≤ 0.45`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem redist_c_pos : 0 < switchC := by linarith [switchC_bounds.1]

theorem redist_d_pos : 0 < switchD := by linarith [switchD_bounds.1]

theorem redist_edge_pos {t : ℝ} (ht : 0 < t) : 0 < switchC + switchD * t :=
  add_pos redist_c_pos (mul_pos redist_d_pos ht)

theorem redist_edge_mono {s t : ℝ} (h : s ≤ t) :
    switchC + switchD * s ≤ switchC + switchD * t := by
  linarith [mul_le_mul_of_nonneg_left h redist_d_pos.le]

/-- `√t < c + d t`, squared. -/
theorem redist_edge_sq {t : ℝ} (ht : 0 < t) : t < (switchC + switchD * t) ^ 2 := by
  have h1 := switchC_bounds.1
  have h2 := switchD_bounds.1
  have h3 : 0.3459 * 1.0267 < switchC * switchD := by
    apply mul_lt_mul'' h1 h2 <;> norm_num
  nlinarith [sq_nonneg (switchC - switchD * t), mul_pos (sub_pos.2 h3) ht]

theorem redist_gauss_log {t : ℝ} (ht : 0 < t) (y : ℝ) :
    gaussDensity t y = Real.exp (-(y ^ 2 / t + Real.log t) / 2) / √(2 * Real.pi) := by
  rw [gaussDensity_exp ht]
  have h : √t = Real.exp (Real.log t / 2) := by
    rw [← Real.log_sqrt ht.le, Real.exp_log (Real.sqrt_pos.2 ht)]
  rw [h, show -(y ^ 2 / t + Real.log t) / 2 = -y ^ 2 / (2 * t) - Real.log t / 2 by ring,
    Real.exp_sub]
  field_simp

theorem redist_gauss_lt_iff {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (y : ℝ) :
    gaussDensity t y < gaussDensity σ y ↔
      y ^ 2 / σ + Real.log σ < y ^ 2 / t + Real.log t := by
  rw [redist_gauss_log ht, redist_gauss_log hσ,
    div_lt_div_iff_of_pos_right (by positivity), Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- For `σ ≤ t` and `σ t ≤ y⁴` the density with the larger variance is the larger one. -/
theorem redist_gauss_le {σ t y : ℝ} (hσ : 0 < σ) (ht : σ ≤ t) (hy : σ * t ≤ (y ^ 2) ^ 2) :
    gaussDensity σ y ≤ gaussDensity t y := by
  have ht0 := hσ.trans_le ht
  refine not_lt.1 fun h => absurd ((redist_gauss_lt_iff hσ ht0 y).1 h) (not_lt.2 ?_)
  have h1 := redist_log_le hσ ht
  have h2 : √(σ * t) ≤ y ^ 2 := Real.sqrt_le_iff.2 ⟨sq_nonneg y, hy⟩
  have h3 : 0 < √(σ * t) := Real.sqrt_pos.2 (mul_pos hσ ht0)
  have h4 : (t - σ) / √(σ * t) ≤ y ^ 2 / σ - y ^ 2 / t := by
    have e : y ^ 2 / σ - y ^ 2 / t = y ^ 2 * (t - σ) / (σ * t) := by field_simp
    rw [e, div_le_div_iff₀ h3 (mul_pos hσ ht0)]
    have h5 : σ * t = √(σ * t) * √(σ * t) := (Real.mul_self_sqrt (mul_pos hσ ht0).le).symm
    calc (t - σ) * (σ * t) = (t - σ) * √(σ * t) * √(σ * t) := by rw [mul_assoc, ← h5]
      _ ≤ (t - σ) * √(σ * t) * y ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) h3.le)
      _ = _ := by ring
  linarith

/-- For `y² ≤ s ≤ t` the density with the smaller variance is the larger one. -/
theorem redist_gauss_anti {s t y : ℝ} (hs : 0 < s) (ht : s ≤ t) (hy : y ^ 2 ≤ s) :
    gaussDensity t y ≤ gaussDensity s y := by
  have ht0 := hs.trans_le ht
  refine not_lt.1 fun h => absurd ((redist_gauss_lt_iff ht0 hs y).1 h) (not_lt.2 ?_)
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos ht0 hs)
  rw [Real.log_div ht0.ne' hs.ne', inv_div] at h1
  have h2 : y ^ 2 / s - y ^ 2 / t ≤ 1 - s / t := by
    have e : y ^ 2 / s - y ^ 2 / t = y ^ 2 / s * (1 - s / t) := by field_simp
    rw [e]
    exact mul_le_of_le_one_left (sub_nonneg.2 ((div_le_one ht0).2 ht)) ((div_le_one hs).2 hy)
  linarith

theorem redist_gap_pos {t y : ℝ} (ht : 0 < t) (hy : y ≤ switchC) : 0 < earlyGap t y := by
  rw [earlyGap, frozenDensity, ite_eq_left hy, sub_zero]
  exact gaussDensity_pos ht y

theorem redist_c_lt {t y : ℝ} (ht : 0 < t) (h : earlyGap t y < 0) : switchC < y :=
  not_le.1 fun hy => (redist_gap_pos ht hy).not_gt h

theorem redist_var {t y : ℝ} (hy : switchC < y) (hyR : y ≤ switchC + switchD * t) :
    0 < (y - switchC) / switchD ∧ (y - switchC) / switchD ≤ t := by
  refine ⟨div_pos (by linarith) redist_d_pos, ?_⟩
  rw [div_le_iff₀ redist_d_pos]
  linarith

/-- A sufficient condition for `D_t(y) ≥ 0`. -/
theorem redist_gap_nonneg {t y : ℝ} (ht : 0 < t) (hyR : y ≤ switchC + switchD * t)
    (h : (y - switchC) / switchD * t ≤ (y ^ 2) ^ 2) : 0 ≤ earlyGap t y := by
  rcases le_or_gt y switchC with hy | hy
  · exact (redist_gap_pos ht hy).le
  · obtain ⟨h1, h2⟩ := redist_var hy hyR
    rw [earlyGap, frozenDensity, ite_eq_right (not_le.2 hy)]
    exact sub_nonneg.2 (redist_gauss_le h1 h2 h)

theorem redist_deficit_sq {t y : ℝ} (ht : 0 < t) (hyR : y ≤ switchC + switchD * t)
    (h : earlyGap t y < 0) : y ^ 2 < t := by
  by_contra hy
  push Not at hy
  refine (redist_gap_nonneg ht hyR ?_).not_gt h
  obtain ⟨h1, h2⟩ := redist_var (redist_c_lt ht h) hyR
  nlinarith

/-- Deficits persist. -/
theorem redist_persist {s t y : ℝ} (hs : 0 < s) (hst : s ≤ t) (hyR : y ≤ switchC + switchD * s)
    (h : earlyGap s y < 0) : earlyGap t y < 0 := by
  have h1 := redist_gauss_anti hs hst (redist_deficit_sq hs hyR h).le
  simp only [earlyGap] at h ⊢
  linarith

theorem redist_no_deficit {t y : ℝ} (ht : 0 < t) (ht' : t ≤ 0.45)
    (hyR : y < switchC + switchD * t) : 0 ≤ earlyGap t y := by
  by_contra h
  push Not at h
  exact (check_no_deficit y ⟨redist_c_lt ht h, hyR.trans_le (redist_edge_mono ht')⟩).not_gt
    (redist_persist ht ht' hyR.le h)

theorem redist_deficit_iff {t y : ℝ} (ht : 0 < t) (hy : switchC < y) :
    earlyGap t y < 0 ↔ y ^ 2 / ((y - switchC) / switchD) + Real.log ((y - switchC) / switchD) <
      y ^ 2 / t + Real.log t := by
  rw [earlyGap, frozenDensity, ite_eq_right (not_le.2 hy), sub_neg,
    redist_gauss_lt_iff (div_pos (by linarith) redist_d_pos) ht]

/-- A cubic `-γ + x + α x² - β x³` with `β, γ > 0` does not take values of signs `+, -, +` at three
increasing positive points. -/
theorem redist_cubic {α β γ x y z : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hx : 0 < x) (hxy : x < y)
    (hyz : y < z) (h1 : 0 < -γ + x + α * x ^ 2 - β * x ^ 3)
    (h2 : -γ + y + α * y ^ 2 - β * y ^ 3 < 0) (h3 : 0 < -γ + z + α * z ^ 2 - β * z ^ 3) :
    False := by
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have a1 := mul_pos h1 (mul_pos (mul_pos hy hz) (sub_pos.2 hyz))
  have a2 := mul_pos (neg_pos.2 h2) (mul_pos (mul_pos hx hz) (sub_pos.2 (hxy.trans hyz)))
  have a3 := mul_pos h3 (mul_pos (mul_pos hx hy) (sub_pos.2 hxy))
  have a4 := mul_pos hγ (mul_pos (mul_pos (sub_pos.2 hxy) (sub_pos.2 hyz))
    (sub_pos.2 (hxy.trans hyz)))
  have a5 := mul_pos hβ (mul_pos (mul_pos (mul_pos hx hy) hz) (mul_pos (mul_pos
    (sub_pos.2 hxy) (sub_pos.2 hyz)) (sub_pos.2 (hxy.trans hyz))))
  nlinarith

/-- Between two deficits there is a deficit. -/
theorem redist_deficit_between {t y₁ y y₂ : ℝ} (ht : 0 < t) (h1 : earlyGap t y₁ < 0)
    (h2 : earlyGap t y₂ < 0) (hy1 : y₁ < y) (hy2 : y < y₂) (hR : y₂ < switchC + switchD * t) :
    earlyGap t y < 0 := by
  by_contra h
  have hc := redist_c_lt ht h1
  have hd := redist_d_pos
  rw [redist_deficit_iff ht hc] at h1
  rw [redist_deficit_iff ht (hc.trans hy1)] at h
  rw [redist_deficit_iff ht (hc.trans (hy1.trans hy2))] at h2
  set k : ℝ → ℝ := fun σ => (switchC + switchD * σ) ^ 2 / σ + Real.log σ -
    (switchC + switchD * σ) ^ 2 / t with hk
  set k' : ℝ → ℝ := fun σ => (-switchC ^ 2 + σ + (switchD ^ 2 - 2 * switchC * switchD / t) * σ ^ 2 -
    2 * switchD ^ 2 / t * σ ^ 3) / σ ^ 2 with hk'
  have hder : ∀ σ, 0 < σ → HasDerivAt k (k' σ) σ := by
    intro σ hσ
    have e1 : HasDerivAt (fun σ => switchC + switchD * σ) switchD σ := by
      simpa using ((hasDerivAt_id σ).const_mul switchD).const_add switchC
    have e2 := (((e1.pow 2).div (hasDerivAt_id σ) hσ.ne').add (Real.hasDerivAt_log hσ.ne')).sub
      ((e1.pow 2).div_const t)
    refine e2.congr_deriv ?_
    simp only [hk', id, Pi.pow_apply]
    field_simp
    ring
  have hval : ∀ z, switchC < z → k ((z - switchC) / switchD) = z ^ 2 / ((z - switchC) / switchD) +
      Real.log ((z - switchC) / switchD) - z ^ 2 / t := by
    intro z hz
    simp only [hk, mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  have hkt : k t = Real.log t := by simp [hk]
  set σ₁ := (y₁ - switchC) / switchD with hσ₁
  set σ := (y - switchC) / switchD with hσ
  set σ₂ := (y₂ - switchC) / switchD with hσ₂
  have p1 : 0 < σ₁ := div_pos (by linarith) hd
  have p12 : σ₁ < σ := (div_lt_div_iff_of_pos_right hd).2 (by linarith)
  have p23 : σ < σ₂ := (div_lt_div_iff_of_pos_right hd).2 (by linarith)
  have p3 : σ₂ < t := by rw [hσ₂, div_lt_iff₀ hd]; linarith
  have v1 : k σ₁ = y₁ ^ 2 / σ₁ + Real.log σ₁ - y₁ ^ 2 / t := hval y₁ hc
  have v : k σ = y ^ 2 / σ + Real.log σ - y ^ 2 / t := hval y (hc.trans hy1)
  have v2 : k σ₂ = y₂ ^ 2 / σ₂ + Real.log σ₂ - y₂ ^ 2 / t :=
    hval y₂ (hc.trans (hy1.trans hy2))
  have mvt : ∀ p q, 0 < p → p < q → ∃ r ∈ Set.Ioo p q, k' r = (k q - k p) / (q - p) :=
    fun p q hp hpq => exists_hasDerivAt_eq_slope k k' hpq
      (fun x hx => (hder x (hp.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hder x (hp.trans hx.1))
  obtain ⟨x, hx, ex⟩ := mvt σ₁ σ p1 p12
  obtain ⟨u, hu, eu⟩ := mvt σ σ₂ (p1.trans p12) p23
  obtain ⟨z, hz, ez⟩ := mvt σ₂ t (p1.trans (p12.trans p23)) p3
  have sx : 0 < k' x := by rw [ex]; exact div_pos (by linarith) (by linarith)
  have su : k' u < 0 := by rw [eu]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have sz : 0 < k' z := by rw [ez]; exact div_pos (by linarith) (by linarith)
  have x0 : 0 < x := p1.trans hx.1
  have hxu : x < u := hx.2.trans hu.1
  have huz : u < z := hu.2.trans hz.1
  have u0 := x0.trans hxu
  have z0 := u0.trans huz
  refine redist_cubic (α := switchD ^ 2 - 2 * switchC * switchD / t) (β := 2 * switchD ^ 2 / t)
    (γ := switchC ^ 2) (by positivity) (pow_pos redist_c_pos 2) x0 hxu huz ?_ ?_ ?_
  · exact (div_pos_iff_of_pos_right (by positivity)).1 sx
  · by_contra hn
    exact absurd su (not_lt.2 (div_nonneg (not_lt.1 hn) (by positivity)))
  · exact (div_pos_iff_of_pos_right (by positivity)).1 sz

/-- At time `0.52` there is no deficit on `[√0.45, c + 0.52 d]`. -/
theorem redist_right_no_deficit {y : ℝ} (hy : √0.45 ≤ y) (hR : y ≤ switchC + switchD * 0.52) :
    0 ≤ earlyGap 0.52 y := by
  have h0 : (0 : ℝ) ≤ √0.45 := Real.sqrt_nonneg _
  have h1 : (0.45 : ℝ) ≤ y ^ 2 := by
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 0.45 by norm_num)]
    exact pow_le_pow_left₀ h0 hy 2
  by_contra h
  push Not at h
  have h2 := redist_deficit_sq (by norm_num) hR h
  refine (redist_gap_nonneg (by norm_num) hR ?_).not_gt h
  have h3 : y ≤ 0.7212 := by nlinarith [h0.trans hy]
  have h4 : (y - switchC) / switchD ≤ 0.3656 := by
    rw [div_le_iff₀ redist_d_pos]
    linarith [switchC_bounds.1, switchD_bounds.1]
  nlinarith

end AmericanPutPremiumCalibratedNearExpiry
