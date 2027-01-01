/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.PrimalAux3

/-!
# The optimal marked family for the normal laws

The measures with densities `α_t` form a marked family for the laws `N(0, t)` on `[0, S]`, and the
mass of `α_t` is `massLaw t`. For times `s ≤ v ≤ s + 1/20` in `[0, S]` the
mass newly marked between `s` and `v` has density `β_v - β_s`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

variable {A B q : ℝ → ℝ}

/-! ### Continuity in time -/

/-- A function whose increments lie between `0` and those of a continuous function is
continuous. -/
theorem primal_cont_of_le {K : Set ℝ} {f g : ℝ → ℝ} (hg : ContinuousOn g K)
    (h : ∀ s ∈ K, ∀ v ∈ K, s ≤ v → 0 ≤ f v - f s ∧ f v - f s ≤ g v - g s) :
    ContinuousOn f K := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.1 (hg t ht) ε hε
  refine ⟨δ, hδ, fun z hz hzt => lt_of_le_of_lt ?_ (hd hz hzt)⟩
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total t z with hle | hle
  · have := h t ht z hz hle
    rw [abs_of_nonneg this.1, abs_of_nonneg (this.1.trans this.2)]
    exact this.2
  · have := h z hz t ht hle
    rw [abs_sub_comm, abs_sub_comm (g z), abs_of_nonneg this.1,
      abs_of_nonneg (this.1.trans this.2)]
    exact this.2

theorem primal_gauss_call_cont (k : ℝ) :
    ContinuousOn (fun t : ℝ => call (gaussianReal 0 t.toNNReal) k) (Set.Icc 0 lateHorizon) := by
  have hS := primal_horizon_pos.le
  have hi := (intervalIntegrable_gaussDensity 0 lateHorizon k le_rfl hS).div_const 2
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hS, ← Set.uIcc_of_le hS] at hi
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [Set.uIcc_of_le hS] at hc
  refine (hc.const_add (call (gaussianReal 0 (0 : ℝ).toNNReal) k)).congr fun t ht => ?_
  have h := call_gauss_sub le_rfl ht.1 k
  dsimp only
  linarith

theorem primal_beta_moment_cont (hq : PrimalFrozen q) :
    ContinuousOn (fun t => call (primalDens (primalBeta q t)) 0) (Set.Icc 0 lateHorizon) := by
  have h1 : ContinuousOn (fun t => ∫ y in (0 : ℝ)..upperEdge t, q y * (y - 0))
      (Set.Icc 0 lateHorizon) := by
    have hc : Continuous fun x => ∫ y in (0 : ℝ)..x, q y * (y - 0) :=
      intervalIntegral.continuous_primitive
        (fun a b => (hq.cont.mul (by fun_prop)).intervalIntegrable a b) 0
    exact hc.comp_continuousOn primal_edge_cont
  have h2 : ContinuousOn (fun t => √t * stdPdf (upperEdge t / √t)) (Set.Icc 0 lateHorizon) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · have hz : Tendsto (fun t => √t * stdPdf (upperEdge t / √t))
          (𝓝[Set.Icc 0 lateHorizon] 0) (𝓝 0) := by
        have hs : Tendsto (fun t => √t) (𝓝[Set.Icc 0 lateHorizon] 0) (𝓝 0) := by
          have := Real.continuous_sqrt.tendsto 0
          rw [Real.sqrt_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine squeeze_zero (fun t => mul_nonneg (Real.sqrt_nonneg t) (stdPdf_pos _).le)
          (fun t => ?_) hs
        have := stdPdf_le (upperEdge t / √t)
        nlinarith [Real.sqrt_nonneg t]
      rw [ContinuousWithinAt, Real.sqrt_zero, zero_mul]
      exact hz
    · have hs := Real.sqrt_pos.2 h0
      have hφ : Continuous stdPdf :=
        continuous_iff_continuousAt.2 fun x => (hasDerivAt_stdPdf x).continuousAt
      exact Real.continuous_sqrt.continuousWithinAt.mul (hφ.continuousAt.comp_continuousWithinAt
        ((primal_edge_cont t ht).div Real.continuous_sqrt.continuousWithinAt hs.ne'))
  refine (h1.add h2).congr fun t ht => ?_
  rcases ht.1.eq_or_lt with rfl | h0
  · have hc := switchC_bounds.1
    have hR : upperEdge 0 = switchC := by rw [upperEdge_early zero_le_one]; ring
    have hc0 : 0 ≤ switchC := by linarith
    have hb : switchC ≤ switchB := by
      have := primal_early_edge_le (zero_le_one' ℝ)
      linarith
    have e : ∫ y in (0 : ℝ)..switchC, q y * (y - 0) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => 0) fun y hy => ?_).trans (by simp)
      rw [Set.uIcc_of_le hc0] at hy
      dsimp only
      rw [hq.early y (hy.2.trans hb), frozenDensity, ite_eq_left hy.2, zero_mul]
    have h3 : primalBeta q 0 = fun _ => 0 := funext fun y => primal_beta_time_nonpos le_rfl y
    simp only [Pi.add_apply]
    rw [h3, primal_dens_zero, hR, e, Real.sqrt_zero, zero_mul, add_zero, call,
      integral_zero_measure]
  · rw [primal_beta_call hq ⟨h0, ht.2⟩ le_rfl (primal_edge_pos ht).le, primalN]
    simp

theorem primal_beta_call_incr (hq : PrimalFrozen q) {s v k : ℝ} (hs : 0 ≤ s) (hv : s ≤ v)
    (hS : v ≤ lateHorizon) (hk : 0 ≤ k) :
    0 ≤ call (primalDens (primalBeta q v)) k - call (primalDens (primalBeta q s)) k ∧
      call (primalDens (primalBeta q v)) k - call (primalDens (primalBeta q s)) k ≤
        call (primalDens (primalBeta q v)) 0 - call (primalDens (primalBeta q s)) 0 := by
  have g1 := primal_good_beta hq s
  have g2 := primal_good_beta hq v
  have hle := primal_beta_mono hq hs hv hS
  have g := primal_good_sub g1 g2 hle
  rw [← primal_call_sub g1 g2 hle, ← primal_call_sub g1 g2 hle, primal_call g, primal_call g]
  refine ⟨integral_nonneg fun y => mul_nonneg (g.nonneg y) (le_max_right _ _),
    integral_mono (primal_int_call g k) (primal_int_call g 0) fun y =>
      mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (g.nonneg y)⟩

theorem primal_alpha_call_cont (hAB : Redistribution A B) (hq : PrimalFrozen q) {k : ℝ}
    (hk : 0 ≤ k) : ContinuousOn (fun t => call (primalDens (primalAlpha A B q t)) k)
      (Set.Icc 0 lateHorizon) := by
  have h1 : ContinuousOn (fun t => call (primalDens (primalBeta q t)) k)
      (Set.Icc 0 lateHorizon) :=
    primal_cont_of_le (primal_beta_moment_cont hq) fun s hs v hv hsv =>
      primal_beta_call_incr hq hs.1 hsv hv.2 hk
  have h2 : ContinuousOn (primalU A B q k) (Set.Icc 0 lateHorizon) :=
    primal_cont_of_le (primal_gauss_call_cont k) fun s hs v hv hsv => by
      have := primal_step hAB hq hs.1 hsv hv.2 hk
      exact ⟨sub_nonneg.2 this.1, this.2⟩
  refine (h1.add h2).congr fun t _ => ?_
  simp [primalU]

/-! ### Uniform bounds -/

theorem primal_dens_le_gauss (hAB : Redistribution A B) (hq : PrimalFrozen q) (t : ℝ) :
    primalDens (primalAlpha A B q t) ≤ gaussianReal 0 t.toNNReal := by
  rcases le_or_gt t 0 with ht | ht
  · have h : primalAlpha A B q t = fun _ => 0 := funext fun y => primal_alpha_time_nonpos ht y
    rw [h, primal_dens_zero]
    exact Measure.zero_le _
  · rw [gaussianReal_eq_withDensity ht]
    exact primal_dens_mono (primal_alpha_le hAB hq ht)

theorem primal_id_integrable {g : ℝ → ℝ} (hg : PrimalGood g) :
    Integrable (fun y : ℝ => y) (primalDens g) := by
  rw [primalDens, integrable_withDensity_iff_integrable_smul' hg.meas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hg.int_mul.congr (Eventually.of_forall fun y => ?_)
  simp [ENNReal.toReal_ofReal (hg.nonneg y)]

theorem primal_alpha_Ioc (hAB : Redistribution A B) (hq : PrimalFrozen q) (t : ℝ) {k h : ℝ}
    (hk : 0 < k) (hh : 0 < h) :
    (primalDens (primalAlpha A B q t)).real (Set.Ioc k (k + h)) ≤ h / k := by
  have hg := primal_good_alpha hAB hq t
  have e : (primalDens (primalAlpha A B q t)).real (Set.Ioc k (k + h)) =
      ∫ y in Set.Ioc k (k + h), primalAlpha A B q t y := by
    rw [← integral_indicator_one measurableSet_Ioc, primal_integral hg,
      ← integral_indicator measurableSet_Ioc]
    congr 1
    ext y
    by_cases h : y ∈ Set.Ioc k (k + h) <;> simp [h]
  have hb : ∀ y ∈ Set.Ioc k (k + h), ‖primalAlpha A B q t y‖ ≤ 1 / k := fun y hy => by
    have hy0 := hk.trans hy.1
    rw [Real.norm_of_nonneg (hg.nonneg y)]
    rcases le_or_gt t 0 with ht | ht
    · rw [primal_alpha_time_nonpos ht]; positivity
    · exact ((primal_alpha_le hAB hq ht y).trans (primal_gauss_le_inv ht hy0)).trans
        (one_div_le_one_div_of_le hk hy.1.le)
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (by simp) hb
  rw [Real.volume_real_Ioc_of_le (by linarith)] at h1
  rw [e]
  refine (le_abs_self _).trans (h1.trans (le_of_eq ?_))
  ring

/-- Chebyshev's inequality for the centred normal law. -/
theorem primal_gauss_tail {t N : ℝ} (ht : 0 ≤ t) (hN : 0 < N) :
    (gaussianReal 0 t.toNNReal).real (Set.Ioi N) ≤ t / N ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : ∫ y, (Set.Ioi N).indicator (fun _ => N ^ 2) y ∂gaussianReal 0 t.toNNReal =
      (gaussianReal 0 t.toNNReal).real (Set.Ioi N) * N ^ 2 := by
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul]
  rw [← h1]
  refine (integral_mono ((integrable_const _).indicator measurableSet_Ioi)
    (primal_gauss_sq_int _) fun y => ?_).trans (primal_gauss_sq ht).le
  by_cases h : y ∈ Set.Ioi N
  · rw [Set.indicator_of_mem h]
    exact pow_le_pow_left₀ hN.le (le_of_lt h) 2
  · rw [Set.indicator_of_notMem h]
    positivity

theorem primal_alpha_weak (hAB : Redistribution A B) (hq : PrimalFrozen q)
    (f : BoundedContinuousFunction ℝ ℝ) :
    ContinuousOn (fun t => ∫ y, f y ∂primalDens (primalAlpha A B q t))
      (Set.Icc 0 lateHorizon) := by
  have hS := primal_horizon_pos
  refine primal_weak (fun t _ => primal_isFinite (primal_good_alpha hAB hq t))
    (fun t _ => primal_id_integrable (primal_good_alpha hAB hq t))
    (fun t _ => primal_dens_supp fun y hy => primal_alpha_nonpos t hy)
    (massLaw_continuousOn.congr fun t ht => primal_alpha_mass_eq hAB hq ht)
    (fun t ht => ?_) (fun k hk => primal_alpha_call_cont hAB hq hk.le)
    (fun t _ k h hk hh => primal_alpha_Ioc hAB hq t hk hh) (fun ε hε => ?_) f
  · rw [primal_alpha_mass_eq hAB hq ht]
    have := massLaw_monotoneOn ht (Set.right_mem_Icc.2 hS.le) ht.2
    rw [massLaw_horizon] at this
    linarith
  · have hN : 1 ≤ lateHorizon / ε + 1 := by
      have : 0 ≤ lateHorizon / ε := by positivity
      linarith
    refine ⟨lateHorizon / ε + 1, fun t ht => ?_⟩
    have h1 : (primalDens (primalAlpha A B q t)).real (Set.Ioi (lateHorizon / ε + 1)) ≤
        (gaussianReal 0 t.toNNReal).real (Set.Ioi (lateHorizon / ε + 1)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (primal_dens_le_gauss hAB hq t _)
    refine h1.trans ((primal_gauss_tail ht.1 (by linarith)).trans ?_)
    rw [div_le_iff₀ (by positivity)]
    have h2 : lateHorizon / ε * ε = lateHorizon := by field_simp
    have h3 : lateHorizon / ε + 1 ≤ (lateHorizon / ε + 1) ^ 2 := by nlinarith
    nlinarith [ht.2, mul_le_mul_of_nonneg_left h3 hε.le]

/-! ### The increments -/

/-- For `v - s ≤ 1/20` the newly marked density is at most `α_v`. -/
theorem primal_incr_le (hAB : Redistribution A B) (hq : PrimalFrozen q) {s v : ℝ} (hs : 0 ≤ s)
    (hv : s ≤ v) (hS : v ≤ lateHorizon) (hd : v - s ≤ 1 / 20) (y : ℝ) :
    primalBeta q v y - primalBeta q s y ≤ primalAlpha A B q v y := by
  have b0 := (primal_good_beta hq s).nonneg y
  rcases le_or_gt v 0 with hv0 | hv0
  · rw [primal_beta_time_nonpos hv0, primal_alpha_time_nonpos hv0]
    linarith
  rcases le_or_gt v 0.45 with h1 | h1
  · rw [primal_alpha_early hAB hq ⟨hv0, h1.trans (by norm_num)⟩,
      hAB.trivial_early v ⟨hv0, h1⟩, Set.Ioo_self, Set.indicator_empty]
    linarith
  norm_num at h1
  have hs0 : 0 < s := by linarith
  have hstep := primal_beta_step hq hs0 hv hS (by linarith) y
  rcases le_or_gt y 0 with hy | hy
  · rw [primal_beta_nonpos v hy, primal_beta_nonpos s hy, primal_alpha_nonpos v hy, sub_zero]
  rcases le_or_gt v 1 with h2 | h2
  · rw [primalAlpha, ite_eq_right (by push Not; exact ⟨hv0, hy⟩), ite_eq_left h2]
    split_ifs
    · exact hstep
    · linarith
  · have hvm : v ∈ Set.Icc 1 lateHorizon := ⟨h2.le, hS⟩
    rw [primal_alpha_late hAB hq hvm]
    split_ifs with hL
    · exact hstep
    · have hsm : s ∈ Set.Icc 0 lateHorizon := ⟨hs, hv.trans hS⟩
      have h0m : (0 : ℝ) ∈ Set.Icc 0 lateHorizon := ⟨le_rfl, primal_horizon_pos.le⟩
      have hvm' : v ∈ Set.Icc 0 lateHorizon := ⟨hv0.le, hS⟩
      have l1 := lowerEdge_strictAntiOn.antitoneOn ⟨le_rfl, h2.le.trans hS⟩ hvm h2.le
      rw [lowerEdge_one] at l1
      have r1 := upperEdge_monotoneOn h0m hsm hs
      have r2 := upperEdge_monotoneOn hsm hvm' hv
      rw [upperEdge_early zero_le_one, mul_zero, add_zero] at r1
      have ha := switchA_bounds.2
      have hc := switchC_bounds.1
      norm_num at ha hc
      have hyR : y < upperEdge s := by linarith [not_lt.1 hL]
      rw [primal_beta_lt hs0 hy hyR, primal_beta_lt hv0 hy (hyR.trans_le r2), sub_self]

theorem primal_alpha_moment (hAB : Redistribution A B) (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ≤ lateHorizon) : ∫ y, y ∂primalDens (primalAlpha A B q t) =
      ∫ y, y ∂primalDens (primalBeta q t) := by
  have h := primal_U_strike_zero hAB hq ht
  rw [primalU, primal_call_zero (primal_good_alpha hAB hq t),
    primal_call_zero (primal_good_beta hq t)] at h
  linarith

theorem primal_markFamily (hAB : Redistribution A B) (hq : PrimalFrozen q) :
    MarkFamily lateHorizon (fun t => gaussianReal 0 t.toNNReal)
      fun t => primalDens (primalAlpha A B q t) where
  horizon_pos := primal_horizon_pos
  prob _ _ := inferInstance
  le t _ := primal_dens_le_gauss hAB hq t
  supp t _ := measure_mono_null Set.Iio_subset_Iic_self
    (primal_dens_supp fun y hy => primal_alpha_nonpos t hy)
  sq_integrable _ _ := primal_gauss_sq_int _
  sq_continuous := continuousOn_id.congr fun t ht => primal_gauss_sq ht.1
  mean t _ := by rw [integral_id_gaussianReal, integral_id_gaussianReal]
  weak f := (primal_gauss_weak f).continuousOn
  weak_mark f := primal_alpha_weak hAB hq f
  step := by
    refine ⟨1 / 20, by norm_num, fun s v hs hv hS hd =>
      ⟨primalDens fun y => primalBeta q v y - primalBeta q s y,
        primal_dens_mono (primal_incr_le hAB hq hs hv hS hd), ?_⟩⟩
    have g1 := primal_good_beta hq s
    have g2 := primal_good_beta hq v
    have hle := primal_beta_mono hq hs hv hS
    have g := primal_good_sub g1 g2 hle
    have a1 := primal_good_alpha hAB hq s
    have a2 := primal_good_alpha hAB hq v
    have hsm : s ∈ Set.Icc 0 lateHorizon := ⟨hs, hv.trans hS⟩
    have hvm : v ∈ Set.Icc 0 lateHorizon := ⟨hs.trans hv, hS⟩
    have hmass : (primalDens (primalAlpha A B q v)).real Set.univ =
        (primalDens (primalAlpha A B q s)).real Set.univ +
          (primalDens fun y => primalBeta q v y - primalBeta q s y).real Set.univ := by
      rw [primal_mass_sub g1 g2 hle, primal_alpha_mass_eq hAB hq hsm,
        primal_alpha_mass_eq hAB hq hvm, primal_beta_mass_eq hq hsm, primal_beta_mass_eq hq hvm]
      ring
    have hmom : ∫ y, y ∂primalDens (primalAlpha A B q v) =
        ∫ y, y ∂primalDens (primalAlpha A B q s) +
          ∫ y, y ∂primalDens fun y => primalBeta q v y - primalBeta q s y := by
      rw [primal_alpha_moment hAB hq hS, primal_alpha_moment hAB hq (hv.trans hS),
        ← primal_call_zero g, primal_call_sub g1 g2 hle, primal_call_zero g1,
        primal_call_zero g2]
      ring
    refine ⟨hmass, hmom, fun k => ?_⟩
    rcases le_or_gt k 0 with hk | hk
    · have hG := primal_gauss_call_mono hs hv k
      rw [primal_call_nonpos a1 hk, primal_call_nonpos a2 hk, primal_call_nonpos g hk, hmass, hmom]
      constructor <;> linarith
    · have h := primal_step hAB hq hs hv hS hk.le
      rw [primal_call_sub g1 g2 hle]
      simp only [PrimalStep, primalU] at h
      constructor <;> linarith [h.1, h.2]

/-- The optimal marked family for the normal laws. -/
theorem exists_primal : ∃ α : ℝ → Measure ℝ,
    MarkFamily lateHorizon (fun t => gaussianReal 0 t.toNNReal) α ∧
      ∀ t ∈ Set.Icc 0 lateHorizon, (α t).real Set.univ = massLaw t := by
  obtain ⟨A, B, hAB⟩ := exists_redistribution
  obtain ⟨q, hq⟩ := primal_frozen_exists
  exact ⟨fun t => primalDens (primalAlpha A B q t), primal_markFamily hAB hq,
    fun t ht => primal_alpha_mass_eq hAB hq ht⟩

end AmericanPutPremiumCalibratedNearExpiry
