/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Redistribution
public import AmericanPutPremiumCalibratedNearExpiry.PrimalAux
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Order.ProjIcc

/-!
# The tentative density of the marked part

1. Comparison of normal densities at different times.
2. A continuous density `q` that agrees with `p_t` at the edge `R(t)` for every `t ∈ (0, S]`.
3. The tentative density `β_t`, equal to `q` on `(0, R(t))` and to `p_t` on `[R(t), ∞)`. It
   increases with `t`. Its mass and its call function.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Comparison of normal densities -/

theorem primal_gauss_cont {t : ℝ} (ht : 0 < t) : Continuous (gaussDensity t) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_gaussDensity ht y).continuousAt

/-- `t ↦ p_t(y)` increases on `(0, y²]`. -/
theorem primal_gauss_mono {s v y : ℝ} (hs : 0 < s) (hv : s ≤ v) (hy : v ≤ y ^ 2) :
    gaussDensity s y ≤ gaussDensity v y := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s v)
    (f := fun t => gaussDensity t y)
    (f' := fun t => (y ^ 2 / t - 1) / t * gaussDensity t y / 2)
    (fun t ht =>
      (hasDerivAt_gaussDensity_time (hs.trans_le ht.1) y).continuousAt.continuousWithinAt)
    (fun t ht => ?_) (fun t ht => ?_) (Set.left_mem_Icc.2 hv) (Set.right_mem_Icc.2 hv) hv
  · rw [interior_Icc] at ht
    exact (hasDerivAt_gaussDensity_time (hs.trans ht.1) y).hasDerivWithinAt
  · rw [interior_Icc] at ht
    have h0 := hs.trans ht.1
    have h1 : 1 ≤ y ^ 2 / t := by rw [le_div_iff₀ h0]; linarith [ht.2]
    have h2 := (gaussDensity_pos h0 y).le
    have h3 : 0 ≤ y ^ 2 / t - 1 := by linarith
    positivity

/-- For `s ≤ z ≤ v ≤ 2 s` the density at time `z` is at most the sum of those at `s` and `v`. -/
theorem primal_gauss_split {s z v : ℝ} (hs : 0 < s) (hz : s ≤ z) (hv : z ≤ v) (h2 : v ≤ 2 * s)
    (y : ℝ) : gaussDensity z y ≤ gaussDensity s y + gaussDensity v y := by
  have hz0 := hs.trans_le hz
  have hv0 := hz0.trans_le hv
  rcases le_or_gt v (y ^ 2) with hy | hy
  · linarith [primal_gauss_mono hz0 hv hy, gaussDensity_pos hs y]
  rw [gaussDensity_exp hz0, gaussDensity_exp hs, gaussDensity_exp hv0]
  have hsz := Real.sqrt_le_sqrt hz
  have hzv := Real.sqrt_le_sqrt hv
  have rs := Real.sqrt_pos.2 hs
  have rz := Real.sqrt_pos.2 hz0
  have rv := Real.sqrt_pos.2 hv0
  have rp : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  set E := Real.exp (-y ^ 2 / (2 * z)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have a1 : E ≤ Real.exp (-y ^ 2 / (2 * v)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
  have a2 : E / 2 ≤ Real.exp (-y ^ 2 / (2 * s)) := by
    have e : Real.exp (-y ^ 2 / (2 * s)) =
        E * Real.exp (-y ^ 2 / (2 * s) + y ^ 2 / (2 * z)) := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    have hb : -(1 / 2) ≤ -y ^ 2 / (2 * s) + y ^ 2 / (2 * z) := by
      have : -y ^ 2 / (2 * s) + y ^ 2 / (2 * z) = -(y ^ 2 * (z - s) / (2 * s * z)) := by
        field_simp; ring
      rw [this, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      have : y ^ 2 * (z - s) ≤ z * s := by
        have h3 : y ^ 2 * (z - s) ≤ v * (z - s) :=
          mul_le_mul_of_nonneg_right hy.le (by linarith)
        have h4 : v * (z - s) ≤ 2 * s * (z - s) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
        have h5 : 2 * s * (z - s) ≤ z * s := by nlinarith
        linarith
      linarith
    have := Real.add_one_le_exp (-y ^ 2 / (2 * s) + y ^ 2 / (2 * z))
    rw [e]
    nlinarith
  have hvz : √v ≤ 2 * √z := by
    rw [show (2 : ℝ) * √z = √(4 * z) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have b1 : E / (√(2 * Real.pi) * √z) / 2 ≤ Real.exp (-y ^ 2 / (2 * v)) /
      (√(2 * Real.pi) * √v) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc E * (√(2 * Real.pi) * √v) ≤
        Real.exp (-y ^ 2 / (2 * v)) * (√(2 * Real.pi) * (2 * √z)) := by gcongr
      _ = _ := by ring
  have b2 : E / (√(2 * Real.pi) * √z) / 2 ≤ Real.exp (-y ^ 2 / (2 * s)) /
      (√(2 * Real.pi) * √s) := by
    calc E / (√(2 * Real.pi) * √z) / 2 = E / 2 / (√(2 * Real.pi) * √z) := by ring
      _ ≤ _ := by gcongr
  linarith

/-! ### The frozen density on the whole range of the edge -/

theorem primal_horizon_pos : 0 < lateHorizon := one_pos.trans lateHorizon_gt

theorem primal_edge_cont : ContinuousOn upperEdge (Set.Icc 0 lateHorizon) :=
  upperEdge_lipschitz.choose_spec.continuousOn

theorem primal_edge_pos {t : ℝ} (ht : t ∈ Set.Icc 0 lateHorizon) : 0 < upperEdge t :=
  (Real.sqrt_nonneg t).trans_lt (sqrt_lt_upperEdge ht)

theorem primal_edge_sq {t : ℝ} (ht : t ∈ Set.Icc 0 lateHorizon) : t ≤ upperEdge t ^ 2 := by
  have := sqrt_lt_upperEdge ht
  nlinarith [Real.sq_sqrt ht.1, Real.sqrt_nonneg t]

/-- A continuous inverse of the edge on the late phase. -/
theorem primal_inverse : ∃ ζ : ℝ → ℝ, Continuous ζ ∧ (∀ y, ζ y ∈ Set.Icc 1 lateHorizon) ∧
    ∀ t ∈ Set.Icc 1 lateHorizon, ζ (upperEdge t) = t := by
  obtain ⟨R', -, -, hpos, -, hder⟩ := exists_edgeSlope
  have hS := lateHorizon_gt.le
  have hc : ContinuousOn upperEdge (Set.Icc 1 lateHorizon) := fun t ht =>
    (hder t ht).continuousWithinAt
  have hm : StrictMonoOn upperEdge (Set.Icc 1 lateHorizon) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hc (f' := R') (fun t ht => ?_)
      fun t ht => hpos t (interior_subset ht)
    exact (hder t (interior_subset ht)).mono interior_subset
  have him := hc.image_Icc_of_monotoneOn hS hm.monotoneOn
  have hle : upperEdge 1 ≤ upperEdge lateHorizon :=
    hm.monotoneOn (Set.left_mem_Icc.2 hS) (Set.right_mem_Icc.2 hS) hS
  obtain ⟨i, hi⟩ : ∃ i : Set.Icc 1 lateHorizon ≃o Set.Icc (upperEdge 1) (upperEdge lateHorizon),
      ∀ t, (i t : ℝ) = upperEdge t := by
    have hmem : ∀ t : Set.Icc 1 lateHorizon,
        upperEdge t ∈ Set.Icc (upperEdge 1) (upperEdge lateHorizon) := fun t =>
      him ▸ Set.mem_image_of_mem _ t.2
    refine ⟨StrictMono.orderIsoOfSurjective (fun t => ⟨upperEdge t, hmem t⟩)
      (fun s t hst => hm s.2 t.2 hst) (fun y => ?_), fun t => rfl⟩
    have hy : (y : ℝ) ∈ upperEdge '' Set.Icc 1 lateHorizon := by rw [him]; exact y.2
    obtain ⟨t, ht, hty⟩ := hy
    exact ⟨⟨t, ht⟩, Subtype.ext hty⟩
  refine ⟨fun y => (i.symm (Set.projIcc _ _ hle y) : ℝ), ?_, fun y => (i.symm _).2,
    fun t ht => ?_⟩
  · exact continuous_subtype_val.comp (i.symm.continuous.comp continuous_projIcc)
  · have h1 : Set.projIcc _ _ hle (upperEdge t) = i ⟨t, ht⟩ := by
      refine Subtype.ext ?_
      rw [Set.coe_projIcc, hi, min_eq_right, max_eq_right]
      · exact hm.monotoneOn (Set.left_mem_Icc.2 hS) ht ht.1
      · exact hm.monotoneOn ht (Set.right_mem_Icc.2 hS) ht.2
    exact (congrArg (fun z => (i.symm z : ℝ)) h1).trans
      (congrArg Subtype.val (i.symm_apply_apply ⟨t, ht⟩))

/-- A continuous density that agrees with `frozenDensity` up to `b` and with `p_t` at `R(t)`. -/
structure PrimalFrozen (q : ℝ → ℝ) : Prop where
  cont : Continuous q
  nonneg : ∀ y, 0 ≤ q y
  edge : ∀ t ∈ Set.Ioc 0 lateHorizon, q (upperEdge t) = gaussDensity t (upperEdge t)
  early : ∀ y ≤ switchB, q y = frozenDensity y

/-- The density `frozenDensity` up to `b`, then `y ↦ p_{ζ(y)}(y)`. -/
noncomputable def primalGlue (ζ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ switchB then frozenDensity y else gaussDensity (ζ y) y

theorem primal_frozen_exists : ∃ q, PrimalFrozen q := by
  obtain ⟨ζ, hζ, hmem, hinv⟩ := primal_inverse
  have hS := lateHorizon_gt.le
  have h1 : ζ switchB = 1 := by
    rw [← upperEdge_one]; exact hinv 1 (Set.left_mem_Icc.2 hS)
  have hb : frozenDensity switchB = gaussDensity 1 switchB := by
    have := frozenDensity_edge one_pos
    rwa [mul_one, switchC_add_switchD] at this
  have hp : Continuous fun y => (ζ y, y) := hζ.prodMk continuous_id
  have hm : ∀ y, (ζ y, y) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := fun y =>
    Set.mk_mem_prod (Set.mem_Ioi.2 (one_pos.trans_le (hmem y).1)) (Set.mem_univ _)
  have hc := continuousOn_gaussDensity.comp_continuous hp hm
  refine ⟨primalGlue ζ, ⟨?_, fun y => ?_, fun t ht => ?_, fun y hy => ?_⟩⟩
  · unfold primalGlue
    refine Continuous.if_le continuous_frozenDensity hc continuous_id continuous_const ?_
    intro y hy
    rw [hy, h1, hb]
  · unfold primalGlue
    split_ifs
    · exact frozenDensity_nonneg y
    · exact (gaussDensity_pos (one_pos.trans_le (hmem y).1) y).le
  · unfold primalGlue
    have hd := switchD_bounds.1
    rcases le_or_gt t 1 with h | h
    · rw [upperEdge_early h, ite_eq_left (by rw [← switchC_add_switchD]; nlinarith),
        frozenDensity_edge ht.1]
    · have htm : t ∈ Set.Icc 1 lateHorizon := ⟨h.le, ht.2⟩
      split_ifs with hle
      · have hbt : upperEdge t = switchB := by
          refine le_antisymm hle ?_
          rw [← upperEdge_one]
          exact upperEdge_monotoneOn ⟨zero_le_one, hS⟩ ⟨ht.1.le, ht.2⟩ h.le
        have : t = 1 := by rw [← hinv t htm, hbt, h1]
        exact absurd this h.ne'
      · rw [hinv t htm]
  · unfold primalGlue
    rw [ite_eq_left hy]

/-! ### The tentative density -/

/-- The density `β_t`: `q` on `(0, R(t))` and `p_t` on `[R(t), ∞)`, and `0` at `t ≤ 0`. -/
noncomputable def primalBeta (q : ℝ → ℝ) (t y : ℝ) : ℝ :=
  if t ≤ 0 ∨ y ≤ 0 then 0 else if y < upperEdge t then q y else gaussDensity t y

theorem primal_beta_lt {q : ℝ → ℝ} {t y : ℝ} (ht : 0 < t) (hy : 0 < y) (h : y < upperEdge t) :
    primalBeta q t y = q y := by
  rw [primalBeta, ite_eq_right (by push Not; exact ⟨ht, hy⟩), ite_eq_left h]

theorem primal_beta_ge {q : ℝ → ℝ} {t y : ℝ} (ht : 0 < t) (hy : 0 < y) (h : upperEdge t ≤ y) :
    primalBeta q t y = gaussDensity t y := by
  rw [primalBeta, ite_eq_right (by push Not; exact ⟨ht, hy⟩), ite_eq_right (not_lt.2 h)]

theorem primal_beta_time_nonpos {q : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0) (y : ℝ) :
    primalBeta q t y = 0 := by rw [primalBeta, ite_eq_left (Or.inl ht)]

theorem primal_beta_nonpos {q : ℝ → ℝ} (t : ℝ) {y : ℝ} (hy : y ≤ 0) :
    primalBeta q t y = 0 := by rw [primalBeta, ite_eq_left (Or.inr hy)]

theorem primal_gauss_int {t : ℝ} (ht : 0 < t) : Integrable (gaussDensity t) := by
  have := integrable_gaussianPDFReal 0 t.toNNReal
  exact this.congr (Eventually.of_forall fun y => (gaussDensity_eq ht y).symm)

theorem primal_gauss_integral {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    ∫ y, f y ∂gaussianReal 0 t.toNNReal = ∫ y, gaussDensity t y * f y := by
  rw [gaussianReal_eq_withDensity ht, integral_withDensity_eq_integral_toReal_smul
    (primal_gauss_cont ht).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (gaussDensity_pos ht _).le]

theorem primal_gauss_int_mul {t : ℝ} (ht : 0 < t) :
    Integrable fun y => gaussDensity t y * y := by
  have := primal_gauss_id_int t.toNNReal
  rw [gaussianReal_eq_withDensity ht, integrable_withDensity_iff_integrable_smul'
    (primal_gauss_cont ht).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at this
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp [ENNReal.toReal_ofReal (gaussDensity_pos ht _).le]

theorem primal_good_zero : PrimalGood fun _ => 0 :=
  ⟨measurable_const, fun _ => le_rfl, fun _ _ => rfl, integrable_zero _ _ _,
    by simp⟩

theorem primal_good_beta {q : ℝ → ℝ} (hq : PrimalFrozen q) (t : ℝ) :
    PrimalGood (primalBeta q t) := by
  rcases le_or_gt t 0 with ht | ht
  · convert primal_good_zero using 1
    ext y
    exact primal_beta_time_nonpos ht y
  have hm : Measurable (primalBeta q t) := by
    refine Measurable.ite ?_ measurable_const
      (Measurable.ite measurableSet_Iio hq.cont.measurable (primal_gauss_cont ht).measurable)
    exact (MeasurableSet.const _).union measurableSet_Iic
  have h0 : ∀ y, 0 ≤ primalBeta q t y := fun y => by
    unfold primalBeta
    split_ifs
    exacts [le_rfl, hq.nonneg y, (gaussDensity_pos ht y).le]
  have hle : ∀ y, primalBeta q t y ≤ (Set.Icc 0 (upperEdge t)).indicator q y +
      gaussDensity t y := fun y => by
    have hp := (gaussDensity_pos ht y).le
    have hi : 0 ≤ (Set.Icc 0 (upperEdge t)).indicator q y :=
      Set.indicator_nonneg (fun y _ => hq.nonneg y) y
    rcases le_or_gt y 0 with hy | hy
    · rw [primal_beta_nonpos t hy]; positivity
    rcases lt_or_ge y (upperEdge t) with h | h
    · rw [primal_beta_lt ht hy h, Set.indicator_of_mem (Set.mem_Icc.2 ⟨hy.le, h.le⟩)]; linarith
    · rw [primal_beta_ge ht hy h]; linarith
  have iq : Integrable ((Set.Icc 0 (upperEdge t)).indicator q) :=
    (hq.cont.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have iq' : Integrable ((Set.Icc 0 (upperEdge t)).indicator fun y => q y * y) :=
    ((hq.cont.mul continuous_id).integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine ⟨hm, h0, fun y hy => primal_beta_nonpos t hy, ?_, ?_⟩
  · refine (iq.add (primal_gauss_int ht)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (h0 y)]
    exact hle y
  · refine (iq'.add (primal_gauss_int_mul ht).norm).mono'
      (hm.mul measurable_id).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rcases le_or_gt y 0 with hy | hy
    · rw [primal_beta_nonpos t hy]
      simp only [zero_mul, norm_zero, Pi.add_apply]
      refine add_nonneg (Set.indicator_nonneg (fun y hy => ?_) y) (norm_nonneg _)
      exact mul_nonneg (hq.nonneg y) hy.1
    · rw [Real.norm_of_nonneg (mul_nonneg (h0 y) hy.le)]
      have h1 := mul_le_mul_of_nonneg_right (hle y) hy.le
      have h2 : (Set.Icc 0 (upperEdge t)).indicator q y * y =
          (Set.Icc 0 (upperEdge t)).indicator (fun y => q y * y) y := by
        by_cases h : y ∈ Set.Icc 0 (upperEdge t) <;> simp [h]
      rw [add_mul, h2] at h1
      exact h1.trans (add_le_add le_rfl (le_abs_self _))

/-- Every point between `R(s)` and `R(v)` is `R(z)` with `s ≤ z ≤ v`. -/
theorem primal_edge_ivt {s v y : ℝ} (hs : 0 ≤ s) (hv : s ≤ v) (hS : v ≤ lateHorizon)
    (h1 : upperEdge s ≤ y) (h2 : y ≤ upperEdge v) : ∃ z ∈ Set.Icc s v, upperEdge z = y :=
  intermediate_value_Icc hv (primal_edge_cont.mono (Set.Icc_subset_Icc hs hS)) ⟨h1, h2⟩

/-- The tentative density increases with time. -/
theorem primal_beta_mono {q : ℝ → ℝ} (hq : PrimalFrozen q) {s v : ℝ} (hs : 0 ≤ s) (hv : s ≤ v)
    (hS : v ≤ lateHorizon) (y : ℝ) : primalBeta q s y ≤ primalBeta q v y := by
  rcases hs.eq_or_lt with rfl | hs0
  · rw [primal_beta_time_nonpos le_rfl]
    exact (primal_good_beta hq v).nonneg y
  rcases le_or_gt y 0 with hy | hy
  · rw [primal_beta_nonpos s hy, primal_beta_nonpos v hy]
  have hv0 := hs0.trans_le hv
  have hsm : s ∈ Set.Icc 0 lateHorizon := ⟨hs, hv.trans hS⟩
  have hvm : v ∈ Set.Icc 0 lateHorizon := ⟨hv0.le, hS⟩
  have hR := upperEdge_monotoneOn hsm hvm hv
  rcases lt_or_ge y (upperEdge s) with h | h
  · rw [primal_beta_lt hs0 hy h, primal_beta_lt hv0 hy (h.trans_le hR)]
  rw [primal_beta_ge hs0 hy h]
  rcases lt_or_ge y (upperEdge v) with h' | h'
  · rw [primal_beta_lt hv0 hy h']
    obtain ⟨z, hz, rfl⟩ := primal_edge_ivt hs hv hS h h'.le
    have hzm : z ∈ Set.Ioc 0 lateHorizon := ⟨hs0.trans_le hz.1, hz.2.trans hS⟩
    rw [hq.edge z hzm]
    exact primal_gauss_mono hs0 hz.1 (primal_edge_sq ⟨hzm.1.le, hzm.2⟩)
  · rw [primal_beta_ge hv0 hy h']
    refine primal_gauss_mono hs0 hv ((primal_edge_sq hvm).trans ?_)
    exact pow_le_pow_left₀ (primal_edge_pos hvm).le h' 2

/-- For `0 < s ≤ v ≤ 2 s` the increment of the tentative density is at most `p_v`. -/
theorem primal_beta_step {q : ℝ → ℝ} (hq : PrimalFrozen q) {s v : ℝ} (hs : 0 < s) (hv : s ≤ v)
    (hS : v ≤ lateHorizon) (h2 : v ≤ 2 * s) (y : ℝ) :
    primalBeta q v y - primalBeta q s y ≤ gaussDensity v y := by
  have hv0 := hs.trans_le hv
  have hp := (gaussDensity_pos hv0 y).le
  rcases le_or_gt y 0 with hy | hy
  · rw [primal_beta_nonpos s hy, primal_beta_nonpos v hy, sub_zero]; exact hp
  have hsm : s ∈ Set.Icc 0 lateHorizon := ⟨hs.le, hv.trans hS⟩
  have hvm : v ∈ Set.Icc 0 lateHorizon := ⟨hv0.le, hS⟩
  have hR := upperEdge_monotoneOn hsm hvm hv
  rcases lt_or_ge y (upperEdge s) with h | h
  · rw [primal_beta_lt hs hy h, primal_beta_lt hv0 hy (h.trans_le hR), sub_self]; exact hp
  rw [primal_beta_ge hs hy h]
  rcases lt_or_ge y (upperEdge v) with h' | h'
  · rw [primal_beta_lt hv0 hy h']
    obtain ⟨z, hz, rfl⟩ := primal_edge_ivt hs.le hv hS h h'.le
    have hzm : z ∈ Set.Ioc 0 lateHorizon := ⟨hs.trans_le hz.1, hz.2.trans hS⟩
    rw [hq.edge z hzm]
    linarith [primal_gauss_split hs hz.1 hz.2 h2 (upperEdge z)]
  · rw [primal_beta_ge hv0 hy h']
    linarith [gaussDensity_pos hs y]

/-! ### Tail integrals -/

theorem primal_tail_mass {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y in Set.Ioi x, gaussDensity t y = stdCdf (-(x / √t)) := by
  rw [← gaussianReal_Ioi ht x, ← integral_indicator_one measurableSet_Ioi,
    primal_gauss_integral ht, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext y
  by_cases h : y ∈ Set.Ioi x <;> simp [h]

theorem primal_int_affine {t : ℝ} (ht : 0 < t) (k : ℝ) :
    Integrable fun y => gaussDensity t y * (y - k) := by
  have := (primal_gauss_int_mul ht).sub ((primal_gauss_int ht).mul_const k)
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp [mul_sub]

/-- `∫_x^∞ (y - k) p_t(y) dy = √t φ(x / √t) - k Φ(-x / √t)`. -/
theorem primal_tail_call {t : ℝ} (ht : 0 < t) (x k : ℝ) :
    ∫ y in Set.Ioi x, gaussDensity t y * (y - k) =
      √t * stdPdf (x / √t) - k * stdCdf (-(x / √t)) := by
  have h1 : ∫ y in Set.Ioi x, gaussDensity t y * (y - x) =
      √t * stdPdf (x / √t) - x * stdCdf (-(x / √t)) := by
    rw [← call_gauss ht, call, primal_gauss_integral ht, ← integral_indicator measurableSet_Ioi]
    congr 1
    ext y
    by_cases h : x < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), max_eq_left (by linarith)]
    · rw [Set.indicator_of_notMem (by simpa using h), max_eq_right (by linarith), mul_zero]
  have h2 : ∀ y, gaussDensity t y * (y - k) =
      gaussDensity t y * (y - x) + gaussDensity t y * (x - k) := fun y => by ring
  simp_rw [h2]
  rw [integral_add (primal_int_affine ht x).integrableOn
    ((primal_gauss_int ht).mul_const _).integrableOn, h1, integral_mul_const,
    primal_tail_mass ht]
  ring

/-- `∫ g(y) (y - k)⁺ dy` is an integral over `(k, ∞)`. -/
theorem primal_call_Ioi (g : ℝ → ℝ) (k : ℝ) :
    ∫ y, g y * max (y - k) 0 = ∫ y in Set.Ioi k, g y * (y - k) := by
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  ext y
  by_cases h : k < y
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), max_eq_left (by linarith)]
  · rw [Set.indicator_of_notMem (by simpa using h), max_eq_right (by linarith), mul_zero]

/-- The integral of the tentative density against a continuous weight, split at the edge. -/
theorem primal_beta_split {q : ℝ → ℝ} (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 lateHorizon) {k : ℝ} (hk : 0 ≤ k) (hkR : k ≤ upperEdge t) {w : ℝ → ℝ}
    (hw : Continuous w) (hi : IntegrableOn (fun y => gaussDensity t y * w y)
      (Set.Ioi (upperEdge t))) :
    ∫ y in Set.Ioi k, primalBeta q t y * w y = (∫ y in k..upperEdge t, q y * w y) +
      ∫ y in Set.Ioi (upperEdge t), gaussDensity t y * w y := by
  have h1 : Set.EqOn (fun y => primalBeta q t y * w y) (fun y => q y * w y)
      (Set.Ioc k (upperEdge t)) := fun y hy => by
    have hy0 := hk.trans_lt hy.1
    dsimp only
    rcases hy.2.lt_or_eq with h | h
    · rw [primal_beta_lt ht.1 hy0 h]
    · rw [primal_beta_ge ht.1 hy0 h.ge, h, hq.edge t ht]
  have h2 : Set.EqOn (fun y => primalBeta q t y * w y) (fun y => gaussDensity t y * w y)
      (Set.Ioi (upperEdge t)) := fun y hy => by
    dsimp only
    rw [primal_beta_ge ht.1 ((primal_edge_pos ⟨ht.1.le, ht.2⟩).trans hy) (le_of_lt hy)]
  have i1 : IntegrableOn (fun y => q y * w y) (Set.Ioc k (upperEdge t)) :=
    ((hq.cont.mul hw).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [← Set.Ioc_union_Ioi_eq_Ioi hkR, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi ((integrableOn_congr_fun h1 measurableSet_Ioc).2 i1)
    ((integrableOn_congr_fun h2 measurableSet_Ioi).2 hi),
    setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_congr_fun measurableSet_Ioi h2,
    intervalIntegral.integral_of_le hkR]

/-- The closed form of the call function of `β_t` below the edge. -/
noncomputable def primalN (q : ℝ → ℝ) (k t : ℝ) : ℝ :=
  (∫ y in k..upperEdge t, q y * (y - k)) +
    (√t * stdPdf (upperEdge t / √t) - k * stdCdf (-(upperEdge t / √t)))

theorem primal_beta_call {q : ℝ → ℝ} (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 lateHorizon) {k : ℝ} (hk : 0 ≤ k) (hkR : k ≤ upperEdge t) :
    call (primalDens (primalBeta q t)) k = primalN q k t := by
  rw [primal_call (primal_good_beta hq t), primal_call_Ioi,
    primal_beta_split hq ht hk hkR (by fun_prop) (primal_int_affine ht.1 k).integrableOn,
    primal_tail_call ht.1, primalN]

theorem primal_beta_call_above {q : ℝ → ℝ} (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 lateHorizon) {k : ℝ} (hkR : upperEdge t ≤ k) :
    call (primalDens (primalBeta q t)) k = call (gaussianReal 0 t.toNNReal) k := by
  rw [primal_call (primal_good_beta hq t), call, primal_gauss_integral ht.1, primal_call_Ioi,
    primal_call_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have h1 : upperEdge t < y := hkR.trans_lt hy
  rw [primal_beta_ge ht.1 ((primal_edge_pos ⟨ht.1.le, ht.2⟩).trans h1) h1.le]

theorem primal_beta_mass {q : ℝ → ℝ} (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 lateHorizon) : (primalDens (primalBeta q t)).real Set.univ =
      (∫ y in (0 : ℝ)..upperEdge t, q y) + stdCdf (-(upperEdge t / √t)) := by
  have h := primal_beta_split hq ht le_rfl (primal_edge_pos ⟨ht.1.le, ht.2⟩).le
    (w := fun _ => 1) continuous_const (by simpa using (primal_gauss_int ht.1).integrableOn)
  simp only [mul_one] at h
  rw [primal_mass (primal_good_beta hq t), ← primal_tail_mass ht.1, ← h,
    ← integral_indicator measurableSet_Ioi]
  congr 1
  ext y
  by_cases hy : 0 < y
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hy)]
  · rw [Set.indicator_of_notMem (by simpa using hy), primal_beta_nonpos t (not_lt.1 hy)]

/-- On the early phase the tentative density has mass `lineMass t`. -/
theorem primal_beta_mass_early {q : ℝ → ℝ} (hq : PrimalFrozen q) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (primalDens (primalBeta q t)).real Set.univ = lineMass t := by
  have hS := lateHorizon_gt.le
  have hd := switchD_bounds.1
  have hc := switchC_bounds.1
  have hd0 : 0 < switchD := by linarith
  have hR : upperEdge t = switchC + switchD * t := upperEdge_early ht.2
  have hR0 : 0 ≤ switchC + switchD * t := by have := ht.1; nlinarith
  have hRb : switchC + switchD * t ≤ switchB := by
    rw [← switchC_add_switchD]; have := ht.2; nlinarith
  rw [primal_beta_mass hq ⟨ht.1, ht.2.trans hS⟩, hR]
  have e : ∫ y in (0 : ℝ)..(switchC + switchD * t), q y =
      ∫ y in (0 : ℝ)..(switchC + switchD * t), frozenDensity y := by
    refine intervalIntegral.integral_congr fun y hy => hq.early y ?_
    rw [Set.uIcc_of_le hR0] at hy
    exact hy.2.trans hRb
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_frozenMass x)
    (continuous_frozenDensity.intervalIntegrable _ _)]
  have e1 : (switchC + switchD * t - switchC) / switchD = t := by field_simp; ring
  have e2 : frozenMass ((0 - switchC) / switchD) = 0 := by
    rw [frozenMass, ite_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le)]
  rw [e1, e2, frozenMass, ite_eq_right (not_le.2 ht.1)]
  ring

end AmericanPutPremiumCalibratedNearExpiry
