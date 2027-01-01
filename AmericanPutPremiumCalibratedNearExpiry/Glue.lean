/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.GlueAux
public import AmericanPutPremiumCalibratedNearExpiry.Upper
public import AmericanPutPremiumCalibratedNearExpiry.Laws
public import AmericanPutPremiumCalibratedNearExpiry.Dual

/-!
# The upper bounds for the Gaussian problem and for the put

Both problems are read in loss coordinates on `[0, S]`, with `S = lateHorizon`, as marked models to
which `abstract_upper` applies, in the case of the put for small `T`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Rescaled time -/

/-- The time `T t / S` of `[0, T]` that corresponds to `t ∈ [0, S]`. -/
noncomputable def glueTime {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : Set.Icc (0 : ℝ) T :=
  Set.projIcc 0 T hT (T * (t / lateHorizon))

theorem glue_horizon_pos : 0 < lateHorizon := one_pos.trans lateHorizon_gt

theorem glueTime_coe {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 lateHorizon) :
    (glueTime hT t : ℝ) = T * (t / lateHorizon) := by
  have hS := glue_horizon_pos
  have h1 : t / lateHorizon ≤ 1 := (div_le_one hS).2 ht.2
  have h0 : 0 ≤ t / lateHorizon := div_nonneg ht.1 hS.le
  rw [glueTime, Set.projIcc_of_mem hT ⟨mul_nonneg hT h0, mul_le_of_le_one_right hT h1⟩]

theorem glueTime_horizon {T : ℝ} (hT : 0 ≤ T) :
    glueTime hT lateHorizon = ⟨T, Set.right_mem_Icc.2 hT⟩ := by
  apply Subtype.ext
  rw [glueTime_coe hT ⟨glue_horizon_pos.le, le_rfl⟩, div_self glue_horizon_pos.ne', mul_one]

theorem glueTime_mono {T : ℝ} (hT : 0 ≤ T) {s v : ℝ} (h : s ≤ v) :
    glueTime hT s ≤ glueTime hT v := by
  have hS := glue_horizon_pos
  refine Set.monotone_projIcc hT ?_
  gcongr

/-- An affine image of a calibrated martingale, with increasing marks known in time. -/
theorem glue_marked {T : ℝ} {ν : ℝ → Measure ℝ} (m : CalibratedMartingale T ν) (α β : ℝ)
    (H : ℝ → Set m.Ω)
    (hH : ∀ t ∈ Set.Icc 0 lateHorizon, MeasurableSet[m.𝓕 (glueTime m.horizon_nonneg t)] (H t))
    (hm : ∀ s v : ℝ, 0 ≤ s → s ≤ v → v ≤ lateHorizon → H s ⊆ H v) :
    MarkedModel m.P (fun t ω => α + β * m.X (glueTime m.horizon_nonneg t) ω) H where
  integrable t _ := (integrable_const α).add ((m.martingale.integrable _).const_mul β)
  measurableSet t ht := m.𝓕.le _ _ (hH t ht)
  mono := hm
  jensen s v h0 hsv hv f hc hf := by
    refine glue_jensen m (glueTime_mono _ hsv) (hH s ⟨h0, hsv.trans hv⟩)
      (f := fun x => f (α + β * x)) ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩ ?_
    · have h := hc.2 (Set.mem_univ (α + β * x)) (Set.mem_univ (α + β * y)) ha hb hab
      have e : α + β * (a • x + b • y) = a • (α + β * x) + b • (α + β * y) := by
        simp only [smul_eq_mul]
        linear_combination (-α) * hab
      simpa only [e] using h
    · obtain ⟨L, hL⟩ := hf
      refine ⟨L * ‖β‖₊, hL.comp (LipschitzWith.of_dist_le_mul fun x y => ?_)⟩
      rw [Real.dist_eq, Real.dist_eq, coe_nnnorm, Real.norm_eq_abs, ← abs_mul]
      exact le_of_eq (congrArg _ (by ring))

/-- `glue_layer` in the time of `[0, S]`. -/
theorem glue_layer_scaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ} (hT : 0 < T) {Z : Ω → ℝ} (hZ : Measurable Z) (h0 : ∀ ω, 0 ≤ Z ω) (H : Set Ω) :
    ∫ t in (0 : ℝ)..lateHorizon, P.real (H ∩ {ω | Z ω ≤ T * (t / lateHorizon)}) =
      lateHorizon / T * ∫ ω in H, max (T - Z ω) 0 ∂P := by
  have hS := glue_horizon_pos
  have hc : T / lateHorizon ≠ 0 := (div_pos hT hS).ne'
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := lateHorizon)
    (fun u => P.real (H ∩ {ω | Z ω ≤ u})) hc
  have e : ∀ t, T * (t / lateHorizon) = T / lateHorizon * t := fun t => by ring
  simp only [e]
  rw [h, mul_zero, div_mul_cancel₀ _ hS.ne', glue_layer hT.le hZ h0, inv_div, smul_eq_mul]

/-! ### The Gaussian problem -/

theorem glue_stop_eq.{u} (q : GaussianSignStrategy.{u} 1) (s : ℝ) :
    {ω | ∃ t : Set.Icc (0 : ℝ) 1, q.ρ ω = t ∧ (t : ℝ) ≤ s} =
      {ω | q.ρ ω ≠ ⊤} ∩ {ω | (((q.ρ ω).untopD ⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1) : ℝ) ≤ s} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  induction q.ρ ω using WithTop.recTopCoe with
  | top => simp
  | coe a => simp

theorem glue_stop_measurable.{u} (q : GaussianSignStrategy.{u} 1) (u : Set.Icc (0 : ℝ) 1) :
    MeasurableSet[q.𝓕 u] {ω | ∃ t : Set.Icc (0 : ℝ) 1, q.ρ ω = t ∧ (t : ℝ) ≤ u} := by
  convert q.isStoppingTime u using 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  induction q.ρ ω using WithTop.recTopCoe with
  | top => simp
  | coe a => simp

theorem glue_reward.{u} (q : GaussianSignStrategy.{u} 1) :
    ∫ t in (0 : ℝ)..lateHorizon, q.stopCDF (t / lateHorizon) = lateHorizon * q.reward := by
  set Z : q.Ω → Set.Icc (0 : ℝ) 1 := fun ω => (q.ρ ω).untopD ⟨0, by simp⟩ with hZ
  set G : Set q.Ω := {ω | q.ρ ω ≠ ⊤} with hG
  have hGm : MeasurableSet G := by
    have h := q.𝓕.le _ _ (glue_stop_measurable q ⟨1, by simp⟩)
    rw [glue_stop_eq] at h
    convert h using 1
    refine (Set.inter_eq_left.2 fun ω _ => ?_).symm
    exact (Z ω).2.2
  have hZm : Measurable Z := glue_measurable_Iic q.mΩ fun v => by
    have h := (q.𝓕.le _ _ (glue_stop_measurable q v)).union hGm.compl
    rw [glue_stop_eq] at h
    convert h using 1
    ext ω
    by_cases hω : q.ρ ω = ⊤
    · simp [hZ, hG, hω, ← Subtype.coe_le_coe, v.2.1]
    · simp [hZ, hG, hω, ← Subtype.coe_le_coe]
  have h1 := glue_layer_scaled (P := q.P) one_pos (measurable_subtype_coe.comp hZm)
    (fun ω => (Z ω).2.1) G
  have h2 : q.reward = ∫ ω in G, max (1 - (Z ω : ℝ)) 0 ∂q.P := by
    rw [← integral_indicator hGm]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hZ, hG, Set.indicator, Set.mem_ofPred_eq]
    induction q.ρ ω using WithTop.recTopCoe with
    | top => simp [timeLeft]
    | coe a => simp [timeLeft]
  simp only [one_mul, div_one, Function.comp_apply] at h1
  rw [h2, ← h1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [GaussianSignStrategy.stopCDF, glue_stop_eq]
  rfl

theorem gauss_upper.{u} : ∃ A : ℝ, 0 < A ∧ ∀ q : GaussianSignStrategy.{u} 1,
    q.reward ≤ exerciseValue ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |q.stopCDF s - exerciseLaw s| ≤ A * √(exerciseValue - q.reward) := by
  have hS := glue_horizon_pos
  obtain ⟨C₀, hC, hlaw⟩ := lawsClose_gauss.{u}
  obtain ⟨A, hA, hup⟩ := abstract_upper.{u} C₀ hC
  refine ⟨A * √lateHorizon, by positivity, fun q => ?_⟩
  have h01 := q.horizon_nonneg
  set Y : ℝ → q.Ω → ℝ := fun t ω => 0 + (-√lateHorizon) * q.X (glueTime h01 t) ω with hY
  set H : ℝ → Set q.Ω :=
    fun t => {ω | ∃ u : Set.Icc (0 : ℝ) 1, q.ρ ω = u ∧ (u : ℝ) ≤ t / lateHorizon} with hH
  have hmark : MarkedModel q.P Y H := by
    refine glue_marked q.toCalibratedMartingale 0 (-√lateHorizon) H (fun t ht => ?_)
      fun s v _ hsv _ ω => ?_
    · have := glue_stop_measurable q (glueTime h01 t)
      rwa [glueTime_coe h01 ht, one_mul] at this
    · rintro ⟨u, h1, h2⟩
      exact ⟨u, h1, h2.trans (by gcongr)⟩
  have hclose : LawsClose C₀ 0 q.P Y := by
    refine hlaw q.Ω q.P Y fun t ht => ?_
    have h1 := q.marginal (glueTime h01 t)
    have h2 : HasLaw (fun x : ℝ => -√lateHorizon * x) (gaussianReal 0 t.toNNReal)
        (gaussianReal 0 (glueTime h01 t : ℝ).toNNReal) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      apply NNReal.eq
      have : 0 ≤ t / lateHorizon := div_nonneg ht.1 hS.le
      rw [glueTime_coe h01 ht, one_mul, NNReal.coe_mul, Real.coe_toNNReal _ this,
        Real.coe_toNNReal _ ht.1, NNReal.coe_mk, neg_sq, Real.sq_sqrt hS.le,
        mul_div_cancel₀ _ hS.ne']
    simpa only [hY, zero_add] using h2.fun_comp h1
  have hpen : ∫ ω in H lateHorizon, max (-Y lateHorizon ω) 0 ∂q.P = 0 := by
    have hm := hmark.measurableSet lateHorizon ⟨hS.le, le_rfl⟩
    refine (setIntegral_congr_ae (g := fun _ => (0 : ℝ)) hm ?_).trans (by simp)
    filter_upwards [q.sign] with ω hω hmem
    obtain ⟨u, h1, _⟩ := hmem
    have h2 := hω ⟨1, by simp⟩ (by rw [h1]; exact_mod_cast u.2.2)
    simp only [hY, glueTime_horizon, zero_add]
    refine max_eq_right ?_
    have := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg lateHorizon) h2
    linarith
  have hmain := fun κ hκ => hup 0 (by simp) κ hκ q.Ω q.P Y H hmark hclose
  simp only [hpen, mul_zero, sub_zero, zero_add, integral_massLaw] at hmain
  have hrew : ∫ t in (0 : ℝ)..lateHorizon, q.P.real (H t) = lateHorizon * q.reward :=
    glue_reward q
  rw [hrew] at hmain
  have hlim : Tendsto (fun κ : ℝ => A * (1 / κ)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul A
  constructor
  · have h := ge_of_tendsto (hlim.const_add (lateHorizon * exerciseValue))
      ((eventually_ge_atTop 1).mono fun κ hκ => (hmain κ hκ).1)
    rw [add_zero] at h
    exact le_of_mul_le_mul_left h hS
  · intro s hs
    have ht : lateHorizon * s ∈ Set.Icc 0 lateHorizon :=
      ⟨mul_nonneg hS.le hs.1, mul_le_of_le_one_right hS.le hs.2⟩
    have hl2 : Tendsto (fun κ : ℝ => A * √(lateHorizon * exerciseValue - lateHorizon * q.reward +
        A * (1 / κ))) atTop
        (𝓝 (A * √(lateHorizon * exerciseValue - lateHorizon * q.reward + 0))) :=
      ((hlim.const_add _).sqrt).const_mul A
    have h := ge_of_tendsto hl2
      ((eventually_ge_atTop 1).mono fun κ hκ => (hmain κ hκ).2 _ ht)
    rw [add_zero, ← mul_sub, Real.sqrt_mul hS.le, ← mul_assoc] at h
    rw [exerciseLaw_eq_massLaw]
    have e : q.P.real (H (lateHorizon * s)) = q.stopCDF s := by
      simp only [hH, mul_div_cancel_left₀ _ hS.ne']
      rfl
    rwa [e] at h

/-! ### The put -/

theorem glue_put_bound.{u} {σ r K T : ℝ} (hr : 0 < r) (hK : 0 < K)
    (q : StoppedPutModel.{u} σ K T) : ∀ᵐ ω ∂q.P, ∀ u : Set.Icc (0 : ℝ) T,
      max (K * Real.exp (-r * (u : ℝ)) - q.X u ω) 0 ≤ K := by
  filter_upwards [q.nonneg] with ω h u
  have h1 : Real.exp (-r * (u : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hr.le) u.2.1)
  have h2 := h u
  exact max_le (by nlinarith) hK.le

theorem put_gain_le.{u} {σ r K T : ℝ} (hr : 0 < r) (hK : 0 < K)
    (q : StoppedPutModel.{u} σ K T) : q.gain r ≤ K := by
  have h1 : ∫ ω, max (K * Real.exp (-r * (q.τ ω : ℝ)) - q.X (q.τ ω) ω) 0 ∂q.P ≤
      ∫ _, K ∂q.P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => le_max_right _ _) (integrable_const K) ?_
    filter_upwards [glue_put_bound hr hK q] with ω h
    exact h _
  have h2 : 0 ≤ ∫ ω, max (K * Real.exp (-r * T) -
      q.X ⟨T, Set.right_mem_Icc.2 q.horizon_nonneg⟩ ω) 0 ∂q.P :=
    integral_nonneg fun ω => le_max_right _ _
  simp only [integral_const, probReal_univ, one_smul] at h1
  unfold StoppedPutModel.gain
  linarith

theorem glue_measurableSet_lt {Ω : Type*} (mm : MeasurableSpace Ω) {f g : Ω → ℝ}
    (hf : Measurable[mm] f) (hg : Measurable[mm] g) : MeasurableSet[mm] {ω | f ω < g ω} :=
  measurableSet_lt hf hg

/-- The exercises counted up to time `u` are known at time `u`. -/
theorem glue_early_measurable.{u} {σ K T : ℝ} (q : StoppedPutModel.{u} σ K T) (r : ℝ)
    (u : Set.Icc (0 : ℝ) T) : MeasurableSet[q.𝓕 u] (q.earlyExercise r ∩ {ω | q.τ ω ≤ u}) := by
  have h1 : Measurable[q.𝓕 u] fun ω => ((min (q.τ ω) u : Set.Icc (0 : ℝ) T) : ℝ) :=
    measurable_subtype_coe.comp
      (glue_min_measurable q.toCalibratedMartingale q.isStoppingTime u)
  have h2 := glue_stopped_measurable q.toCalibratedMartingale q.isStoppingTime u
  have h3 : Measurable[q.𝓕 u] fun ω =>
      K * Real.exp (-r * ((min (q.τ ω) u : Set.Icc (0 : ℝ) T) : ℝ)) :=
    (by fun_prop : Measurable fun x : ℝ => K * Real.exp (-r * x)).comp h1
  have h4 := ((h1 (measurableSet_Iio (a := T))).inter (glue_measurableSet_lt (q.𝓕 u) h2 h3)).inter
    (glue_le_measurable q.toCalibratedMartingale q.isStoppingTime u)
  convert h4 using 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, StoppedPutModel.earlyExercise,
    Set.mem_preimage, Set.mem_Iio]
  refine and_congr_left fun h => ?_
  rw [min_eq_left h]

theorem glue_early_measurable'.{u} {σ K T : ℝ} (q : StoppedPutModel.{u} σ K T) (r : ℝ) :
    MeasurableSet (q.earlyExercise r) := by
  have h := q.𝓕.le _ _ (glue_early_measurable q r ⟨T, Set.right_mem_Icc.2 q.horizon_nonneg⟩)
  have e : q.earlyExercise r ∩ {ω | q.τ ω ≤ ⟨T, Set.right_mem_Icc.2 q.horizon_nonneg⟩} =
      q.earlyExercise r := Set.inter_eq_left.2 fun ω _ => (q.τ ω).2.2
  rwa [e] at h

theorem glue_tau_measurable.{u} {σ K T : ℝ} (q : StoppedPutModel.{u} σ K T) :
    Measurable q.τ :=
  glue_measurable_Iic q.mΩ fun v =>
    q.𝓕.le _ _ (glue_le_measurable q.toCalibratedMartingale q.isStoppingTime v)

theorem glue_stopped_measurable'.{u} {σ K T : ℝ} (q : StoppedPutModel.{u} σ K T) :
    Measurable fun ω => q.X (q.τ ω) ω := by
  have h := (glue_stopped_measurable q.toCalibratedMartingale q.isStoppingTime
    ⟨T, Set.right_mem_Icc.2 q.horizon_nonneg⟩).mono (q.𝓕.le _) le_rfl
  have e : ∀ ω, min (q.τ ω) ⟨T, Set.right_mem_Icc.2 q.horizon_nonneg⟩ = q.τ ω := fun ω =>
    min_eq_left (q.τ ω).2.2
  simpa only [e] using h

/-- The gain is at most the interest earned on the counted exercises, less the call part of the
terminal price on them. -/
theorem glue_gain_le.{u} {σ r K T : ℝ} (hr : 0 < r) (hK : 0 < K)
    (q : StoppedPutModel.{u} σ K T) :
    q.gain r ≤ r * K * ∫ ω in q.earlyExercise r, max (T - (q.τ ω : ℝ)) 0 ∂q.P -
      ∫ ω in q.earlyExercise r,
        max (q.X ⟨T, Set.right_mem_Icc.2 q.horizon_nonneg⟩ ω - K) 0 ∂q.P := by
  set e : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.2 q.horizon_nonneg⟩ with he
  set G := q.earlyExercise r with hG
  have hGm : MeasurableSet G := glue_early_measurable' q r
  have hτm : Measurable fun ω => (q.τ ω : ℝ) := measurable_subtype_coe.comp (glue_tau_measurable q)
  have hXτ := glue_stopped_measurable' q
  have hXi : Integrable (q.X e) q.P := q.martingale.integrable e
  have hXe : AEMeasurable (q.X e) q.P := hXi.aemeasurable
  have hb := glue_put_bound hr hK q
  set a : q.Ω → ℝ := fun ω => K * Real.exp (-r * (q.τ ω : ℝ)) with ha
  have ham : Measurable a := by fun_prop
  set p1 : q.Ω → ℝ := fun ω => max (K * Real.exp (-r * T) - q.X e ω) 0 with hp1
  have i0 : Integrable (fun ω => max (a ω - q.X (q.τ ω) ω) 0) q.P := by
    refine Integrable.of_bound ((ham.sub hXτ).max measurable_const).aestronglyMeasurable K ?_
    filter_upwards [hb] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact h _
  have i1 : Integrable p1 q.P := by
    refine Integrable.of_bound
      ((hXe.const_sub _).max aemeasurable_const).aestronglyMeasurable K ?_
    filter_upwards [hb] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact h e
  have hale : ∀ ω, 0 ≤ a ω ∧ a ω ≤ K := fun ω => by
    have h1 : Real.exp (-r * (q.τ ω : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hr.le) (q.τ ω).2.1)
    exact ⟨by positivity, mul_le_of_le_one_right hK.le h1⟩
  have i2 : IntegrableOn a G q.P :=
    (Integrable.of_bound ham.aestronglyMeasurable K (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hale ω).1]; exact (hale ω).2)).integrableOn
  have hGK : ∀ ω ∈ G, q.X (q.τ ω) ω ≤ K := fun ω hω => hω.2.le.trans (hale ω).2
  have i3 : IntegrableOn (fun ω => q.X (q.τ ω) ω) G q.P := by
    refine Integrable.of_bound hXτ.aestronglyMeasurable K ?_
    filter_upwards [ae_restrict_of_ae q.nonneg, ae_restrict_mem hGm] with ω h h2
    rw [Real.norm_eq_abs, abs_of_nonneg (h _)]
    exact hGK ω h2
  have i4 : IntegrableOn (fun ω => max (T - (q.τ ω : ℝ)) 0) G q.P := by
    refine (Integrable.of_bound ((hτm.const_sub T).max measurable_const).aestronglyMeasurable T
      (ae_of_all _ fun ω => ?_)).integrableOn
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(q.τ ω).2.1]) q.horizon_nonneg
  have i5 : IntegrableOn (fun ω => max (q.X e ω - K) 0) G q.P :=
    ((hXi.sub (integrable_const K)).pos_part).integrableOn
  have hs : ∫ ω in G, q.X e ω ∂q.P ≤ ∫ ω in G, q.X (q.τ ω) ω ∂q.P :=
    glue_sampling q.toCalibratedMartingale q.isStoppingTime (glue_early_measurable q r)
      q.nonneg hGK
  have s1 : q.gain r ≤ ∫ ω in G, (a ω - q.X (q.τ ω) ω - p1 ω) ∂q.P := by
    change (∫ ω, max (a ω - q.X (q.τ ω) ω) 0 ∂q.P) - ∫ ω, p1 ω ∂q.P ≤ _
    rw [← integral_sub i0 i1, ← integral_indicator hGm]
    refine integral_mono (i0.sub i1) (((i2.sub i3).sub i1.integrableOn).integrable_indicator hGm)
      fun ω => ?_
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω, max_eq_left (sub_nonneg.2 hω.2.le)]
    · rw [Set.indicator_of_notMem hω]
      by_cases ht : (q.τ ω : ℝ) < T
      · have : a ω ≤ q.X (q.τ ω) ω := not_lt.1 fun h => hω ⟨ht, h⟩
        rw [max_eq_right (sub_nonpos.2 this)]
        exact sub_nonpos.2 (le_max_right _ _)
      · have : q.τ ω = e := Subtype.ext (le_antisymm (q.τ ω).2.2 (not_lt.1 ht))
        simp only [ha, hp1, this]
        exact (sub_self _).le
  have s2 : ∫ ω in G, (a ω - q.X e ω - p1 ω) ∂q.P ≤
      ∫ ω in G, (r * K * max (T - (q.τ ω : ℝ)) 0 - max (q.X e ω - K) 0) ∂q.P := by
    refine integral_mono ((i2.sub hXi.integrableOn).sub i1.integrableOn)
      ((i4.const_mul _).sub i5) fun ω => ?_
    have ht : 0 ≤ T - (q.τ ω : ℝ) := sub_nonneg.2 (q.τ ω).2.2
    simp only [ha, hp1, max_eq_left ht]
    have h1 : Real.exp (-r * (q.τ ω : ℝ)) - Real.exp (-r * T) ≤ r * (T - (q.τ ω : ℝ)) := by
      have e1 : Real.exp (-r * T) =
          Real.exp (-r * (q.τ ω : ℝ)) * Real.exp (-r * (T - (q.τ ω : ℝ))) := by
        rw [← Real.exp_add]; ring_nf
      have h2 := Real.add_one_le_exp (-r * (T - (q.τ ω : ℝ)))
      have h3 : Real.exp (-r * (q.τ ω : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hr.le) (q.τ ω).2.1)
      have h4 := Real.exp_pos (-r * (q.τ ω : ℝ))
      have h5 : 0 ≤ r * (T - (q.τ ω : ℝ)) := mul_nonneg hr.le ht
      rw [e1]
      nlinarith
    have h6 : K * Real.exp (-r * T) ≤ K := mul_le_of_le_one_right hK.le
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hr.le)
        q.horizon_nonneg))
    have h7 := mul_le_mul_of_nonneg_left h1 hK.le
    rcases le_total (K * Real.exp (-r * T)) (q.X e ω) with h | h <;>
      rcases le_total (q.X e ω) K with h' | h' <;>
      simp only [max_eq_left, max_eq_right, sub_nonneg, sub_nonpos, h, h'] <;> nlinarith
  have t1 : ∫ ω in G, (a ω - q.X (q.τ ω) ω - p1 ω) ∂q.P =
      ∫ ω in G, a ω ∂q.P - ∫ ω in G, q.X (q.τ ω) ω ∂q.P - ∫ ω in G, p1 ω ∂q.P := by
    have j : IntegrableOn (fun ω => a ω - q.X (q.τ ω) ω) G q.P := i2.sub i3
    rw [integral_sub j i1.integrableOn, integral_sub i2 i3]
  have t2 : ∫ ω in G, (a ω - q.X e ω - p1 ω) ∂q.P =
      ∫ ω in G, a ω ∂q.P - ∫ ω in G, q.X e ω ∂q.P - ∫ ω in G, p1 ω ∂q.P := by
    have j : IntegrableOn (fun ω => a ω - q.X e ω) G q.P := i2.sub hXi.integrableOn
    rw [integral_sub j i1.integrableOn, integral_sub i2 hXi.integrableOn]
  rw [integral_sub (i4.const_mul _) i5, integral_const_mul] at s2
  linarith

/-- The rescaled loss `(1 - X / K) / ε` has law `lossLaw ε t` when `ε = σ √(T / S)`. -/
theorem glue_loss_law {σ K T : ℝ} (hK : 0 < K) (hT : 0 < T) {t : ℝ} :
    HasLaw (fun x : ℝ => 1 / (σ * √(T / lateHorizon)) +
        -(1 / (K * (σ * √(T / lateHorizon)))) * x)
      (lossLaw (σ * √(T / lateHorizon)) t) (blackScholesLaw σ K (T * (t / lateHorizon))) := by
  have hS := glue_horizon_pos
  have hc : 0 ≤ T / lateHorizon := (div_pos hT hS).le
  refine ⟨by fun_prop, ?_⟩
  rw [blackScholesLaw, lossLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext z
  have e1 : T * (t / lateHorizon) = T / lateHorizon * t := by ring
  have e2 : (σ * √(T / lateHorizon)) ^ 2 = σ ^ 2 * (T / lateHorizon) := by
    rw [mul_pow, Real.sq_sqrt hc]
  have e3 : σ * √(T / lateHorizon * t) * z - σ ^ 2 * (T / lateHorizon * t) / 2 =
      σ * √(T / lateHorizon) * √t * z - (σ * √(T / lateHorizon)) ^ 2 * t / 2 := by
    rw [e2, Real.sqrt_mul hc]; ring
  simp only [Function.comp_apply, e1, e3]
  generalize Real.exp _ = E
  generalize σ * √(T / lateHorizon) = ε
  rcases eq_or_ne ε 0 with h | h
  · simp [h]
  · field_simp
    ring

theorem put_upper.{u} (σ r K : ℝ) (hσ : 0 < σ) (hr : 0 < r) (hK : 0 < K) :
    ∃ A T₀ : ℝ, 0 < A ∧ 0 < T₀ ∧ ∀ T ∈ Set.Ioo (0 : ℝ) T₀, ∀ q : StoppedPutModel.{u} σ K T,
      q.gain r / (r * K * T) ≤ exerciseValue + A * √T ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, |q.exerciseCDF r s - exerciseLaw s| ≤
          A * √(exerciseValue - q.gain r / (r * K * T) + A * √T) := by
  have hS := glue_horizon_pos
  have hS1 := lateHorizon_gt
  obtain ⟨C₀, ε₀, hC, hε₀, hlaw⟩ := lawsClose_loss.{u}
  obtain ⟨A, hA, hup⟩ := abstract_upper.{u} C₀ hC
  set B : ℝ := σ + r / σ with hB
  have hBpos : 0 < B := by positivity
  set w : ℝ := min (min (ε₀ / σ) (1 / σ)) (σ / r) with hw
  have hwpos : 0 < w := by positivity
  refine ⟨A * √lateHorizon + A * B, w ^ 2, by positivity, by positivity, fun T hT q => ?_⟩
  have hT0 : 0 < T := hT.1
  have hx : 0 < √T := Real.sqrt_pos.2 hT0
  have hxw : √T < w := (Real.sqrt_lt' hwpos).2 hT.2
  have hx1 : σ * √T < ε₀ := by
    have := hxw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    rwa [lt_div_iff₀ hσ, mul_comm] at this
  have hx2 : σ * √T < 1 := by
    have := hxw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rwa [lt_div_iff₀ hσ, mul_comm] at this
  have hx3 : r * √T < σ := by
    have := hxw.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hr, mul_comm] at this
  have hsq : √T * √T = T := Real.mul_self_sqrt hT0.le
  set ε : ℝ := σ * √(T / lateHorizon) with hε
  have hεpos : 0 < ε := by positivity
  have hεle : ε ≤ σ * √T := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hσ.le
    exact div_le_self hT0.le hS1.le
  -- the penalty weight
  set κ : ℝ := lateHorizon * ε / (r * T) with hκ
  have hSε : σ * √T ≤ lateHorizon * ε := by
    have h1 : √lateHorizon * √(T / lateHorizon) = √T := by
      rw [← Real.sqrt_mul hS.le, mul_div_cancel₀ _ hS.ne']
    have h2 : √lateHorizon ≤ lateHorizon := Real.sqrt_le_iff.2 ⟨hS.le, by nlinarith⟩
    have h3 : √lateHorizon * √(T / lateHorizon) ≤ lateHorizon * √(T / lateHorizon) :=
      mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    rw [h1] at h3
    calc σ * √T ≤ σ * (lateHorizon * √(T / lateHorizon)) := mul_le_mul_of_nonneg_left h3 hσ.le
      _ = lateHorizon * ε := by rw [hε]; ring
  have hκ1 : 1 ≤ κ := by
    rw [hκ, one_le_div (by positivity)]
    refine le_trans ?_ hSε
    nlinarith
  have hκ2 : 1 / κ ≤ r / σ * √T := by
    rw [hκ, one_div_div, div_le_iff₀ (by positivity)]
    calc r * T = r / σ * √T * (σ * √T) := by field_simp; rw [sq, hsq]
      _ ≤ r / σ * √T * (lateHorizon * ε) := by gcongr
  have hsum : A * (ε + 1 / κ) ≤ A * B * √T := by
    have : ε + 1 / κ ≤ B * √T := by rw [hB, add_mul]; exact add_le_add hεle hκ2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this hA.le
  have hT' := q.horizon_nonneg
  set Y : ℝ → q.Ω → ℝ := fun t ω => 1 / ε + -(1 / (K * ε)) * q.X (glueTime hT' t) ω with hY
  set H : ℝ → Set q.Ω := fun t =>
    q.earlyExercise r ∩ {ω | (q.τ ω : ℝ) ≤ T * (t / lateHorizon)} with hH
  have hmark : MarkedModel q.P Y H := by
    refine glue_marked q.toCalibratedMartingale (1 / ε) (-(1 / (K * ε))) H (fun t ht => ?_)
      fun s v _ hsv _ ω hω => ⟨hω.1, le_trans (show (q.τ ω : ℝ) ≤ _ from hω.2) ?_⟩
    · have := glue_early_measurable q r (glueTime hT' t)
      simp only [← Subtype.coe_le_coe, glueTime_coe hT' ht] at this
      exact this
    · gcongr
  have hclose : LawsClose C₀ ε q.P Y := by
    refine hlaw ε ⟨hεpos, hεle.trans_lt hx1⟩ q.Ω q.P Y fun t ht => ?_
    have h1 := q.marginal (glueTime hT' t)
    simp only [glueTime_coe hT' ht] at h1
    exact (glue_loss_law hK hT0).fun_comp h1
  have hcdf : ∀ s, q.P.real (H (lateHorizon * s)) = q.exerciseCDF r s := fun s => by
    simp only [hH, mul_div_cancel_left₀ _ hS.ne', StoppedPutModel.exerciseCDF]
    congr 1
    ext ω
    exact and_comm
  have hHS : H lateHorizon = q.earlyExercise r := by
    refine Set.inter_eq_left.2 fun ω _ => ?_
    simp only [Set.mem_ofPred_eq, div_self hS.ne', mul_one]
    exact (q.τ ω).2.2
  have hpen : κ * ∫ ω in H lateHorizon, max (-Y lateHorizon ω) 0 ∂q.P =
      lateHorizon / (r * K * T) * ∫ ω in q.earlyExercise r,
        max (q.X ⟨T, Set.right_mem_Icc.2 q.horizon_nonneg⟩ ω - K) 0 ∂q.P := by
    have e : ∀ ω, max (-Y lateHorizon ω) 0 = 1 / (K * ε) *
        max (q.X ⟨T, Set.right_mem_Icc.2 q.horizon_nonneg⟩ ω - K) 0 := fun ω => by
      rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
      simp only [hY, glueTime_horizon]
      congr 1
      field_simp
      ring
    simp only [e]
    rw [integral_const_mul, hHS, ← mul_assoc]
    congr 1
    rw [hκ]
    field_simp
  have hlay : ∫ t in (0 : ℝ)..lateHorizon, q.P.real (H t) =
      lateHorizon / T * ∫ ω in q.earlyExercise r, max (T - (q.τ ω : ℝ)) 0 ∂q.P :=
    glue_layer_scaled hT0 (measurable_subtype_coe.comp (glue_tau_measurable q))
      (fun ω => (q.τ ω).2.1) _
  have hmain := hup ε ⟨hεpos.le, (hεle.trans_lt hx2).le⟩ κ hκ1 q.Ω q.P Y H hmark hclose
  simp only [integral_massLaw, hpen, hlay] at hmain
  set g : ℝ := q.gain r / (r * K * T) with hg
  set J : ℝ := lateHorizon / T * (∫ ω in q.earlyExercise r, max (T - (q.τ ω : ℝ)) 0 ∂q.P) -
    lateHorizon / (r * K * T) * ∫ ω in q.earlyExercise r,
        max (q.X ⟨T, Set.right_mem_Icc.2 q.horizon_nonneg⟩ ω - K) 0 ∂q.P with hJ
  have hgJ : lateHorizon * g ≤ J := by
    have h := mul_le_mul_of_nonneg_left (glue_gain_le hr hK q)
      (show 0 ≤ lateHorizon / (r * K * T) by positivity)
    calc lateHorizon * g = lateHorizon / (r * K * T) * q.gain r := by rw [hg]; ring
      _ ≤ _ := h
      _ = J := by rw [hJ]; field_simp
  have hABx : 0 ≤ A * B * √T := by positivity
  have hAS : 0 ≤ A * √lateHorizon * √T := by positivity
  have hSAB : A * B * √T ≤ lateHorizon * (A * B * √T) := le_mul_of_one_le_left hABx hS1.le
  constructor
  · have h : lateHorizon * g ≤ lateHorizon * (exerciseValue + A * B * √T) := by
      rw [mul_add]
      linarith [hmain.1]
    have := le_of_mul_le_mul_left h hS
    rw [add_mul]
    linarith
  · intro s hs
    have ht : lateHorizon * s ∈ Set.Icc 0 lateHorizon :=
      ⟨mul_nonneg hS.le hs.1, mul_le_of_le_one_right hS.le hs.2⟩
    have h := hmain.2 _ ht
    rw [hcdf, ← exerciseLaw_eq_massLaw] at h
    refine h.trans ?_
    have h1 : lateHorizon * exerciseValue - J + A * (ε + 1 / κ) ≤
        lateHorizon * (exerciseValue - g + (A * √lateHorizon + A * B) * √T) := by
      have := mul_nonneg hS.le hAS
      nlinarith
    calc _ ≤ A * √(lateHorizon *
          (exerciseValue - g + (A * √lateHorizon + A * B) * √T)) := by gcongr
      _ = A * √lateHorizon * √(exerciseValue - g + (A * √lateHorizon + A * B) * √T) := by
        rw [Real.sqrt_mul hS.le, mul_assoc]
      _ ≤ _ := by
        gcongr
        linarith [mul_pos hA hBpos]

/-- The counted exercises have probability `F_T(1)`. -/
theorem exerciseCDF_one.{u} {σ K T : ℝ} (q : StoppedPutModel.{u} σ K T) (r : ℝ) :
    q.exerciseCDF r 1 = q.P.real (q.earlyExercise r) := by
  unfold StoppedPutModel.exerciseCDF
  congr 1
  ext ω
  simp only [mul_one, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨(q.τ ω).2.2, h⟩⟩

end AmericanPutPremiumCalibratedNearExpiry
