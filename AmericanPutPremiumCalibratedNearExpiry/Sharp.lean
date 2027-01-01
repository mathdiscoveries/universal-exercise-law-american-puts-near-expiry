/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.PutLower
public import AmericanPutPremiumCalibratedNearExpiry.Glue

/-!
# The square root in the stability bound cannot be improved

Take a pair on `[0, 1]` with reward `exerciseValue` whose stop has distribution function
`exerciseLaw`, and for small `h > 0` move every stop in `[1/2, 1/2 + h)` to `1/2 + h`. The reward
falls by at most a constant times `h ^ 2`, while the distribution function at `1/2 + h / 2` falls by
at least a constant times `h`. So no power above `1/2` of the lost reward bounds the change.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- Delaying every stop in `[s₀, s₁)` to `s₁` gives another admissible pair. Its distribution
function is `P(ρ < s₀)` on `[s₀, s₁)` and is unchanged elsewhere on `[0, 1]`. -/
theorem sharp_delay.{u} (q : GaussianSignStrategy.{u} 1) (s₀ s₁ : Set.Icc (0 : ℝ) 1) :
    ∃ q' : GaussianSignStrategy.{u} 1, ∀ s : Set.Icc (0 : ℝ) 1,
      q'.stopCDF s = if s₀ ≤ s ∧ s < s₁ then q.P.real {ω | q.ρ ω < s₀} else q.stopCDF s := by
  classical
  let ρ' : q.Ω → WithTop (Set.Icc (0 : ℝ) 1) := fun ω =>
    if (s₀ : WithTop (Set.Icc (0 : ℝ) 1)) ≤ q.ρ ω ∧ q.ρ ω < s₁ then s₁ else q.ρ ω
  have hset : ∀ t : Set.Icc (0 : ℝ) 1, {ω | ρ' ω ≤ t} =
      if s₀ ≤ t ∧ t < s₁ then {ω | q.ρ ω < s₀} else {ω | q.ρ ω ≤ t} := by
    intro t
    split_ifs with ht
    · have h0 : (s₀ : WithTop (Set.Icc (0 : ℝ) 1)) ≤ t := WithTop.coe_le_coe.2 ht.1
      have h1 : (t : WithTop (Set.Icc (0 : ℝ) 1)) < s₁ := WithTop.coe_lt_coe.2 ht.2
      ext ω
      simp only [Set.mem_ofPred_eq, ρ']
      split_ifs with h
      · exact ⟨fun h' => absurd h' (not_le.2 h1), fun h' => absurd h.1 (not_le.2 h')⟩
      · constructor
        · intro h'
          by_contra h''
          exact h ⟨not_lt.1 h'', h'.trans_lt h1⟩
        · exact fun h' => h'.le.trans h0
    · ext ω
      simp only [Set.mem_ofPred_eq, ρ']
      split_ifs with h
      · constructor
        · exact fun h' => h.2.le.trans h'
        · intro h'
          have h2 : s₀ ≤ t := WithTop.coe_le_coe.1 (h.1.trans h')
          exact WithTop.coe_le_coe.2 (not_lt.1 fun h3 => ht ⟨h2, h3⟩)
      · exact Iff.rfl
  have hstop : IsStoppingTime q.𝓕 ρ' := fun t => by
    rw [hset t]
    split_ifs with ht
    · exact q.isStoppingTime.measurableSet_lt_le ht.1
    · exact q.isStoppingTime t
  have hle : ∀ ω, q.ρ ω ≤ ρ' ω := fun ω => by
    simp only [ρ']
    split_ifs with h
    · exact h.2.le
    · exact le_rfl
  have hsign : ∀ᵐ ω ∂q.P, ∀ t : Set.Icc (0 : ℝ) 1, ρ' ω ≤ t → q.X t ω ≤ 0 := by
    filter_upwards [q.sign] with ω hω t ht
    exact hω t ((hle ω).trans ht)
  refine ⟨{ q with ρ := ρ', isStoppingTime := hstop, sign := hsign }, fun s => ?_⟩
  have h1 : ∀ r : q.Ω → WithTop (Set.Icc (0 : ℝ) 1),
      {ω | ∃ t : Set.Icc (0 : ℝ) 1, r ω = t ∧ (t : ℝ) ≤ s} = {ω | r ω ≤ s} := fun r =>
    Set.ext fun ω => putStop_set (r ω) s
  have h2 : q.stopCDF s = q.P.real {ω | q.ρ ω ≤ s} := congrArg q.P.real (h1 q.ρ)
  change q.P.real {ω | ∃ t : Set.Icc (0 : ℝ) 1, ρ' ω = t ∧ (t : ℝ) ≤ s} = _
  rw [h1 ρ', hset s, h2]
  split_ifs <;> rfl

/-- The reward is the integral of the distribution function of the stop, which is integrable. -/
theorem sharp_reward.{u} (q : GaussianSignStrategy.{u} 1) :
    IntervalIntegrable q.stopCDF volume 0 1 ∧ q.reward = ∫ s in (0 : ℝ)..1, q.stopCDF s := by
  refine ⟨MonotoneOn.intervalIntegrable fun x _ y _ hxy => ?_,
    (putTimeLeft_integral q.P zero_le_one fun t => q.𝓕.le _ _ (q.isStoppingTime t)).2⟩
  exact measureReal_mono fun ω ⟨t, h, h'⟩ => ⟨t, h, h'.trans hxy⟩

/-- The exercise law grows at most linearly on `[0, 1]`. -/
theorem sharp_lipschitz : ∃ K : ℝ, 0 < K ∧ ∀ s v : ℝ, 0 ≤ s → s ≤ v → v ≤ 1 →
    exerciseLaw v - exerciseLaw s ≤ K * (v - s) := by
  obtain ⟨Km, hK⟩ := massLaw_lipschitz
  have hS : 0 < lateHorizon := one_pos.trans lateHorizon_gt
  refine ⟨Km * lateHorizon + 1, by positivity, fun s v hs hsv hv => ?_⟩
  have h := hK.dist_le_mul (lateHorizon * v) ⟨by nlinarith, by nlinarith⟩ (lateHorizon * s)
    ⟨by positivity, by nlinarith⟩
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_of_nonneg (mul_nonneg hS.le (sub_nonneg.2 hsv))]
    at h
  rw [exerciseLaw_eq_massLaw, exerciseLaw_eq_massLaw]
  nlinarith [le_abs_self (massLaw (lateHorizon * v) - massLaw (lateHorizon * s)), sub_nonneg.2 hsv]

/-- Just after `1/2` the exercise law grows at least linearly. -/
theorem sharp_growth : ∃ m : ℝ, 0 < m ∧ ∀ᶠ x in 𝓝[>] (0 : ℝ),
    m * x ≤ exerciseLaw (1 / 2 + x) - exerciseLaw (1 / 2) := by
  have hS : 0 < lateHorizon := one_pos.trans lateHorizon_gt
  set t := lateHorizon * (1 / 2) with ht
  have htm : t ∈ Set.Ioo 0 lateHorizon := ⟨by positivity, by rw [ht]; linarith⟩
  set D := upperEdge t / (2 * t) * gaussDensity t (upperEdge t) with hD
  have hDpos : 0 < D := by
    have h1 : 0 < upperEdge t :=
      (Real.sqrt_nonneg t).trans_lt (sqrt_lt_upperEdge ⟨htm.1.le, htm.2.le⟩)
    have h2 : 0 < gaussDensity t (upperEdge t) := by
      rw [gaussDensity]
      exact div_pos (stdPdf_pos _) (Real.sqrt_pos.2 htm.1)
    have := htm.1
    positivity
  have hd : HasDerivAt (fun x : ℝ => exerciseLaw (1 / 2 + x)) (D * lateHorizon) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => lateHorizon * (1 / 2 + x)) lateHorizon 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).const_mul lateHorizon).congr_deriv
        (mul_one _)
    have h2 : HasDerivAt massLaw D (lateHorizon * (1 / 2 + 0)) := by
      rw [add_zero]
      exact hasDerivAt_massLaw htm
    have h3 := h2.comp (0 : ℝ) h1
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    exact exerciseLaw_eq_massLaw _
  refine ⟨D * lateHorizon / 2, by positivity, ?_⟩
  have h1 := hd.tendsto_slope_zero_right
  have h2 : D * lateHorizon / 2 < D * lateHorizon := half_lt_self (by positivity)
  filter_upwards [h1.eventually (eventually_gt_nhds h2), self_mem_nhdsWithin] with x hx hx0
  have hx0' : (0 : ℝ) < x := hx0
  simp only [zero_add, add_zero, smul_eq_mul] at hx
  rw [lt_inv_mul_iff₀ hx0'] at hx
  linarith

/-- For small `h > 0` some admissible pair loses at most `K h ^ 2` of reward, while its
distribution function is at least `m h` away from the exercise law at some point of `[0, 1]`. -/
theorem sharp_pair.{u} : ∃ K m : ℝ, 0 < K ∧ 0 < m ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∃ q : GaussianSignStrategy.{u} 1, exerciseValue - q.reward ≤ K * h ^ 2 ∧
      ∃ s ∈ Set.Icc (0 : ℝ) 1, m * h ≤ |q.stopCDF s - exerciseLaw s| := by
  obtain ⟨K, hK, hlip⟩ := sharp_lipschitz
  obtain ⟨m, hm, hgrow⟩ := sharp_growth
  obtain ⟨q, hq, hcdf⟩ := gauss_optimiser.{u}
  have hhalf : Tendsto (fun h : ℝ => h / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun h : ℝ => h / 2) (𝓝 0) (𝓝 (0 / 2)) := tendsto_id.div_const 2
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact half_pos hh
  refine ⟨K, m / 2, hK, by positivity, ?_⟩
  filter_upwards [hhalf.eventually hgrow, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with h hg hh0 hh1
  have h0 : 0 < h := hh0
  have h1 : h < 1 / 2 := hh1.2
  let s₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let s₁ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 + h, by linarith, by linarith⟩
  obtain ⟨q', hq'⟩ := sharp_delay q s₀ s₁
  set p := q.P.real {ω | q.ρ ω < s₀} with hp
  have hple : p ≤ exerciseLaw (1 / 2) := by
    rw [← hcdf (1 / 2) s₀.2]
    refine measureReal_mono fun ω (hω : q.ρ ω < s₀) => ?_
    exact (putStop_set (q.ρ ω) s₀).2 hω.le
  have hpge : exerciseLaw (1 / 2) ≤ p := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ := min (1 / 4) (ε / K)
    have hδ : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ2 : K * δ ≤ ε := by
      have := min_le_right (1 / 4) (ε / K)
      calc K * δ ≤ K * (ε / K) := by gcongr
        _ = ε := by field_simp
    let s : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 - δ, by linarith, by linarith⟩
    have h2 := hlip (1 / 2 - δ) (1 / 2) (by linarith) (by linarith) (by norm_num)
    have h3 : exerciseLaw (1 / 2 - δ) ≤ p := by
      rw [← hcdf (1 / 2 - δ) s.2]
      refine measureReal_mono fun ω hω => ?_
      have h4 : q.ρ ω ≤ s := (putStop_set (q.ρ ω) s).1 hω
      refine h4.trans_lt (WithTop.coe_lt_coe.2 (Subtype.mk_lt_mk.2 ?_))
      linarith
    linarith [sub_sub_cancel (1 / 2) δ, congrArg (K * ·) (sub_sub_cancel (1 / 2) δ)]
  have hpe : p = exerciseLaw (1 / 2) := le_antisymm hple hpge
  refine ⟨q', ?_, 1 / 2 + h / 2, ⟨by linarith, by linarith⟩, ?_⟩
  · obtain ⟨hi, hr⟩ := sharp_reward q
    obtain ⟨hi', hr'⟩ := sharp_reward q'
    rw [← hq, hr, hr', ← intervalIntegral.integral_sub hi hi',
      intervalIntegral.integral_of_le zero_le_one]
    have hind : Integrable ((Set.Ico (1 / 2) (1 / 2 + h)).indicator fun _ => K * h)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (integrable_const _).indicator measurableSet_Ico
    calc ∫ s in Set.Ioc (0 : ℝ) 1, (q.stopCDF s - q'.stopCDF s)
        ≤ ∫ s in Set.Ioc (0 : ℝ) 1, (Set.Ico (1 / 2) (1 / 2 + h)).indicator (fun _ => K * h) s := by
          refine setIntegral_mono_on ((hi.sub hi').1) hind measurableSet_Ioc fun s hs => ?_
          have hsm : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
          rw [show q'.stopCDF s = _ from hq' ⟨s, hsm⟩]
          by_cases hc : s ∈ Set.Ico (1 / 2) (1 / 2 + h)
          · have hc' : s₀ ≤ ⟨s, hsm⟩ ∧ (⟨s, hsm⟩ : Set.Icc (0 : ℝ) 1) < s₁ := hc
            rw [ite_eq_left hc', Set.indicator_of_mem hc, hpe, hcdf s hsm]
            refine (hlip _ _ (by norm_num) hc.1 hs.2).trans ?_
            gcongr
            linarith [hc.2]
          · have hc' : ¬(s₀ ≤ ⟨s, hsm⟩ ∧ (⟨s, hsm⟩ : Set.Icc (0 : ℝ) 1) < s₁) := hc
            rw [ite_eq_right hc', Set.indicator_of_notMem hc]
            simp
      _ = (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (Set.Ico (1 / 2) (1 / 2 + h)) * (K * h) := by
          rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
      _ ≤ h * (K * h) := by
          gcongr
          rw [measureReal_restrict_apply measurableSet_Ico]
          refine (measureReal_mono Set.inter_subset_left measure_Ico_lt_top.ne).trans ?_
          rw [Real.volume_real_Ico_of_le (by linarith)]
          linarith
      _ = K * h ^ 2 := by ring
  · have hsm : 1 / 2 + h / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hc' : s₀ ≤ ⟨1 / 2 + h / 2, hsm⟩ ∧
        (⟨1 / 2 + h / 2, hsm⟩ : Set.Icc (0 : ℝ) 1) < s₁ :=
      ⟨Subtype.mk_le_mk.2 (by linarith), Subtype.mk_lt_mk.2 (by linarith)⟩
    rw [show q'.stopCDF (1 / 2 + h / 2) = _ from hq' ⟨1 / 2 + h / 2, hsm⟩, ite_eq_left hc', hpe,
      abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith

/-- No power `β > 1/2` of the lost reward bounds the distance to the exercise law uniformly. -/
theorem sharp_power.{u} (β : ℝ) (hβ : 1 / 2 < β) :
    ¬∃ A : ℝ, ∀ q : GaussianSignStrategy.{u} 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |q.stopCDF s - exerciseLaw s| ≤ A * (exerciseValue - q.reward) ^ β := by
  rintro ⟨A, hA⟩
  obtain ⟨K, m, hK, hm, hpair⟩ := sharp_pair.{u}
  obtain ⟨A₀, -, hup⟩ := gauss_upper.{u}
  have hlim : Tendsto (fun h : ℝ => |A| * K ^ β * h ^ (2 * β - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => h ^ (2 * β - 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (2 * β - 1))) :=
      (Real.continuousAt_rpow_const 0 (2 * β - 1) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at h1
    simpa using (h1.mono_left nhdsWithin_le_nhds).const_mul (|A| * K ^ β)
  obtain ⟨h, ⟨q, hq, s, hs, hms⟩, hlt, hh⟩ :=
    (hpair.and ((hlim.eventually (eventually_lt_nhds hm)).and self_mem_nhdsWithin)).exists
  have h0 : 0 < h := hh
  have hnn : 0 ≤ exerciseValue - q.reward := sub_nonneg.2 (hup q).1
  have h1 : (exerciseValue - q.reward) ^ β ≤ (K * h ^ 2) ^ β :=
    Real.rpow_le_rpow hnn hq (by linarith)
  have h2 : (K * h ^ 2) ^ β = K ^ β * h ^ (2 * β - 1) * h := by
    rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_natCast h 2, ← Real.rpow_mul h0.le,
      mul_assoc, ← Real.rpow_add_one h0.ne']
    norm_num
  have h3 : m * h ≤ |A| * K ^ β * h ^ (2 * β - 1) * h := by
    calc m * h ≤ A * (exerciseValue - q.reward) ^ β := hms.trans (hA q s hs)
      _ ≤ |A| * (exerciseValue - q.reward) ^ β :=
        mul_le_mul_of_nonneg_right (le_abs_self A) (Real.rpow_nonneg hnn β)
      _ ≤ |A| * (K * h ^ 2) ^ β := mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
      _ = _ := by rw [h2]; ring
  exact absurd (le_of_mul_le_mul_right h3 h0) (not_le.2 hlt)

end AmericanPutPremiumCalibratedNearExpiry
