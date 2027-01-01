/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Root
public import AmericanPutPremiumCalibratedNearExpiry.Late
public import AmericanPutPremiumCalibratedNearExpiry.Value
public import AmericanPutPremiumCalibratedNearExpiry.Sharp

/-!
# Main theorems

`switch_equations_unique_root` is proved in `Root` and `exercise_law_well_defined` in `Late`. This
file proves the other three main theorems from the upper bounds in `Glue`, the constructions in
`PutLower`, the sharpness argument in `Sharp` and the decimal bounds in `Value`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- `C` is the integral of the exercise law over `[0, 1]`. -/
theorem exerciseValue_eq_integral : exerciseValue = ∫ s in (0 : ℝ)..1, exerciseLaw s := by
  have hS : 0 < lateHorizon := one_pos.trans lateHorizon_gt
  have h1 : ∫ s in (0 : ℝ)..1, exerciseLaw s = ∫ s in (0 : ℝ)..1, massLaw (lateHorizon * s) :=
    intervalIntegral.integral_congr fun s _ => exerciseLaw_eq_massLaw s
  rw [h1, intervalIntegral.integral_comp_mul_left (fun t => massLaw t) hS.ne', mul_zero, mul_one,
    integral_massLaw, smul_eq_mul]
  field_simp

theorem exerciseLaw_one : exerciseLaw 1 = 1 / 2 := by
  rw [exerciseLaw_eq_massLaw, mul_one, massLaw_horizon]

/-- **The Gaussian optimum.** The reward `J = E[(1 - ρ)⁺]` has the maximum `C` over all admissible
pairs on `[0, 1]` taken together, where the probability space and the filtration satisfying the
usual conditions may vary. So `c_* = sup J = max J = C`. Moreover `C = ∫_0^1 F(s) ds` and
`0.40030837 < C < 0.40030838`, and some admissible pair with reward `C` has `P(ρ ≤ s) = F(s)` for
all `0 ≤ s ≤ 1`. -/
theorem gaussian_optimal_value.{u} :
    IsGreatest (Set.range fun q : GaussianSignStrategy.{u} 1 => q.reward) exerciseValue ∧
      gaussianSignSup.{u} = exerciseValue ∧
      exerciseValue = ∫ s in (0 : ℝ)..1, exerciseLaw s ∧
      0.40030837 < exerciseValue ∧ exerciseValue < 0.40030838 ∧
      ∃ q : GaussianSignStrategy.{u} 1, q.reward = exerciseValue ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, q.stopCDF s = exerciseLaw s := by
  have hmax : IsGreatest (Set.range fun q : GaussianSignStrategy.{u} 1 => q.reward)
      exerciseValue := by
    obtain ⟨A, -, hA⟩ := gauss_upper.{u}
    obtain ⟨q, hq, -⟩ := gauss_optimiser.{u}
    refine ⟨⟨q, hq⟩, ?_⟩
    rintro _ ⟨q', rfl⟩
    exact (hA q').1
  exact ⟨hmax, hmax.csSup_eq, exerciseValue_eq_integral, exerciseValue_bounds.1,
    exerciseValue_bounds.2, gauss_optimiser⟩

/-- **Sharp stability of the Gaussian optimum.**

1. One finite constant `A > 0` serves every admissible pair on `[0, 1]`: the distribution function
   of `ρ` differs from `F` by at most `A √(C - J)`, uniformly on `[0, 1]`.
2. No power `β > 1/2` of `C - J` admits such a uniform bound, whatever the finite constant.
3. Every maximiser has `P(ρ ≤ s) = F(s)` for `0 ≤ s ≤ 1` and `P(ρ = ∞) = 1/2`, so the law of the
   stop is unique among maximisers. -/
theorem gaussian_sharp_stability.{u} :
    (∃ A : ℝ, 0 < A ∧ ∀ q : GaussianSignStrategy.{u} 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |q.stopCDF s - exerciseLaw s| ≤ A * √(exerciseValue - q.reward)) ∧
      (∀ β : ℝ, 1 / 2 < β → ¬ ∃ A : ℝ, ∀ q : GaussianSignStrategy.{u} 1,
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          |q.stopCDF s - exerciseLaw s| ≤ A * (exerciseValue - q.reward) ^ β) ∧
      ∀ q : GaussianSignStrategy.{u} 1, q.reward = exerciseValue →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, q.stopCDF s = exerciseLaw s) ∧
          q.P.real {ω | q.ρ ω = ⊤} = 1 / 2 := by
  obtain ⟨A, hA, hup⟩ := gauss_upper.{u}
  refine ⟨⟨A, hA, fun q => (hup q).2⟩, sharp_power, fun q hq => ?_⟩
  have hlaw : ∀ s ∈ Set.Icc (0 : ℝ) 1, q.stopCDF s = exerciseLaw s := fun s hs => by
    have h := (hup q).2 s hs
    rw [hq, sub_self, Real.sqrt_zero, mul_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  refine ⟨hlaw, ?_⟩
  let e : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hset : {ω | q.ρ ω = ⊤} = {ω | ∃ t : Set.Icc (0 : ℝ) 1, q.ρ ω = t ∧ (t : ℝ) ≤ 1}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · rintro h ⟨t, ht, -⟩
      rw [h] at ht
      exact WithTop.top_ne_coe ht
    · intro h
      by_contra h'
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h'
      exact h ⟨t, ht.symm, t.2.2⟩
  have hm : MeasurableSet {ω | ∃ t : Set.Icc (0 : ℝ) 1, q.ρ ω = t ∧ (t : ℝ) ≤ 1} :=
    q.𝓕.le _ _ (glue_stop_measurable q e)
  have h1 : q.P.real {ω | ∃ t : Set.Icc (0 : ℝ) 1, q.ρ ω = t ∧ (t : ℝ) ≤ 1} = 1 / 2 :=
    (hlaw 1 e.2).trans exerciseLaw_one
  rw [hset, probReal_compl_eq_one_sub hm, h1]
  norm_num

/-! ### The put premium -/

theorem premium_bddAbove.{u} {σ r K T : ℝ} (hr : 0 < r) (hK : 0 < K) :
    BddAbove (Set.range fun q : StoppedPutModel.{u} σ K T => q.gain r) :=
  ⟨K, by rintro _ ⟨q, rfl⟩; exact put_gain_le hr hK q⟩

theorem gain_le_premium.{u} {σ r K T : ℝ} (hr : 0 < r) (hK : 0 < K)
    (q : StoppedPutModel.{u} σ K T) : q.gain r ≤ premiumSup.{u} σ r K T :=
  le_csSup (premium_bddAbove hr hK) ⟨q, rfl⟩

/-- For small maturities the normalised premium is within `A √T` of `C`, and the exercise law of
every pair is controlled by its normalised loss against the premium. -/
theorem premium_rate.{u} (σ r K : ℝ) (hσ : 0 < σ) (hr : 0 < r) (hK : 0 < K) :
    ∃ A T₀ : ℝ, 0 < A ∧ 0 < T₀ ∧ ∀ T ∈ Set.Ioo (0 : ℝ) T₀,
      |premiumSup.{u} σ r K T / (r * K * T) - exerciseValue| ≤ A * √T ∧
        ∀ q : StoppedPutModel.{u} σ K T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          |q.exerciseCDF r s - exerciseLaw s| ≤
            A * √((premiumSup.{u} σ r K T - q.gain r) / (r * K * T) + √T) := by
  obtain ⟨A, T₀, hA, hT₀, hup⟩ := put_upper.{u} σ r K hσ hr hK
  obtain ⟨B, T₁, hB, hT₁, hlo⟩ := put_lower.{u} σ r K hσ hr hK
  set M := A + B + 1 with hM
  have hM1 : 1 ≤ M := by linarith
  refine ⟨(A + B) * M, min T₀ T₁, by positivity, lt_min hT₀ hT₁, fun T hT => ?_⟩
  have hT0 : 0 < T := hT.1
  have hn : 0 < r * K * T := by positivity
  have hs : 0 ≤ √T := Real.sqrt_nonneg T
  have hu := hup T ⟨hT0, hT.2.trans_le (min_le_left _ _)⟩
  obtain ⟨q₀, hq₀⟩ := hlo T ⟨hT0, hT.2.trans_le (min_le_right _ _)⟩
  have hle : premiumSup.{u} σ r K T / (r * K * T) ≤ exerciseValue + A * √T := by
    rw [div_le_iff₀ hn]
    refine csSup_le ⟨_, q₀, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩
    exact (div_le_iff₀ hn).1 (hu q).1
  have hge : exerciseValue - B * √T ≤ premiumSup.{u} σ r K T / (r * K * T) :=
    hq₀.trans (div_le_div_of_nonneg_right (gain_le_premium hr hK q₀) hn.le)
  have hAB : A + B ≤ (A + B) * M := le_mul_of_one_le_right (by positivity) hM1
  refine ⟨?_, fun q s hsm => ((hu q).2 s hsm).trans ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hAB hs)
    rw [abs_le]
    constructor <;> nlinarith
  · set g := (premiumSup.{u} σ r K T - q.gain r) / (r * K * T) with hg
    have hg0 : 0 ≤ g := div_nonneg (sub_nonneg.2 (gain_le_premium hr hK q)) hn.le
    have hgeq : g = premiumSup.{u} σ r K T / (r * K * T) - q.gain r / (r * K * T) := sub_div _ _ _
    have h1 : exerciseValue - q.gain r / (r * K * T) + A * √T ≤ M ^ 2 * (g + √T) := by
      have h2 : M ≤ M ^ 2 := by nlinarith
      have h3 : g + M * √T ≤ M ^ 2 * (g + √T) := by
        nlinarith [mul_nonneg hs (sub_nonneg.2 h2), mul_nonneg hg0 (sub_nonneg.2 (hM1.trans h2))]
      have h4 : exerciseValue - q.gain r / (r * K * T) + A * √T ≤ g + (A + B) * √T := by
        rw [hgeq, add_mul]
        linarith
      have h5 : (A + B) * √T ≤ M * √T := by gcongr; linarith
      linarith
    calc A * √(exerciseValue - q.gain r / (r * K * T) + A * √T)
        ≤ A * √(M ^ 2 * (g + √T)) := by gcongr
      _ = A * M * √(g + √T) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]; ring
      _ ≤ (A + B) * M * √(g + √T) := by gcongr; linarith

theorem sqrt_tendsto_zero : Tendsto (fun T : ℝ => √T) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [Real.sqrt_zero] at h

theorem premium_tendsto.{u} (σ r K : ℝ) (hσ : 0 < σ) (hr : 0 < r) (hK : 0 < K) :
    Tendsto (fun T : ℝ => premiumSup.{u} σ r K T / (r * K * T)) (𝓝[>] 0) (𝓝 exerciseValue) := by
  obtain ⟨A, T₀, -, hT₀, h⟩ := premium_rate.{u} σ r K hσ hr hK
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g := fun T => A * √T) ?_ ?_)
  · filter_upwards [Ioo_mem_nhdsGT hT₀] with T hT
    exact (h T hT).1
  · simpa using sqrt_tendsto_zero.const_mul A

/-- The interest `K (1 - e^{-rT})` on the strike divided by `r K T` tends to `1`. -/
theorem interest_tendsto {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    Tendsto (fun T : ℝ => K * (1 - Real.exp (-r * T)) / (r * K * T)) (𝓝[>] 0) (𝓝 1) := by
  have h1 : HasDerivAt (fun T : ℝ => Real.exp (-r * T)) (-r) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (-r)).exp
    refine h.congr_deriv ?_
    simp
  have h2 := h1.tendsto_slope_zero_right.const_mul (-(1 / r))
  have h3 : -(1 / r) * -r = 1 := by field_simp
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT0 : (0 : ℝ) < T := hT
  simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

theorem premium_interest_tendsto.{u} (σ r K : ℝ) (hσ : 0 < σ) (hr : 0 < r) (hK : 0 < K) :
    Tendsto (fun T : ℝ => premiumSup.{u} σ r K T / (K * (1 - Real.exp (-r * T))))
      (𝓝[>] 0) (𝓝 exerciseValue) := by
  have h := (premium_tendsto.{u} σ r K hσ hr hK).div (interest_tendsto hr hK) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT0 : (0 : ℝ) < T := hT
  exact div_div_div_cancel_right₀ (by positivity : r * K * T ≠ 0) _ _

/-- Pairs that lose `o(T)` against the premium have the limiting law `exerciseLaw`. -/
theorem premium_sequence.{u} (σ r K : ℝ) (hσ : 0 < σ) (hr : 0 < r) (hK : 0 < K) (T : ℕ → ℝ)
    (q : ∀ n, StoppedPutModel.{u} σ K (T n)) (hT : ∀ n, 0 < T n) (hT0 : Tendsto T atTop (𝓝 0))
    (hq : Tendsto (fun n => (premiumSup.{u} σ r K (T n) - (q n).gain r) / T n) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n s => (q n).exerciseCDF r s) exerciseLaw atTop (Set.Icc 0 1) ∧
      Tendsto (fun n => (q n).P.real ((q n).earlyExercise r)ᶜ) atTop (𝓝 (1 / 2)) := by
  obtain ⟨A, T₀, -, hT₀, h⟩ := premium_rate.{u} σ r K hσ hr hK
  have hT1 : Tendsto T atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hT0, Eventually.of_forall hT⟩
  have hb : Tendsto (fun n => A * √((premiumSup.{u} σ r K (T n) - (q n).gain r) / (r * K * T n) +
      √(T n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (premiumSup.{u} σ r K (T n) - (q n).gain r) / (r * K * T n))
        atTop (𝓝 0) := by
      have h2 := hq.const_mul (1 / (r * K))
      rw [mul_zero] at h2
      refine h2.congr fun n => ?_
      have := hT n
      field_simp
    have h3 := (Real.continuous_sqrt.tendsto _).comp (h1.add (sqrt_tendsto_zero.comp hT1))
    have h4 := h3.const_mul A
    rw [add_zero, Real.sqrt_zero, mul_zero] at h4
    exact h4
  have hu : TendstoUniformlyOn (fun n s => (q n).exerciseCDF r s) exerciseLaw atTop
      (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hT1.eventually (Ioo_mem_nhdsGT hT₀), hb.eventually (eventually_lt_nhds hε)]
      with n hn hn' s hs
    rw [dist_comm]
    exact ((h (T n) hn).2 (q n) s hs).trans_lt hn'
  refine ⟨hu, ?_⟩
  have h1 := hu.tendsto_at (Set.right_mem_Icc.2 zero_le_one)
  rw [exerciseLaw_one] at h1
  have h2 := h1.const_sub 1
  have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h3] at h2
  refine h2.congr fun n => ?_
  rw [exerciseCDF_one, probReal_compl_eq_one_sub (glue_early_measurable' (q n) r)]

/-- **The limiting exercise law at the largest calibrated American put premium.** Fix `σ, r, K > 0`,
let `F` be the explicit law `exerciseLaw` and let `C` be the Gaussian supremum `c_*`.

1. `C = ∫_0^1 F(s) ds`, `0.40030837 < C < 0.40030838` and `F(1) = 1/2`. Some admissible Gaussian
   pair attains `C` with `P(ρ ≤ s) = F(s)` on `[0, 1]`.
2. For every `T > 0` calibrated models exist and their gains are bounded above, so `premiumSup` is a
   true supremum.
3. There are `A, T₀ > 0`, depending only on `σ, r, K`, such that for every `0 < T < T₀` the ratio
   `e_high(T) / (r K T)` is within `A √T` of `C`. For the same `T`, every calibrated model and every
   stopping time satisfy `|F_T(s) - F(s)| ≤ A √((e_high(T) - G_T) / (r K T) + √T)` for all
   `0 ≤ s ≤ 1`.
4. As `T ↓ 0`, `e_high(T) / (r K T)` tends to `C`, and so does the fraction
   `e_high(T) / (K (1 - e^{-rT}))` of the interest on the strike.
5. Take any maturities `T n > 0` tending to `0`, and any calibrated models and stopping times with
   `e_high(T n) - G_{T n} = o(T n)`. Then `F_{T n}` tends to `F` uniformly on `[0, 1]`, and the
   probability of no counted exercise tends to `1/2`.

Uniqueness is stated for the limiting exercise-time distribution only. Nothing is said about the
joint law of the stock. -/
theorem calibrated_upper_exercise_law.{u} (σ r K : ℝ) (hσ : 0 < σ) (hr : 0 < r) (hK : 0 < K) :
    let F := exerciseLaw
    let C := gaussianSignSup.{u}
    C = (∫ s in (0 : ℝ)..1, F s) ∧ 0.40030837 < C ∧ C < 0.40030838 ∧ F 1 = 1 / 2 ∧
      (∃ q : GaussianSignStrategy.{u} 1, q.reward = C ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, q.stopCDF s = F s) ∧
      (∀ T : ℝ, 0 < T → Nonempty (StoppedPutModel.{u} σ K T) ∧
        BddAbove (Set.range fun q : StoppedPutModel.{u} σ K T => q.gain r)) ∧
      (∃ A T₀ : ℝ, 0 < A ∧ 0 < T₀ ∧ ∀ T ∈ Set.Ioo (0 : ℝ) T₀,
        |premiumSup.{u} σ r K T / (r * K * T) - C| ≤ A * √T ∧
          ∀ q : StoppedPutModel.{u} σ K T, ∀ s ∈ Set.Icc (0 : ℝ) 1,
            |q.exerciseCDF r s - F s| ≤
              A * √((premiumSup.{u} σ r K T - q.gain r) / (r * K * T) + √T)) ∧
      Tendsto (fun T : ℝ => premiumSup.{u} σ r K T / (r * K * T)) (𝓝[>] 0) (𝓝 C) ∧
      Tendsto (fun T : ℝ => premiumSup.{u} σ r K T / (K * (1 - Real.exp (-r * T))))
        (𝓝[>] 0) (𝓝 C) ∧
      ∀ (T : ℕ → ℝ) (q : ∀ n, StoppedPutModel.{u} σ K (T n)), (∀ n, 0 < T n) →
        Tendsto T atTop (𝓝 0) →
        Tendsto (fun n => (premiumSup.{u} σ r K (T n) - (q n).gain r) / T n) atTop (𝓝 0) →
          TendstoUniformlyOn (fun n s => (q n).exerciseCDF r s) F atTop (Set.Icc 0 1) ∧
            Tendsto (fun n => (q n).P.real ((q n).earlyExercise r)ᶜ) atTop (𝓝 (1 / 2)) := by
  obtain ⟨-, hsup, hint, hlo, hhi, hopt⟩ := gaussian_optimal_value.{u}
  rw [hsup]
  exact ⟨hint, hlo, hhi, exerciseLaw_one, hopt,
    fun T hT => ⟨put_nonempty σ K T hσ hK hT, premium_bddAbove hr hK⟩,
    premium_rate σ r K hσ hr hK, premium_tendsto σ r K hσ hr hK,
    premium_interest_tendsto σ r K hσ hr hK, premium_sequence σ r K hσ hr hK⟩

end AmericanPutPremiumCalibratedNearExpiry
