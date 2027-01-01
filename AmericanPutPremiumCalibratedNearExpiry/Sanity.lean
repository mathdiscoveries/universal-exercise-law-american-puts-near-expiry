/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Main

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests of the definitions

1. Witnesses for the hypotheses of the five theorems and for the models that they quantify over.
2. For every definition in `Defs` a statement that holds and one that fails.

The model tests use three kinds of model. Constant paths give explicit models: at horizon `0` for
the Gaussian problem and for the put with any volatility, and at every nonnegative horizon for the
put with volatility `0` and strike `K ≥ 0`. The library constructs a Gaussian pair on `[0, 1]` and
calibrated put models for all `σ, K, T > 0`. The remaining tests hold for every admissible pair on
`[0, 1]`, or show that no model with given laws exists.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry.Sanity

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## 1. Hypotheses -/

/-- The hypotheses of `calibrated_upper_exercise_law` hold together. -/
theorem calibrated_upper_exercise_law_nonvacuous :
    ∃ (σ : ℝ) (r : ℝ) (K : ℝ), ∃ _ : 0 < σ, ∃ _ : 0 < r, ∃ _ : 0 < K, True :=
  ⟨1, 1, 1, one_pos, one_pos, one_pos, trivial⟩

/-- There is an admissible pair on `[0, 1]` with reward `exerciseValue`, as part 3 of
`gaussian_sharp_stability` assumes. -/
theorem gaussian_maximiser_nonvacuous.{u} :
    ∃ q : GaussianSignStrategy.{u} 1, q.reward = exerciseValue :=
  gauss_optimiser.imp fun _ h => h.1

/-- Calibrated put models exist at volatility, strike and maturity `1`. -/
theorem stoppedPutModel_one_nonvacuous.{u} : Nonempty (StoppedPutModel.{u} 1 1 1) :=
  put_nonempty 1 1 1 one_pos one_pos one_pos

/-- Part 5 of `calibrated_upper_exercise_law` assumes maturities tending to `0` and pairs that lose
`o(T n)` against the premium. Such a sequence exists for `σ = r = K = 1`. -/
theorem near_optimal_sequence_nonvacuous.{u} :
    ∃ (T : ℕ → ℝ) (q : ∀ n, StoppedPutModel.{u} 1 1 (T n)), (∀ n, 0 < T n) ∧
      Tendsto T atTop (𝓝 0) ∧
      Tendsto (fun n => (premiumSup.{u} 1 1 1 (T n) - (q n).gain 1) / T n) atTop (𝓝 0) := by
  let T : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hT : ∀ n, 0 < T n := fun n => by positivity
  have hlim : Tendsto T atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ n, ∃ q : StoppedPutModel.{u} 1 1 (T n),
      premiumSup.{u} 1 1 1 (T n) - T n ^ 2 < q.gain 1 := fun n => by
    obtain ⟨q₀⟩ := put_nonempty.{u} 1 1 (T n) one_pos one_pos (hT n)
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_lt_csSup
      (s := Set.range fun q : StoppedPutModel.{u} 1 1 (T n) => q.gain 1) ⟨_, q₀, rfl⟩
      (sub_lt_self (premiumSup.{u} 1 1 1 (T n)) (pow_pos (hT n) 2))
    exact ⟨q, hq⟩
  choose q hq using hex
  refine ⟨T, q, hT, hlim, squeeze_zero (fun n => ?_) (fun n => ?_) hlim⟩
  · exact div_nonneg (sub_nonneg.2 (gain_le_premium one_pos one_pos (q n))) (hT n).le
  · rw [div_le_iff₀ (hT n)]
    linarith [hq n, sq (T n)]

/-! ## 2. The normal density and distribution function -/

theorem stdPdf_zero : stdPdf 0 = (√(2 * Real.pi))⁻¹ := by
  simp [stdPdf, gaussianPDFReal]

theorem stdPdf_zero_ne : stdPdf 0 ≠ 0 :=
  (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'

theorem stdCdf_zero : stdCdf 0 = 1 / 2 :=
  AmericanPutPremiumCalibratedNearExpiry.stdCdf_zero

theorem stdCdf_zero_ne : stdCdf 0 ≠ 1 := by
  rw [stdCdf_zero]; norm_num

/-! ## 3. The usual conditions and prescribed laws -/

theorem usualConditions_top :
    UsualConditions (Filtration.const (Set.Icc (0 : ℝ) 1) (⊤ : MeasurableSpace Bool) le_rfl)
      (Measure.dirac true) :=
  ⟨fun _ => le_top, fun _ _ _ => trivial⟩

/-- The trivial filtration on two points misses the null set `{false}`. -/
theorem not_usualConditions_bot :
    ¬ UsualConditions (mΩ := (⊤ : MeasurableSpace Bool))
      (Filtration.const (Set.Icc (0 : ℝ) 1) (⊥ : MeasurableSpace Bool) bot_le)
      (@Measure.dirac Bool ⊤ true) := by
  intro h
  have hd : @Measure.dirac Bool ⊤ true {false} = 0 := by
    let : MeasurableSpace Bool := ⊤
    rw [Measure.dirac_apply' true (show MeasurableSet ({false} : Set Bool) from trivial)]
    simp
  have h0 := h.complete ⟨0, by simp⟩ {false} hd
  rw [Filtration.const_apply, MeasurableSpace.measurableSet_bot_iff] at h0
  rcases h0 with h0 | h0
  · exact Set.singleton_ne_empty _ h0
  · have : true ∈ ({false} : Set Bool) := h0 ▸ Set.mem_univ _
    simp at this

/-- The constant process at `x` on one point, with all prescribed laws equal to `δ_x`. -/
noncomputable def constantMartingale.{u} (T x : ℝ) (hT : 0 ≤ T) (ν : ℝ → Measure ℝ)
    (hν : ∀ t ∈ Set.Icc (0 : ℝ) T, ν t = Measure.dirac x) : CalibratedMartingale.{u} T ν where
  horizon_nonneg := hT
  Ω := PUnit.{u + 1}
  mΩ := ⊤
  P := @Measure.dirac PUnit.{u + 1} ⊤ PUnit.unit
  prob := @Measure.dirac.isProbabilityMeasure PUnit.{u + 1} ⊤ PUnit.unit
  𝓕 := Filtration.const _ ⊤ le_rfl
  usual := ⟨fun _ => le_top, fun _ _ _ => trivial⟩
  X := fun _ _ => x
  martingale :=
    letI : MeasurableSpace PUnit.{u + 1} := ⊤
    martingale_const _ _ x
  cadlag := ae_of_all _ fun _ => IsCadlag.const
  marginal := fun t =>
    letI : MeasurableSpace PUnit.{u + 1} := ⊤
    ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul, hν t t.2]⟩

theorem calibratedMartingale_constant.{u} :
    Nonempty (CalibratedMartingale.{u} 1 fun _ => Measure.dirac 3) :=
  ⟨constantMartingale 1 3 zero_le_one _ fun _ _ => rfl⟩

/-- No martingale has the law `δ_t` at every time `t`, because its mean would increase. -/
theorem not_calibratedMartingale_dirac.{u} :
    ¬ Nonempty (CalibratedMartingale.{u} 1 fun t => Measure.dirac t) := by
  rintro ⟨M⟩
  have h := M.martingale.setIntegral_eq (i := ⟨0, by simp⟩) (j := ⟨1, by simp⟩)
    (by simp) (s := Set.univ) MeasurableSet.univ
  have e : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, M.X t ω ∂M.P = t := fun t => by
    rw [(M.marginal t).integral_eq]; simp
  rw [setIntegral_univ, setIntegral_univ, e, e] at h
  norm_num at h

/-! ## 4. The Gaussian problem -/

/-- At horizon `0` the constant path `0` with the stop `ρ = 0` is admissible. -/
noncomputable def zeroStrategy.{u} : GaussianSignStrategy.{u} 0 where
  toCalibratedMartingale := constantMartingale 0 0 le_rfl _ fun t ht => by
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simp [gaussianReal_zero_var]
  ρ := fun _ => ((⟨0, le_rfl, le_rfl⟩ : Set.Icc (0 : ℝ) 0) : WithTop (Set.Icc (0 : ℝ) 0))
  isStoppingTime := fun _ => trivial
  sign := ae_of_all _ fun _ _ _ => le_rfl

theorem gaussianSignStrategy_horizon_zero.{u} :
    ∃ q : GaussianSignStrategy.{u} 0, (∀ ω, q.ρ ω ≠ ⊤) ∧ q.stopCDF 0 = 1 := by
  refine ⟨zeroStrategy, fun ω => WithTop.coe_ne_top, ?_⟩
  have h : {ω | ∃ t : Set.Icc (0 : ℝ) 0, zeroStrategy.{u}.ρ ω = t ∧ (t : ℝ) ≤ 0} = Set.univ :=
    Set.eq_univ_of_forall fun ω => ⟨⟨0, le_rfl, le_rfl⟩, rfl, le_rfl⟩
  rw [GaussianSignStrategy.stopCDF, h, probReal_univ]

theorem timeLeft_top : timeLeft 1 ⊤ = 0 := rfl

theorem timeLeft_quarter :
    timeLeft 1 ((⟨1 / 4, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) :
      WithTop (Set.Icc (0 : ℝ) 1)) = 3 / 4 := by
  change max ((1 : ℝ) - 1 / 4) 0 = 3 / 4
  norm_num

theorem timeLeft_quarter_ne :
    timeLeft 1 ((⟨1 / 4, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) :
      WithTop (Set.Icc (0 : ℝ) 1)) ≠ 0 := by
  rw [timeLeft_quarter]; norm_num

/-- For every admissible pair on `[0, 1]` the stop is finite with probability at most `1/2`. -/
theorem stopCDF_le_half.{u} (q : GaussianSignStrategy.{u} 1) (s : ℝ) : q.stopCDF s ≤ 1 / 2 := by
  have h1 := (q.marginal ⟨1, by simp⟩).measureReal_eq (p := fun x => x ≤ 0) measurableSet_Iic
  have h2 := gaussian_Iic_zero (Real.toNNReal 1) (by simp)
  have h3 : q.stopCDF s ≤ q.P.real {ω | q.X ⟨1, by simp⟩ ω ≤ 0} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [q.sign] with ω hω hs
    obtain ⟨t, ht, -⟩ := hs
    refine hω ⟨1, by simp⟩ ?_
    rw [ht]
    exact WithTop.coe_le_coe.2 t.2.2
  exact h3.trans (h1.trans h2).le

theorem stopCDF_ne_one.{u} (q : GaussianSignStrategy.{u} 1) (s : ℝ) : q.stopCDF s ≠ 1 := by
  have := stopCDF_le_half q s
  intro h
  linarith

/-- No admissible pair on `[0, 1]` stops at time `0` for sure. -/
theorem not_stop_at_zero.{u} :
    ¬ ∃ q : GaussianSignStrategy.{u} 1,
      ∀ ω, q.ρ ω = ((⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1) : WithTop (Set.Icc (0 : ℝ) 1)) := by
  rintro ⟨q, hq⟩
  refine stopCDF_ne_one q 0 ?_
  have h : {ω | ∃ t : Set.Icc (0 : ℝ) 1, q.ρ ω = t ∧ (t : ℝ) ≤ 0} = Set.univ :=
    Set.eq_univ_of_forall fun ω => ⟨⟨0, by simp⟩, hq ω, le_rfl⟩
  rw [GaussianSignStrategy.stopCDF, h, probReal_univ]

/-- Every reward on `[0, 1]` is at most `1/2`. -/
theorem reward_le_half.{u} (q : GaussianSignStrategy.{u} 1) : q.reward ≤ 1 / 2 := by
  have hm : MeasurableSet {ω | ∃ t : Set.Icc (0 : ℝ) 1, q.ρ ω = t ∧ (t : ℝ) ≤ 1} := by
    have h := q.𝓕.le _ _ (q.isStoppingTime ⟨1, by simp⟩)
    convert h using 1
    ext ω
    constructor
    · rintro ⟨t, ht, h1⟩
      change q.ρ ω ≤ _
      rw [ht]
      exact WithTop.coe_le_coe.2 h1
    · intro h
      obtain ⟨t, ht, -⟩ := WithTop.le_coe_iff.1 h
      exact ⟨t, ht, t.2.2⟩
  refine le_trans ?_ (stopCDF_le_half q 1)
  rw [GaussianSignStrategy.stopCDF, ← integral_indicator_one hm]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => ?_)
    ((integrable_const (1 : ℝ)).indicator hm) (ae_of_all _ fun ω => ?_)
  · change (0 : ℝ) ≤ timeLeft 1 (q.ρ ω)
    induction q.ρ ω using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe t => exact le_max_right _ _
  · change timeLeft 1 (q.ρ ω) ≤ _
    by_cases h : ω ∈ {ω | ∃ t : Set.Icc (0 : ℝ) 1, q.ρ ω = t ∧ (t : ℝ) ≤ 1}
    · rw [Set.indicator_of_mem h]
      obtain ⟨t, ht, -⟩ := h
      rw [ht]
      change max (1 - (t : ℝ)) 0 ≤ 1
      exact max_le (by linarith [t.2.1]) zero_le_one
    · rw [Set.indicator_of_notMem h]
      have : q.ρ ω = ⊤ := by
        by_contra hne
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
        exact h ⟨t, ht.symm, t.2.2⟩
      rw [this]
      exact le_rfl

theorem reward_ne_one.{u} (q : GaussianSignStrategy.{u} 1) : q.reward ≠ 1 := by
  have := reward_le_half q
  intro h
  linarith

theorem gaussianSignSup_le_half.{u} : gaussianSignSup.{u} ≤ 1 / 2 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨q, rfl⟩
  exact reward_le_half q

theorem gaussianSignSup_ne_one.{u} : gaussianSignSup.{u} ≠ 1 := by
  have := gaussianSignSup_le_half.{u}
  intro h
  linarith

/-! ## 5. Calibrated puts -/

theorem blackScholesLaw_time_zero (σ K : ℝ) : blackScholesLaw σ K 0 = Measure.dirac K := by
  simp [blackScholesLaw]

theorem blackScholesLaw_volatility_zero (K t : ℝ) :
    blackScholesLaw 0 K t = Measure.dirac K := by
  simp [blackScholesLaw]

/-- Every law has mean `K`, as a martingale started at `K` needs. -/
theorem blackScholesLaw_mean (σ K t : ℝ) (ht : 0 ≤ t) : ∫ x, x ∂blackScholesLaw σ K t = K := by
  rw [blackScholesLaw, integral_map (by fun_prop) (by fun_prop)]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (σ * √t)
  rw [mgf] at h
  have e : ∀ z : ℝ, K * Real.exp (σ * √t * z - σ ^ 2 * t / 2) =
      K * Real.exp (-(σ ^ 2 * t / 2)) * Real.exp (σ * √t * id z) := fun z => by
    rw [mul_assoc K, ← Real.exp_add]; simp only [id]; ring_nf
  simp_rw [e]
  rw [integral_const_mul, h, mul_assoc, ← Real.exp_add]
  have : -(σ ^ 2 * t / 2) + (0 * (σ * √t) + ((1 : NNReal) : ℝ) * (σ * √t) ^ 2 / 2) = 0 := by
    rw [mul_pow, Real.sq_sqrt ht]; push_cast; ring
  rw [this, Real.exp_zero, mul_one]

/-- With volatility `1` and start `1` the law at time `1` is not the point mass at `1`. -/
theorem blackScholesLaw_ne_dirac : blackScholesLaw 1 1 1 ≠ Measure.dirac 1 := by
  intro h
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 : blackScholesLaw 1 1 1 {1} = 0 := by
    rw [blackScholesLaw, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    refine measure_mono_null (t := {1 / 2}) (fun z hz => ?_) (measure_singleton _)
    have hz : (1 : ℝ) * Real.exp (1 * √1 * z - 1 ^ 2 * 1 / 2) = 1 := hz
    rw [one_mul, Real.exp_eq_one_iff, Real.sqrt_one] at hz
    change z = 1 / 2
    linarith
  rw [h] at h1
  simp at h1

/-- Constant paths at the strike, with exercise at a fixed time `t₀`, form a calibrated model when
the volatility is `0`. -/
noncomputable def constantPut.{u} (K T : ℝ) (hK : 0 ≤ K) (t₀ : Set.Icc (0 : ℝ) T) :
    StoppedPutModel.{u} 0 K T where
  toCalibratedMartingale := constantMartingale T K (t₀.2.1.trans t₀.2.2) _ fun t _ =>
    blackScholesLaw_volatility_zero K t
  nonneg := ae_of_all _ fun _ _ => hK
  τ := fun _ => t₀
  isStoppingTime := fun _ => trivial

/-- At horizon `0` a calibrated model exists for every volatility. -/
theorem stoppedPutModel_horizon_zero.{u} (σ K : ℝ) (hK : 0 ≤ K) :
    Nonempty (StoppedPutModel.{u} σ K 0) :=
  ⟨{ toCalibratedMartingale := constantMartingale 0 K le_rfl _ fun t ht => by
        obtain rfl : t = 0 := le_antisymm ht.2 ht.1
        exact blackScholesLaw_time_zero σ K
     nonneg := ae_of_all _ fun _ _ => hK
     τ := fun _ => ⟨0, le_rfl, le_rfl⟩
     isStoppingTime := fun _ => trivial }⟩

/-- A nonnegative stock cannot start at `-1`. -/
theorem not_stoppedPutModel_neg.{u} : ¬ Nonempty (StoppedPutModel.{u} 1 (-1) 1) := by
  rintro ⟨q⟩
  have h := (q.marginal ⟨0, by simp⟩).integral_eq
  rw [blackScholesLaw_mean 1 (-1) 0 le_rfl] at h
  have h0 : 0 ≤ ∫ ω, q.X ⟨0, by simp⟩ ω ∂q.P :=
    integral_nonneg_of_ae (q.nonneg.mono fun ω hω => hω ⟨0, by simp⟩)
  linarith

theorem gain_constantPut.{u} (K T r : ℝ) (hK : 0 ≤ K) (t₀ : Set.Icc (0 : ℝ) T) :
    StoppedPutModel.gain (constantPut.{u} K T hK t₀) r =
      max (K * Real.exp (-r * t₀) - K) 0 - max (K * Real.exp (-r * T) - K) 0 := by
  change (∫ _, max (K * Real.exp (-r * (t₀ : ℝ)) - K) 0 ∂(constantPut.{u} K T hK t₀).P) -
    ∫ _, max (K * Real.exp (-r * T) - K) 0 ∂(constantPut.{u} K T hK t₀).P = _
  rw [integral_const, integral_const, probReal_univ, one_smul, one_smul]

/-- At rate `-1` the strike grows, so stopping the constant stock at time `0` has a nonzero gain. -/
theorem gain_constantPut_ne.{u} :
    StoppedPutModel.gain (constantPut.{u} 1 1 zero_le_one ⟨0, by simp⟩) (-1) ≠ 0 := by
  rw [gain_constantPut]
  have : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  simp only [neg_neg, one_mul, mul_zero, Real.exp_zero, sub_self, max_self, zero_sub]
  rw [max_eq_left (by linarith)]
  intro h
  linarith

/-- The constant stock at `1` with maturity `1` and exercise at time `1/2`. -/
noncomputable def middlePut.{u} : StoppedPutModel.{u} 0 1 1 :=
  constantPut 1 1 zero_le_one ⟨1 / 2, by norm_num, by norm_num⟩

/-- At rate `-1` the exercise at time `1/2` is strictly in the money. -/
theorem earlyExercise_middlePut.{u} :
    StoppedPutModel.earlyExercise middlePut.{u} (-1) = Set.univ := by
  refine Set.eq_univ_of_forall fun ω => ⟨?_, ?_⟩
  · change (1 / 2 : ℝ) < 1
    norm_num
  · change (1 : ℝ) < 1 * Real.exp (- -1 * (1 / 2))
    rw [one_mul, Real.one_lt_exp_iff]
    norm_num

/-- At rate `1` the same exercise is out of the money, so it is not counted. -/
theorem earlyExercise_middlePut_ne.{u} :
    StoppedPutModel.earlyExercise middlePut.{u} 1 ≠ Set.univ := by
  intro h
  have h0 : PUnit.unit ∈ middlePut.{u}.earlyExercise 1 := h ▸ Set.mem_univ _
  have h1 : (1 : ℝ) < 1 * Real.exp (-1 * (1 / 2)) := h0.2
  rw [one_mul, Real.one_lt_exp_iff] at h1
  norm_num at h1

/-- In this model exercise at maturity is in the money, but it is not counted. -/
theorem earlyExercise_maturity_ne.{u} :
    StoppedPutModel.earlyExercise (constantPut.{u} 1 1 zero_le_one ⟨1, by simp⟩) (-1) ≠
      Set.univ := by
  intro h
  exact lt_irrefl (1 : ℝ) (h ▸ Set.mem_univ PUnit.unit :
    PUnit.unit ∈ (constantPut.{u} 1 1 zero_le_one ⟨1, by simp⟩).earlyExercise (-1)).1

/-- All the mass is counted by the scaled time `1/2`. -/
theorem exerciseCDF_middlePut.{u} :
    StoppedPutModel.exerciseCDF middlePut.{u} (-1) (1 / 2) = 1 := by
  have h : {ω | (middlePut.{u}.τ ω : ℝ) ≤ 1 * (1 / 2) ∧ ω ∈ middlePut.{u}.earlyExercise (-1)} =
      Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ⟨?_, earlyExercise_middlePut ▸ Set.mem_univ _⟩
    change (1 / 2 : ℝ) ≤ 1 * (1 / 2)
    norm_num
  rw [StoppedPutModel.exerciseCDF, h, probReal_univ]

/-- Not all of it is counted by the scaled time `1/4`. -/
theorem exerciseCDF_middlePut_ne.{u} :
    StoppedPutModel.exerciseCDF middlePut.{u} (-1) (1 / 4) ≠ 1 := by
  have h : {ω | (middlePut.{u}.τ ω : ℝ) ≤ 1 * (1 / 4) ∧ ω ∈ middlePut.{u}.earlyExercise (-1)} =
      ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    have : (1 / 2 : ℝ) ≤ 1 * (1 / 4) := hω.1
    norm_num at this
  rw [StoppedPutModel.exerciseCDF, h, measureReal_empty]
  exact zero_ne_one

/-- With maturity `0` there is no time to gain anything. -/
theorem premiumSup_horizon_zero.{u} (σ r K : ℝ) (hK : 0 ≤ K) : premiumSup.{u} σ r K 0 = 0 := by
  obtain ⟨q₀⟩ := stoppedPutModel_horizon_zero.{u} σ K hK
  have h : ∀ q : StoppedPutModel.{u} σ K 0, q.gain r = 0 := fun q => by
    have e : ∀ ω, q.τ ω = ⟨0, Set.right_mem_Icc.2 q.horizon_nonneg⟩ := fun ω =>
      Subtype.ext (le_antisymm (q.τ ω).2.2 (q.τ ω).2.1)
    simp only [StoppedPutModel.gain, e, sub_self]
  have : (Set.range fun q : StoppedPutModel.{u} σ K 0 => q.gain r) = {0} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact h q
    · rintro rfl
      exact ⟨q₀, h q₀⟩
  rw [premiumSup, this, csSup_singleton]

theorem premiumSup_horizon_zero_ne.{u} : premiumSup.{u} 1 1 1 0 ≠ 1 := by
  rw [premiumSup_horizon_zero 1 1 1 zero_le_one]
  exact zero_ne_one

/-! ## 6. The parameters -/

theorem switchMass_diagonal (b : ℝ) : switchMass b b = stdCdf (-b) := by
  simp [switchMass]

theorem switchMass_zero_ne : switchMass 0 0 ≠ 1 := by
  rw [switchMass_diagonal, neg_zero]
  exact stdCdf_zero_ne

/-- The three residuals at `(a, b, c) = (0, 1, 0)`, where `d = 1` and `B = Φ(1)`. -/
theorem switchResidual_at : switchResidual (0, 1, 0) =
    (1 / 2 - stdCdf 1, stdPdf 0 - stdPdf 1 - (stdCdf 1 - stdCdf (-1) - 2 * stdPdf 1),
      Real.exp (1 / 2) - 2) := by
  have hB : switchMass 1 0 = stdCdf 1 := by simp [switchMass]
  have h0 := stdCdf_zero
  simp only [switchResidual, hB, neg_zero, h0]
  norm_num
  ring

theorem switchResidual_ne : switchResidual (0, 1, 0) ≠ 0 := by
  rw [switchResidual_at]
  intro h
  have h3 : Real.exp (1 / 2) - 2 = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have h4 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have h5 := Real.exp_one_lt_d9
  rw [h4, show Real.exp (1 / 2) = 2 by linarith] at h5
  norm_num at h5

theorem switchCentre_order :
    0 < switchCentre.1 ∧ switchCentre.1 < switchCentre.2.2 ∧
      switchCentre.2.2 < switchCentre.2.1 := by
  norm_num [switchCentre]

theorem switchCentre_ne : switchCentre ≠ 0 := fun h =>
  switchCentre_order.1.ne' (congrArg Prod.fst h)

theorem switchCentre_mem : switchCentre ∈ switchCube :=
  AmericanPutPremiumCalibratedNearExpiry.switchCentre_mem

theorem zero_not_mem_switchCube : ¬ (0 : ℝ × ℝ × ℝ) ∈ switchCube := by
  norm_num [switchCube, switchCentre, abs_le]

theorem switchPoint_mem : switchPoint ∈ switchCube :=
  AmericanPutPremiumCalibratedNearExpiry.switchPoint_mem

theorem switchPoint_ne : switchPoint ≠ 0 := fun h =>
  zero_not_mem_switchCube (h ▸ switchPoint_mem)

theorem switchA_bounds : 0.333 < switchA ∧ switchA < 0.3331 :=
  AmericanPutPremiumCalibratedNearExpiry.switchA_bounds

theorem switchA_ne : switchA ≠ 0 := by
  have := switchA_bounds.1
  intro h
  norm_num [h] at this

theorem switchB_bounds : 1.3727 < switchB ∧ switchB < 1.3728 :=
  AmericanPutPremiumCalibratedNearExpiry.switchB_bounds

theorem switchB_ne : switchB ≠ 0 := by
  have := switchB_bounds.1
  intro h
  norm_num [h] at this

theorem switchC_bounds : 0.3459 < switchC ∧ switchC < 0.346 :=
  AmericanPutPremiumCalibratedNearExpiry.switchC_bounds

theorem switchC_ne : switchC ≠ 0 := by
  have := switchC_bounds.1
  intro h
  norm_num [h] at this

theorem switchD_bounds : 1.0267 < switchD ∧ switchD < 1.0269 :=
  AmericanPutPremiumCalibratedNearExpiry.switchD_bounds

theorem switchD_ne : switchD ≠ 0 := by
  have := switchD_bounds.1
  intro h
  norm_num [h] at this

/-! ## 7. The tangency root, the late phase and the law -/

/-- For `0 ≤ u ≤ 1/2` the infimum in `tangencyRoot` is attained at a root greater than `1`. -/
theorem tangencyRoot_spec (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    1 < tangencyRoot u ∧ tangencyRoot u ≤ 2 ∧
      Real.exp ((tangencyRoot u ^ 2 - u ^ 2) / 2) =
        1 + tangencyRoot u * (tangencyRoot u - u) :=
  AmericanPutPremiumCalibratedNearExpiry.tangencyRoot_spec u h0 h1

theorem tangencyRoot_zero_ne : tangencyRoot 0 ≠ 1 :=
  (tangencyRoot_spec 0 le_rfl (by norm_num)).1.ne'

theorem lateRate_gt (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : 3 < lateRate u := by
  have hv := (tangencyRoot_spec u h0 h1).1
  have hp : 0 < tangencyRoot u := one_pos.trans hv
  have : 2 < tangencyRoot u + 1 / tangencyRoot u := by
    rw [← sub_pos]
    have e : tangencyRoot u + 1 / tangencyRoot u - 2 =
        (tangencyRoot u - 1) ^ 2 / tangencyRoot u := by
      field_simp
      ring
    rw [e]
    have : 0 < tangencyRoot u - 1 := by linarith
    positivity
  unfold lateRate
  linarith

theorem lateRate_zero_ne : lateRate 0 ≠ 0 := by
  have := lateRate_gt 0 le_rfl (by norm_num)
  intro h
  linarith

theorem lateTime_switchA : lateTime switchA = 1 := by
  simp [lateTime]

theorem lateTime_switchA_ne : lateTime switchA ≠ 0 := by
  rw [lateTime_switchA]; exact one_ne_zero

theorem one_le_lateHorizon : 1 ≤ lateHorizon := by
  have ha := switchA_bounds
  norm_num at ha
  refine Real.one_le_exp (intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_)
  linarith [lateRate_gt u hu.1 (by linarith [hu.2])]

theorem lateHorizon_ne : lateHorizon ≠ 0 := (one_pos.trans_le one_le_lateHorizon).ne'

theorem lateBoundary_one : lateBoundary 1 = switchA :=
  AmericanPutPremiumCalibratedNearExpiry.lateBoundary_one

theorem lateBoundary_one_ne : lateBoundary 1 ≠ 0 := by
  rw [lateBoundary_one]; exact switchA_ne

theorem exerciseLaw_zero : exerciseLaw 0 = 0 := by
  simp [exerciseLaw]

/-- At the switch time `t = 1` the law equals `B = e^{-2cd} Φ(d - c)`. -/
theorem exerciseLaw_switch : exerciseLaw (1 / lateHorizon) = switchMass switchB switchC := by
  have h : lateHorizon * (1 / lateHorizon) = 1 := mul_one_div_cancel lateHorizon_ne
  simp only [exerciseLaw, h, switchMass, switchD]
  norm_num

theorem exerciseLaw_switch_ne : exerciseLaw (1 / lateHorizon) ≠ 0 := by
  rw [exerciseLaw_switch]
  exact (mul_pos (Real.exp_pos _) (stdCdf_pos _)).ne'

/-- The value is less than `1/2`, the probability that a standard normal variable is negative. -/
theorem exerciseValue_lt_half : exerciseValue < 1 / 2 := by
  have ha := switchA_bounds
  have hb := switchB_bounds
  have hd := switchD_bounds
  norm_num at ha hb hd
  have hphi : stdPdf switchB < stdPdf switchA := by
    simp only [stdPdf, gaussianPDFReal]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (by positivity)
    simp only [sub_zero, NNReal.coe_one, mul_one]
    nlinarith
  have hI : 0 ≤ ∫ u in (0 : ℝ)..switchA, lateTime u * stdPdf u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ =>
      mul_nonneg (Real.exp_pos _).le (stdPdf_pos u).le
  have hS := one_pos.trans_le one_le_lateHorizon
  have h1 : 0 < (stdPdf switchA - stdPdf switchB) / (2 * switchD) :=
    div_pos (by linarith) (by linarith)
  have : 0 < 1 / lateHorizon * ((stdPdf switchA - stdPdf switchB) / (2 * switchD) +
      ∫ u in (0 : ℝ)..switchA, lateTime u * stdPdf u) :=
    mul_pos (by positivity) (by linarith)
  unfold exerciseValue
  linarith

theorem exerciseValue_ne_half : exerciseValue ≠ 1 / 2 := exerciseValue_lt_half.ne

end AmericanPutPremiumCalibratedNearExpiry.Sanity
