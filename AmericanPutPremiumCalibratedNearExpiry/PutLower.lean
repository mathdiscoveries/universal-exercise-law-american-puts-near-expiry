/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Transfer
public import AmericanPutPremiumCalibratedNearExpiry.PutLowerAux2
public import AmericanPutPremiumCalibratedNearExpiry.Primal
public import AmericanPutPremiumCalibratedNearExpiry.Dual

/-!
# Optimal Gaussian pair and the lower bound for the put premium

The marked family for the normal laws gives a pair on `[0, 1]` whose stop has the distribution
function `exerciseLaw` and whose reward is `exerciseValue`. Transferred to the rescaled lognormal
laws, it gives, for `σ, r, K > 0` and small `T > 0`, put models whose gain divided by `r K T` is at
least `exerciseValue - O(√T)`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem putGauss_map {S t : ℝ} (hS : 0 < S) :
    (gaussianReal 0 (S / 1 * t).toNNReal).map (fun x => 0 + -(1 / √S) * x) =
      gaussianReal 0 t.toNNReal := by
  simp only [zero_add]
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  refine NNReal.eq ?_
  have h1 : (-(1 / √S)) ^ 2 = 1 / S := by
    rw [neg_sq, div_pow, one_pow, Real.sq_sqrt hS.le]
  rw [NNReal.coe_mul, NNReal.coe_mk, h1, Real.coe_toNNReal', Real.coe_toNNReal', div_one,
    mul_max_of_nonneg _ _ (by positivity), mul_zero]
  congr 1
  field_simp

/-- A pair on `[0, 1]` with reward `exerciseValue` whose stop has distribution function
`exerciseLaw`. -/
theorem gauss_optimiser.{u} : ∃ q : GaussianSignStrategy.{u} 1, q.reward = exerciseValue ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, q.stopCDF s = exerciseLaw s := by
  have hS : 0 < lateHorizon := one_pos.trans lateHorizon_gt
  obtain ⟨α, hα, hαm⟩ := exists_primal
  obtain ⟨m, ρ, hρ, hpos, hmass⟩ := realise.{u} hα
  let e := putScale hS one_pos
  let m0 : CalibratedMartingale.{u} 1 (fun t => gaussianReal 0 t.toNNReal) :=
    putAffine m zero_le_one e 0 (-(1 / √lateHorizon)) fun t => putGauss_map hS
  let ρ' : m0.Ω → WithTop (Set.Icc (0 : ℝ) 1) := fun ω => WithTop.map e.symm (ρ ω)
  have hρ' : IsStoppingTime m0.𝓕 ρ' := fun t => by
    have h1 : {ω | ρ' ω ≤ t} = {ω | ρ ω ≤ e t} := Set.ext fun ω => putMap_le e _ _
    rw [h1]
    exact hρ (e t)
  have hsign : ∀ᵐ ω ∂m0.P, ∀ t : Set.Icc (0 : ℝ) 1, ρ' ω ≤ t → m0.X t ω ≤ 0 := by
    have hpos' : ∀ᵐ ω ∂m0.P, ∀ t : Set.Icc (0 : ℝ) lateHorizon, ρ ω ≤ t → 0 ≤ m.X t ω := hpos
    filter_upwards [hpos'] with ω hω t ht
    have h1 := hω (e t) ((putMap_le e (ρ ω) t).1 ht)
    change 0 + -(1 / √lateHorizon) * m.X (e t) ω ≤ 0
    have := mul_nonneg (by positivity : 0 ≤ 1 / √lateHorizon) h1
    linarith
  let q : GaussianSignStrategy.{u} 1 :=
    { m0 with ρ := ρ', isStoppingTime := hρ', sign := hsign }
  have hcdf : ∀ s ∈ Set.Icc (0 : ℝ) 1, q.stopCDF s = exerciseLaw s := fun s hs => by
    have h1 := hmass (e ⟨s, hs⟩)
    rw [hαm _ (e ⟨s, hs⟩).2, putScale_apply, div_one] at h1
    rw [exerciseLaw_eq_massLaw, ← h1]
    change m.P.real _ = m.P.real _
    congr 1
    ext ω
    exact (putStop_set (ρ' ω) ⟨s, hs⟩).trans (putMap_le e _ _)
  refine ⟨q, ?_, hcdf⟩
  have h1 := (putTimeLeft_integral m0.P zero_le_one fun t => m0.𝓕.le _ _ (hρ' t)).2
  have h2 : q.reward = ∫ u in (0 : ℝ)..1, massLaw (lateHorizon * u) := by
    refine Eq.trans h1 (intervalIntegral.integral_congr fun u hu => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact (hcdf u hu).trans (exerciseLaw_eq_massLaw u)
  rw [h2, intervalIntegral.integral_comp_mul_left (fun t => massLaw t) hS.ne', mul_zero, mul_one,
    integral_massLaw, smul_eq_mul]
  field_simp

/-- There is a calibrated put model for all positive parameters. -/
theorem put_nonempty.{u} (σ K T : ℝ) (hσ : 0 < σ) (hK : 0 < K) (hT : 0 < T) :
    Nonempty (StoppedPutModel.{u} σ K T) := by
  have h := zero_family hT (show 0 < σ * √(T / T) by positivity)
  exact ⟨(putGain_exists hσ one_pos hK hT hT h).choose⟩

/-- For small maturities some calibrated put model has gain at least
`(exerciseValue - A √T) r K T`. -/
theorem put_lower.{u} (σ r K : ℝ) (hσ : 0 < σ) (hr : 0 < r) (hK : 0 < K) :
    ∃ A T₀ : ℝ, 0 < A ∧ 0 < T₀ ∧ ∀ T ∈ Set.Ioo (0 : ℝ) T₀, ∃ q : StoppedPutModel.{u} σ K T,
      exerciseValue - A * √T ≤ q.gain r / (r * K * T) := by
  have hS1 := lateHorizon_gt
  have hS : 0 < lateHorizon := one_pos.trans hS1
  obtain ⟨C, ε₀, hC, hε₀, hloss⟩ := putLoss_small
  obtain ⟨α, hα, hαm⟩ := exists_primal
  set S := lateHorizon with hSdef
  have hs0 : 0 < √S := Real.sqrt_pos.2 hS
  have hs1 : 1 ≤ √S := Real.one_le_sqrt.2 hS1.le
  set V := exerciseValue with hV
  let t₀ := min 1 (min (1 / σ) (ε₀ / σ))
  have ht₀ : 0 < t₀ := by positivity
  refine ⟨(r + 10 * σ) * |V| + C * (σ + r * √S / σ), t₀ ^ 2, by positivity, by positivity,
    fun T hT => ?_⟩
  have hT0 := hT.1
  have hx0 : 0 < √T := Real.sqrt_pos.2 hT0
  have hxt : √T < t₀ := (Real.sqrt_lt' ht₀).2 hT.2
  have hxx : √T * √T = T := Real.mul_self_sqrt hT0.le
  have hx1 : √T < 1 := hxt.trans_le (min_le_left _ _)
  have hx2 : σ * √T < 1 := by
    have := hxt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ hσ] at this
    linarith
  have hx3 : σ * √T < ε₀ := by
    have := hxt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hσ] at this
    linarith
  have hεeq : σ * √(T / S) = σ * √T / √S := by rw [Real.sqrt_div hT0.le]; ring
  set ε := σ * √(T / S) with hεdef
  have hε : 0 < ε := by positivity
  have hεle : ε ≤ σ * √T := by
    rw [hεeq]
    exact div_le_self (by positivity) hs1
  have hεS : ε ≤ 1 / √S := by
    rw [hεeq]
    gcongr
  obtain ⟨α', hα', hmass⟩ := transfer hS hα hε hεS
  obtain ⟨q, hq⟩ := putGain_exists.{u} hσ hr hK hT0 hS hα'
  refine ⟨q, ?_⟩
  set q0 := Real.exp (-10 * √S * ε) with hq0
  have hcont : ContinuousOn (fun t => (α' t).real Set.univ) (Set.Icc 0 S) := by
    have := hα'.weak_mark (BoundedContinuousFunction.const ℝ 1)
    simpa using this
  have hint : q0 * (S * V) ≤ ∫ t in (0 : ℝ)..S, (α' t).real Set.univ := by
    rw [← integral_massLaw, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hS.le ?_ ?_ fun t ht => ?_
    · exact (massLaw_continuousOn.intervalIntegrable_of_Icc hS.le).const_mul q0
    · exact hcont.intervalIntegrable_of_Icc hS.le
    · rw [← hαm t ht]
      exact hmass t ht
  have hθ := hloss ε ⟨hε, hεle.trans_lt hx3⟩ (r * T / ε) (by positivity)
  have hθ' : r * T / ε = r * √S / σ * √T := by
    rw [hεeq]
    nth_rw 1 [← hxx]
    field_simp
  have hbad : (lossLaw ε S).real (Set.Ico 0 (r * T / ε)) ≤ C * (σ + r * √S / σ) * √T := by
    refine hθ.trans ?_
    rw [hθ', mul_assoc C, add_mul]
    gcongr
  have hexp : V - (r + 10 * σ) * |V| * √T ≤ Real.exp (-r * T) * q0 * V := by
    have e1 : Real.exp (-r * T) * q0 = Real.exp (-(r * T + 10 * (σ * √T))) := by
      rw [hq0, ← Real.exp_add, hεeq]
      congr 1
      field_simp
      ring
    rw [e1]
    set x := r * T + 10 * (σ * √T) with hx
    have hx0' : 0 ≤ x := by positivity
    have hxle : x ≤ (r + 10 * σ) * √T := by
      have : r * T ≤ r * √T := by
        have : T ≤ √T := by nlinarith
        gcongr
      rw [hx]
      linarith
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : V * (1 - Real.exp (-x)) ≤ |V| * x :=
      mul_le_mul (le_abs_self V) (by linarith) (by linarith) (abs_nonneg V)
    have h4 := mul_le_mul_of_nonneg_left hxle (abs_nonneg V)
    linarith
  have hden : 0 < r * K * T := by positivity
  rw [le_div_iff₀ hden]
  refine le_trans ?_ hq
  have hE := Real.exp_pos (-r * T)
  have h5 : Real.exp (-r * T) * q0 * V ≤
      Real.exp (-r * T) * (1 / S * ∫ t in (0 : ℝ)..S, (α' t).real Set.univ) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hE.le
    calc q0 * V = 1 / S * (q0 * (S * V)) := by field_simp
      _ ≤ _ := by gcongr
  calc (V - ((r + 10 * σ) * |V| + C * (σ + r * √S / σ)) * √T) * (r * K * T)
      ≤ (Real.exp (-r * T) * (1 / S * ∫ t in (0 : ℝ)..S, (α' t).real Set.univ) -
          (lossLaw ε S).real (Set.Ico 0 (r * T / ε))) * (r * K * T) := by
        refine mul_le_mul_of_nonneg_right ?_ hden.le
        linarith
    _ = _ := by ring

end AmericanPutPremiumCalibratedNearExpiry
