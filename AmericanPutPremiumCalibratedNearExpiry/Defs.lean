/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag

/-!
# Definitions: calibrated models, the Gaussian problem and the exercise law

1. Filtered martingale models on a finite horizon with every one-time law prescribed.
2. The Gaussian problem: stops after which the martingale is never positive again.
3. American puts in models matching every Black–Scholes European price.
4. The explicit exercise law `F` and its integral `C`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## 1. Filtered models with prescribed one-time laws -/

/-- The usual conditions: the filtration `𝓕` is right-continuous, and each `𝓕 i` contains every
set of `P`-outer measure zero (so `P` is complete). Mathlib's `𝓕.rightCont` is
`i ↦ ⨅ j > i, 𝓕 j` at times that are limits from the right and `𝓕 i` at the others, such as the
last time of a closed interval. -/
structure UsualConditions.{v, u} {ι : Type v} [PartialOrder ι] {Ω : Type u}
    {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop where
  rightContinuous : 𝓕.rightCont ≤ 𝓕
  complete : ∀ (i : ι) (s : Set Ω), P s = 0 → MeasurableSet[𝓕 i] s

/-- A martingale `X` on the time interval `[0, T]` whose law at each time `t` is `ν t`. The
probability space and the filtration are part of the model, so the filtration may carry more
information than `X`. It satisfies the usual conditions, and almost every path is càdlàg. Only
one-time laws are prescribed, never joint laws. -/
structure CalibratedMartingale.{u} (T : ℝ) (ν : ℝ → Measure ℝ) where
  horizon_nonneg : 0 ≤ T
  Ω : Type u
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ
  usual : UsualConditions 𝓕 P
  X : Set.Icc (0 : ℝ) T → Ω → ℝ
  martingale : Martingale X 𝓕 P
  cadlag : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω
  marginal : ∀ t : Set.Icc (0 : ℝ) T, HasLaw (X t) (ν t) P

/-! ## 2. The Gaussian problem -/

/-- An admissible pair of the Gaussian problem on the time interval `[0, S]`: a càdlàg martingale
`X` with `X t ∼ N(0, t)` for every `t` (so `X 0 = 0` almost surely), and a stopping time `ρ` with
values in `[0, S] ∪ {∞}` such that, almost surely, `X t ≤ 0` for all `t ∈ [ρ, S]` whenever `ρ` is
finite. The value `⊤` stands for `∞`. The theorems use `S = 1`. -/
structure GaussianSignStrategy.{u} (S : ℝ) extends
    CalibratedMartingale.{u} S (fun t => gaussianReal 0 t.toNNReal) where
  ρ : Ω → WithTop (Set.Icc (0 : ℝ) S)
  isStoppingTime : IsStoppingTime 𝓕 ρ
  sign : ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ) S, ρ ω ≤ t → X t ω ≤ 0

/-- The time left `(S - ρ)⁺` at a stop `ρ ∈ [0, S] ∪ {∞}`, with value `0` at `ρ = ∞`. -/
noncomputable def timeLeft (S : ℝ) (ρ : WithTop (Set.Icc (0 : ℝ) S)) : ℝ :=
  WithTop.recTopCoe 0 (fun t => max (S - (t : ℝ)) 0) ρ

/-- The reward `J = E[(S - ρ)⁺]`, where `ρ = ∞` earns zero. -/
noncomputable def GaussianSignStrategy.reward.{u} {S : ℝ} (q : GaussianSignStrategy.{u} S) : ℝ :=
  ∫ ω, timeLeft S (q.ρ ω) ∂q.P

/-- The distribution function `P(ρ ≤ s)` of the stop. The mass at `ρ = ∞` is never counted. -/
noncomputable def GaussianSignStrategy.stopCDF.{u} {S : ℝ} (q : GaussianSignStrategy.{u} S)
    (s : ℝ) : ℝ :=
  q.P.real {ω | ∃ t : Set.Icc (0 : ℝ) S, q.ρ ω = t ∧ (t : ℝ) ≤ s}

/-- `c_* = sup J`, the supremum of the reward over all admissible pairs on `[0, 1]`. -/
noncomputable def gaussianSignSup.{u} : ℝ :=
  sSup (Set.range fun q : GaussianSignStrategy.{u} 1 => q.reward)

/-! ## 3. American puts in fully calibrated models -/

/-- The Black–Scholes law of the discounted stock at time `t` when it starts at `K`: the law of
`K exp(σ √t Z - σ² t / 2)` with `Z` standard normal. -/
noncomputable def blackScholesLaw (σ K t : ℝ) : Measure ℝ :=
  (gaussianReal 0 1).map fun z => K * Real.exp (σ * √t * z - σ ^ 2 * t / 2)

/-- A calibrated model with an exercise strategy: a nonnegative càdlàg martingale `X` on `[0, T]`,
the discounted stock, whose law at every time `t` is the Black–Scholes law started at `K` (so
`X 0 = K` almost surely), and a stopping time `τ` with `0 ≤ τ ≤ T`. The strike is also `K`. -/
structure StoppedPutModel.{u} (σ K T : ℝ) extends
    CalibratedMartingale.{u} T (blackScholesLaw σ K) where
  nonneg : ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ) T, 0 ≤ X t ω
  τ : Ω → Set.Icc (0 : ℝ) T
  isStoppingTime : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop (Set.Icc (0 : ℝ) T))

/-- The early exercise gain
`G_T = E[(K e^{-rτ} - X_τ)⁺] - E[(K e^{-rT} - X_T)⁺]` of a strategy, at interest rate `r`. -/
noncomputable def StoppedPutModel.gain.{u} {σ K T : ℝ} (q : StoppedPutModel.{u} σ K T)
    (r : ℝ) : ℝ :=
  (∫ ω, max (K * Real.exp (-r * (q.τ ω : ℝ)) - q.X (q.τ ω) ω) 0 ∂q.P) -
    ∫ ω, max (K * Real.exp (-r * T) - q.X ⟨T, Set.right_mem_Icc.2 q.horizon_nonneg⟩ ω) 0 ∂q.P

/-- The strictly in-the-money exercises before maturity: `τ < T` and `X_τ < K e^{-rτ}`. -/
def StoppedPutModel.earlyExercise.{u} {σ K T : ℝ} (q : StoppedPutModel.{u} σ K T) (r : ℝ) :
    Set q.Ω :=
  {ω | (q.τ ω : ℝ) < T ∧ q.X (q.τ ω) ω < K * Real.exp (-r * (q.τ ω : ℝ))}

/-- `F_T(s) = P(τ ≤ T s, τ < T, X_τ < K e^{-rτ})`, the distribution function of `τ / T` that counts
only strictly in-the-money exercises before maturity. -/
noncomputable def StoppedPutModel.exerciseCDF.{u} {σ K T : ℝ} (q : StoppedPutModel.{u} σ K T)
    (r s : ℝ) : ℝ :=
  q.P.real {ω | (q.τ ω : ℝ) ≤ T * s ∧ ω ∈ q.earlyExercise r}

/-- `e_high(T)`, the supremum of the gain over all calibrated models and all stopping times. -/
noncomputable def premiumSup.{u} (σ r K T : ℝ) : ℝ :=
  sSup (Set.range fun q : StoppedPutModel.{u} σ K T => q.gain r)

/-! ## 4. The explicit exercise law -/

/-- The standard normal density `φ`. -/
noncomputable def stdPdf (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- The standard normal distribution function `Φ`. -/
noncomputable def stdCdf (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- `B = e^{-2cd} Φ(d - c)` with `d = b - c`. -/
noncomputable def switchMass (b c : ℝ) : ℝ :=
  Real.exp (-2 * c * (b - c)) * stdCdf (b - c - c)

/-- The left sides minus the right sides of the three equations for `(a, b, c)`, in order. With
`d = b - c` and `B = e^{-2cd} Φ(d - c)` the equations are `Φ(-a) = B`,
`φ(a) - φ(b) = (B - Φ(-b)) / d + 2 (c B - φ(b))` and `e^{(b² - a²)/2} = 1 + b (b - a)`. -/
noncomputable def switchResidual (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  (stdCdf (-a) - switchMass b c,
    stdPdf a - stdPdf b -
      ((switchMass b c - stdCdf (-b)) / (b - c) + 2 * (c * switchMass b c - stdPdf b)),
    Real.exp ((b ^ 2 - a ^ 2) / 2) - (1 + b * (b - a)))

/-- The centre of the cube that contains the parameters `(a, b, c)`. -/
noncomputable def switchCentre : ℝ × ℝ × ℝ :=
  (0.333018772666695, 1.372764011339297, 0.345949399965066)

/-- The closed cube of radius `10⁻¹¹` in the maximum norm around `switchCentre`. -/
def switchCube : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1 - switchCentre.1| ≤ 1 / 10 ^ 11 ∧ |p.2.1 - switchCentre.2.1| ≤ 1 / 10 ^ 11 ∧
    |p.2.2 - switchCentre.2.2| ≤ 1 / 10 ^ 11}

open scoped Classical in
/-- The parameters `(a, b, c)`: the solution of the three equations in the cube. The theorem
`switch_equations_unique_root` states that there is exactly one. Without a solution the definition
would return the centre of the cube, a case that the theorem rules out. -/
noncomputable def switchPoint : ℝ × ℝ × ℝ :=
  if h : ∃ p : ℝ × ℝ × ℝ, p ∈ switchCube ∧ switchResidual p = 0 then h.choose else switchCentre

/-- The parameter `a`. -/
noncomputable def switchA : ℝ := switchPoint.1

/-- The parameter `b`. -/
noncomputable def switchB : ℝ := switchPoint.2.1

/-- The parameter `c`. -/
noncomputable def switchC : ℝ := switchPoint.2.2

/-- The parameter `d = b - c`. -/
noncomputable def switchD : ℝ := switchB - switchC

/-- `η(u)`, the root `v > 1` of `e^{(v² - u²)/2} = 1 + v (v - u)`. It is written as an infimum. The
theorem `exercise_law_well_defined` states that there is exactly one root for `0 ≤ u ≤ a`. -/
noncomputable def tangencyRoot (u : ℝ) : ℝ :=
  sInf {v | 1 < v ∧ Real.exp ((v ^ 2 - u ^ 2) / 2) = 1 + v * (v - u)}

/-- `h(u) = 2 (η(u) + 1 / η(u) - u)`. -/
noncomputable def lateRate (u : ℝ) : ℝ := 2 * (tangencyRoot u + 1 / tangencyRoot u - u)

/-- `t(u) = exp (∫_u^a h(z) dz)`, for `0 ≤ u ≤ a`. -/
noncomputable def lateTime (u : ℝ) : ℝ := Real.exp (∫ z in u..switchA, lateRate z)

/-- `S = t(0)`. -/
noncomputable def lateHorizon : ℝ := lateTime 0

/-- `u(t)`, the inverse of `u ↦ t(u)` on `[1, S]`, written as the largest `u ∈ [0, a]` with
`t ≤ t(u)`. The theorem `exercise_law_well_defined` states that it is the inverse. -/
noncomputable def lateBoundary (t : ℝ) : ℝ := sSup {u | u ∈ Set.Icc 0 switchA ∧ t ≤ lateTime u}

/-- The exercise law `F` on `[0, 1]`, with remaining mass `1/2` at infinity. With `t = S s`, it is
`F(s) = 0` at `t = 0`, `F(s) = e^{-2cd} Φ(d √t - c / √t)` for `0 < t ≤ 1`, and
`F(s) = Φ(-u(t))` for `1 < t ≤ S`. -/
noncomputable def exerciseLaw (s : ℝ) : ℝ :=
  let t := lateHorizon * s
  if t ≤ 0 then 0
  else if t ≤ 1 then
    Real.exp (-2 * switchC * switchD) * stdCdf (switchD * √t - switchC / √t)
  else stdCdf (-lateBoundary t)

/-- `C = 1/2 - (1/S) ((φ(a) - φ(b)) / (2d) + ∫_0^a t(u) φ(u) du)`. -/
noncomputable def exerciseValue : ℝ :=
  1 / 2 - 1 / lateHorizon * ((stdPdf switchA - stdPdf switchB) / (2 * switchD) +
    ∫ u in (0 : ℝ)..switchA, lateTime u * stdPdf u)

end AmericanPutPremiumCalibratedNearExpiry
