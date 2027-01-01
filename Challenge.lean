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
# The limiting exercise law at the largest calibrated American put premium

Statements only. Sections 1 to 4 hold the definitions and section 5 the theorems.

All filtrations satisfy the usual conditions and may carry extra information. Martingales are
càdlàg. Only one-time laws are prescribed. The strike equals the initial stock price `K`, and the
interest rate `r` and the volatility `σ` are positive constants.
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

/-! ## 5. The theorems -/

/-- **The parameters.** The three equations have exactly one solution `(a, b, c)` in the closed cube
of radius `10⁻¹¹` in the maximum norm around
`(0.333018772666695, 1.372764011339297, 0.345949399965066)`, and `switchPoint` is that solution. -/
theorem switch_equations_unique_root :
    (∃! p : ℝ × ℝ × ℝ, p ∈ switchCube ∧ switchResidual p = 0) ∧
      switchPoint ∈ switchCube ∧ switchResidual switchPoint = 0 := by
  sorry

/-- **The exercise law is well defined.**

1. For `0 ≤ u ≤ a` the equation `e^{(v² - u²)/2} = 1 + v (v - u)` has exactly one root `v > 1`, and
   `tangencyRoot u` is that root.
2. The rate `h` is continuous on `[0, a]`, so the integral in `t(u)` is a true integral.
3. `t` is strictly decreasing and maps `[0, a]` bijectively onto `[1, S]`, with `S > 1`, and
   `lateBoundary` is its inverse on `[1, S]`.
4. `F` satisfies the three displayed formulas, the last one also at `t = 1`.
5. `F` is continuous and nondecreasing on `[0, 1]`, with `F(0) = 0` and `F(1) = 1/2`. -/
theorem exercise_law_well_defined :
    (∀ u ∈ Set.Icc 0 switchA,
      (∃! v : ℝ, 1 < v ∧ Real.exp ((v ^ 2 - u ^ 2) / 2) = 1 + v * (v - u)) ∧
        1 < tangencyRoot u ∧
        Real.exp ((tangencyRoot u ^ 2 - u ^ 2) / 2) =
          1 + tangencyRoot u * (tangencyRoot u - u)) ∧
      ContinuousOn lateRate (Set.Icc 0 switchA) ∧
      1 < lateHorizon ∧
      StrictAntiOn lateTime (Set.Icc 0 switchA) ∧
      Set.BijOn lateTime (Set.Icc 0 switchA) (Set.Icc 1 lateHorizon) ∧
      (∀ t ∈ Set.Icc 1 lateHorizon,
        lateBoundary t ∈ Set.Icc 0 switchA ∧ lateTime (lateBoundary t) = t) ∧
      exerciseLaw 0 = 0 ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, exerciseLaw (t / lateHorizon) =
        Real.exp (-2 * switchC * switchD) * stdCdf (switchD * √t - switchC / √t)) ∧
      (∀ t ∈ Set.Icc 1 lateHorizon,
        exerciseLaw (t / lateHorizon) = stdCdf (-lateBoundary t)) ∧
      ContinuousOn exerciseLaw (Set.Icc 0 1) ∧
      MonotoneOn exerciseLaw (Set.Icc 0 1) ∧
      exerciseLaw 1 = 1 / 2 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end AmericanPutPremiumCalibratedNearExpiry
