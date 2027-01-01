/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Instances
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Auxiliary curves, marked families and the dual certificate

Loss coordinates are used throughout: `Y t = -√S W (t / S)` on `[0, S]`, with `S = lateHorizon`.
Positive values are favourable for a put.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- The density at `y` of the centred normal law with variance `t`, for `t > 0`. -/
noncomputable def gaussDensity (t y : ℝ) : ℝ := stdPdf (y / √t) / √t

/-- `B_t = e^{-2cd} Φ(d √t - c / √t)`, the exercised mass at time `0 < t ≤ 1`. -/
noncomputable def lineMass (t : ℝ) : ℝ :=
  Real.exp (-2 * switchC * switchD) * stdCdf (switchD * √t - switchC / √t)

/-- The exercised mass `m_*(t)` on `[0, S]`, so that `exerciseLaw s = massLaw (S s)`. -/
noncomputable def massLaw (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then lineMass t else stdCdf (-lateBoundary t)

/-- The moving edge `R(t)`: the line `c + d t` up to time `1`, then `√t η(u(t))`. -/
noncomputable def upperEdge (t : ℝ) : ℝ :=
  if t ≤ 1 then switchC + switchD * t else √t * tangencyRoot (lateBoundary t)

/-- The lower edge `L(t) = √t u(t)` of the late phase `1 ≤ t ≤ S`. -/
noncomputable def lowerEdge (t : ℝ) : ℝ := √t * lateBoundary t

/-- The call function `k ↦ ∫ (y - k)⁺ dm(y)` of a measure on the line. -/
noncomputable def call (m : Measure ℝ) (k : ℝ) : ℝ := ∫ y, max (y - k) 0 ∂m

/-! ### Early phase in closed form -/

/-- The frozen density `q(y)`, equal to the normal density with variance `(y - c) / d` at `y > c`,
and `0` for `y ≤ c`. -/
noncomputable def frozenDensity (y : ℝ) : ℝ :=
  if y ≤ switchC then 0 else gaussDensity ((y - switchC) / switchD) y

/-- `∫_c^{c + d t} q`, equal to `B_t - Φ(-(c + d t) / √t)` for `t > 0`. -/
noncomputable def frozenMass (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else lineMass t - stdCdf (-((switchC + switchD * t) / √t))

/-- `∫_c^{c + d t} y q(y) dy`, in closed form for `t > 0`. -/
noncomputable def frozenMoment (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    frozenMass t / switchD +
      2 * (switchC * lineMass t - √t * stdPdf ((switchC + switchD * t) / √t))

/-- `D_t(y) = p_t(y) - q(y)`. -/
noncomputable def earlyGap (t y : ℝ) : ℝ := gaussDensity t y - frozenDensity y

/-- `M(t, x) = ∫_x^{c + d t} D_t`, in closed form. -/
noncomputable def earlyM (t x : ℝ) : ℝ :=
  stdCdf ((switchC + switchD * t) / √t) - stdCdf (x / √t) - frozenMass t +
    frozenMass ((x - switchC) / switchD)

/-- `Q(t, x) = ∫_x^{c + d t} (y - x) D_t(y) dy`, in closed form. -/
noncomputable def earlyQ (t x : ℝ) : ℝ :=
  √t * (stdPdf (x / √t) - stdPdf ((switchC + switchD * t) / √t)) - frozenMoment t +
    frozenMoment ((x - switchC) / switchD) - x * earlyM t x

/-- Half the difference at `x` between the tangent to `p_t` at `R(t) = c + d t` and `p_t`. -/
noncomputable def earlyE (t x : ℝ) : ℝ :=
  (gaussDensity t (switchC + switchD * t) -
      (switchC + switchD * t) / t * gaussDensity t (switchC + switchD * t) *
        (x - (switchC + switchD * t)) -
    gaussDensity t x) / 2

/-- The potential moved by the redistribution on `(A t, B t)`: the difference between `Q(t, ·)` and
its tangent at `B t`, and `0` off the interval. -/
noncomputable def redistributed (A B : ℝ → ℝ) (t x : ℝ) : ℝ :=
  open scoped Classical in
  if x ∈ Set.Ioo (A t) (B t) then earlyQ t x - earlyQ t (B t) - earlyM t (B t) * (B t - x) else 0

/-- Endpoints `A t ≤ B t` of the redistribution interval at the times `0 < t ≤ 1`, with `A t = B t`
when nothing is moved. The two balance equations say that `D_t` has zero mass and zero first moment
on `(A t, B t)`. The last two fields say that the moved potential increases, at most at the rate
`p_t / 2` of the full normal law. -/
structure Redistribution (A B : ℝ → ℝ) : Prop where
  nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ A t
  le : ∀ t ∈ Set.Ioc (0 : ℝ) 1, A t ≤ B t
  le_edge : ∀ t ∈ Set.Ioc (0 : ℝ) 1, B t ≤ switchC + switchD * t
  mass : ∀ t ∈ Set.Ioc (0 : ℝ) 1, earlyM t (A t) = earlyM t (B t)
  moment : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    earlyQ t (A t) = earlyQ t (B t) + earlyM t (B t) * (B t - A t)
  gap_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioo 0 (switchC + switchD * t),
    y ∉ Set.Ioo (A t) (B t) → 0 ≤ earlyGap t y
  trivial_early : ∀ t ∈ Set.Ioc (0 : ℝ) 0.45, A t = B t
  left_one : A 1 = switchA
  right_one : B 1 = switchB
  moved_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ redistributed A B t x
  moved_mono : ∀ s v : ℝ, 0 < s → s ≤ v → v ≤ 1 → ∀ x : ℝ,
    redistributed A B s x ≤ redistributed A B v x
  moved_le : ∀ s v : ℝ, 0 < s → s ≤ v → v ≤ 1 → ∀ x : ℝ,
    redistributed A B v x - redistributed A B s x ≤ ∫ z in s..v, gaussDensity z x / 2

/-! ### Laws of the rescaled lognormal loss -/

/-- The law of `(1 - exp (ε √t Z - ε² t / 2)) / ε`, with `Z` standard normal. -/
noncomputable def lossLaw (ε t : ℝ) : Measure ℝ :=
  (gaussianReal 0 1).map fun z => (1 - Real.exp (ε * √t * z - ε ^ 2 * t / 2)) / ε

/-- For `ε > 0` and `t > 0`, half of `(1 - ε k)²` times the density of `lossLaw ε t` at
`k < 1 / ε`, and `0` for `k ≥ 1 / ε`. -/
noncomputable def lossRate (ε t k : ℝ) : ℝ :=
  if 1 ≤ ε * k then 0 else
    (1 - ε * k) / 2 * (stdPdf ((-Real.log (1 - ε * k) / ε - ε * t / 2) / √t) / √t)

/-! ### Marked families of laws -/

/-- A family of probability laws `μ t` on `[0, T]` with sub-measures `α t`, the marked part, that a
martingale with increasing marks can realise. In the field `step`, `J` is the mass marked between
`s` and `v`. The mass, moment and call conditions say that for `v - s ≤ δ` the two groups present
at time `s` increase in convex order: `α s` to `α v - J`, and `μ s - α s` to `(μ v - α v) + J`. -/
structure MarkFamily (T : ℝ) (μ α : ℝ → Measure ℝ) : Prop where
  horizon_pos : 0 < T
  prob : ∀ t ∈ Set.Icc 0 T, IsProbabilityMeasure (μ t)
  le : ∀ t ∈ Set.Icc 0 T, α t ≤ μ t
  supp : ∀ t ∈ Set.Icc 0 T, α t (Set.Iio 0) = 0
  sq_integrable : ∀ t ∈ Set.Icc 0 T, Integrable (fun y : ℝ => y ^ 2) (μ t)
  sq_continuous : ContinuousOn (fun t => ∫ y, y ^ 2 ∂μ t) (Set.Icc 0 T)
  mean : ∀ t ∈ Set.Icc 0 T, ∫ y, y ∂μ t = ∫ y, y ∂μ 0
  weak : ∀ f : BoundedContinuousFunction ℝ ℝ,
    ContinuousOn (fun t => ∫ y, f y ∂μ t) (Set.Icc 0 T)
  weak_mark : ∀ f : BoundedContinuousFunction ℝ ℝ,
    ContinuousOn (fun t => ∫ y, f y ∂α t) (Set.Icc 0 T)
  step : ∃ δ : ℝ, 0 < δ ∧ ∀ s v : ℝ, 0 ≤ s → s ≤ v → v ≤ T → v - s ≤ δ →
    ∃ J : Measure ℝ, J ≤ α v ∧ (α v).real Set.univ = (α s).real Set.univ + J.real Set.univ ∧
      ∫ y, y ∂α v = ∫ y, y ∂α s + ∫ y, y ∂J ∧
      ∀ k : ℝ, call (α s) k + call J k ≤ call (α v) k ∧
        call (α v) k - call (α s) k - call J k ≤ call (μ v) k - call (μ s) k

/-- The dyadic times `T k / 2 ^ n` with `k ≤ 2 ^ n`. -/
def dyadicTimes (T : ℝ) : Set ℝ := {t | ∃ n k : ℕ, k ≤ 2 ^ n ∧ t = T * k / 2 ^ n}

/-! ### Models seen at fixed times -/

/-- What the upper bound uses of a model: an integrable process `Y` on `[0, S]`, increasing marks
`H`, and Jensen's inequality on marked paths. -/
structure MarkedModel.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ → Ω → ℝ)
    (H : ℝ → Set Ω) : Prop where
  integrable : ∀ t ∈ Set.Icc 0 lateHorizon, Integrable (Y t) P
  measurableSet : ∀ t ∈ Set.Icc 0 lateHorizon, MeasurableSet (H t)
  mono : ∀ s v : ℝ, 0 ≤ s → s ≤ v → v ≤ lateHorizon → H s ⊆ H v
  jensen : ∀ s v : ℝ, 0 ≤ s → s ≤ v → v ≤ lateHorizon → ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f →
    (∃ K, LipschitzWith K f) → ∫ ω in H s, f (Y s ω) ∂P ≤ ∫ ω in H s, f (Y v ω) ∂P

/-- The three properties of the laws of `Y` that the stability estimate uses: upper tails at
`y ≥ 0` for `0 < t ≤ S` within `C₀ ε` of those of the centred normal laws, mass at most `C₀ θ` on
`[-θ, 0]` at the horizon for `0 ≤ θ ≤ 1`, and a lower bound for the growth of capped calls at the
edge. -/
structure LawsClose.{u} (C₀ ε : ℝ) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ → Ω → ℝ) : Prop where
  tail : ∀ t ∈ Set.Ioc 0 lateHorizon, ∀ y : ℝ, 0 ≤ y →
    |P.real {ω | y < Y t ω} - (gaussianReal 0 t.toNNReal).real (Set.Ioi y)| ≤ C₀ * ε
  near_zero : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    P.real {ω | -θ ≤ Y lateHorizon ω ∧ Y lateHorizon ω ≤ 0} ≤ C₀ * θ
  increment : ∀ s v : ℝ, 0 ≤ s → s ≤ v → v ≤ lateHorizon → ∀ z ∈ Set.Ioc (0 : ℝ) 1,
    z * (massLaw v - massLaw s) - C₀ * z * (v - s) * (z + ε + (v - s)) ≤
      (∫ ω, (max (Y v ω - upperEdge s) 0 - max (Y v ω - upperEdge s - z) 0) ∂P) -
        ∫ ω, (max (Y s ω - upperEdge s) 0 - max (Y s ω - upperEdge s - z) 0) ∂P

/-- A dual certificate: a function `V` that is convex in the state, with a kink of size at least
`1 / d` at `R(t)`, and that grows in time at least at the rate `1 - g`. The field `value` says that
the resulting upper bound equals the integral of `massLaw`. -/
structure DualCertificate (V g : ℝ → ℝ → ℝ) (Λ : ℝ) : Prop where
  slope_pos : 0 < Λ
  nonneg : ∀ t y : ℝ, 0 ≤ V t y
  kink_convex : ∀ t ∈ Set.Icc 0 lateHorizon,
    ConvexOn ℝ Set.univ fun y => V t y - 1 / switchD * max (y - upperEdge t) 0
  lipschitz : ∀ t ∈ Set.Icc 0 lateHorizon, ∀ y y' : ℝ, |V t y - V t y'| ≤ Λ * |y - y'|
  increment : ∀ s v : ℝ, 0 ≤ s → s ≤ v → v ≤ lateHorizon → ∀ y : ℝ,
    ∫ z in s..v, (1 - g z y) ≤ V v y - V s y
  g_measurable : Measurable (Function.uncurry g)
  g_nonneg : ∀ t y : ℝ, 0 ≤ g t y
  g_le_one : ∀ t y : ℝ, g t y ≤ 1
  g_mono : ∀ t : ℝ, Monotone (g t)
  g_nonpos : ∀ t y : ℝ, y ≤ 0 → g t y = 0
  g_above : ∀ t ∈ Set.Icc 0 lateHorizon, ∀ y : ℝ, upperEdge t < y → g t y = 1
  terminal : ∀ y : ℝ, V lateHorizon y = Λ * max (upperEdge lateHorizon - y) 0
  value : (∫ y in Set.Ioi 0, V lateHorizon y ∂gaussianReal 0 lateHorizon.toNNReal) +
    ∫ t in (0 : ℝ)..lateHorizon, ∫ y, g t y ∂gaussianReal 0 t.toNNReal =
      ∫ t in (0 : ℝ)..lateHorizon, massLaw t

end AmericanPutPremiumCalibratedNearExpiry
