/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Root

/-!
# The three switch equations for the parameters

The first is restated through `lineMass` and the second through `frozenMoment`. The third is the
tangency equation at `u = a`, with the root `b`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- `Φ(-a) = B`. -/
theorem lineMass_one : lineMass 1 = stdCdf (-switchA) := by
  have h := congrArg Prod.fst switch_equations_unique_root.2.2
  have h' : stdCdf (-switchA) - switchMass switchB switchC = 0 := h
  have : switchMass switchB switchC = lineMass 1 := by
    simp [switchMass, lineMass, switchD]
  linarith

/-- `c + d = b`. -/
theorem switchC_add_switchD : switchC + switchD = switchB := by simp [switchD]

/-- The second equation: `N_1 = φ(a) - φ(b)`. -/
theorem frozenMoment_one : frozenMoment 1 = stdPdf switchA - stdPdf switchB := by
  have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) switch_equations_unique_root.2.2
  have h' : stdPdf switchA - stdPdf switchB -
      ((switchMass switchB switchC - stdCdf (-switchB)) / (switchB - switchC) +
        2 * (switchC * switchMass switchB switchC - stdPdf switchB)) = 0 := h
  have e : switchMass switchB switchC = lineMass 1 := by simp [switchMass, lineMass, switchD]
  rw [e] at h'
  simp only [frozenMoment, frozenMass, not_le.2 one_pos, ite_false, Real.sqrt_one, mul_one, div_one,
    switchC_add_switchD, one_mul]
  change _ = _ + _ at *
  rw [show switchB - switchC = switchD from rfl] at h'
  linarith

/-- The third equation: `b` satisfies the tangency equation at `u = a`. -/
theorem tangency_at_switch :
    Real.exp ((switchB ^ 2 - switchA ^ 2) / 2) = 1 + switchB * (switchB - switchA) := by
  have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) switch_equations_unique_root.2.2
  have h' : Real.exp ((switchB ^ 2 - switchA ^ 2) / 2) -
    (1 + switchB * (switchB - switchA)) = 0 := h
  linarith

end AmericanPutPremiumCalibratedNearExpiry
