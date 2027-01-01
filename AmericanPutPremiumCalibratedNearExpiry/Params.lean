/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Curves
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First bounds for the parameters

Positivity of `φ` and `Φ`, decimal bounds for `a, b, c, d`, and the infimum in `tangencyRoot`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem stdPdf_pos (x : ℝ) : 0 < stdPdf x := gaussianPDFReal_pos 0 1 x one_ne_zero

theorem stdCdf_pos (x : ℝ) : 0 < stdCdf x := by
  rw [stdCdf, cdf_eq_real, measureReal_def]
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  have h0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  rw [Real.volume_Iic] at h0
  exact ENNReal.top_ne_zero h0

/-- A centred normal law with positive variance gives mass `1/2` to `(-∞, 0]`. -/
theorem gaussian_Iic_zero (v : NNReal) (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Iic 0) = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h1 : (gaussianReal 0 v).real (Set.Ici 0) = (gaussianReal 0 v).real (Set.Iic 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext x
    simp
  have h2 : (gaussianReal 0 v).real (Set.Ici 0) = (gaussianReal 0 v).real (Set.Iic 0)ᶜ := by
    rw [Set.compl_Iic, measureReal_def, measureReal_def, Ioi_ae_eq_Ici.measure_eq]
  have h3 := probReal_add_probReal_compl (μ := gaussianReal 0 v) (s := Set.Iic (0 : ℝ))
    measurableSet_Iic
  linarith

theorem stdCdf_zero : stdCdf 0 = 1 / 2 := by
  rw [stdCdf, cdf_eq_real, gaussian_Iic_zero 1 one_ne_zero]

theorem switchCentre_mem : switchCentre ∈ switchCube := by
  norm_num [switchCube]

theorem switchPoint_mem : switchPoint ∈ switchCube := by
  unfold switchPoint
  split_ifs with h
  · exact h.choose_spec.1
  · exact switchCentre_mem

theorem switchA_bounds : 0.333 < switchA ∧ switchA < 0.3331 := by
  have h := abs_le.1 switchPoint_mem.1
  norm_num [switchCentre] at h
  constructor <;> norm_num [switchA] <;> linarith

theorem switchB_bounds : 1.3727 < switchB ∧ switchB < 1.3728 := by
  have h := abs_le.1 switchPoint_mem.2.1
  norm_num [switchCentre] at h
  constructor <;> norm_num [switchB] <;> linarith

theorem switchC_bounds : 0.3459 < switchC ∧ switchC < 0.346 := by
  have h := abs_le.1 switchPoint_mem.2.2
  norm_num [switchCentre] at h
  constructor <;> norm_num [switchC] <;> linarith

theorem switchD_bounds : 1.0267 < switchD ∧ switchD < 1.0269 := by
  have h1 := switchB_bounds
  have h2 := switchC_bounds
  norm_num at h1 h2
  constructor <;> norm_num [switchD] <;> linarith

/-- For `0 ≤ u ≤ 1/2` the infimum in `tangencyRoot` is attained at a root greater than `1`. -/
theorem tangencyRoot_spec (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    1 < tangencyRoot u ∧ tangencyRoot u ≤ 2 ∧
      Real.exp ((tangencyRoot u ^ 2 - u ^ 2) / 2) =
        1 + tangencyRoot u * (tangencyRoot u - u) := by
  set f : ℝ → ℝ := fun v => Real.exp ((v ^ 2 - u ^ 2) / 2) - (1 + v * (v - u)) with hf
  have hc : Continuous f := by fun_prop
  have f1 : f 1 < 0 := by
    have hlog := Real.le_log_one_add_of_nonneg (x := 1 - u) (by linarith)
    have hx : (1 ^ 2 - u ^ 2) / 2 < 2 * (1 - u) / (1 - u + 2) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith [pow_pos (show 0 < 1 - u by linarith) 3]
    have := Real.exp_lt_exp.2 (hx.trans_le hlog)
    rw [Real.exp_log (by linarith)] at this
    simp only [hf]
    linarith
  have f2 : 0 < f 2 := by
    have h : Real.exp 1 * (1 + 7 / 8) ≤ Real.exp ((2 ^ 2 - u ^ 2) / 2) := by
      have e : Real.exp ((2 ^ 2 - u ^ 2) / 2) =
          Real.exp 1 * Real.exp ((2 ^ 2 - u ^ 2) / 2 - 1) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
      have := Real.add_one_le_exp ((2 ^ 2 - u ^ 2) / 2 - 1)
      nlinarith
    have h' := Real.exp_one_gt_d9
    simp only [hf]
    linarith
  have hset : {v | 1 < v ∧ Real.exp ((v ^ 2 - u ^ 2) / 2) = 1 + v * (v - u)} =
      Set.Ici 1 ∩ f ⁻¹' {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
      Set.mem_singleton_iff, hf, sub_eq_zero]
    refine ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨lt_of_le_of_ne h.1 ?_, h.2⟩⟩
    rintro rfl
    exact f1.ne (sub_eq_zero.2 h.2)
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc one_le_two hc.continuousOn ⟨f1.le, f2.le⟩
  have hne : (Set.Ici 1 ∩ f ⁻¹' {0}).Nonempty := ⟨v, hv.1, hv0⟩
  have hb : BddBelow (Set.Ici 1 ∩ f ⁻¹' {0}) := ⟨1, fun x hx => hx.1⟩
  have hmem := (isClosed_Ici.inter (isClosed_singleton.preimage hc)).csInf_mem hne hb
  rw [← hset] at hmem
  refine ⟨hmem.1, ?_, hmem.2⟩
  unfold tangencyRoot
  rw [hset]
  exact (csInf_le hb ⟨hv.1, hv0⟩).trans hv.2

end AmericanPutPremiumCalibratedNearExpiry
