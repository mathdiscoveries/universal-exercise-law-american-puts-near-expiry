/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Params
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Call functions of probability measures on the line

All measures here have finite first moments. Calls tend to zero at `+∞` and puts at `-∞`.
Call functions are Lipschitz and determine the measure. If two measures have equal means and the
call function of the first is somewhere below that of the second, then this happens at a point of
the support of the first.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem strassen_int_call {m : Measure ℝ} [IsFiniteMeasure m]
    (h : Integrable (fun y : ℝ => y) m) (k : ℝ) : Integrable (fun y => max (y - k) 0) m :=
  (h.sub (integrable_const k)).pos_part

theorem strassen_int_put {m : Measure ℝ} [IsFiniteMeasure m]
    (h : Integrable (fun y : ℝ => y) m) (k : ℝ) : Integrable (fun y => max (k - y) 0) m :=
  ((integrable_const k).sub h).pos_part

/-- The put function in terms of the call function and the mean. -/
theorem strassen_parity {m : Measure ℝ} [IsProbabilityMeasure m]
    (h : Integrable (fun y : ℝ => y) m) (k : ℝ) :
    ∫ y, max (k - y) 0 ∂m = call m k - ∫ y, y ∂m + k := by
  have e : ∀ y : ℝ, max (k - y) 0 = max (y - k) 0 - y + k := by
    intro y
    rcases le_total y k with hy | hy
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  simp_rw [e]
  have h1 := strassen_int_call h k
  have h2 : Integrable (fun y => max (y - k) 0 - y) m := h1.sub h
  rw [integral_add h2 (integrable_const k), integral_sub h1 h]
  simp [call]

theorem strassen_call_lip {m : Measure ℝ} [IsProbabilityMeasure m]
    (h : Integrable (fun y : ℝ => y) m) (k l : ℝ) : |call m k - call m l| ≤ |k - l| := by
  unfold call
  rw [← integral_sub (strassen_int_call h k) (strassen_int_call h l), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := |k - l|) (ae_of_all _ fun y => ?_)).trans
    (by simp)
  have := abs_max_sub_max_le_abs (y - k) (y - l) 0
  rw [Real.norm_eq_abs]
  refine this.trans (le_of_eq ?_)
  rw [abs_sub_comm k l]
  congr 1
  ring

theorem strassen_call_continuous {m : Measure ℝ} [IsProbabilityMeasure m]
    (h : Integrable (fun y : ℝ => y) m) : Continuous (call m) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun k l => ?_).continuous
  simpa [Real.dist_eq] using strassen_call_lip h k l

theorem strassen_call_atTop {m : Measure ℝ} [IsFiniteMeasure m]
    (h : Integrable (fun y : ℝ => y) m) : Tendsto (call m) atTop (𝓝 0) := by
  suffices H : Tendsto (call m) atTop (𝓝 (∫ _y, (0 : ℝ) ∂m)) by
    rwa [integral_zero] at H
  refine tendsto_integral_filter_of_dominated_convergence (fun y => |y|) ?_ ?_ h.abs ?_
  · exact Eventually.of_forall fun k => (strassen_int_call h k).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self y]) (abs_nonneg y)
  · refine ae_of_all _ fun y => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop y] with k hk
    rw [max_eq_right (by linarith)]

theorem strassen_put_atBot {m : Measure ℝ} [IsFiniteMeasure m]
    (h : Integrable (fun y : ℝ => y) m) :
    Tendsto (fun k => ∫ y, max (k - y) 0 ∂m) atBot (𝓝 0) := by
  suffices H : Tendsto (fun k => ∫ y, max (k - y) 0 ∂m) atBot (𝓝 (∫ _y, (0 : ℝ) ∂m)) by
    rwa [integral_zero] at H
  refine tendsto_integral_filter_of_dominated_convergence (fun y => |y|) ?_ ?_ h.abs ?_
  · exact Eventually.of_forall fun k => (strassen_int_put h k).aestronglyMeasurable
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with k hk
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [neg_abs_le y]) (abs_nonneg y)
  · refine ae_of_all _ fun y => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot y] with k hk
    rw [max_eq_right (by linarith)]

/-- The mass of `[a, ∞)` is a limit of difference quotients of the call function. -/
theorem strassen_call_tendsto_Ici {m : Measure ℝ} [IsProbabilityMeasure m]
    (h : Integrable (fun y : ℝ => y) m) (a : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (call m (a - 1 / ((n : ℝ) + 1)) - call m a)) atTop
      (𝓝 (m.real (Set.Ici a))) := by
  have e : ∀ n : ℕ, ((n : ℝ) + 1) * (call m (a - 1 / ((n : ℝ) + 1)) - call m a) =
      ∫ y, ((n : ℝ) + 1) * (max (y - (a - 1 / ((n : ℝ) + 1))) 0 - max (y - a) 0) ∂m := by
    intro n
    rw [integral_const_mul, integral_sub (strassen_int_call h _) (strassen_int_call h _)]
    rfl
  simp_rw [e]
  rw [← integral_indicator_one measurableSet_Ici]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · exact (((strassen_int_call h _).sub (strassen_int_call h _)).const_mul _).aestronglyMeasurable
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := abs_max_sub_max_le_abs (y - (a - 1 / ((n : ℝ) + 1))) (y - a) 0
    have h2 : y - (a - 1 / ((n : ℝ) + 1)) - (y - a) = 1 / ((n : ℝ) + 1) := by ring
    rw [h2, abs_of_pos (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn]
    calc ((n : ℝ) + 1) * _ ≤ ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by gcongr
      _ = 1 := by field_simp
  · refine tendsto_const_nhds.congr' ?_
    rcases le_or_gt a y with hy | hy
    · refine Eventually.of_forall fun n => ?_
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      beta_reduce
      rw [Set.indicator_of_mem (Set.mem_Ici.2 hy), max_eq_left (show 0 ≤ y - a by linarith),
        max_eq_left (show 0 ≤ y - (a - 1 / ((n : ℝ) + 1)) by linarith)]
      simp only [Pi.one_apply]
      field_simp
      ring
    · have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      filter_upwards [hlim.eventually_lt_const (sub_pos.2 hy)] with n hn
      rw [Set.indicator_of_notMem (by simpa using hy), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      simp

/-- Two probability measures with finite first moments and equal call functions are equal. -/
theorem strassen_ext {m n : Measure ℝ} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (hm : Integrable (fun y : ℝ => y) m) (hn : Integrable (fun y : ℝ => y) n)
    (h : ∀ k, call m k = call n k) : m = n := by
  refine Measure.ext_of_Ici m n fun a => ?_
  have h1 := strassen_call_tendsto_Ici hm a
  simp_rw [h] at h1
  have h2 := tendsto_nhds_unique h1 (strassen_call_tendsto_Ici hn a)
  exact (measureReal_eq_measureReal_iff).1 h2

/-- If the means agree and the call function of `n` is below that of `m` at some strike, then it is
below that of `m` at some point `x` of the support of `n`. -/
theorem strassen_exists_point {m n : Measure ℝ} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (hm : Integrable (fun y : ℝ => y) m) (hn : Integrable (fun y : ℝ => y) n)
    (hmean : ∫ y, y ∂n = ∫ y, y ∂m) (k₀ : ℝ) (h₀ : call n k₀ < call m k₀) :
    ∃ x, call n x < call m x ∧ ∀ δ > 0, n (Set.Ioo (x - δ) (x + δ)) ≠ 0 := by
  set D : ℝ → ℝ := fun k => call m k - call n k with hD
  have hDc : Continuous D := (strassen_call_continuous hm).sub (strassen_call_continuous hn)
  have hDt : Tendsto D atTop (𝓝 0) := by
    simpa using (strassen_call_atTop hm).sub (strassen_call_atTop hn)
  have hDb : Tendsto D atBot (𝓝 0) := by
    have h1 := (strassen_put_atBot hm).sub (strassen_put_atBot hn)
    simp_rw [strassen_parity hm, strassen_parity hn, hmean] at h1
    rw [sub_zero] at h1
    refine h1.congr fun k => ?_
    simp only [hD]
    ring
  have hpos : 0 < D k₀ := sub_pos.2 h₀
  have hco : ∀ᶠ k in cocompact ℝ, D k < D k₀ := by
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    exact ⟨hDb.eventually_lt_const hpos, hDt.eventually_lt_const hpos⟩
  obtain ⟨x₁, hx₁⟩ := hDc.exists_forall_ge' k₀ (hco.mono fun k hk => hk.le)
  have hM : 0 < D x₁ := hpos.trans_le (hx₁ k₀)
  have hK : IsCompact (D ⁻¹' {D x₁}) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_singleton.preimage hDc) ?_
    obtain ⟨K, hK, hK'⟩ := mem_cocompact.1 hco
    refine hK.isBounded.subset fun k hk => ?_
    by_contra hkK
    have h1 : D k < D k₀ := hK' hkK
    have h2 : D k = D x₁ := hk
    linarith [hx₁ k₀]
  obtain ⟨x, hx, hxu⟩ := hK.exists_isGreatest ⟨x₁, rfl⟩
  have hx' : D x = D x₁ := hx
  refine ⟨x, sub_pos.1 (hx'.symm ▸ hM : 0 < D x), fun δ hδ h0 => ?_⟩
  have hlt : D (x + δ) < D x := by
    refine lt_of_le_of_ne (hx'.symm ▸ hx₁ _) fun he => ?_
    have : x + δ ≤ x := hxu (show D (x + δ) = D x₁ from he.trans hx')
    linarith
  have hle : D (x - δ) ≤ D x := hx'.symm ▸ hx₁ _
  have sec : ∀ r : Measure ℝ, IsProbabilityMeasure r → Integrable (fun y : ℝ => y) r →
      call r (x - δ) + call r (x + δ) - 2 * call r x =
        ∫ y, (max (y - (x - δ)) 0 + max (y - (x + δ)) 0 - 2 * max (y - x) 0) ∂r := by
    intro r _ hr
    have h1 : Integrable (fun y => max (y - (x - δ)) 0 + max (y - (x + δ)) 0) r :=
      (strassen_int_call hr _).add (strassen_int_call hr _)
    rw [integral_sub h1
      ((strassen_int_call hr _).const_mul 2), integral_add (strassen_int_call hr _)
      (strassen_int_call hr _), integral_const_mul]
    rfl
  have sm : 0 ≤ call m (x - δ) + call m (x + δ) - 2 * call m x := by
    rw [sec m inferInstance hm]
    refine integral_nonneg fun y => ?_
    simp only [Pi.zero_apply]
    rcases le_total y x with hy | hy
    · rw [max_eq_right (show y - x ≤ 0 by linarith)]
      linarith [le_max_right (y - (x - δ)) 0, le_max_right (y - (x + δ)) 0]
    · rw [max_eq_left (show 0 ≤ y - x by linarith)]
      linarith [le_max_left (y - (x - δ)) 0, le_max_left (y - (x + δ)) 0]
  have sn : call n (x - δ) + call n (x + δ) - 2 * call n x = 0 := by
    rw [sec n inferInstance hn]
    refine integral_eq_zero_of_ae ?_
    have : ∀ᵐ y ∂n, y ∉ Set.Ioo (x - δ) (x + δ) := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [this] with y hy
    simp only [Pi.zero_apply]
    rcases le_or_gt y (x - δ) with h1 | h1
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · have h2 : x + δ ≤ y := not_lt.1 fun h => hy ⟨h1, h⟩
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
  simp only [hD] at hlt hle
  linarith

end AmericanPutPremiumCalibratedNearExpiry
