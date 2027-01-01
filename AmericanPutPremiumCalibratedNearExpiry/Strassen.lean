/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.StrassenAux2
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Strassen's theorem on the line

Two finite measures on the line with equal masses, equal finite means and ordered call functions
are linked by a martingale kernel. The proof maximises `∫ √(1 + y²)` over the compact set
`strassenSet`: if the second marginal of a maximiser had a call function different from that of
`m₂`, moving the mass of a short interval to its endpoints would increase the integral.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction

/-! ### The strictly convex test function -/

theorem strassen_sqrt_lip (y z : ℝ) : |√(1 + y ^ 2) - √(1 + z ^ 2)| ≤ |y - z| := by
  have key : ∀ u v : ℝ, √(1 + u ^ 2) ≤ √(1 + v ^ 2) + |u - v| := by
    intro u v
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : |v| ≤ √(1 + v ^ 2) := Real.abs_le_sqrt (by linarith)
    have h2 := Real.sq_sqrt (show 0 ≤ 1 + v ^ 2 by positivity)
    have h3 : v * (u - v) ≤ √(1 + v ^ 2) * |u - v| :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    nlinarith [sq_abs (u - v)]
  have h1 := key y z
  have h2 := key z y
  rw [abs_sub_comm z y] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem strassen_sqrt_tangent {y t : ℝ} (h : t ≠ y) : 1 + t * y < √(1 + t ^ 2) * √(1 + y ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.lt_sqrt_of_sq_lt ?_
  have : 0 < (t - y) ^ 2 := by have := sub_ne_zero.2 h; positivity
  nlinarith

theorem strassen_sqrt_strict {a b y w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hab : a ≠ y) (hb : b ≠ y)
    (hy : w * a + (1 - w) * b = y) :
    √(1 + y ^ 2) < w * √(1 + a ^ 2) + (1 - w) * √(1 + b ^ 2) := by
  have h1 := mul_lt_mul_of_pos_left (strassen_sqrt_tangent hab) hw0
  have h2 := mul_lt_mul_of_pos_left (strassen_sqrt_tangent hb) (sub_pos.2 hw1)
  have h3 := Real.sq_sqrt (show 0 ≤ 1 + y ^ 2 by positivity)
  have hp : 0 < √(1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine lt_of_mul_lt_mul_right ?_ hp.le
  have h4 : w * (1 + a * y) + (1 - w) * (1 + b * y) = 1 + y ^ 2 := by
    linear_combination y * hy
  linarith

/-! ### Moving the mass of an interval to its endpoints -/

/-- The weight of `a` when a unit mass at `y ∈ (a, b)` is moved to `{a, b}` with the same mean,
and `1` for `y ∉ (a, b)`. -/
noncomputable def strassenW (a b y : ℝ) : ℝ := if y ∈ Set.Ioo a b then (b - y) / (b - a) else 1

/-- The map equal to `c` on `(a, b)` and to the identity elsewhere. -/
noncomputable def strassenTo (a b c y : ℝ) : ℝ := if y ∈ Set.Ioo a b then c else y

theorem strassenW_measurable (a b : ℝ) : Measurable (strassenW a b) :=
  Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

theorem strassenTo_measurable (a b c : ℝ) : Measurable (strassenTo a b c) :=
  Measurable.ite measurableSet_Ioo measurable_const measurable_id

theorem strassenW_mem (a b y : ℝ) : 0 ≤ strassenW a b y ∧ strassenW a b y ≤ 1 := by
  unfold strassenW
  split_ifs with h
  · have : 0 < b - a := by linarith [h.1, h.2]
    exact ⟨div_nonneg (by linarith [h.2]) this.le, (div_le_one this).2 (by linarith [h.1])⟩
  · norm_num

theorem strassenTo_abs (a b c y : ℝ) : |strassenTo a b c y| ≤ |c| + |y| := by
  unfold strassenTo
  split_ifs
  · linarith [abs_nonneg y]
  · linarith [abs_nonneg c]

/-- The average of `g` over the two-point law that replaces the unit mass at `y`. -/
noncomputable def strassenAvg (a b : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  strassenW a b y * g (strassenTo a b a y) + (1 - strassenW a b y) * g (strassenTo a b b y)

theorem strassenAvg_of_notMem {a b y : ℝ} (g : ℝ → ℝ) (h : y ∉ Set.Ioo a b) :
    strassenAvg a b g y = g y := by
  simp [strassenAvg, strassenW, strassenTo, h]

theorem strassenAvg_of_mem {a b y : ℝ} (g : ℝ → ℝ) (h : y ∈ Set.Ioo a b) :
    strassenAvg a b g y = (b - y) / (b - a) * g a + (1 - (b - y) / (b - a)) * g b := by
  simp only [strassenAvg, strassenW, strassenTo, ite_eq_left h]

theorem strassenAvg_id (a b y : ℝ) : strassenAvg a b (fun y => y) y = y := by
  by_cases h : y ∈ Set.Ioo a b
  · rw [strassenAvg_of_mem _ h]
    have : b - a ≠ 0 := by have := h.1.trans h.2; exact (sub_pos.2 this).ne'
    field_simp
    ring
  · exact strassenAvg_of_notMem _ h

/-- The law on the plane after the second coordinate is moved from `(a, b)` to `{a, b}`. -/
noncomputable def strassenSplit (π : Measure (ℝ × ℝ)) (a b : ℝ) : Measure (ℝ × ℝ) :=
  (π.withDensity fun p => ((strassenW a b p.2).toNNReal : ENNReal)).map
      (fun p => (p.1, strassenTo a b a p.2)) +
    (π.withDensity fun p => ((1 - strassenW a b p.2).toNNReal : ENNReal)).map
      (fun p => (p.1, strassenTo a b b p.2))

theorem strassenSplit_isProbabilityMeasure (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (a b : ℝ) : IsProbabilityMeasure (strassenSplit π a b) := by
  have hw := (strassenW_measurable a b).comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
  have hA : ∀ c, Measurable fun p : ℝ × ℝ => (p.1, strassenTo a b c p.2) := fun c =>
    measurable_fst.prodMk ((strassenTo_measurable a b c).comp measurable_snd)
  have hw1 : Measurable fun p : ℝ × ℝ => ((strassenW a b p.2).toNNReal : ENNReal) :=
    hw.real_toNNReal.coe_nnreal_ennreal
  constructor
  rw [strassenSplit, Measure.add_apply, Measure.map_apply (hA a) MeasurableSet.univ,
    Measure.map_apply (hA b) MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← lintegral_add_left hw1]
  have : ∀ p : ℝ × ℝ, ((strassenW a b p.2).toNNReal : ENNReal) +
      ((1 - strassenW a b p.2).toNNReal : ENNReal) = 1 := by
    intro p
    have h := strassenW_mem a b p.2
    rw [← ENNReal.coe_add, ← Real.toNNReal_add h.1 (by linarith [h.2])]
    simp
  simp [this]

/-- Integrals of `h x * g y` against `strassenSplit π a b`. -/
theorem strassenSplit_integral (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (hπ : Integrable (fun p : ℝ × ℝ => p.2) π) (a b : ℝ) {g : ℝ → ℝ}
    (hg : ∀ y z, |g y - g z| ≤ |y - z|) (h : ℝ →ᵇ ℝ) :
    Integrable (fun p : ℝ × ℝ => h p.1 * g p.2) (strassenSplit π a b) ∧
      Integrable (fun p : ℝ × ℝ => h p.1 * strassenAvg a b g p.2) π ∧
      ∫ p, h p.1 * g p.2 ∂(strassenSplit π a b) = ∫ p, h p.1 * strassenAvg a b g p.2 ∂π := by
  have hc := strassen_lip_continuous hg
  have hw := (strassenW_measurable a b).comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
  have hw1 : Measurable fun p : ℝ × ℝ => (strassenW a b p.2).toNNReal := hw.real_toNNReal
  have hw2 : Measurable fun p : ℝ × ℝ => (1 - strassenW a b p.2).toNNReal :=
    (hw.const_sub 1).real_toNNReal
  have hA : ∀ c, Measurable fun p : ℝ × ℝ => (p.1, strassenTo a b c p.2) := fun c =>
    measurable_fst.prodMk ((strassenTo_measurable a b c).comp measurable_snd)
  have hG : Continuous fun p : ℝ × ℝ => h p.1 * g p.2 := by fun_prop
  -- integrability of the weighted pieces
  have hint : ∀ (c : ℝ) (v : ℝ → ℝ), Measurable v → (∀ y, 0 ≤ v y ∧ v y ≤ 1) →
      Integrable (fun p : ℝ × ℝ => v p.2 * (h p.1 * g (strassenTo a b c p.2))) π := by
    intro c v hv hv1
    refine (((integrable_const (|g 0| + |c|)).add hπ.abs).const_mul ‖h‖).mono'
      ((hv.comp measurable_snd).mul (hG.measurable.comp (hA c))).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs (v p.2), abs_of_nonneg (hv1 _).1,
      Real.norm_eq_abs (g _)]
    have h1 : |g (strassenTo a b c p.2)| ≤ |g 0| + |c| + |p.2| := by
      linarith [strassen_lip_bound hg (strassenTo a b c p.2), strassenTo_abs a b c p.2]
    calc v p.2 * (‖h p.1‖ * |g (strassenTo a b c p.2)|)
        ≤ 1 * (‖h p.1‖ * |g (strassenTo a b c p.2)|) := by
          gcongr
          exact (hv1 _).2
      _ ≤ ‖h‖ * (|g 0| + |c| + |p.2|) := by
          rw [one_mul]
          exact mul_le_mul (h.norm_coe_le_norm _) h1 (abs_nonneg _) (norm_nonneg _)
  have i1 := hint a (strassenW a b) (strassenW_measurable a b) (strassenW_mem a b)
  have i2 := hint b (fun y => 1 - strassenW a b y) ((strassenW_measurable a b).const_sub 1)
    (fun y => ⟨by linarith [(strassenW_mem a b y).2], by linarith [(strassenW_mem a b y).1]⟩)
  have c1 : ∀ y, ((strassenW a b y).toNNReal : ℝ) = strassenW a b y := fun y =>
    Real.coe_toNNReal _ (strassenW_mem a b y).1
  have c2 : ∀ y, ((1 - strassenW a b y).toNNReal : ℝ) = 1 - strassenW a b y := fun y =>
    Real.coe_toNNReal _ (by linarith [(strassenW_mem a b y).2])
  have j1 : Integrable (fun p : ℝ × ℝ => h p.1 * g p.2)
      ((π.withDensity fun p => ((strassenW a b p.2).toNNReal : ENNReal)).map
        (fun p => (p.1, strassenTo a b a p.2))) := by
    rw [integrable_map_measure hG.aestronglyMeasurable (hA a).aemeasurable,
      integrable_withDensity_iff_integrable_coe_smul hw1]
    simpa only [c1, smul_eq_mul, Function.comp_def] using i1
  have j2 : Integrable (fun p : ℝ × ℝ => h p.1 * g p.2)
      ((π.withDensity fun p => ((1 - strassenW a b p.2).toNNReal : ENNReal)).map
        (fun p => (p.1, strassenTo a b b p.2))) := by
    rw [integrable_map_measure hG.aestronglyMeasurable (hA b).aemeasurable,
      integrable_withDensity_iff_integrable_coe_smul hw2]
    simpa only [c2, smul_eq_mul, Function.comp_def] using i2
  have e : ∀ p : ℝ × ℝ, h p.1 * strassenAvg a b g p.2 =
      strassenW a b p.2 * (h p.1 * g (strassenTo a b a p.2)) +
        (1 - strassenW a b p.2) * (h p.1 * g (strassenTo a b b p.2)) := by
    intro p
    unfold strassenAvg
    ring
  refine ⟨j1.add_measure j2, ?_, ?_⟩
  · simp_rw [e]
    exact i1.add i2
  · simp_rw [e]
    rw [integral_add i1 i2, strassenSplit, integral_add_measure j1 j2,
      integral_map (hA a).aemeasurable hG.aestronglyMeasurable,
      integral_map (hA b).aemeasurable hG.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul hw1, integral_withDensity_eq_integral_smul hw2]
    simp only [NNReal.smul_def, c1, c2, smul_eq_mul]

theorem strassen_call_fn_lip (k y z : ℝ) : |max (y - k) 0 - max (z - k) 0| ≤ |y - z| := by
  have := abs_max_sub_max_le_abs (y - k) (z - k) 0
  rwa [sub_sub_sub_cancel_right] at this

/-- Averaging leaves `(y - k)⁺` unchanged for `k ∉ (a, b)`. -/
theorem strassenAvg_call_eq {a b k : ℝ} (hk : k ∉ Set.Ioo a b) (y : ℝ) :
    strassenAvg a b (fun y => max (y - k) 0) y = max (y - k) 0 := by
  by_cases h : y ∈ Set.Ioo a b
  · have hid := strassenAvg_id a b y
    rw [strassenAvg_of_mem _ h] at hid ⊢
    rcases le_or_gt k a with h1 | h1
    · rw [max_eq_left (by linarith : 0 ≤ a - k), max_eq_left (by linarith [h.1, h.2] : 0 ≤ b - k),
        max_eq_left (by linarith [h.1] : 0 ≤ y - k)]
      linear_combination hid
    · have h2 : b ≤ k := not_lt.1 fun h' => hk ⟨h1, h'⟩
      rw [max_eq_right (by linarith : a - k ≤ 0), max_eq_right (by linarith : b - k ≤ 0),
        max_eq_right (by linarith [h.2] : y - k ≤ 0)]
      ring
  · exact strassenAvg_of_notMem _ h

/-- Averaging raises `(y - k)⁺` by at most `b - a`. -/
theorem strassenAvg_call_le {a b : ℝ} (hab : a < b) (k y : ℝ) :
    strassenAvg a b (fun y => max (y - k) 0) y ≤ max (y - k) 0 + (b - a) := by
  by_cases h : y ∈ Set.Ioo a b
  · have hw := strassenW_mem a b y
    rw [strassenAvg_of_mem _ h]
    rw [strassenW, ite_eq_left h] at hw
    set w := (b - y) / (b - a)
    have h1 : max (a - k) 0 ≤ max (y - k) 0 + (b - a) :=
      max_le (by linarith [le_max_left (y - k) 0, h.1]) (by linarith [le_max_right (y - k) 0])
    have h2 : max (b - k) 0 ≤ max (y - k) 0 + (b - a) :=
      max_le (by linarith [le_max_left (y - k) 0, h.1]) (by linarith [le_max_right (y - k) 0])
    have h3 := mul_le_mul_of_nonneg_left h1 hw.1
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hw.2)
    linarith
  · rw [strassenAvg_of_notMem _ h]
    linarith

/-! ### Existence of a martingale coupling -/

/-- The law of `(x, x)` with `x` distributed as `m₁` lies in `strassenSet m₁ m₂`. -/
theorem strassenSet_nonempty {m₁ m₂ : Measure ℝ} [IsProbabilityMeasure m₁]
    [IsProbabilityMeasure m₂] (h₁ : Integrable (fun y : ℝ => y) m₁)
    (h₂ : Integrable (fun y : ℝ => y) m₂) (hmean : ∫ y, y ∂m₁ = ∫ y, y ∂m₂)
    (hcall : ∀ k : ℝ, call m₁ k ≤ call m₂ k) : (strassenSet m₁ m₂).Nonempty := by
  have hd : Measurable fun x : ℝ => (x, x) := by fun_prop
  have : IsProbabilityMeasure (m₁.map fun x => (x, x)) :=
    (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).2 inferInstance
  refine ⟨⟨m₁.map fun x => (x, x), this⟩, strassenSet_intro h₂ hmean _ ?_ ?_ ?_ ?_⟩
  · rw [ProbabilityMeasure.coe_mk, integrable_map_measure (by fun_prop) hd.aemeasurable]
    exact h₁
  · intro h
    rw [ProbabilityMeasure.coe_mk, integral_map hd.aemeasurable (by fun_prop)]
  · intro h
    rw [ProbabilityMeasure.coe_mk, integral_map hd.aemeasurable (by fun_prop)]
  · intro k
    rw [ProbabilityMeasure.coe_mk, integral_map hd.aemeasurable (by fun_prop)]
    exact hcall k

/-- Probability measures with equal finite means and ordered call functions have a martingale
coupling. -/
theorem strassen_coupling {m₁ m₂ : Measure ℝ} [IsProbabilityMeasure m₁]
    [IsProbabilityMeasure m₂] (h₁ : Integrable (fun y : ℝ => y) m₁)
    (h₂ : Integrable (fun y : ℝ => y) m₂) (hmean : ∫ y, y ∂m₁ = ∫ y, y ∂m₂)
    (hcall : ∀ k : ℝ, call m₁ k ≤ call m₂ k) :
    ∃ π ∈ strassenSet m₁ m₂, (π : Measure (ℝ × ℝ)).snd = m₂ := by
  set one : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ 1 with hone
  obtain ⟨π, hπ, hmax⟩ := (strassenSet_isCompact (m₁ := m₁) h₂).exists_isMaxOn
    (strassenSet_nonempty h₁ h₂ hmean hcall)
    ((strassenPre_continuousOn (m₁ := m₁) h₂ strassen_sqrt_lip one).mono fun _ h => h.1)
  refine ⟨π, hπ, ?_⟩
  have hi := strassenPre_integrable hπ.1
  have hs : Integrable (fun y : ℝ => y) (π : Measure (ℝ × ℝ)).snd := by
    rw [Measure.snd, integrable_map_measure (by fun_prop) measurable_snd.aemeasurable]
    exact hi
  have hcs : ∀ k, call (π : Measure (ℝ × ℝ)).snd k =
      ∫ p, max (p.2 - k) 0 ∂(π : Measure (ℝ × ℝ)) := fun k => by
    rw [call, Measure.snd, integral_map measurable_snd.aemeasurable (by fun_prop)]
  have hle : ∀ k, call (π : Measure (ℝ × ℝ)).snd k ≤ call m₂ k := fun k =>
    (hcs k).trans_le (strassenPre_call hπ.1 k).2
  have hms : ∫ y, y ∂(π : Measure (ℝ × ℝ)).snd = ∫ y, y ∂m₂ := by
    rw [Measure.snd, integral_map measurable_snd.aemeasurable (by fun_prop), ← hmean]
    simpa [hone] using hπ.2 one
  refine strassen_ext hs h₂ fun k₀ => (hle k₀).antisymm (not_lt.1 fun hlt => ?_)
  obtain ⟨x, hx, hsupp⟩ := strassen_exists_point h₂ hs hms k₀ hlt
  set δ : ℝ := (call m₂ x - call (π : Measure (ℝ × ℝ)).snd x) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hab : x - δ < x + δ := by linarith
  have hP := strassenSplit_isProbabilityMeasure (π : Measure (ℝ × ℝ)) (x - δ) (x + δ)
  have hI := fun {g : ℝ → ℝ} (hg : ∀ y z, |g y - g z| ≤ |y - z|) (h : ℝ →ᵇ ℝ) =>
    strassenSplit_integral (π : Measure (ℝ × ℝ)) hi (x - δ) (x + δ) hg h
  have hmem : (⟨strassenSplit (π : Measure (ℝ × ℝ)) (x - δ) (x + δ), hP⟩ :
      ProbabilityMeasure (ℝ × ℝ)) ∈ strassenSet m₁ m₂ := by
    refine strassenSet_intro h₂ hmean _ ?_ ?_ ?_ ?_
    · simpa [hone] using (hI (g := fun y => y) (fun _ _ => le_rfl) one).1
    · intro h
      have := (hI (g := fun _ => 1) (fun _ _ => by simp) h).2.2
      simp only [strassenAvg, mul_one, add_sub_cancel] at this
      rw [← hπ.1.1 h]
      exact this
    · intro h
      have := (hI (g := fun y => y) (fun _ _ => le_rfl) h).2.2
      simp only [strassenAvg_id] at this
      rw [← hπ.2 h]
      exact this
    · intro k
      have h3 := hI (strassen_call_fn_lip k) one
      simp only [hone, BoundedContinuousFunction.const_apply, one_mul] at h3
      refine (h3.2.2).trans_le ?_
      by_cases hk : k ∈ Set.Ioo (x - δ) (x + δ)
      · have hci := (strassenPre_call hπ.1 k).1
        have h4 : ∫ p, strassenAvg (x - δ) (x + δ) (fun y => max (y - k) 0) p.2
            ∂(π : Measure (ℝ × ℝ)) ≤ call (π : Measure (ℝ × ℝ)).snd k + 2 * δ := by
          refine (integral_mono h3.2.1 (hci.add (integrable_const (2 * δ))) fun p => ?_).trans ?_
          · refine (strassenAvg_call_le hab k p.2).trans (le_of_eq ?_)
            simp only [Pi.add_apply]
            ring
          · simp only [Pi.add_apply]
            rw [integral_add hci (integrable_const _), hcs k]
            simp
        have hkx : |k - x| ≤ δ := abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩
        have l1 := abs_le.1 ((strassen_call_lip h₂ k x).trans hkx)
        have l2 := abs_le.1 ((strassen_call_lip hs k x).trans hkx)
        have : call m₂ x - call (π : Measure (ℝ × ℝ)).snd x = 4 * δ := by rw [hδ]; ring
        linarith [l1.1, l2.2]
      · simp only [strassenAvg_call_eq hk]
        exact (strassenPre_call hπ.1 k).2
  have hF : ∫ p, one p.1 * √(1 + p.2 ^ 2) ∂(strassenSplit (π : Measure (ℝ × ℝ)) (x - δ) (x + δ)) ≤
      ∫ p, one p.1 * √(1 + p.2 ^ 2) ∂(π : Measure (ℝ × ℝ)) := hmax hmem
  have h5 := hI strassen_sqrt_lip one
  have h6 := strassen_integrable_mul hi strassen_sqrt_lip one
  rw [h5.2.2] at hF
  simp only [hone, BoundedContinuousFunction.const_apply, one_mul] at hF h5 h6
  have hgap : ∀ y ∈ Set.Ioo (x - δ) (x + δ),
      √(1 + y ^ 2) < strassenAvg (x - δ) (x + δ) (fun y => √(1 + y ^ 2)) y := by
    intro y hy
    have hid := strassenAvg_id (x - δ) (x + δ) y
    rw [strassenAvg_of_mem _ hy] at hid ⊢
    have hd : 0 < x + δ - (x - δ) := sub_pos.2 hab
    exact strassen_sqrt_strict (div_pos (sub_pos.2 hy.2) hd)
      ((div_lt_one hd).2 (by linarith [hy.1])) hy.1.ne hy.2.ne' hid
  have hnn : ∀ p : ℝ × ℝ, 0 ≤ strassenAvg (x - δ) (x + δ) (fun y => √(1 + y ^ 2)) p.2 -
      √(1 + p.2 ^ 2) := by
    intro p
    by_cases hp : p.2 ∈ Set.Ioo (x - δ) (x + δ)
    · exact (sub_pos.2 (hgap _ hp)).le
    · rw [strassenAvg_of_notMem _ hp, sub_self]
  have hpos : 0 < ∫ p, (strassenAvg (x - δ) (x + δ) (fun y => √(1 + y ^ 2)) p.2 -
      √(1 + p.2 ^ 2)) ∂(π : Measure (ℝ × ℝ)) := by
    rw [integral_pos_iff_support_of_nonneg hnn (h5.2.1.sub h6)]
    have h7 := hsupp δ hδ0
    rw [Measure.snd_apply measurableSet_Ioo] at h7
    refine (pos_iff_ne_zero.2 h7).trans_le (measure_mono fun p hp => ?_)
    exact (sub_pos.2 (hgap _ hp)).ne'
  rw [integral_sub h5.2.1 h6] at hpos
  linarith

/-! ### Disintegration -/

/-- Strassen's theorem for probability measures. -/
theorem strassen_kernel_prob {m₁ m₂ : Measure ℝ} [IsProbabilityMeasure m₁]
    [IsProbabilityMeasure m₂] (h₁ : Integrable (fun y : ℝ => y) m₁)
    (h₂ : Integrable (fun y : ℝ => y) m₂) (hmean : ∫ y, y ∂m₁ = ∫ y, y ∂m₂)
    (hcall : ∀ k : ℝ, call m₁ k ≤ call m₂ k) :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ m₁.bind κ = m₂ ∧
      ∀ᵐ x ∂m₁, Integrable (fun y : ℝ => y) (κ x) ∧ ∫ y, y ∂κ x = x := by
  obtain ⟨π, hπ, hsnd⟩ := strassen_coupling h₁ h₂ hmean hcall
  have hdis : m₁ ⊗ₘ (π : Measure (ℝ × ℝ)).condKernel = (π : Measure (ℝ × ℝ)) := by
    conv_lhs => rw [← strassenPre_fst hπ.1]
    exact Measure.IsCondKernel.disintegrate
  set κ := (π : Measure (ℝ × ℝ)).condKernel with hκ
  have hi : Integrable (fun p : ℝ × ℝ => p.2) (m₁ ⊗ₘ κ) := by
    rw [hdis]
    exact strassenPre_integrable hπ.1
  have hi' := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).1 hi
  have hm : Integrable (fun x => ∫ y, y ∂κ x) m₁ := by
    have h := Integrable.integral_compProd (κ := Kernel.const Unit m₁)
      (η := Kernel.prodMkLeft Unit κ) (a := ()) hi
    simpa using h
  refine ⟨κ, inferInstance, ?_, ?_⟩
  · rw [← Measure.snd_compProd, hdis, hsnd]
  · have h0 : ∀ᵐ x ∂m₁, (∫ y, y ∂κ x) - x = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hm.sub h₁).locallyIntegrable
        fun g hg hgs => ?_
      obtain ⟨C, hC⟩ := hgs.exists_bound_of_continuous hg.continuous
      set h : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous C hC
      have h3 : ∫ p, g p.1 * p.2 ∂(π : Measure (ℝ × ℝ)) = ∫ x, g x * x ∂m₁ := hπ.2 h
      have h4 : Integrable (fun p : ℝ × ℝ => g p.1 * p.2) (m₁ ⊗ₘ κ) :=
        strassen_integrable_mul hi (g := fun y => y) (fun _ _ => le_rfl) h
      rw [← hdis, Measure.integral_compProd h4] at h3
      have h5 : ∀ x, ∫ y, g x * y ∂κ x = g x * ∫ y, y ∂κ x := fun x => integral_const_mul _ _
      simp only [h5] at h3
      have b1 : Integrable (fun x => g x * ∫ y, y ∂κ x) m₁ :=
        hm.bdd_mul hg.continuous.aestronglyMeasurable (ae_of_all _ hC)
      have b2 : Integrable (fun x => g x * x) m₁ :=
        h₁.bdd_mul hg.continuous.aestronglyMeasurable (ae_of_all _ hC)
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub b1 b2, h3, sub_self]
    filter_upwards [h0, hi'.1] with x hx hx'
    exact ⟨hx', sub_eq_zero.1 hx⟩

/-- **Strassen's theorem on the line**, for finite measures with finite first moments, stated with
call functions. -/
theorem strassen_kernel (m₁ m₂ : Measure ℝ) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (h₁ : Integrable (fun y : ℝ => y) m₁) (h₂ : Integrable (fun y : ℝ => y) m₂)
    (hmass : m₁.real Set.univ = m₂.real Set.univ) (hmean : ∫ y, y ∂m₁ = ∫ y, y ∂m₂)
    (hcall : ∀ k : ℝ, call m₁ k ≤ call m₂ k) :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ m₁.bind κ = m₂ ∧
      ∀ᵐ x ∂m₁, Integrable (fun y : ℝ => y) (κ x) ∧ ∫ y, y ∂κ x = x := by
  have hmass' : m₁ Set.univ = m₂ Set.univ := (measureReal_eq_measureReal_iff).1 hmass
  rcases eq_or_ne m₁ 0 with rfl | hne
  · have h2 : m₂ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← hmass']
      simp
    subst h2
    exact ⟨Kernel.const ℝ (Measure.dirac 0), inferInstance, by simp, by simp⟩
  have hu : m₁ Set.univ ≠ 0 := fun h => hne (Measure.measure_univ_eq_zero.1 h)
  have hu2 : m₂ Set.univ ≠ 0 := hmass' ▸ hu
  set c : ENNReal := (m₁ Set.univ)⁻¹ with hc
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 hu
  have p1 : IsProbabilityMeasure (c • m₁) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, hc, ENNReal.inv_mul_cancel hu (measure_ne_top _ _)]⟩
  have p2 : IsProbabilityMeasure (c • m₂) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, hc, hmass',
      ENNReal.inv_mul_cancel hu2 (measure_ne_top _ _)]⟩
  obtain ⟨κ, hκ, hb, hae⟩ := strassen_kernel_prob (m₁ := c • m₁) (m₂ := c • m₂)
    (h₁.smul_measure hct) (h₂.smul_measure hct)
    (by rw [integral_smul_measure, integral_smul_measure, hmean]) fun k => by
      unfold call
      rw [integral_smul_measure, integral_smul_measure]
      exact mul_le_mul_of_nonneg_left (hcall k) ENNReal.toReal_nonneg
  refine ⟨κ, hκ, ?_, ?_⟩
  · have h3 : c • (m₁.bind κ) = c • m₂ := by rw [← hb, Measure.comp_smul]
    ext s hs
    have h4 := congrArg (fun m : Measure ℝ => m s) h3
    simp only [Measure.smul_apply, smul_eq_mul] at h4
    exact (ENNReal.mul_right_inj hc0 hct).1 h4
  · exact (Measure.ae_ennreal_smul_measure_iff hc0).1 hae

end AmericanPutPremiumCalibratedNearExpiry
