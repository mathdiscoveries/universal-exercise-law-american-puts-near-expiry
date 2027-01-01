/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Dyadic
public import AmericanPutPremiumCalibratedNearExpiry.RealiseAux3

/-!
# Realisation of marked families

Every marked family of laws is realised by a càdlàg martingale on `[0, T]` and a stopping time.
The probability space is a completed copy of the space of dyadic paths, in any universe.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The history of the coordinates up to a dyadic time. -/
def realiseHistory (T : ℝ) :
    Filtration (dyadicTimes T) (inferInstance : MeasurableSpace (dyadicTimes T → ℝ × Bool)) where
  seq d := ⨆ i : {i : dyadicTimes T // i ≤ d},
    MeasurableSpace.comap (fun ω : dyadicTimes T → ℝ × Bool => ω i.1) inferInstance
  mono' _ _ hde := iSup_le fun i => le_iSup_of_le ⟨i.1, i.2.trans hde⟩ le_rfl
  le' _ := iSup_le fun i => (measurable_pi_apply i.1).comap_le

theorem realise_measurable_coord {T : ℝ} (d : dyadicTimes T) :
    Measurable[realiseHistory T d] fun ω : dyadicTimes T → ℝ × Bool => ω d := by
  refine Measurable.of_comap_le ?_
  exact le_iSup_of_le (f := fun i : {i : dyadicTimes T // i ≤ d} =>
    MeasurableSpace.comap (fun ω : dyadicTimes T → ℝ × Bool => ω i.1) inferInstance)
    ⟨d, le_rfl⟩ le_rfl

/-- The pullback of a filtration along a measurable map, with all null sets added. -/
def realisePullback {ι Ω Ω₀ : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    {m₀ : MeasurableSpace Ω₀} (P : Measure Ω) [P.IsComplete] {π : Ω → Ω₀} (hπ : Measurable π)
    (𝒢 : Filtration ι m₀) : Filtration ι mΩ where
  seq i := eventuallyMeasurableSpace ((𝒢 i).comap π) (ae P)
  mono' _ _ hij := by
    rintro s ⟨A, hA, hs⟩
    exact ⟨A, MeasurableSpace.comap_mono (𝒢.mono hij) A hA, hs⟩
  le' i := by
    rintro s ⟨A, ⟨B, hB, rfl⟩, hs⟩
    have h : NullMeasurableSet s P :=
      (hπ (𝒢.le i B hB)).nullMeasurableSet.congr hs.symm
    exact h.measurable_of_complete

theorem realise_pullback_martingale {ι Ω Ω₀ : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
    {m₀ : MeasurableSpace Ω₀} {P : Measure Ω} [P.IsComplete] [IsProbabilityMeasure P]
    {P₀ : Measure Ω₀} {π : Ω → Ω₀} (hπ : MeasurePreserving π P P₀) {𝒢 : Filtration ι m₀}
    {Y : ι → Ω₀ → ℝ} (hY : ∀ i, Measurable[𝒢 i] (Y i)) (hi : ∀ i, Integrable (Y i) P₀)
    (hm : ∀ i j, i ≤ j → ∀ A, MeasurableSet[𝒢 i] A → ∫ ω in A, Y j ω ∂P₀ = ∫ ω in A, Y i ω ∂P₀) :
    Martingale (fun i ω => Y i (π ω)) (realisePullback P hπ.measurable 𝒢) P := by
  have hY' : ∀ i, Measurable[realisePullback P hπ.measurable 𝒢 i] fun ω => Y i (π ω) := by
    intro i B hB
    exact ⟨_, ⟨Y i ⁻¹' B, hY i hB, rfl⟩, EventuallyEq.refl _ _⟩
  have hi' : ∀ i, Integrable (fun ω => Y i (π ω)) P := fun i =>
    hπ.integrable_comp_of_integrable (hi i)
  refine ⟨fun i => (hY' i).stronglyMeasurable, fun i j hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((realisePullback P hπ.measurable 𝒢).le i)
    (hi' j) (fun _ _ _ => (hi' i).integrableOn) ?_
    (hY' i).stronglyMeasurable.aestronglyMeasurable).symm
  rintro s ⟨A, ⟨B, hB, rfl⟩, hs⟩ -
  have key : ∀ k, ∫ ω in s, Y k (π ω) ∂P = ∫ ω in B, Y k ω ∂P₀ := by
    intro k
    have hYk : AEStronglyMeasurable (Y k) (P.map π) := by rw [hπ.map_eq]; exact (hi k).1
    rw [setIntegral_congr_set hs, ← hπ.map_eq,
      setIntegral_map (𝒢.le i B hB) hYk hπ.measurable.aemeasurable]
  rw [key, key, hm i j hij B hB]

theorem realise_integrable_id {m : Measure ℝ} [IsProbabilityMeasure m]
    (h : Integrable (fun y : ℝ => y ^ 2) m) : Integrable (fun y : ℝ => y) m := by
  refine ((integrable_const 1).add h).mono' measurable_id.aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  change |y| ≤ 1 + y ^ 2
  nlinarith [sq_abs y, sq_nonneg (|y| - 1), abs_nonneg y]

/-- A complete probability space in any universe with a measure-preserving map to a given one. -/
theorem realise_exists_complete.{u} {Ω₀ : Type} {m₀ : MeasurableSpace Ω₀} (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (π : Ω → Ω₀), IsProbabilityMeasure P ∧ P.IsComplete ∧ MeasurePreserving π P P₀ := by
  have hup : Measurable (ULift.up.{u} : Ω₀ → ULift.{u} Ω₀) := measurable_up
  set P₁ : Measure (ULift.{u} Ω₀) := P₀.map ULift.up with hP₁
  have hp : IsProbabilityMeasure P₁ :=
    ⟨by rw [hP₁, Measure.map_apply hup MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hdown : Measurable (ULift.down.{u} : ULift.{u} Ω₀ → Ω₀) := measurable_down
  have hdown' : Measurable (β := Ω₀) (α := NullMeasurableSpace (ULift.{u} Ω₀) P₁) ULift.down :=
    fun s hs => (hdown hs).nullMeasurableSet
  refine ⟨NullMeasurableSpace (ULift.{u} Ω₀) P₁, inferInstance, P₁.completion, ULift.down,
    ⟨hp.measure_univ⟩, inferInstance, hdown', ?_⟩
  ext B hB
  rw [Measure.map_apply hdown' hB]
  exact Measure.map_apply hup (hdown hB)

/-- **Realisation.** For every marked family there are a càdlàg martingale with the one-time laws
`μ t` and a stopping time `ρ`, from which on the martingale is nonnegative, such that `P(ρ ≤ t)` is
the mass of `α t`. -/
theorem realise.{u} {T : ℝ} {μ α : ℝ → Measure ℝ} (h : MarkFamily T μ α) :
    ∃ (m : CalibratedMartingale.{u} T μ) (ρ : m.Ω → WithTop (Set.Icc (0 : ℝ) T)),
      IsStoppingTime m.𝓕 ρ ∧
      (∀ᵐ ω ∂m.P, ∀ t : Set.Icc (0 : ℝ) T, ρ ω ≤ t → 0 ≤ m.X t ω) ∧
      ∀ t : Set.Icc (0 : ℝ) T, m.P.real {ω | ρ ω ≤ t} = (α t).real Set.univ := by
  obtain ⟨P₀, hP₀, hlaw, hmark, hmono, hmart⟩ := exists_dyadic h
  obtain ⟨Ω, mΩ, P, π, hP, hPc, hπ⟩ := realise_exists_complete.{u} P₀
  have hT := h.horizon_pos
  have hid : ∀ t ∈ Set.Icc 0 T, Integrable (fun y : ℝ => y) (μ t) := fun t ht =>
    have := h.prob t ht
    realise_integrable_id (h.sq_integrable t ht)
  have hYm : ∀ d : dyadicTimes T, Measurable fun ω : dyadicTimes T → ℝ × Bool => (ω d).1 :=
    fun d => (measurable_pi_apply d).fst
  have hHm : ∀ d : dyadicTimes T,
      MeasurableSet[realiseHistory T d] {ω : dyadicTimes T → ℝ × Bool | (ω d).2 = true} :=
    fun d => (measurable_snd.comp (realise_measurable_coord d)) (measurableSet_singleton true)
  have hYi : ∀ d : dyadicTimes T, Integrable (fun ω => (ω d).1) P₀ := fun d => by
    have h1 := hid d (realise_dyadic_mem hT d)
    rw [← hlaw d] at h1
    exact h1.comp_measurable (hYm d)
  set H : dyadicTimes T → Set Ω := fun d => {ω | (π ω d).2 = true} with hH
  have hD : RealiseData P T (realisePullback P hπ.measurable (realiseHistory T))
      (fun d ω => (π ω d).1) H :=
    { pos := hT
      complete := fun d s hs => ⟨∅, MeasurableSpace.measurableSet_empty _, ae_eq_empty.2 hs⟩
      martingale := realise_pullback_martingale hπ
        (fun d => measurable_fst.comp (realise_measurable_coord d)) hYi hmart
      mark_measurable := fun d => ⟨_, ⟨_, hHm d, rfl⟩, EventuallyEq.refl _ _⟩
      mark_mono := fun d e hde => hπ.quasiMeasurePreserving.ae (hmono d e hde)
      mark_nonneg := fun d => by
        have h1 := hmark d (Set.Iio 0) measurableSet_Iio
        rw [h.supp d (realise_dyadic_mem hT d)] at h1
        have h2 : ∀ᵐ ω ∂P₀, (ω d).2 = true → 0 ≤ (ω d).1 := by
          rw [ae_iff]
          refine (measure_mono fun ω hω => ?_).trans h1.le |>.antisymm zero_le
          simp only [Set.mem_ofPred_eq, Classical.not_imp, not_le] at hω
          exact ⟨hω.2, hω.1⟩
        exact hπ.quasiMeasurePreserving.ae h2 }
  have hX := hD.hasLaw (μ := μ) (fun d => by
    rw [← hlaw d, ← hπ.map_eq, Measure.map_map (hYm d) hπ.measurable]
    rfl) h.prob h.weak
  have hXi : ∀ t : Set.Icc (0 : ℝ) T,
      Integrable (fun ω => realisePath (fun d => (π ω d).1) t) P := fun t => by
    have h1 := hid t t.2
    rw [← (hX t).map_eq] at h1
    exact h1.comp_aemeasurable (hX t).aemeasurable
  let M : CalibratedMartingale.{u} T μ :=
    { horizon_nonneg := hT.le
      Ω := Ω
      P := P
      𝓕 := realiseFiltration (realisePullback P hπ.measurable (realiseHistory T))
      usual := hD.usual
      X := fun t ω => realisePath (fun d => (π ω d).1) t
      martingale := hD.martingale_path hXi
      cadlag := by
        filter_upwards [hD.ae_regular] with ω hω using hω.isCadlag hT
      marginal := hX }
  have hset : ∀ t : Set.Icc (0 : ℝ) T, {ω | realiseFirst H ω ≤ t} = realiseMark H t :=
    fun t => Set.ext fun ω => realise_first_le_iff H ω t
  refine ⟨M, realiseFirst H, fun t => ?_, ?_, fun t => ?_⟩
  · rw [hset]
    exact hD.measurableSet_mark t
  · filter_upwards [hD.ae_nonneg] with ω hω t ht
    exact hω t ((realise_first_le_iff H ω t).1 ht)
  · rw [hset]
    refine hD.measure_mark (α := α) (fun d => ?_) ?_ t
    · have h1 := hmark d Set.univ MeasurableSet.univ
      simp only [Set.mem_univ, true_and] at h1
      rw [measureReal_def, measureReal_def, ← h1]
      congr 1
      exact hπ.measure_preimage ((realiseHistory T).le d _ (hHm d)).nullMeasurableSet
    · have h1 := h.weak_mark (BoundedContinuousFunction.const ℝ 1)
      simpa using h1

end AmericanPutPremiumCalibratedNearExpiry
