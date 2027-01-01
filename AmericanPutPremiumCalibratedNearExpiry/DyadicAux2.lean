/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Instances
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Finite chains of marked steps

Take a sequence of marked probability laws with integrable first coordinate, joined by Markov
kernels that preserve the mean of the first coordinate and keep the marks. For every `N` its terms
up to the index `N` are realised by one probability measure on sequences.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- A probability measure on sequences realises the laws `m 0, …, m N` as a marked martingale: the
marks increase, and the first coordinate has the martingale property tested against bounded
measurable functions of the past. -/
structure DyadicChain (m : ℕ → Measure (ℝ × Bool)) (N : ℕ) (Q : Measure (ℕ → ℝ × Bool)) :
    Prop where
  prob : IsProbabilityMeasure Q
  law : ∀ k ≤ N, Q.map (fun ω => ω k) = m k
  mark : ∀ j k : ℕ, j ≤ k → k ≤ N → ∀ᵐ ω ∂Q, (ω j).2 = true → (ω k).2 = true
  mart : ∀ j k : ℕ, j ≤ k → k ≤ N → ∀ g : (ℕ → ℝ × Bool) → ℝ, Measurable g →
    (∃ C, ∀ ω, ‖g ω‖ ≤ C) → DependsOn g (Set.Iic j) →
      ∫ ω, g ω * (ω k).1 ∂Q = ∫ ω, g ω * (ω j).1 ∂Q

/-- Keep the first `N + 1` terms of a sequence and make every later term equal to `p.2`. -/
def dyadicAppend (N : ℕ) (p : (ℕ → ℝ × Bool) × (ℝ × Bool)) : ℕ → ℝ × Bool :=
  fun i => if i ≤ N then p.1 i else p.2

theorem dyadicAppend_of_le {N k : ℕ} (h : k ≤ N) (p : (ℕ → ℝ × Bool) × (ℝ × Bool)) :
    dyadicAppend N p k = p.1 k := ite_eq_left h

theorem dyadicAppend_succ (N : ℕ) (p : (ℕ → ℝ × Bool) × (ℝ × Bool)) :
    dyadicAppend N p (N + 1) = p.2 := ite_eq_right (by omega)

theorem dyadicAppend_measurable (N : ℕ) : Measurable (dyadicAppend N) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i ≤ N
  · simp only [dyadicAppend, h, ite_true]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [dyadicAppend, h, ite_false]
    exact measurable_snd

theorem dyadicChain_succ {m : ℕ → Measure (ℝ × Bool)} {N : ℕ} {Q : Measure (ℕ → ℝ × Bool)}
    (hQ : DyadicChain m N Q) (hi : Integrable Prod.fst (m (N + 1)))
    (κ : Kernel (ℝ × Bool) (ℝ × Bool)) [IsMarkovKernel κ] (hb : (m N).bind κ = m (N + 1))
    (hm : ∀ᵐ x ∂m N, Integrable Prod.fst (κ x) ∧ ∫ z, z.1 ∂κ x = x.1)
    (ht : ∀ x : ℝ × Bool, x.2 = true → ∀ᵐ z ∂κ x, z.2 = true) :
    ∃ Q' : Measure (ℕ → ℝ × Bool), DyadicChain m (N + 1) Q' := by
  have := hQ.prob
  have me (k : ℕ) : Measurable (fun ω : ℕ → ℝ × Bool => ω k) := measurable_pi_apply k
  set K : Kernel (ℕ → ℝ × Bool) (ℝ × Bool) := κ.comap (fun ω => ω N) (me N) with hK
  have hKa (ω : ℕ → ℝ × Bool) : K ω = κ (ω N) := Kernel.comap_apply _ _ _
  set R := Q ⊗ₘ K with hR
  have hΦ := dyadicAppend_measurable N
  have hfst : R.map Prod.fst = Q := Measure.fst_compProd Q K
  have hsnd : R.map Prod.snd = m (N + 1) := by
    rw [← hb, ← hQ.law N le_rfl, Measure.bind_map (me N).aemeasurable κ.aemeasurable]
    exact Measure.snd_compProd Q K
  have ms (k : ℕ) : MeasurableSet {ω : ℕ → ℝ × Bool | (ω k).2 = true} :=
    (measurable_snd.comp (me k)) (measurableSet_singleton true)
  have mjk (j k : ℕ) : MeasurableSet {ω : ℕ → ℝ × Bool | (ω j).2 = true → (ω k).2 = true} := by
    have : {ω : ℕ → ℝ × Bool | (ω j).2 = true → (ω k).2 = true} =
        {ω | (ω j).2 = true}ᶜ ∪ {ω | (ω k).2 = true} := by
      ext ω
      simp [imp_iff_not_or]
    rw [this]
    exact (ms j).compl.union (ms k)
  refine ⟨R.map (dyadicAppend N), inferInstance, ?_, ?_, ?_⟩
  · intro k hk
    rw [Measure.map_map (me k) hΦ]
    rcases Nat.le_succ_iff.1 hk with h | rfl
    · rw [← hQ.law k h, ← hfst, Measure.map_map (me k) measurable_fst]
      congr 1
      funext p
      exact dyadicAppend_of_le h p
    · rw [← hsnd]
      congr 1
      funext p
      exact dyadicAppend_succ N p
  · intro j k hjk hk
    rw [ae_map_iff hΦ.aemeasurable (mjk j k)]
    rcases Nat.le_succ_iff.1 hk with h | rfl
    · simp only [dyadicAppend_of_le h, dyadicAppend_of_le (hjk.trans h)]
      have := hQ.mark j k hjk h
      rw [← hfst] at this
      exact ae_of_ae_map measurable_fst.aemeasurable this
    · rcases Nat.le_succ_iff.1 hjk with h | rfl
      · simp only [dyadicAppend_of_le h, dyadicAppend_succ]
        refine Measure.ae_compProd_of_ae_ae ?_ ?_
        · have : {p : (ℕ → ℝ × Bool) × (ℝ × Bool) | (p.1 j).2 = true → p.2.2 = true} =
              {p | (p.1 j).2 = true}ᶜ ∪ {p | p.2.2 = true} := by
            ext ω
            simp [imp_iff_not_or]
          rw [this]
          exact (measurable_fst (ms j)).compl.union
            ((measurable_snd.comp measurable_snd) (measurableSet_singleton true))
        · filter_upwards [hQ.mark j N h le_rfl] with ω hω
          rw [hKa]
          by_cases hj : (ω j).2 = true
          · filter_upwards [ht _ (hω hj)] with z hz _ using hz
          · exact Eventually.of_forall fun z hz => absurd hz hj
      · exact Eventually.of_forall fun _ h => h
  · intro j k hjk hk g hg hgC hgd
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    have hj : j ≤ N := by omega
    have hgΦ (p : (ℕ → ℝ × Bool) × (ℝ × Bool)) : g (dyadicAppend N p) = g p.1 :=
      hgd fun i hi => dyadicAppend_of_le (le_trans hi hj) p
    have mg (k : ℕ) : Measurable fun ω : ℕ → ℝ × Bool => g ω * (ω k).1 :=
      hg.mul (measurable_fst.comp (me k))
    have low (k : ℕ) (h : k ≤ N) : ∫ ω, g ω * (ω k).1 ∂R.map (dyadicAppend N) =
        ∫ ω, g ω * (ω k).1 ∂Q := by
      rw [integral_map hΦ.aemeasurable (mg k).aestronglyMeasurable]
      simp only [hgΦ, dyadicAppend_of_le h]
      conv_rhs => rw [← hfst]
      rw [integral_map measurable_fst.aemeasurable (mg k).aestronglyMeasurable]
    rw [low j hj]
    rcases Nat.le_succ_iff.1 hk with h | rfl
    · rw [low k h]
      exact hQ.mart j k hjk h g hg hgC hgd
    · rw [integral_map hΦ.aemeasurable (mg _).aestronglyMeasurable]
      simp only [hgΦ, dyadicAppend_succ]
      obtain ⟨C, hC⟩ := hgC
      have i1 : Integrable (fun p : (ℕ → ℝ × Bool) × (ℝ × Bool) => p.2.1) R := by
        rw [← hsnd] at hi
        exact hi.comp_measurable measurable_snd
      have i2 : Integrable (fun p : (ℕ → ℝ × Bool) × (ℝ × Bool) => g p.1 * p.2.1) R :=
        i1.bdd_mul (hg.comp measurable_fst).aestronglyMeasurable
          (Eventually.of_forall fun p => hC p.1)
      rw [hR, Measure.integral_compProd i2, ← hQ.mart j N hj le_rfl g hg ⟨C, hC⟩ hgd]
      refine integral_congr_ae ?_
      have hm' := hm
      rw [← hQ.law N le_rfl] at hm'
      filter_upwards [ae_of_ae_map (me N).aemeasurable hm'] with ω hω
      simp only [hKa]
      rw [integral_const_mul, hω.2]

/-- Laws joined by mean-preserving kernels that keep the marks are realised by a chain. -/
theorem exists_dyadicChain (m : ℕ → Measure (ℝ × Bool)) [IsProbabilityMeasure (m 0)]
    (hi : ∀ k, Integrable Prod.fst (m k))
    (h : ∀ k, ∃ κ : Kernel (ℝ × Bool) (ℝ × Bool), IsMarkovKernel κ ∧ (m k).bind κ = m (k + 1) ∧
      (∀ᵐ x ∂m k, Integrable Prod.fst (κ x) ∧ ∫ z, z.1 ∂κ x = x.1) ∧
      ∀ x : ℝ × Bool, x.2 = true → ∀ᵐ z ∂κ x, z.2 = true) (N : ℕ) :
    ∃ Q : Measure (ℕ → ℝ × Bool), DyadicChain m N Q := by
  induction N with
  | zero =>
    have hc : Measurable fun (x : ℝ × Bool) (_ : ℕ) => x :=
      measurable_pi_iff.2 fun _ => measurable_id
    refine ⟨(m 0).map fun x _ => x, inferInstance, ?_, ?_, ?_⟩
    · intro k hk
      obtain rfl : k = 0 := by omega
      rw [Measure.map_map (measurable_pi_apply 0) hc]
      exact Measure.map_id
    · intro j k hjk hk
      obtain rfl : k = 0 := by omega
      obtain rfl : j = 0 := by omega
      exact Eventually.of_forall fun _ h => h
    · intro j k hjk hk g _ _ _
      obtain rfl : k = 0 := by omega
      obtain rfl : j = 0 := by omega
      rfl
  | succ N ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨κ, _, hb, hm, ht⟩ := h N
    exact dyadicChain_succ hQ (hi _) κ hb hm ht

end AmericanPutPremiumCalibratedNearExpiry
