/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.DyadicAux
public import AmericanPutPremiumCalibratedNearExpiry.DyadicAux2
public import AmericanPutPremiumCalibratedNearExpiry.DyadicAux3

/-!
# A marked martingale at the dyadic times

For a marked family of laws on `[0, T]`, a probability measure on `ℝ × Bool`-valued functions of
the dyadic times under which the first coordinate is a martingale with the given laws, the marks
increase, and the marked part has the given sub-laws. On each sufficiently fine
dyadic grid the steps are chained; the joint law is a limit point of these chains.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

theorem dyadicTimes_mem {T : ℝ} (hT : 0 < T) (d : dyadicTimes T) : (d : ℝ) ∈ Set.Icc 0 T := by
  obtain ⟨_, n, k, hk, rfl⟩ := d
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hk' : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ h2]
  exact mul_le_mul_of_nonneg_left hk' hT.le

theorem dyadicTimes_countable (T : ℝ) : (dyadicTimes T).Countable := by
  refine (Set.countable_range fun p : ℕ × ℕ => T * p.2 / 2 ^ p.1).mono ?_
  rintro _ ⟨n, k, _, rfl⟩
  exact ⟨(n, k), rfl⟩

/-- The grid time `T k / 2 ^ n`, stopped at `T`. -/
noncomputable def dyadicGrid (T : ℝ) (n k : ℕ) : ℝ := T * (min k (2 ^ n) : ℕ) / 2 ^ n

/-- The index in the `n`-th grid of the last grid time up to `d`. -/
noncomputable def dyadicIndex (T : ℝ) (n : ℕ) (d : ℝ) : ℕ := ⌊d * 2 ^ n / T⌋₊

theorem dyadicGrid_mem {T : ℝ} (hT : 0 < T) (n k : ℕ) : dyadicGrid T n k ∈ Set.Icc 0 T :=
  dyadicTimes_mem hT ⟨_, n, min k (2 ^ n), min_le_right _ _, rfl⟩

theorem dyadicGrid_mono {T : ℝ} (hT : 0 < T) (n k : ℕ) :
    dyadicGrid T n k ≤ dyadicGrid T n (k + 1) := by
  have : ((min k (2 ^ n) : ℕ) : ℝ) ≤ (min (k + 1) (2 ^ n) : ℕ) := by
    exact_mod_cast min_le_min_right _ (Nat.le_succ k)
  unfold dyadicGrid
  gcongr

theorem dyadicGrid_step {T : ℝ} (hT : 0 < T) (n k : ℕ) :
    dyadicGrid T n (k + 1) - dyadicGrid T n k ≤ T / 2 ^ n := by
  have : ((min (k + 1) (2 ^ n) : ℕ) : ℝ) ≤ (min k (2 ^ n) : ℕ) + 1 := by
    exact_mod_cast (by omega : min (k + 1) (2 ^ n) ≤ min k (2 ^ n) + 1)
  unfold dyadicGrid
  rw [← sub_div]
  gcongr
  nlinarith

theorem dyadicIndex_mono {T : ℝ} (hT : 0 < T) (n : ℕ) {d e : ℝ} (h : d ≤ e) :
    dyadicIndex T n d ≤ dyadicIndex T n e := by
  unfold dyadicIndex
  gcongr

theorem dyadicIndex_le {T : ℝ} (hT : 0 < T) (n : ℕ) {d : ℝ} (h : d ≤ T) :
    dyadicIndex T n d ≤ 2 ^ n := by
  refine (dyadicIndex_mono hT n h).trans (le_of_eq ?_)
  have : T * 2 ^ n / T = ((2 ^ n : ℕ) : ℝ) := by
    rw [mul_div_cancel_left₀ _ hT.ne']
    push_cast
    rfl
  rw [dyadicIndex, this, Nat.floor_natCast]

theorem dyadicGrid_index {T : ℝ} (hT : 0 < T) (d : dyadicTimes T) :
    ∀ᶠ n in atTop, dyadicGrid T n (dyadicIndex T n d) = d := by
  obtain ⟨_, m, k, hk, rfl⟩ := d
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : T * k / 2 ^ m * 2 ^ (m + l) / T = ((k * 2 ^ l : ℕ) : ℝ) := by
    push_cast
    rw [pow_add]
    field_simp
  have h2 : k * 2 ^ l ≤ 2 ^ (m + l) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hk
  simp only [dyadicIndex, h1, Nat.floor_natCast, dyadicGrid, min_eq_left h2]
  push_cast
  rw [pow_add]
  field_simp

/-- A marked martingale at the dyadic times with the prescribed marked laws. -/
theorem exists_dyadic {T : ℝ} {μ α : ℝ → Measure ℝ} (h : MarkFamily T μ α) :
    ∃ P : Measure (dyadicTimes T → ℝ × Bool), IsProbabilityMeasure P ∧
      (∀ d : dyadicTimes T, P.map (fun ω => (ω d).1) = μ d) ∧
      (∀ d : dyadicTimes T, ∀ B : Set ℝ, MeasurableSet B →
        P {ω | (ω d).1 ∈ B ∧ (ω d).2 = true} = α d B) ∧
      (∀ d e : dyadicTimes T, d ≤ e → ∀ᵐ ω ∂P, (ω d).2 = true → (ω e).2 = true) ∧
      ∀ d e : dyadicTimes T, d ≤ e → ∀ A : Set (dyadicTimes T → ℝ × Bool),
        MeasurableSet[⨆ i : {i : dyadicTimes T // i ≤ d},
          MeasurableSpace.comap (fun ω => ω i.1) inferInstance] A →
          ∫ ω in A, (ω e).1 ∂P = ∫ ω in A, (ω d).1 ∂P := by
  have hT := h.horizon_pos
  have := (dyadicTimes_countable T).to_subtype
  have fst_eq (t : ℝ) (ht : t ∈ Set.Icc 0 T) : (dyadicLaw μ α t).map Prod.fst = μ t := by
    have := h.prob t ht
    have : IsFiniteMeasure (α t) := isFiniteMeasure_of_le _ (h.le t ht)
    rw [dyadicLaw, dyadicMark_fst, add_comm, Measure.sub_add_cancel_of_le (h.le t ht)]
  have prob (t : ℝ) (ht : t ∈ Set.Icc 0 T) : IsProbabilityMeasure (dyadicLaw μ α t) := by
    have h1 := h.prob t ht
    rw [← fst_eq t ht] at h1
    exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  have int (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Integrable Prod.fst (dyadicLaw μ α t) := by
    have := h.prob t ht
    have h1 := dyadic_integrable_id (h.sq_integrable t ht)
    rw [← fst_eq t ht] at h1
    exact h1.comp_measurable measurable_fst
  obtain ⟨δ, hδ, step⟩ := dyadic_step h
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀, T / 2 ^ n ≤ δ := by
    have ht : Tendsto (fun n : ℕ => T / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    exact eventually_atTop.1 (ht.eventually (ge_mem_nhds hδ))
  have chain (n : ℕ) : ∃ Q : Measure (ℕ → ℝ × Bool),
      DyadicChain (fun k => dyadicLaw μ α (dyadicGrid T (n₀ + n) k)) (2 ^ (n₀ + n)) Q := by
    have := prob _ (dyadicGrid_mem hT (n₀ + n) 0)
    refine exists_dyadicChain _ (fun k => int _ (dyadicGrid_mem hT _ k)) (fun k => ?_) _
    exact step _ _ (dyadicGrid_mem hT _ k).1 (dyadicGrid_mono hT _ k) (dyadicGrid_mem hT _ _).2
      ((dyadicGrid_step hT _ k).trans (hn₀ _ (Nat.le_add_right _ _)))
  choose Q hQ using chain
  let I (n : ℕ) (d : dyadicTimes T) : ℕ := dyadicIndex T (n₀ + n) d
  have hI (n : ℕ) (d : dyadicTimes T) : I n d ≤ 2 ^ (n₀ + n) :=
    dyadicIndex_le hT _ (dyadicTimes_mem hT d).2
  have hII (n : ℕ) {d e : dyadicTimes T} (hde : d ≤ e) : I n d ≤ I n e :=
    dyadicIndex_mono hT _ hde
  let Ψ (n : ℕ) (ω : ℕ → ℝ × Bool) (d : dyadicTimes T) : ℝ × Bool := ω (I n d)
  have mΨ (n : ℕ) : Measurable (Ψ n) := measurable_pi_iff.2 fun d => measurable_pi_apply _
  have pQ (n : ℕ) : IsProbabilityMeasure (Q n) := (hQ n).prob
  have lim := dyadic_limit (ι := dyadicTimes T)
    (m := fun d => dyadicLaw μ α d) (p := fun n => (Q n).map (Ψ n))
    (fun d => int d (dyadicTimes_mem hT d)) ?_ ?_ ?_
  · obtain ⟨P, hP, law, mark, mart⟩ := lim
    refine ⟨P, hP, fun d => ?_, fun d B hB => ?_, mark, mart⟩
    · rw [← fst_eq d (dyadicTimes_mem hT d), ← law d,
        Measure.map_map measurable_fst (measurable_pi_apply d)]
      rfl
    · have hS : MeasurableSet {z : ℝ × Bool | z.1 ∈ B ∧ z.2 = true} :=
        (measurable_fst hB).inter (measurable_snd (measurableSet_singleton true))
      rw [← dyadicMark_true (α d) (μ d - α d) hB]
      change _ = dyadicLaw μ α d _
      rw [← law d, Measure.map_apply (measurable_pi_apply d) hS]
      rfl
  · intro d
    have hg := (tendsto_add_atTop_nat n₀).eventually (dyadicGrid_index hT d)
    filter_upwards [hg] with n hn
    rw [Measure.map_map (measurable_pi_apply d) (mΨ n)]
    refine ((hQ n).law (I n d) (hI n d)).trans ?_
    change dyadicLaw μ α (dyadicGrid T (n₀ + n) (dyadicIndex T (n₀ + n) d)) = _
    rw [add_comm n₀ n, hn]
  · intro d e hde n
    have hs (i : dyadicTimes T) :
        MeasurableSet {ω : dyadicTimes T → ℝ × Bool | (ω i).2 = true} :=
      (measurable_snd.comp (measurable_pi_apply i)) (measurableSet_singleton true)
    have he : {ω : dyadicTimes T → ℝ × Bool | (ω d).2 = true → (ω e).2 = true} =
        {ω | (ω d).2 = true}ᶜ ∪ {ω | (ω e).2 = true} := by
      ext ω
      simp [imp_iff_not_or]
    rw [ae_map_iff (mΨ n).aemeasurable (by rw [he]; exact (hs d).compl.union (hs e))]
    exact (hQ n).mark _ _ (hII n hde) (hI n e)
  · intro d e hde n g
    have hr : Measurable fun (ω : dyadicTimes T → ℝ × Bool) (k : {k // k ≤ d}) => ω k.1 :=
      measurable_pi_iff.2 fun k => measurable_pi_apply k.1
    have hgr := g.continuous.measurable.comp hr
    have hm (i : dyadicTimes T) : AEStronglyMeasurable
        (fun ω : dyadicTimes T → ℝ × Bool => g (fun k : {k // k ≤ d} => ω k.1) * (ω i).1)
        ((Q n).map (Ψ n)) :=
      (hgr.mul (measurable_fst.comp (measurable_pi_apply i))).aestronglyMeasurable
    rw [integral_map (mΨ n).aemeasurable (hm e), integral_map (mΨ n).aemeasurable (hm d)]
    refine (hQ n).mart _ _ (hII n hde) (hI n e)
      (fun ω => g fun k : {k // k ≤ d} => Ψ n ω k.1) (hgr.comp (mΨ n))
      ⟨‖g‖, fun ω => g.norm_coe_le_norm _⟩ fun ω ω' hω => ?_
    exact congrArg g (funext fun k => hω _ (hII n k.2))

end AmericanPutPremiumCalibratedNearExpiry
