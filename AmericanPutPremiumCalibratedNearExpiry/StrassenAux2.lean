/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.StrassenAux
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A compact set of martingale couplings

For probability measures `m₁`, `m₂` on the line, `strassenSet m₁ m₂` is the set of martingale
couplings with first marginal `m₁` whose second marginal has call and put functions below those of
`m₂`. If `m₂` has a finite first moment, this set is compact, and integrals of `h x * g y` with `h`
bounded continuous and `g` `1`-Lipschitz are continuous on it.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction

/-- Laws on the plane with first marginal `m₁` and second marginal with truncated calls and puts
below the calls and puts of `m₂`. -/
def strassenPre (m₁ m₂ : Measure ℝ) : Set (ProbabilityMeasure (ℝ × ℝ)) :=
  {π | (∀ h : ℝ →ᵇ ℝ, ∫ p, h p.1 ∂(π : Measure (ℝ × ℝ)) = ∫ x, h x ∂m₁) ∧
    ∀ (k : ℝ) (n : ℕ),
      ∫ p, min (max (p.2 - k) 0) (n : ℝ) ∂(π : Measure (ℝ × ℝ)) ≤ call m₂ k ∧
      ∫ p, min (max (k - p.2) 0) (n : ℝ) ∂(π : Measure (ℝ × ℝ)) ≤ ∫ y, max (k - y) 0 ∂m₂}

/-- The laws in `strassenPre m₁ m₂` that satisfy the martingale identity. -/
def strassenSet (m₁ m₂ : Measure ℝ) : Set (ProbabilityMeasure (ℝ × ℝ)) :=
  {π | π ∈ strassenPre m₁ m₂ ∧
    ∀ h : ℝ →ᵇ ℝ, ∫ p, h p.1 * p.2 ∂(π : Measure (ℝ × ℝ)) = ∫ x, h x * x ∂m₁}

theorem strassen_continuous_bdd {f : ℝ × ℝ → ℝ} (hf : Continuous f) (C : ℝ)
    (hC : ∀ p, ‖f p‖ ≤ C) :
    Continuous fun π : ProbabilityMeasure (ℝ × ℝ) => ∫ p, f p ∂(π : Measure (ℝ × ℝ)) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC)

theorem strassen_trunc_bound (t : ℝ) (n : ℕ) : ‖min (max t 0) (n : ℝ)‖ ≤ n := by
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) n.cast_nonneg)]
  exact min_le_right _ _

theorem strassenPre_isClosed (m₁ m₂ : Measure ℝ) : IsClosed (strassenPre m₁ m₂) := by
  have : strassenPre m₁ m₂ =
      (⋂ h : ℝ →ᵇ ℝ, {π : ProbabilityMeasure (ℝ × ℝ) |
        ∫ p, h p.1 ∂(π : Measure (ℝ × ℝ)) = ∫ x, h x ∂m₁}) ∩
      ⋂ (k : ℝ) (n : ℕ),
        ({π : ProbabilityMeasure (ℝ × ℝ) |
          ∫ p, min (max (p.2 - k) 0) (n : ℝ) ∂(π : Measure (ℝ × ℝ)) ≤ call m₂ k} ∩
        {π : ProbabilityMeasure (ℝ × ℝ) |
          ∫ p, min (max (k - p.2) 0) (n : ℝ) ∂(π : Measure (ℝ × ℝ)) ≤
            ∫ y, max (k - y) 0 ∂m₂}) := by
    ext π
    simp [strassenPre]
  rw [this]
  refine (isClosed_iInter fun h => ?_).inter
    (isClosed_iInter fun k => isClosed_iInter fun n => IsClosed.inter ?_ ?_)
  · exact isClosed_eq (strassen_continuous_bdd (by fun_prop) ‖h‖ fun p => h.norm_coe_le_norm _)
      continuous_const
  · exact isClosed_le (strassen_continuous_bdd (by fun_prop) n fun p => strassen_trunc_bound _ _)
      continuous_const
  · exact isClosed_le (strassen_continuous_bdd (by fun_prop) n fun p => strassen_trunc_bound _ _)
      continuous_const

/-- A bound for the integrals of all truncations of a nonnegative function bounds its integral. -/
theorem strassen_of_trunc {α : Type*} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m]
    {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) {C : ℝ}
    (hC : ∀ n : ℕ, ∫ x, min (f x) n ∂m ≤ C) : Integrable f m ∧ ∫ x, f x ∂m ≤ C := by
  have hC0 : 0 ≤ C := by simpa [min_eq_right (h0 _)] using hC 0
  have hlim : Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (min (f x) n) ∂m) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂m)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => by fun_prop)
      (ae_of_all _ fun x a b hab => ENNReal.ofReal_le_ofReal
        (min_le_min_left _ (Nat.cast_le.2 hab))) (ae_of_all _ fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (f x)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [min_eq_left (hN.trans (Nat.cast_le.2 hn))]
  have hle : ∫⁻ x, ENNReal.ofReal (f x) ∂m ≤ ENNReal.ofReal C := by
    refine le_of_tendsto' hlim fun n => ?_
    have hi : Integrable (fun x => min (f x) (n : ℝ)) m := by
      refine Integrable.of_bound (by fun_prop) (n : ℝ) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (h0 x) n.cast_nonneg)]
      exact min_le_right _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x => le_min (h0 x) n.cast_nonneg)]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hi : Integrable f m := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hC0).1 hle

section

variable {m₁ m₂ : Measure ℝ} {π : ProbabilityMeasure (ℝ × ℝ)}

theorem strassenPre_call (hπ : π ∈ strassenPre m₁ m₂) (k : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (p.2 - k) 0) (π : Measure (ℝ × ℝ)) ∧
      ∫ p, max (p.2 - k) 0 ∂(π : Measure (ℝ × ℝ)) ≤ call m₂ k :=
  strassen_of_trunc (by fun_prop) (fun _ => le_max_right _ _) fun n => (hπ.2 k n).1

theorem strassenPre_put (hπ : π ∈ strassenPre m₁ m₂) (k : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (k - p.2) 0) (π : Measure (ℝ × ℝ)) ∧
      ∫ p, max (k - p.2) 0 ∂(π : Measure (ℝ × ℝ)) ≤ ∫ y, max (k - y) 0 ∂m₂ :=
  strassen_of_trunc (by fun_prop) (fun _ => le_max_right _ _) fun n => (hπ.2 k n).2

theorem strassenPre_integrable (hπ : π ∈ strassenPre m₁ m₂) :
    Integrable (fun p : ℝ × ℝ => p.2) (π : Measure (ℝ × ℝ)) := by
  refine ((strassenPre_call hπ 0).1.sub (strassenPre_put hπ 0).1).congr (ae_of_all _ fun p => ?_)
  simp only [Pi.sub_apply, sub_zero, zero_sub]
  exact max_zero_sub_eq_self p.2

/-- The tail bound `call m₂ R + ∫ (-R - y)⁺ dm₂`. -/
noncomputable def strassenTail (m₂ : Measure ℝ) (R : ℝ) : ℝ :=
  call m₂ R + ∫ y, max (-R - y) 0 ∂m₂

theorem strassenTail_tendsto [IsFiniteMeasure m₂] (h₂ : Integrable (fun y : ℝ => y) m₂) :
    Tendsto (fun n : ℕ => strassenTail m₂ n) atTop (𝓝 0) := by
  have h1 := (strassen_call_atTop h₂).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := (strassen_put_atBot h₂).comp
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa [strassenTail] using h1.add h2

theorem strassenPre_tail (hπ : π ∈ strassenPre m₁ m₂) (R : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (p.2 - R) 0 + max (-R - p.2) 0) (π : Measure (ℝ × ℝ)) ∧
    ∫ p, (max (p.2 - R) 0 + max (-R - p.2) 0) ∂(π : Measure (ℝ × ℝ)) ≤ strassenTail m₂ R := by
  have h1 := strassenPre_call hπ R
  have h2 := strassenPre_put hπ (-R)
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [integral_add h1.1 h2.1]
  exact add_le_add h1.2 h2.2

end

/-- The nearest point of `[-R, R]`, for `0 ≤ R`. -/
noncomputable def strassenClamp (R y : ℝ) : ℝ := max (-R) (min y R)

theorem strassenClamp_continuous (R : ℝ) : Continuous (strassenClamp R) := by
  unfold strassenClamp; fun_prop

theorem strassenClamp_abs {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : |strassenClamp R y| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem strassenClamp_sub {R : ℝ} (hR : 0 ≤ R) (y : ℝ) :
    |y - strassenClamp R y| ≤ max (y - R) 0 + max (-R - y) 0 := by
  unfold strassenClamp
  have h1 := le_max_left (y - R) 0
  have h2 := le_max_right (y - R) 0
  have h3 := le_max_left (-R - y) 0
  have h4 := le_max_right (-R - y) 0
  rw [abs_le]
  rcases le_total y R with h | h
  · rw [min_eq_left h]
    rcases le_total (-R) y with h' | h'
    · rw [max_eq_right h']; constructor <;> linarith
    · rw [max_eq_left h']; constructor <;> linarith
  · rw [min_eq_right h, max_eq_right (by linarith : -R ≤ R)]; constructor <;> linarith

theorem strassen_lip_continuous {g : ℝ → ℝ} (hg : ∀ y z, |g y - g z| ≤ |y - z|) :
    Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun k l => by
    simpa [Real.dist_eq] using hg k l).continuous

theorem strassen_lip_bound {g : ℝ → ℝ} (hg : ∀ y z, |g y - g z| ≤ |y - z|) (y : ℝ) :
    |g y| ≤ |g 0| + |y| := by
  have h := hg y 0
  rw [sub_zero] at h
  have := abs_sub_abs_le_abs_sub (g y) (g 0)
  linarith

theorem strassen_integrable_mul {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    (hπ : Integrable (fun p : ℝ × ℝ => p.2) π) {g : ℝ → ℝ} (hg : ∀ y z, |g y - g z| ≤ |y - z|)
    (h : ℝ →ᵇ ℝ) : Integrable (fun p : ℝ × ℝ => h p.1 * g p.2) π := by
  have hc := strassen_lip_continuous hg
  refine (((integrable_const |g 0|).add hπ.abs).const_mul ‖h‖).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [norm_mul, Real.norm_eq_abs (g p.2)]
  exact mul_le_mul (h.norm_coe_le_norm _) (strassen_lip_bound hg _) (abs_nonneg _) (norm_nonneg _)

/-- Integrals of `h x * g y` with `g` `1`-Lipschitz are continuous on `strassenPre`. -/
theorem strassenPre_continuousOn {m₁ m₂ : Measure ℝ} [IsFiniteMeasure m₂]
    (h₂ : Integrable (fun y : ℝ => y) m₂) {g : ℝ → ℝ} (hg : ∀ y z, |g y - g z| ≤ |y - z|)
    (h : ℝ →ᵇ ℝ) :
    ContinuousOn (fun π : ProbabilityMeasure (ℝ × ℝ) =>
      ∫ p, h p.1 * g p.2 ∂(π : Measure (ℝ × ℝ))) (strassenPre m₁ m₂) := by
  have hc := strassen_lip_continuous hg
  have hbd : ∀ (n : ℕ) (p : ℝ × ℝ),
      ‖h p.1 * g (strassenClamp n p.2)‖ ≤ ‖h‖ * (|g 0| + n) := by
    intro n p
    rw [norm_mul]
    refine mul_le_mul (h.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
    exact (strassen_lip_bound hg _).trans
      (by linarith [strassenClamp_abs (n.cast_nonneg (α := ℝ)) p.2])
  have hcc : ∀ n : ℕ, Continuous fun p : ℝ × ℝ => h p.1 * g (strassenClamp n p.2) := fun n =>
    (h.continuous.comp continuous_fst).mul
      (hc.comp ((strassenClamp_continuous n).comp continuous_snd))
  have hlim : TendstoUniformlyOn
      (fun (n : ℕ) (π : ProbabilityMeasure (ℝ × ℝ)) =>
        ∫ p, h p.1 * g (strassenClamp n p.2) ∂(π : Measure (ℝ × ℝ)))
      (fun π => ∫ p, h p.1 * g p.2 ∂(π : Measure (ℝ × ℝ))) atTop (strassenPre m₁ m₂) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => ‖h‖ * strassenTail m₂ n) atTop (𝓝 0) := by
      simpa using (strassenTail_tendsto h₂).const_mul ‖h‖
    filter_upwards [ht.eventually_lt_const hε] with n hn π hπ
    refine lt_of_le_of_lt ?_ hn
    have hi := strassen_integrable_mul (strassenPre_integrable hπ) hg h
    have hi' : Integrable (fun p : ℝ × ℝ => h p.1 * g (strassenClamp n p.2))
        (π : Measure (ℝ × ℝ)) :=
      Integrable.of_bound (hcc n).aestronglyMeasurable _ (ae_of_all _ (hbd n))
    have htail := strassenPre_tail hπ n
    rw [Real.dist_eq, ← integral_sub hi hi', ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (htail.1.const_mul ‖h‖) (ae_of_all _ fun p => ?_)).trans ?_
    · rw [← mul_sub, norm_mul]
      refine mul_le_mul (h.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
      exact (hg _ _).trans (strassenClamp_sub n.cast_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left htail.2 (norm_nonneg _)
  exact hlim.continuousOn (Frequently.of_forall fun n =>
    (strassen_continuous_bdd (hcc n) _ (hbd n)).continuousOn)

theorem strassenPre_fst {m₁ m₂ : Measure ℝ} [IsFiniteMeasure m₁] {π : ProbabilityMeasure (ℝ × ℝ)}
    (hπ : π ∈ strassenPre m₁ m₂) : (π : Measure (ℝ × ℝ)).fst = m₁ := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_
  rw [Measure.fst, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact hπ.1 h

theorem strassenPre_isCompact {m₁ m₂ : Measure ℝ} [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (h₂ : Integrable (fun y : ℝ => y) m₂) : IsCompact (strassenPre m₁ m₂) := by
  rw [← (strassenPre_isClosed m₁ m₂).closure_eq]
  refine isCompact_closure_of_isTightMeasureSet (IsTightMeasureSet.prodMk ?_ ?_)
  · refine (isTightMeasureSet_singleton (μ := m₁)).subset ?_
    rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
    exact strassenPre_fst hπ
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have ht := ENNReal.tendsto_ofReal (strassenTail_tendsto h₂)
    rw [ENNReal.ofReal_zero] at ht
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const hε).exists
    refine ⟨Set.Icc (-(n + 1 : ℝ)) (n + 1), isCompact_Icc, ?_⟩
    rintro _ ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
    refine le_trans ?_ hn.le
    have htail := strassenPre_tail hπ n
    rw [Measure.snd_apply measurableSet_Icc.compl]
    have h1 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun p : ℝ × ℝ => add_nonneg (le_max_right (p.2 - n) 0)
        (le_max_right (-n - p.2) 0)) htail.1 1
    rw [one_mul] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top (π : Measure (ℝ × ℝ)) _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h1.trans htail.2))
    refine measureReal_mono fun p hp => ?_
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hp
    show (1 : ℝ) ≤ max (p.2 - n) 0 + max (-n - p.2) 0
    rcases hp with hp | hp
    · linarith [le_max_right (p.2 - n) 0, le_max_left (-n - p.2) 0]
    · linarith [le_max_left (p.2 - n) 0, le_max_right (-n - p.2) 0]

theorem strassenSet_isCompact {m₁ m₂ : Measure ℝ} [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (h₂ : Integrable (fun y : ℝ => y) m₂) : IsCompact (strassenSet m₁ m₂) := by
  have e : strassenSet m₁ m₂ = strassenPre m₁ m₂ ∩ ⋂ h : ℝ →ᵇ ℝ, (strassenPre m₁ m₂ ∩
      (fun π : ProbabilityMeasure (ℝ × ℝ) => ∫ p, h p.1 * p.2 ∂(π : Measure (ℝ × ℝ))) ⁻¹'
        {∫ x, h x * x ∂m₁}) := by
    ext π
    simp only [strassenSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, fun k => ⟨h.1, h.2 k⟩⟩, fun h => ⟨h.1, fun k => (h.2 k).2⟩⟩
  rw [e]
  refine (strassenPre_isCompact h₂).inter_right (isClosed_iInter fun h => ?_)
  have hc := strassenPre_continuousOn (m₁ := m₁) h₂ (g := fun y => y) (fun _ _ => le_rfl) h
  exact hc.preimage_isClosed_of_isClosed (strassenPre_isClosed m₁ m₂) isClosed_singleton

/-- A martingale coupling with first marginal `m₁` and second marginal with call function below
that of `m₂` lies in `strassenSet m₁ m₂`, if `m₁` and `m₂` have the same mean. -/
theorem strassenSet_intro {m₁ m₂ : Measure ℝ} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (h₂ : Integrable (fun y : ℝ => y) m₂) (hmean : ∫ y, y ∂m₁ = ∫ y, y ∂m₂)
    (π : ProbabilityMeasure (ℝ × ℝ))
    (hi : Integrable (fun p : ℝ × ℝ => p.2) (π : Measure (ℝ × ℝ)))
    (hfst : ∀ h : ℝ →ᵇ ℝ, ∫ p, h p.1 ∂(π : Measure (ℝ × ℝ)) = ∫ x, h x ∂m₁)
    (hmart : ∀ h : ℝ →ᵇ ℝ, ∫ p, h p.1 * p.2 ∂(π : Measure (ℝ × ℝ)) = ∫ x, h x * x ∂m₁)
    (hcall : ∀ k, ∫ p, max (p.2 - k) 0 ∂(π : Measure (ℝ × ℝ)) ≤ call m₂ k) :
    π ∈ strassenSet m₁ m₂ := by
  have hm : ∫ p, p.2 ∂(π : Measure (ℝ × ℝ)) = ∫ y, y ∂m₂ := by
    have := hmart (BoundedContinuousFunction.const ℝ 1)
    simpa [hmean] using this
  have hic : ∀ k, Integrable (fun p : ℝ × ℝ => max (p.2 - k) 0) (π : Measure (ℝ × ℝ)) :=
    fun k => (hi.sub (integrable_const k)).pos_part
  have hip : ∀ k, Integrable (fun p : ℝ × ℝ => max (k - p.2) 0) (π : Measure (ℝ × ℝ)) :=
    fun k => ((integrable_const k).sub hi).pos_part
  have hput : ∀ k, ∫ p, max (k - p.2) 0 ∂(π : Measure (ℝ × ℝ)) ≤ ∫ y, max (k - y) 0 ∂m₂ := by
    intro k
    have hs : Integrable (fun y : ℝ => y) (π : Measure (ℝ × ℝ)).snd := by
      rw [Measure.snd, integrable_map_measure (by fun_prop) measurable_snd.aemeasurable]
      exact hi
    have h1 := strassen_parity hs k
    rw [call, Measure.snd, integral_map measurable_snd.aemeasurable (by fun_prop),
      integral_map measurable_snd.aemeasurable (by fun_prop),
      integral_map measurable_snd.aemeasurable (by fun_prop), hm] at h1
    rw [h1, strassen_parity h₂ k]
    linarith [hcall k]
  refine ⟨⟨hfst, fun k n => ⟨?_, ?_⟩⟩, hmart⟩
  · refine le_trans (integral_mono ?_ (hic k) fun p => min_le_left _ _) (hcall k)
    exact Integrable.of_bound (by fun_prop) (n : ℝ) (ae_of_all _ fun p => strassen_trunc_bound _ _)
  · refine le_trans (integral_mono ?_ (hip k) fun p => min_le_left _ _) (hput k)
    exact Integrable.of_bound (by fun_prop) (n : ℝ) (ae_of_all _ fun p => strassen_trunc_bound _ _)

end AmericanPutPremiumCalibratedNearExpiry
