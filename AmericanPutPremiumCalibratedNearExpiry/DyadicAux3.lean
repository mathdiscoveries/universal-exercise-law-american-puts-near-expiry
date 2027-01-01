/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Instances
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Limits of marked martingales on a countable index set

A sequence of probability measures on `ι → ℝ × Bool`, with `ι` countable, whose one-dimensional
marginals are eventually constant has a limit point. Increasing marks and the martingale property
pass to it.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

/-- A finite set of finite measures on `ℝ × Bool` is tight. -/
theorem dyadic_tight_finite {S : Set (Measure (ℝ × Bool))} (hS : S.Finite)
    (h : ∀ m ∈ S, IsFiniteMeasure m) : IsTightMeasureSet S := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    exact (isTightMeasureSet_singleton (μ := (0 : Measure (ℝ × Bool)))).subset (Set.empty_subset _)
  | insert _ _ ih =>
    rename_i m S _ _
    have := h m (Set.mem_insert _ _)
    rw [Set.insert_eq]
    exact isTightMeasureSet_singleton.union (ih fun n hn => h n (Set.mem_insert_of_mem _ hn))

/-- A set of measures on a countable product is tight when all its marginals are tight. -/
theorem dyadic_tight_pi {ι : Type*} [Countable ι] {S : Set (Measure (ι → ℝ × Bool))}
    (h : ∀ i, IsTightMeasureSet ((fun P : Measure (ι → ℝ × Bool) => P.map fun ω => ω i) '' S)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨ε', hε', hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  have h' (i : ι) := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (h i) (ε' i) (hε' i)
  choose K hK hKm using h'
  refine ⟨Set.univ.pi K, isCompact_univ_pi hK, fun P hP => ?_⟩
  have hc : (Set.univ.pi K)ᶜ = ⋃ i, (fun ω : ι → ℝ × Bool => ω i) ⁻¹' (K i)ᶜ := by
    ext ω
    simp [Set.mem_pi]
  rw [hc]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun i => ?_).trans hs.le)
  rw [← Measure.map_apply (measurable_pi_apply i) (hK i).measurableSet.compl]
  exact hKm i _ (Set.mem_image_of_mem _ hP)

/-- Truncation of a real number to `[-R, R]`. -/
noncomputable def dyadicTrunc (R : ℕ) (y : ℝ) : ℝ := max (-(R : ℝ)) (min y R)

theorem dyadicTrunc_continuous (R : ℕ) : Continuous (dyadicTrunc R) := by
  unfold dyadicTrunc
  fun_prop

theorem dyadicTrunc_abs_le (R : ℕ) (y : ℝ) : |dyadicTrunc R y| ≤ R := by
  have hR : (0 : ℝ) ≤ R := R.cast_nonneg
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem dyadicTrunc_sub_le (R : ℕ) (y : ℝ) : |y - dyadicTrunc R y| ≤ |y| := by
  have hR : (0 : ℝ) ≤ R := R.cast_nonneg
  unfold dyadicTrunc
  rcases le_total y R with h | h
  · rw [min_eq_left h]
    rcases le_total (-(R : ℝ)) y with h' | h'
    · simp [max_eq_right h']
    · rw [max_eq_left h', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_right h, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith

theorem dyadicTrunc_eq {R : ℕ} {y : ℝ} (h : |y| ≤ R) : dyadicTrunc R y = y := by
  rw [dyadicTrunc, min_eq_left (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem dyadicTrunc_tendsto {ν : Measure ℝ} (h : Integrable (fun y : ℝ => y) ν) :
    Tendsto (fun R : ℕ => ∫ y, |y - dyadicTrunc R y| ∂ν) atTop (𝓝 0) := by
  have h0 : ∫ _, (0 : ℝ) ∂ν = 0 := by simp
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence (fun y => |y|) (fun R => ?_) h.abs
    (fun R => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
  · exact ((continuous_id.sub (dyadicTrunc_continuous R)).abs).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_abs]
    exact dyadicTrunc_sub_le R y
  · obtain ⟨N, hN⟩ := exists_nat_ge |y|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with R hR
    rw [dyadicTrunc_eq (hN.trans (by exact_mod_cast hR)), sub_self, abs_zero]

theorem dyadic_trunc_error {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Q : Measure X} {u : X → ℝ} (hu : Continuous u) {ν : Measure ℝ}
    [IsFiniteMeasure Q] (hν : Integrable (fun y : ℝ => y) ν) (hQ : Q.map u = ν) (g : X →ᵇ ℝ)
    (R : ℕ) :
    |∫ x, g x * u x ∂Q - ∫ x, g x * dyadicTrunc R (u x) ∂Q| ≤
      ‖g‖ * ∫ y, |y - dyadicTrunc R y| ∂ν := by
  have cT := (dyadicTrunc_continuous R).comp hu
  have iu : Integrable u Q := by
    rw [← hQ] at hν
    exact hν.comp_measurable hu.measurable
  have iT : Integrable (fun x => dyadicTrunc R (u x)) Q :=
    Integrable.of_bound cT.aestronglyMeasurable (R : ℝ)
      (Eventually.of_forall fun x => dyadicTrunc_abs_le R (u x))
  have hg : ∀ᵐ x ∂Q, ‖g x‖ ≤ ‖g‖ := Eventually.of_forall g.norm_coe_le_norm
  have gm := g.continuous.aestronglyMeasurable (μ := Q)
  rw [← integral_sub (iu.bdd_mul gm hg) (iT.bdd_mul gm hg), ← hQ,
    integral_map (f := fun y => |y - dyadicTrunc R y|) hu.measurable.aemeasurable
      ((continuous_id.sub (dyadicTrunc_continuous R)).abs).aestronglyMeasurable,
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun x => abs_nonneg _) ((iu.sub iT).abs.const_mul _)
    (Eventually.of_forall fun x => ?_))
  simp only [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (abs_nonneg _)

/-- Weak convergence passes to the product of a bounded continuous function and a continuous
function `u` whose law is eventually constant and integrable. -/
theorem dyadic_tendsto_mul {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ℕ} {p : ℕ → ProbabilityMeasure X} {P : ProbabilityMeasure X}
    (h : Tendsto p l (𝓝 P)) {u : X → ℝ} (hu : Continuous u) {ν : Measure ℝ}
    (hν : Integrable (fun y : ℝ => y) ν) (hp : ∀ᶠ n in l, (p n : Measure X).map u = ν)
    (hP : (P : Measure X).map u = ν) (g : X →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, g x * u x ∂(p n : Measure X)) l
      (𝓝 (∫ x, g x * u x ∂(P : Measure X))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun R : ℕ => ‖g‖ * ∫ y, |y - dyadicTrunc R y| ∂ν) atTop (𝓝 0) := by
    simpa using (dyadicTrunc_tendsto hν).const_mul ‖g‖
  obtain ⟨R, hR⟩ := (ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  let T : X →ᵇ ℝ := g * BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => dyadicTrunc R (u x)) ((dyadicTrunc_continuous R).comp hu) R
    (fun x => dyadicTrunc_abs_le R (u x))
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h T
  filter_upwards [hp, Metric.tendsto_nhds.1 hT (ε / 3) (by positivity)] with n hn hTn
  have e1 := dyadic_trunc_error hu hν hn g R
  have e2 := dyadic_trunc_error hu hν hP g R
  have e3 : |∫ x, g x * dyadicTrunc R (u x) ∂(p n : Measure X) -
    ∫ x, g x * dyadicTrunc R (u x) ∂(P : Measure X)| < ε / 3 := hTn
  rw [Real.dist_eq]
  rw [abs_le] at e1 e2
  rw [abs_lt] at e3 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- If an integrable `D` integrates to zero against every bounded continuous function of `ρ`, then
it integrates to zero over every event `ρ ∈ B`. -/
theorem dyadic_setIntegral_eq_zero {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y] {P : Measure X}
    {ρ : X → Y} (hρ : Measurable ρ) {D : X → ℝ} (hDm : Measurable D) (hD : Integrable D P)
    (h : ∀ g : Y →ᵇ ℝ, ∫ x, g (ρ x) * D x ∂P = 0) {B : Set Y} (hB : MeasurableSet B) :
    ∫ x in ρ ⁻¹' B, D x ∂P = 0 := by
  have f1 := isFiniteMeasure_withDensity_ofReal hD.2
  have f2 := isFiniteMeasure_withDensity_ofReal hD.neg.2
  have m1 : Measurable fun x => ENNReal.ofReal (D x) := hDm.ennreal_ofReal
  have m2 : Measurable fun x => ENNReal.ofReal ((-D) x) := hDm.neg.ennreal_ofReal
  have key : (P.withDensity fun x => ENNReal.ofReal (D x)).map ρ =
      (P.withDensity fun x => ENNReal.ofReal ((-D) x)).map ρ := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    have gm : Measurable fun x => g (ρ x) := g.continuous.measurable.comp hρ
    have hb : ∀ᵐ x ∂P, ‖g (ρ x)‖ ≤ ‖g‖ := Eventually.of_forall fun x => g.norm_coe_le_norm _
    rw [integral_map hρ.aemeasurable g.continuous.aestronglyMeasurable,
      integral_map hρ.aemeasurable g.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul m1
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul m2
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← sub_eq_zero]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
    have i1 : Integrable (fun x => max (D x) 0 * g (ρ x)) P :=
      hD.pos_part.mul_bdd gm.aestronglyMeasurable hb
    have i2 : Integrable (fun x => max ((-D) x) 0 * g (ρ x)) P :=
      hD.neg.pos_part.mul_bdd gm.aestronglyMeasurable hb
    rw [← integral_sub i1 i2]
    refine Eq.trans ?_ (h g)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : max (D x) 0 - max (-D x) 0 = D x := by
      rcases le_total 0 (D x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    simp only [Pi.neg_apply]
    rw [← sub_mul, this, mul_comm]
  have hA : MeasurableSet (ρ ⁻¹' B) := hρ hB
  have hk := congrArg (fun m : Measure Y => m B) key
  simp only [Measure.map_apply hρ hB, withDensity_apply _ hA, Pi.neg_apply] at hk
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hD.integrableOn, hk, sub_self]

/-- **Limit of marked martingales.** -/
theorem dyadic_limit {ι : Type*} [Countable ι] [Preorder ι] {m : ι → Measure (ℝ × Bool)}
    (hi : ∀ i, Integrable Prod.fst (m i)) {p : ℕ → Measure (ι → ℝ × Bool)}
    [∀ n, IsProbabilityMeasure (p n)]
    (hl : ∀ i, ∀ᶠ n in atTop, (p n).map (fun ω => ω i) = m i)
    (hk : ∀ i j, i ≤ j → ∀ n, ∀ᵐ ω ∂p n, (ω i).2 = true → (ω j).2 = true)
    (hm : ∀ i j, i ≤ j → ∀ n, ∀ g : ({k : ι // k ≤ i} → ℝ × Bool) →ᵇ ℝ,
      ∫ ω, g (fun k => ω k.1) * (ω j).1 ∂p n = ∫ ω, g (fun k => ω k.1) * (ω i).1 ∂p n) :
    ∃ P : Measure (ι → ℝ × Bool), IsProbabilityMeasure P ∧ (∀ i, P.map (fun ω => ω i) = m i) ∧
      (∀ i j, i ≤ j → ∀ᵐ ω ∂P, (ω i).2 = true → (ω j).2 = true) ∧
      ∀ i j, i ≤ j → ∀ A : Set (ι → ℝ × Bool),
        MeasurableSet[⨆ k : {k : ι // k ≤ i},
          MeasurableSpace.comap (fun ω => ω k.1) inferInstance] A →
          ∫ ω in A, (ω j).1 ∂P = ∫ ω in A, (ω i).1 ∂P := by
  let q : ℕ → ProbabilityMeasure (ι → ℝ × Bool) := fun n => ⟨p n, inferInstance⟩
  have tight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (ι → ℝ × Bool)) : Measure (ι → ℝ × Bool)) | μ ∈ Set.range q} := by
    refine dyadic_tight_pi fun i => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hl i)
    refine (dyadic_tight_finite
      (S := (fun n => (p n).map fun ω => ω i) '' Set.Iic N)
      ((Set.finite_Iic N).image _) ?_).subset ?_
    · rintro _ ⟨n, _, rfl⟩
      infer_instance
    · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      rcases le_total n N with h | h
      · exact ⟨n, h, rfl⟩
      · exact ⟨N, le_refl N, (hN N le_rfl).trans (hN n h).symm⟩
  obtain ⟨P, -, hP⟩ := (isCompact_closure_of_isTightMeasureSet tight).ultrafilter_le_nhds
    ((hyperfilter ℕ).map q) (le_principal_iff.2 (mem_map.2
      (univ_mem' fun n => subset_closure (Set.mem_range_self n))))
  have hq : Tendsto q (hyperfilter ℕ : Filter ℕ) (𝓝 P) := hP
  have hat : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have ce (i : ι) : Continuous fun ω : ι → ℝ × Bool => ω i := continuous_apply i
  have law (i : ι) : (P : Measure (ι → ℝ × Bool)).map (fun ω => ω i) = m i := by
    have mP : IsProbabilityMeasure (m i) := by
      obtain ⟨n, hn⟩ := (hl i).exists
      rw [← hn]
      infer_instance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hq
      (f.compContinuous ⟨_, ce i⟩)
    rw [integral_map (ce i).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hat (hl i)] with n hn
    rw [← hn, integral_map (ce i).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  have law1 (i : ι) : (P : Measure (ι → ℝ × Bool)).map (fun ω => (ω i).1) = (m i).map Prod.fst := by
    rw [← law i, Measure.map_map measurable_fst (ce i).measurable]
    rfl
  have int1 (i : ι) : Integrable (fun ω : ι → ℝ × Bool => (ω i).1) (P : Measure _) := by
    have := hi i
    rw [← law i] at this
    exact this.comp_measurable (ce i).measurable
  refine ⟨P, inferInstance, law, ?_, ?_⟩
  · intro i j hij
    let b : Bool × Bool → ℝ := fun z => if z.1 = true ∧ z.2 = false then 1 else 0
    have hb0 (z : Bool × Bool) : 0 ≤ b z := by
      simp only [b]
      split_ifs <;> norm_num
    have hb1 (z : Bool × Bool) : ‖b z‖ ≤ 1 := by
      simp only [b]
      split_ifs <;> norm_num
    let f : (ι → ℝ × Bool) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ω => b ((ω i).2, (ω j).2))
      ((continuous_of_discreteTopology (f := b)).comp
        ((continuous_snd.comp (ce i)).prodMk (continuous_snd.comp (ce j)))) 1 fun ω => hb1 _
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hq f
    have h2 : ∫ ω, f ω ∂(P : Measure (ι → ℝ × Bool)) = 0 := by
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
      symm
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hk i j hij n] with ω hω
      change b ((ω i).2, (ω j).2) = 0
      simp only [b]
      rw [ite_eq_right]
      rintro ⟨h, h'⟩
      simp [hω h] at h'
    rw [integral_eq_zero_iff_of_nonneg (f := f) (fun ω => hb0 _) (f.integrable _)] at h2
    filter_upwards [h2] with ω hω h
    by_contra h'
    have : b ((ω i).2, (ω j).2) = 0 := hω
    simp [b, h, h'] at this
  · intro i j hij A hA
    let ρ : (ι → ℝ × Bool) → ({k : ι // k ≤ i} → ℝ × Bool) := fun ω k => ω k.1
    have cρ : Continuous ρ := continuous_pi fun k => ce k.1
    have hs : (⨆ k : {k : ι // k ≤ i}, MeasurableSpace.comap
        (fun ω : ι → ℝ × Bool => ω k.1) inferInstance) =
          MeasurableSpace.comap ρ MeasurableSpace.pi := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      simp only [MeasurableSpace.comap_comp]
      rfl
    rw [hs] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    have lim (k : ι) (g : ({k : ι // k ≤ i} → ℝ × Bool) →ᵇ ℝ) :=
      dyadic_tendsto_mul hq (continuous_fst.comp (ce k)) (ν := (m k).map Prod.fst)
        ((integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).2 (hi k))
        (by
          filter_upwards [hat (hl k)] with n hn
          rw [← hn, Measure.map_map measurable_fst (ce k).measurable]
          rfl) (law1 k) (g.compContinuous ⟨ρ, cρ⟩)
    have hz := dyadic_setIntegral_eq_zero (P := (P : Measure (ι → ℝ × Bool))) cρ.measurable
      (D := fun ω => (ω j).1 - (ω i).1)
      ((measurable_fst.comp (ce j).measurable).sub (measurable_fst.comp (ce i).measurable))
      ((int1 j).sub (int1 i)) (fun g => ?_) hB
    · rw [integral_sub (int1 j).integrableOn (int1 i).integrableOn] at hz
      linarith
    · have gb : ∀ᵐ ω ∂(P : Measure (ι → ℝ × Bool)), ‖g (ρ ω)‖ ≤ ‖g‖ :=
        Eventually.of_forall fun ω => g.norm_coe_le_norm _
      have gm : AEStronglyMeasurable (fun ω => g (ρ ω)) (P : Measure (ι → ℝ × Bool)) :=
        (g.continuous.comp cρ).aestronglyMeasurable
      simp only [mul_sub]
      rw [integral_sub ((int1 j).bdd_mul gm gb) ((int1 i).bdd_mul gm gb), sub_eq_zero]
      refine tendsto_nhds_unique (lim j g) ((lim i g).congr fun n => ?_)
      exact (hm i j hij n g).symm

end AmericanPutPremiumCalibratedNearExpiry
