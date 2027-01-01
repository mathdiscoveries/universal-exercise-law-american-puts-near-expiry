/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Instances
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stopped values of a calibrated martingale

Jensen's inequality on an event of the past, measurability of the stopped value, and one half of
optional sampling for a nonnegative martingale whose stopped value is bounded above on the event.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem glue_lip_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) {f : ℝ → ℝ} (hf : ∃ K, LipschitzWith K f) :
    Integrable (fun ω => f (Z ω)) P := by
  obtain ⟨K, hK⟩ := hf
  refine ((integrable_const |f 0|).add (hZ.abs.const_mul (K : ℝ))).mono'
    (hK.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  have h := hK.dist_le_mul (Z ω) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
  have h2 := abs_sub_abs_le_abs_sub (f (Z ω)) (f 0)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  linarith

/-- Jensen's inequality on an event `H` known at time `s ≤ v`. -/
theorem glue_jensen {T : ℝ} {ν : ℝ → Measure ℝ} (m : CalibratedMartingale T ν)
    {s v : Set.Icc (0 : ℝ) T} (hsv : s ≤ v) {H : Set m.Ω} (hH : MeasurableSet[m.𝓕 s] H)
    {f : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ f) (hf : ∃ K, LipschitzWith K f) :
    ∫ ω in H, f (m.X s ω) ∂m.P ≤ ∫ ω in H, f (m.X v ω) ∂m.P := by
  have hi := m.martingale.integrable
  have hv := glue_lip_integrable (hi v) hf
  have h1 := hc.map_condExp_le_of_finiteDimensional (m.𝓕.le s) (hi v) hv
  have h2 := m.martingale.condExp_ae_eq hsv
  rw [← setIntegral_condExp (m.𝓕.le s) hv hH]
  refine setIntegral_mono_ae (glue_lip_integrable (hi s) hf).integrableOn
    integrable_condExp.integrableOn ?_
  filter_upwards [h1, h2] with ω a b
  rw [← b]
  exact a

/-- The point `min u ((k + 1) / (n + 1))` of `[0, T]`. -/
noncomputable def gluePt {T : ℝ} (hT : 0 ≤ T) (u : Set.Icc (0 : ℝ) T) (n k : ℕ) :
    Set.Icc (0 : ℝ) T :=
  min u (Set.projIcc 0 T hT (((k : ℝ) + 1) / ((n : ℝ) + 1)))

/-- The index `⌊(n + 1) t⌋`. -/
noncomputable def glueIx (n : ℕ) (t : ℝ) : ℕ := ⌊((n : ℝ) + 1) * t⌋₊

theorem glueIx_measurable (n : ℕ) : Measurable (glueIx n) :=
  Nat.measurable_floor.comp (measurable_const.mul measurable_id)

theorem gluePt_coe {T : ℝ} (hT : 0 ≤ T) (u : Set.Icc (0 : ℝ) T) (n k : ℕ) :
    (gluePt hT u n k : ℝ) = min (u : ℝ) (((k : ℝ) + 1) / ((n : ℝ) + 1)) := by
  have h : (0 : ℝ) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
  have hu := u.2.2
  have e : (gluePt hT u n k : ℝ) =
      min (u : ℝ) (max 0 (min T (((k : ℝ) + 1) / ((n : ℝ) + 1)))) := by
    rw [gluePt, ← Set.coe_projIcc]
    exact (Subtype.mono_coe _).map_min
  rw [e, max_eq_right (le_min hT h), ← min_assoc, min_eq_left hu]

theorem glueIx_lt (n : ℕ) (t : ℝ) : t < ((glueIx n t : ℝ) + 1) / ((n : ℝ) + 1) := by
  rw [lt_div_iff₀ (by positivity), mul_comm]
  exact Nat.lt_floor_add_one _

theorem glueIx_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((glueIx n t : ℝ) + 1) / ((n : ℝ) + 1) ≤ t + 1 / ((n : ℝ) + 1) := by
  rw [add_div]
  gcongr
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact Nat.floor_le (by positivity)

theorem le_gluePt {T : ℝ} (hT : 0 ≤ T) {u t : Set.Icc (0 : ℝ) T} (h : t ≤ u) (n : ℕ) :
    t ≤ gluePt hT u n (glueIx n t) := by
  rw [← Subtype.coe_le_coe, gluePt_coe]
  exact le_min h (glueIx_lt n t).le

theorem glue_tendsto {T : ℝ} (hT : 0 ≤ T) {u t : Set.Icc (0 : ℝ) T} (h : t ≤ u)
    {x : Set.Icc (0 : ℝ) T → ℝ} (hx : IsCadlag x) :
    Tendsto (fun n : ℕ => x (gluePt hT u n (glueIx n t))) atTop (𝓝 (x t)) := by
  have h1 : Tendsto (fun n : ℕ => gluePt hT u n (glueIx n t)) atTop (𝓝 t) := by
    rw [tendsto_subtype_rng]
    have h2 : Tendsto (fun n : ℕ => (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (t : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n => le_gluePt hT h n) fun n => ?_
    simp only [gluePt_coe]
    exact (min_le_right _ _).trans (glueIx_le n t.2.1)
  have h3 : ContinuousWithinAt x (Set.Ici t) t :=
    continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous t)
  exact h3.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n =>
    le_gluePt hT h n⟩)

theorem glue_measurable_Iic {Ω : Type*} (mm : MeasurableSpace Ω) {T : ℝ}
    {g : Ω → Set.Icc (0 : ℝ) T} (h : ∀ v, MeasurableSet[mm] {ω | g ω ≤ v}) : Measurable[mm] g :=
  measurable_of_Iic h

theorem glue_measurable_index {Ω : Type*} (mm : MeasurableSpace Ω) {k : Ω → ℕ}
    (hk : Measurable[mm] k) {F : ℕ → Ω → ℝ} (hF : ∀ i, Measurable[mm] (F i)) :
    Measurable[mm] fun ω => F (k ω) ω :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × Ω => F p.1 p.2) hF).comp
    (hk.prodMk measurable_id)

/-- A limit off a null set `N` is measurable when every subset of `N` is measurable. -/
theorem glue_measurable_limit {Ω : Type*} (mm : MeasurableSpace Ω) {N : Set Ω}
    (hN : ∀ s ⊆ N, MeasurableSet[mm] s) {G : ℕ → Ω → ℝ} (hG : ∀ i, Measurable[mm] (G i))
    {g : Ω → ℝ} (hg : ∀ ω ∉ N, Tendsto (fun i => G i ω) atTop (𝓝 (g ω))) : Measurable[mm] g := by
  have hNm := hN N subset_rfl
  have h2 : Measurable (Nᶜ.indicator g) := by
    refine measurable_of_tendsto_metrizable (fun n => (hG n).indicator hNm.compl)
      (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ N
    · simp [hω]
    · simpa [hω] using hg ω hω
  intro B hB
  have e : g ⁻¹' B = (Nᶜ.indicator g) ⁻¹' B ∩ Nᶜ ∪ g ⁻¹' B ∩ N := by
    ext ω
    by_cases hω : ω ∈ N <;> simp [hω]
  rw [e]
  exact ((h2 hB).inter hNm.compl).union (hN _ Set.inter_subset_right)

section
variable {T : ℝ} {ν : ℝ → Measure ℝ} (m : CalibratedMartingale T ν)
  {τ : m.Ω → Set.Icc (0 : ℝ) T}
  (hτ : IsStoppingTime m.𝓕 fun ω => (τ ω : WithTop (Set.Icc (0 : ℝ) T)))
include hτ

theorem glue_le_measurable (u : Set.Icc (0 : ℝ) T) : MeasurableSet[m.𝓕 u] {ω | τ ω ≤ u} := by
  simpa only [WithTop.coe_le_coe] using hτ u

theorem glue_min_measurable (u : Set.Icc (0 : ℝ) T) :
    Measurable[m.𝓕 u] fun ω => min (τ ω) u := by
  refine glue_measurable_Iic (m.𝓕 u) fun v => ?_
  rcases le_or_gt u v with h | h
  · convert @MeasurableSet.univ _ (m.𝓕 u)
    ext ω
    simp [h]
  · convert m.𝓕.mono h.le _ (glue_le_measurable m hτ v) using 1
    ext ω
    simp [h.not_ge]

/-- The stopped value `X_{min τ u}` is known at time `u`. -/
theorem glue_stopped_measurable (u : Set.Icc (0 : ℝ) T) :
    Measurable[m.𝓕 u] fun ω => m.X (min (τ ω) u) ω := by
  have hT := m.horizon_nonneg
  refine glue_measurable_limit (m.𝓕 u) (N := {ω | ¬ IsCadlag fun t => m.X t ω})
    (G := fun n ω => m.X (gluePt hT u n (glueIx n (min (τ ω) u : Set.Icc (0 : ℝ) T))) ω)
    (fun s hs => m.usual.complete u s (measure_mono_null hs m.cadlag)) (fun n => ?_)
    fun ω hω => glue_tendsto hT (min_le_right _ _) (not_not.1 hω)
  have a : Measurable[m.𝓕 u] fun ω => glueIx n (min (τ ω) u : Set.Icc (0 : ℝ) T) :=
    (glueIx_measurable n).comp (measurable_subtype_coe.comp (glue_min_measurable m hτ u))
  exact glue_measurable_index (m.𝓕 u) a (F := fun k ω => m.X (gluePt hT u n k) ω) fun k =>
    ((m.martingale.stronglyAdapted (gluePt hT u n k)).measurable).mono
      (m.𝓕.mono (min_le_left _ _)) le_rfl

/-- Jensen's inequality from a stopping time on a grid to maturity. -/
theorem glue_stopped_jensen {H : Set m.Ω}
    (hH : ∀ u, MeasurableSet[m.𝓕 u] (H ∩ {ω | τ ω ≤ u}))
    {f : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ f) (hf : ∃ K, LipschitzWith K f) (n : ℕ) :
    ∫ ω in H, f (m.X (gluePt m.horizon_nonneg ⟨T, Set.right_mem_Icc.2 m.horizon_nonneg⟩ n
        (glueIx n (τ ω))) ω) ∂m.P ≤
      ∫ ω in H, f (m.X ⟨T, Set.right_mem_Icc.2 m.horizon_nonneg⟩ ω) ∂m.P := by
  set e : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.2 m.horizon_nonneg⟩
  have hT := m.horizon_nonneg
  set A : ℕ → Set m.Ω := fun k => H ∩ {ω | glueIx n (τ ω) = k} with hA
  have hAm : ∀ k, MeasurableSet[m.𝓕 (gluePt hT e n k)] (A k) := fun k => by
    set c := gluePt hT e n k
    have a : Measurable[m.𝓕 c] fun ω => glueIx n (min (τ ω) c : Set.Icc (0 : ℝ) T) :=
      (glueIx_measurable n).comp (measurable_subtype_coe.comp (glue_min_measurable m hτ c))
    convert (hH c).inter (a (measurableSet_singleton k)) using 1
    ext ω
    simp only [hA, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : τ ω ≤ c := by
        have := le_gluePt hT (u := e) (t := τ ω) (τ ω).2.2 n
        rwa [h2] at this
      exact ⟨⟨h1, h3⟩, by rwa [min_eq_left h3]⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      rw [min_eq_left h3] at h2
      exact ⟨h1, h2⟩
  have hAm' : ∀ k, MeasurableSet (A k) := fun k => m.𝓕.le _ _ (hAm k)
  have hU : H = ⋃ k ∈ Finset.range (glueIx n T + 1), A k := by
    ext ω
    simp only [hA, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop]
    refine ⟨fun h => ⟨_, Nat.lt_succ_of_le (Nat.floor_le_floor ?_), h, rfl⟩, ?_⟩
    · exact mul_le_mul_of_nonneg_left (τ ω).2.2 (by positivity)
    · rintro ⟨_, _, h, _⟩
      exact h
  have hd : Set.Pairwise (↑(Finset.range (glueIx n T + 1))) (Function.onFun Disjoint A) := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun ω h1 h2 => hij (h1.2.symm.trans h2.2)
  have hi : ∀ t, Integrable (fun ω => f (m.X t ω)) m.P := fun t =>
    glue_lip_integrable (m.martingale.integrable t) hf
  have hcg : ∀ k, Set.EqOn (fun ω => f (m.X (gluePt hT e n (glueIx n (τ ω))) ω))
      (fun ω => f (m.X (gluePt hT e n k) ω)) (A k) := fun k ω hω => by
    have : glueIx n (τ ω) = k := hω.2
    simp only [this]
  rw [hU, integral_biUnion_finset _ (fun k _ => hAm' k) hd, integral_biUnion_finset _
    (fun k _ => hAm' k) hd fun k _ => (hi e).integrableOn]
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [setIntegral_congr_fun (hAm' k) (hcg k)]
    exact glue_jensen m (min_le_left _ _) (hAm k) hc hf
  · exact fun k _ => ((hi _).integrableOn.congr_fun (hcg k).symm (hAm' k))

/-- One half of optional sampling, for a nonnegative martingale whose stopped value is at most `K`
on the event `H`. -/
theorem glue_sampling {H : Set m.Ω}
    (hH : ∀ u, MeasurableSet[m.𝓕 u] (H ∩ {ω | τ ω ≤ u}))
    (h0 : ∀ᵐ ω ∂m.P, ∀ t, 0 ≤ m.X t ω) {K : ℝ} (hK : ∀ ω ∈ H, m.X (τ ω) ω ≤ K) :
    ∫ ω in H, m.X ⟨T, Set.right_mem_Icc.2 m.horizon_nonneg⟩ ω ∂m.P ≤
      ∫ ω in H, m.X (τ ω) ω ∂m.P := by
  set e : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.2 m.horizon_nonneg⟩
  have hT := m.horizon_nonneg
  have hτe : ∀ ω, τ ω ≤ e := fun ω => (τ ω).2.2
  have hHm : MeasurableSet H := by
    have := m.𝓕.le _ _ (hH e)
    have h2 : H ∩ {ω | τ ω ≤ e} = H := Set.inter_eq_left.2 fun ω _ => hτe ω
    rwa [h2] at this
  have hXm : ∀ t, Measurable (m.X t) := fun t =>
    ((m.martingale.stronglyAdapted t).measurable).mono (m.𝓕.le t) le_rfl
  have hgm : ∀ n : ℕ, Measurable fun ω => m.X (gluePt hT e n (glueIx n (τ ω))) ω := fun n => by
    have a : Measurable fun ω => glueIx n (τ ω) := by
      have := ((glue_min_measurable m hτ e).mono (m.𝓕.le e) le_rfl)
      simp only [min_eq_left (hτe _)] at this
      exact (glueIx_measurable n).comp (measurable_subtype_coe.comp this)
    exact glue_measurable_index m.mΩ a (F := fun k ω => m.X (gluePt hT e n k) ω) fun k =>
      hXm (gluePt hT e n k)
  have hstep : ∀ M : ℝ, 0 ≤ M → K ≤ M →
      ∫ ω in H, min (m.X e ω) M ∂m.P ≤ ∫ ω in H, m.X (τ ω) ω ∂m.P := by
    intro M hM hKM
    have hc : ConvexOn ℝ Set.univ fun x : ℝ => max (-x) (-M) :=
      (concaveOn_id convex_univ).neg.sup (convexOn_const _ convex_univ)
    have hl : ∃ L, LipschitzWith L fun x : ℝ => max (-x) (-M) :=
      ⟨1, (LipschitzWith.id.neg).max_const (-M)⟩
    have hj : ∀ n : ℕ, ∫ ω in H, min (m.X e ω) M ∂m.P ≤
        ∫ ω in H, min (m.X (gluePt hT e n (glueIx n (τ ω))) ω) M ∂m.P := fun n => by
      have := glue_stopped_jensen m hτ hH hc hl n
      simp only [max_neg_neg, integral_neg] at this
      exact neg_le_neg_iff.1 this
    have hlim : Tendsto (fun n : ℕ =>
        ∫ ω in H, min (m.X (gluePt hT e n (glueIx n (τ ω))) ω) M ∂m.P) atTop
        (𝓝 (∫ ω in H, min (m.X (τ ω) ω) M ∂m.P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => M)
        (fun n => ((hgm n).min measurable_const).aestronglyMeasurable) (integrable_const _)
        (fun n => ?_) ?_
      · filter_upwards [ae_restrict_of_ae h0] with ω h
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (h _) hM)]
        exact min_le_right _ _
      · filter_upwards [ae_restrict_of_ae m.cadlag] with ω h
        exact (glue_tendsto hT (hτe ω) h).min tendsto_const_nhds
    refine (ge_of_tendsto' hlim hj).trans (le_of_eq (setIntegral_congr_fun hHm fun ω hω => ?_))
    exact min_eq_left ((hK ω hω).trans hKM)
  have hlim : Tendsto (fun n : ℕ => ∫ ω in H, min (m.X e ω) n ∂m.P) atTop
      (𝓝 (∫ ω in H, m.X e ω ∂m.P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => |m.X e ω|)
      (fun n => ((hXm e).min measurable_const).aestronglyMeasurable)
      (m.martingale.integrable e).abs.integrableOn (fun n => ?_) ?_
    · filter_upwards [ae_restrict_of_ae h0] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (h _) n.cast_nonneg), abs_of_nonneg (h _)]
      exact min_le_left _ _
    · refine ae_of_all _ fun ω => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈m.X e ω⌉₊] with n hn
      exact (min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))).symm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈K⌉₊] with n hn
  exact hstep n n.cast_nonneg ((Nat.le_ceil _).trans (by exact_mod_cast hn))

end

/-- The integral over `[0, T]` of `u ↦ P(H ∩ {Z ≤ u})` is `E[1_H (T - Z)⁺]`, for `Z ≥ 0`. -/
theorem glue_layer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ} (hT : 0 ≤ T) {Z : Ω → ℝ} (hZ : Measurable Z) (h0 : ∀ ω, 0 ≤ Z ω) (H : Set Ω) :
    ∫ u in (0 : ℝ)..T, P.real (H ∩ {ω | Z ω ≤ u}) = ∫ ω in H, max (T - Z ω) 0 ∂P := by
  have hm : MeasurableSet {p : ℝ × Ω | Z p.2 ≤ p.1} :=
    measurableSet_le (hZ.comp measurable_snd) measurable_fst
  have h1 : ∀ u : ℝ, P.real (H ∩ {ω | Z ω ≤ u}) =
      ∫ ω in H, {p : ℝ × Ω | Z p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)) (u, ω) ∂P := fun u => by
    have : (fun ω => {p : ℝ × Ω | Z p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)) (u, ω)) =
        {ω | Z ω ≤ u}.indicator 1 := by
      ext ω
      by_cases h : Z ω ≤ u <;> simp [h]
    have hs : MeasurableSet {ω | Z ω ≤ u} := hZ measurableSet_Iic
    rw [this, integral_indicator_one hs, measureReal_restrict_apply hs, Set.inter_comm]
  simp_rw [h1]
  rw [intervalIntegral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have e : (fun u : ℝ => {p : ℝ × Ω | Z p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)) (u, ω)) =
        (Set.Ici (Z ω)).indicator 1 := by
      ext u
      by_cases h : Z ω ≤ u <;> simp [h]
    simp only [e]
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      integral_indicator_one measurableSet_Ici, measureReal_restrict_apply measurableSet_Ici]
    have : Set.Ici (Z ω) ∩ Set.Icc 0 T = Set.Icc (Z ω) T := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (h0 ω).trans h.1, h.2⟩⟩
    rw [this, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal']
  · have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Set.uIoc_of_le hT]; exact measure_Ioc_lt_top⟩
    exact (integrable_const (1 : ℝ)).indicator hm

end AmericanPutPremiumCalibratedNearExpiry
