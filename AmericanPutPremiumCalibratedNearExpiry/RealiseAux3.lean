/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.RealiseAux2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# From the dyadic times to the interval

The right limits of a marked martingale on the dyadic times, over a complete filtration, with its
own value at `T`, define a process on `[0, T]`. If the values of this process are integrable, it is
a martingale for a filtration that satisfies the usual conditions. The first marked time is a
stopping time.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- A marked martingale on the dyadic times, for a filtration that contains all null sets. -/
structure RealiseData {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ)
    (𝒢 : Filtration (dyadicTimes T) mΩ) (Y : dyadicTimes T → Ω → ℝ)
    (H : dyadicTimes T → Set Ω) : Prop where
  pos : 0 < T
  complete : ∀ (d : dyadicTimes T) (s : Set Ω), P s = 0 → MeasurableSet[𝒢 d] s
  martingale : Martingale Y 𝒢 P
  mark_measurable : ∀ d, MeasurableSet[𝒢 d] (H d)
  mark_mono : ∀ d e, d ≤ e → ∀ᵐ ω ∂P, ω ∈ H d → ω ∈ H e
  mark_nonneg : ∀ d, ∀ᵐ ω ∂P, ω ∈ H d → 0 ≤ Y d ω

/-- The intersection of the dyadic histories strictly after `t`, and the full history at `T`. -/
def realiseFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    (𝒢 : Filtration (dyadicTimes T) mΩ) : Filtration (Set.Icc (0 : ℝ) T) mΩ where
  seq t := ⨅ d : {d : dyadicTimes T // (t : ℝ) < d ∨ d = realiseTop T}, 𝒢 d
  mono' _ _ hst := le_iInf fun d => iInf_le_of_le
    ⟨d.1, d.2.imp_left (lt_of_le_of_lt (Subtype.coe_le_coe.2 hst))⟩ le_rfl
  le' _ := iInf_le_of_le ⟨realiseTop T, .inr rfl⟩ (𝒢.le _)

theorem realise_measurableSet_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    {𝒢 : Filtration (dyadicTimes T) mΩ} {t : Set.Icc (0 : ℝ) T} {s : Set Ω} :
    MeasurableSet[realiseFiltration 𝒢 t] s ↔
      ∀ d : dyadicTimes T, (t : ℝ) < d ∨ d = realiseTop T → MeasurableSet[𝒢 d] s := by
  change MeasurableSet[⨅ d : {d : dyadicTimes T // (t : ℝ) < d ∨ d = realiseTop T}, 𝒢 d] s ↔ _
  rw [MeasurableSpace.measurableSet_iInf]
  exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d.1 d.2⟩

/-- The event that all dyadic times strictly after `t` are marked, and `T` as well. -/
def realiseMark {Ω : Type*} {T : ℝ} (H : dyadicTimes T → Set Ω) (t : ℝ) : Set Ω :=
  {ω | ω ∈ H (realiseTop T) ∧ ∀ d : dyadicTimes T, t < d → ω ∈ H d}

theorem realise_measurable_congr {Ω β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace β]
    {P : Measure Ω} {m : MeasurableSpace Ω} (hm : ∀ s, P s = 0 → MeasurableSet[m] s)
    {f g : Ω → β} (hg : Measurable[m] g) (hfg : f =ᵐ[P] g) : Measurable[m] f := by
  intro B hB
  have hN : P {ω | ¬ f ω = g ω} = 0 := hfg
  have h : f ⁻¹' B = (g ⁻¹' B \ {ω | ¬ f ω = g ω}) ∪ (f ⁻¹' B ∩ {ω | ¬ f ω = g ω}) := by
    ext ω
    by_cases h : f ω = g ω <;> simp [h]
  rw [h]
  exact ((hg hB).diff (hm _ hN)).union (hm _ (measure_mono_null Set.inter_subset_right hN))

theorem realise_measurableSet_congr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : MeasurableSpace Ω} (hm : ∀ s, P s = 0 → MeasurableSet[m] s)
    {A B : Set Ω} (hB : MeasurableSet[m] B) (hAB : ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ B) :
    MeasurableSet[m] A := by
  have hN : P {ω | ¬ (ω ∈ A ↔ ω ∈ B)} = 0 := hAB
  have h : A = (B \ {ω | ¬ (ω ∈ A ↔ ω ∈ B)}) ∪ (A ∩ {ω | ¬ (ω ∈ A ↔ ω ∈ B)}) := by
    ext ω
    by_cases h : ω ∈ A <;> by_cases h' : ω ∈ B <;> simp [h, h']
  rw [h]
  exact (hB.diff (hm _ hN)).union (hm _ (measure_mono_null Set.inter_subset_right hN))

theorem realise_right_tendsto {T t : ℝ} (hT : 0 < T) :
    Tendsto (fun d : dyadicTimes T => (d : ℝ)) (realiseRight T t) (𝓝[Set.Icc 0 T] t) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_comap.mono_right nhdsWithin_le_nhds) (.of_forall (realise_dyadic_mem hT))

namespace RealiseData

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {𝒢 : Filtration (dyadicTimes T) mΩ} {Y : dyadicTimes T → Ω → ℝ} {H : dyadicTimes T → Set Ω}

omit [IsProbabilityMeasure P] in
theorem lt_or_eq_top (t : Set.Icc (0 : ℝ) T) : (t : ℝ) < T ∨ (t : ℝ) = T := t.2.2.lt_or_eq

omit [IsProbabilityMeasure P] in
theorem usual (h : RealiseData P T 𝒢 Y H) : UsualConditions (realiseFiltration 𝒢) P where
  complete _ _ hs := realise_measurableSet_iff.2 fun d _ => h.complete d _ hs
  rightContinuous t := by
    rcases lt_or_eq_top t with ht | ht
    · have hmax : ¬ IsMax t := fun hm =>
        (hm (b := ⟨T, h.pos.le, le_rfl⟩) t.2.2).not_gt ht
      rw [Filtration.rightCont_eq_of_not_isMax _ hmax]
      intro s hs
      refine realise_measurableSet_iff.2 fun d hd => ?_
      have hd' : (t : ℝ) < d := hd.elim id fun h' => by rw [h']; exact ht
      obtain ⟨j, hj1, hj2⟩ := exists_between hd'
      have hj : t < ⟨j, t.2.1.trans hj1.le, hj2.le.trans (realise_dyadic_mem h.pos d).2⟩ := hj1
      have h1 := iInf₂_le (f := fun (j : Set.Icc (0 : ℝ) T) (_ : j > t) => realiseFiltration 𝒢 j)
        _ hj s hs
      exact realise_measurableSet_iff.1 h1 d (.inl hj2)
    · have hmax : IsMax t := fun b _ => Subtype.coe_le_coe.1 (b.2.2.trans ht.ge)
      rw [Filtration.rightCont_eq_of_isMax _ hmax]

theorem ae_regular (h : RealiseData P T 𝒢 Y H) : ∀ᵐ ω ∂P, RealiseRegular fun d => Y d ω :=
  realise_ae_regular h.pos h.martingale

theorem ae_tendsto (h : RealiseData P T 𝒢 Y H) {t : ℝ} (h0 : 0 ≤ t) (ht : t < T) :
    ∀ᵐ ω ∂P, Tendsto (fun d => Y d ω) (realiseRight T t)
      (𝓝 (realisePath (fun d => Y d ω) t)) := by
  filter_upwards [h.ae_regular] with ω hω using hω.tendsto_path h0 ht

theorem measurable_path (h : RealiseData P T 𝒢 Y H) (t : Set.Icc (0 : ℝ) T) :
    Measurable[realiseFiltration 𝒢 t] fun ω => realisePath (fun d => Y d ω) t := by
  intro B hB
  refine realise_measurableSet_iff.2 fun d hd => ?_
  suffices hm : Measurable[𝒢 d] fun ω => realisePath (fun d => Y d ω) t from hm hB
  rcases lt_or_eq_top t with ht | ht
  · have hd' : (t : ℝ) < d := hd.elim id fun h' => by rw [h']; exact ht
    have := realise_right_neBot h.pos t.2.1 ht
    obtain ⟨u, hu⟩ := exists_seq_tendsto (realiseRight T t)
    have hud := hu.eventually ((realise_right_basis T t).mem_of_mem hd')
    classical
    have hm : ∀ n, Measurable[𝒢 d] fun ω => if u n ≤ d then Y (u n) ω else 0 := fun n => by
      by_cases he : u n ≤ d
      · simp only [he, ite_true]
        exact ((h.martingale.1 (u n)).mono (𝒢.mono he)).measurable
      · simp only [he, ite_false]
        exact measurable_const
    refine realise_measurable_congr (h.complete d) (Measurable.limsup hm) ?_
    filter_upwards [h.ae_tendsto t.2.1 ht] with ω hω
    refine (Tendsto.limsup_eq ((hω.comp hu).congr' ?_)).symm
    filter_upwards [hud] with n hn
    have he' : u n ≤ d := hn.2.le
    simp [he']
  · have hd' : d = realiseTop T := hd.elim
      (fun h' => ((realise_dyadic_mem h.pos d).2.not_gt (ht.symm.trans_lt h')).elim) id
    subst hd'
    simp only [ht, realise_path_top]
    exact (h.martingale.1 (realiseTop T)).measurable

omit [IsProbabilityMeasure P] in
theorem ae_mark_mono (h : RealiseData P T 𝒢 Y H) :
    ∀ᵐ ω ∂P, ∀ d e, d ≤ e → ω ∈ H d → ω ∈ H e := by
  rw [ae_all_iff]; intro d
  rw [ae_all_iff]; intro e
  by_cases hde : d ≤ e
  · filter_upwards [h.mark_mono d e hde] with ω hω _ using hω
  · exact .of_forall fun _ h' => absurd h' hde

omit [IsProbabilityMeasure P] in
theorem measurableSet_mark (h : RealiseData P T 𝒢 Y H) (t : Set.Icc (0 : ℝ) T) :
    MeasurableSet[realiseFiltration 𝒢 t] (realiseMark H t) := by
  refine realise_measurableSet_iff.2 fun d hd => ?_
  have hB : MeasurableSet[𝒢 d]
      (H d ∩ ⋂ e : {e : dyadicTimes T // (t : ℝ) < e ∧ e ≤ d}, H e) :=
    (h.mark_measurable d).inter (MeasurableSet.iInter fun e => 𝒢.mono e.2.2 _
      (h.mark_measurable e))
  refine realise_measurableSet_congr (h.complete d) hB ?_
  filter_upwards [h.ae_mark_mono] with ω hω
  rw [Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hd.elim (h2 d) fun h' => h' ▸ h1, fun e => h2 e e.2.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hω _ _ (realise_le_top h.pos d) h1, fun e he => ?_⟩
    rcases le_total e d with hed | hed
    · exact h2 ⟨e, he, hed⟩
    · exact hω _ _ hed h1

/-- Marked paths stay nonnegative. -/
theorem ae_nonneg (h : RealiseData P T 𝒢 Y H) :
    ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ) T, ω ∈ realiseMark H t →
      0 ≤ realisePath (fun d => Y d ω) t := by
  filter_upwards [h.ae_regular, ae_all_iff.2 h.mark_nonneg] with ω hω hn t ht
  rcases lt_or_eq_top t with ht' | ht'
  · exact hω.path_mem h.pos isClosed_Ici (fun d h1 _ => hn d (ht.2 d h1)) t.2.1 ht' le_rfl ht'
  · rw [ht', realise_path_top]
    exact hn _ ht.1

theorem hasLaw (h : RealiseData P T 𝒢 Y H) {μ : ℝ → Measure ℝ}
    (hμ : ∀ d : dyadicTimes T, P.map (Y d) = μ d)
    (hp : ∀ t ∈ Set.Icc 0 T, IsProbabilityMeasure (μ t))
    (hw : ∀ f : BoundedContinuousFunction ℝ ℝ,
      ContinuousOn (fun t => ∫ y, f y ∂μ t) (Set.Icc 0 T)) (t : Set.Icc (0 : ℝ) T) :
    HasLaw (fun ω => realisePath (fun d => Y d ω) t) (μ t) P := by
  have hm := (h.measurable_path t).mono ((realiseFiltration 𝒢).le t) le_rfl
  have hYm : ∀ d, Measurable (Y d) := fun d => ((h.martingale.1 d).mono (𝒢.le d)).measurable
  refine ⟨hm.aemeasurable, ?_⟩
  rcases lt_or_eq_top t with ht | ht
  · have := hp t t.2
    have := realise_right_neBot h.pos t.2.1 ht
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    have h1 : Tendsto (fun d => ∫ ω, f (Y d ω) ∂P) (realiseRight T t)
        (𝓝 (∫ ω, f (realisePath (fun d => Y d ω) t) ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
        (.of_forall fun d => (f.continuous.measurable.comp (hYm d)).aestronglyMeasurable)
        (.of_forall fun d => .of_forall fun ω => f.norm_coe_le_norm _) (integrable_const _) ?_
      filter_upwards [h.ae_tendsto t.2.1 ht] with ω hω
      exact (f.continuous.tendsto _).comp hω
    refine tendsto_nhds_unique h1 (((hw f t t.2).tendsto.comp (realise_right_tendsto h.pos)).congr
      fun d => ?_)
    simp only [Function.comp_apply]
    rw [← hμ d, integral_map (hYm d).aemeasurable f.continuous.aestronglyMeasurable]
  · simp only [ht, realise_path_top]
    exact hμ (realiseTop T)

theorem path_eq_condExp (h : RealiseData P T 𝒢 Y H) (t : Set.Icc (0 : ℝ) T)
    (hi : Integrable (fun ω => realisePath (fun d => Y d ω) t) P) :
    (fun ω => realisePath (fun d => Y d ω) t) =ᵐ[P]
      P[Y (realiseTop T) | realiseFiltration 𝒢 t] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq ((realiseFiltration 𝒢).le t)
    (h.martingale.integrable _) (fun s _ _ => hi.integrableOn) (fun s hs _ => ?_)
    (h.measurable_path t).stronglyMeasurable.aestronglyMeasurable
  rcases lt_or_eq_top t with ht | ht
  · have := realise_right_neBot h.pos t.2.1 ht
    obtain ⟨u, hu⟩ := exists_seq_tendsto (realiseRight T t)
    have hui : UniformIntegrable (fun n => Y (u n)) 1 P :=
      ((h.martingale.integrable (realiseTop T)).uniformIntegrable_condExp
        (ℱ := fun n => 𝒢 (u n)) fun n => 𝒢.le _).ae_eq
        fun n => h.martingale.2 _ _ (realise_le_top h.pos _)
    have hL := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => (h.martingale.integrable (u n)).1) (memLp_one_iff_integrable.2 hi) hui.1
      (by filter_upwards [h.ae_tendsto t.2.1 ht] with ω hω using hω.comp hu)
    have h1 := tendsto_setIntegral_of_L1' _ (.of_forall fun n => h.martingale.integrable (u n)) hL s
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    have hu' := hu.eventually ((realise_right_basis T t).mem_of_mem ht)
    filter_upwards [hu'] with n hn
    exact (h.martingale.setIntegral_eq (realise_le_top h.pos (u n))
      (realise_measurableSet_iff.1 hs _ (.inl hn.1))).symm
  · simp only [ht, realise_path_top]

theorem martingale_path (h : RealiseData P T 𝒢 Y H)
    (hi : ∀ t : Set.Icc (0 : ℝ) T, Integrable (fun ω => realisePath (fun d => Y d ω) t) P) :
    Martingale (fun (t : Set.Icc (0 : ℝ) T) ω => realisePath (fun d => Y d ω) t)
      (realiseFiltration 𝒢) P := by
  refine (martingale_condExp (Y (realiseTop T)) (realiseFiltration 𝒢) P).congr
    (fun t => (h.measurable_path t).stronglyMeasurable) fun t => (h.path_eq_condExp t (hi t)).symm

theorem measure_mark (h : RealiseData P T 𝒢 Y H) {α : ℝ → Measure ℝ}
    (hα : ∀ d : dyadicTimes T, P.real (H d) = (α d).real Set.univ)
    (hw : ContinuousOn (fun t => (α t).real Set.univ) (Set.Icc 0 T)) (t : Set.Icc (0 : ℝ) T) :
    P.real (realiseMark H t) = (α t).real Set.univ := by
  rcases lt_or_eq_top t with ht | ht
  · have := realise_right_neBot h.pos t.2.1 ht
    have hHm : ∀ d, MeasurableSet (H d) := fun d => 𝒢.le d _ (h.mark_measurable d)
    have hMm := (realiseFiltration 𝒢).le t _ (h.measurableSet_mark t)
    have h1 : Tendsto (fun d => ∫ ω, (H d).indicator (fun _ => (1 : ℝ)) ω ∂P) (realiseRight T t)
        (𝓝 (∫ ω, (realiseMark H t).indicator (fun _ => (1 : ℝ)) ω ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        (.of_forall fun d => (measurable_const.indicator (hHm d)).aestronglyMeasurable)
        (.of_forall fun d => .of_forall fun ω => ?_) (integrable_const _) ?_
      · by_cases hω : ω ∈ H d <;> simp [hω]
      filter_upwards [h.ae_mark_mono] with ω hω
      refine tendsto_const_nhds.congr' ?_
      by_cases hM : ω ∈ realiseMark H t
      · filter_upwards [(realise_right_basis T t).mem_of_mem ht] with d hd
        rw [Set.indicator_of_mem hM, Set.indicator_of_mem (hM.2 d hd.1)]
      · have : ∃ e : dyadicTimes T, (t : ℝ) < e ∧ ω ∉ H e := by
          by_contra! hcon
          exact hM ⟨hcon _ ht, hcon⟩
        obtain ⟨e, he, he'⟩ := this
        filter_upwards [(realise_right_basis T t).mem_of_mem he] with d hd
        rw [Set.indicator_of_notMem hM, Set.indicator_of_notMem fun hd' =>
          he' (hω d e hd.2.le hd')]
    simp only [integral_indicator_const _ (hHm _), integral_indicator_const _ hMm, smul_eq_mul,
      mul_one] at h1
    refine tendsto_nhds_unique h1 (((hw t t.2).tendsto.comp (realise_right_tendsto h.pos)).congr
      fun d => ?_)
    exact (hα d).symm
  · have : realiseMark H t = H (realiseTop T) := by
      ext ω
      refine ⟨fun h' => h'.1, fun h' => ⟨h', fun d hd => ?_⟩⟩
      exact ((realise_dyadic_mem h.pos d).2.not_gt (ht.symm.trans_lt hd)).elim
    rw [this, ht]
    exact hα (realiseTop T)

end RealiseData

/-! ### The first marked time -/

theorem realise_exists_first {Ω : Type*} {T : ℝ} (H : dyadicTimes T → Set Ω) (ω : Ω) :
    ∃ r : WithTop (Set.Icc (0 : ℝ) T), ∀ t : Set.Icc (0 : ℝ) T, r ≤ t ↔ ω ∈ realiseMark H t := by
  by_cases hne : ∃ t : Set.Icc (0 : ℝ) T, ω ∈ realiseMark H t
  · obtain ⟨t₀, ht₀⟩ := hne
    set A : Set ℝ := {t | t ∈ Set.Icc 0 T ∧ ω ∈ realiseMark H t} with hA
    have hbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
    have hmem : sInf A ∈ Set.Icc 0 T :=
      ⟨le_csInf ⟨t₀, t₀.2, ht₀⟩ fun t ht => ht.1.1, (csInf_le hbdd ⟨t₀.2, ht₀⟩).trans t₀.2.2⟩
    refine ⟨((⟨sInf A, hmem⟩ : Set.Icc (0 : ℝ) T) : WithTop _), fun t => ?_⟩
    rw [WithTop.coe_le_coe]
    constructor
    · intro ht
      refine ⟨ht₀.1, fun d hd => ?_⟩
      obtain ⟨s, hs, hsd⟩ := exists_lt_of_csInf_lt (s := A) ⟨t₀, t₀.2, ht₀⟩
        ((Subtype.coe_le_coe.2 ht).trans_lt hd)
      exact hs.2.2 d hsd
    · exact fun ht => csInf_le hbdd ⟨t.2, ht⟩
  · push Not at hne
    exact ⟨⊤, fun t => ⟨fun h => absurd h (by simp), fun h => absurd h (hne t)⟩⟩

/-- The first marked time, with value `⊤` on paths that are never marked. -/
noncomputable def realiseFirst {Ω : Type*} {T : ℝ} (H : dyadicTimes T → Set Ω)
    (ω : Ω) : WithTop (Set.Icc (0 : ℝ) T) := (realise_exists_first H ω).choose

theorem realise_first_le_iff {Ω : Type*} {T : ℝ} (H : dyadicTimes T → Set Ω) (ω : Ω)
    (t : Set.Icc (0 : ℝ) T) : realiseFirst H ω ≤ t ↔ ω ∈ realiseMark H t :=
  (realise_exists_first H ω).choose_spec t

end AmericanPutPremiumCalibratedNearExpiry
