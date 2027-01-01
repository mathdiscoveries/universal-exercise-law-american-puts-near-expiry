/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Instances
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Changes of time and state, and optional sampling

A calibrated martingale stays one after an order isomorphism of the time interval and an affine map
of the state. For a stop after which the martingale is bounded, its value at the stop and its last
value have the same integral over the event of stopping. The time left at a stop has mean equal to
the integral of the distribution function of the stop.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Change of time -/

/-- The increasing linear bijection of `[0, T']` onto `[0, T]`. -/
noncomputable def putScale {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    Set.Icc (0 : ℝ) T' ≃o Set.Icc (0 : ℝ) T where
  toFun u := ⟨T / T' * u, mul_nonneg (by positivity) u.2.1, by
    calc T / T' * u ≤ T / T' * T' := by gcongr; exact u.2.2
      _ = T := by field_simp⟩
  invFun u := ⟨T' / T * u, mul_nonneg (by positivity) u.2.1, by
    calc T' / T * u ≤ T' / T * T := by gcongr; exact u.2.2
      _ = T' := by field_simp⟩
  left_inv u := by ext; simp only; field_simp
  right_inv u := by ext; simp only; field_simp
  map_rel_iff' {a b} := by
    change T / T' * (a : ℝ) ≤ T / T' * b ↔ (a : ℝ) ≤ b
    exact mul_le_mul_iff_right₀ (by positivity)

theorem putScale_apply {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') (u : Set.Icc (0 : ℝ) T') :
    (putScale hT hT' u : ℝ) = T / T' * u := rfl

/-- The filtration `𝓕` read along an order isomorphism of the times. -/
def putReindex.{u} {T T' : ℝ} {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ) (e : Set.Icc (0 : ℝ) T' ≃o Set.Icc (0 : ℝ) T) :
    Filtration (Set.Icc (0 : ℝ) T') mΩ where
  seq t := 𝓕 (e t)
  mono' _ _ h := 𝓕.mono (e.monotone h)
  le' t := 𝓕.le (e t)

theorem putReindex_usual.{u} {T T' : ℝ} {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} (h : UsualConditions 𝓕 P)
    (e : Set.Icc (0 : ℝ) T' ≃o Set.Icc (0 : ℝ) T) : UsualConditions (putReindex 𝓕 e) P where
  complete i s hs := h.complete (e i) s hs
  rightContinuous i := by
    by_cases hi : IsMax i
    · rw [Filtration.rightCont_eq_of_isMax _ hi]
    · have hi' : ¬ IsMax (e i) := fun hm => hi fun j hj =>
        e.le_iff_le.1 (hm (e.le_iff_le.2 hj))
      refine le_trans ?_ (h.rightContinuous (e i))
      rw [Filtration.rightCont_eq_of_not_isMax _ hi, Filtration.rightCont_eq_of_not_isMax _ hi']
      refine le_iInf₂ fun j hj => ?_
      refine iInf₂_le_of_le (e.symm j) ((e.lt_symm_apply).2 hj) (le_of_eq ?_)
      change 𝓕 (e (e.symm j)) = 𝓕 j
      rw [e.apply_symm_apply]

theorem putReindex_cadlag {T T' : ℝ} {f : Set.Icc (0 : ℝ) T → ℝ} (h : IsCadlag f)
    (e : Set.Icc (0 : ℝ) T' ≃o Set.Icc (0 : ℝ) T) : IsCadlag fun t => f (e t) where
  isRightContinuous t := (h.isRightContinuous (e t)).comp
    e.continuous.continuousWithinAt fun _ hx => e.strictMono hx
  tendsto_nhdsLT t := by
    obtain ⟨l, hl⟩ := h.tendsto_nhdsLT (e t)
    exact ⟨l, hl.comp (e.continuous.continuousWithinAt.tendsto_nhdsWithin
      fun _ hx => e.strictMono hx)⟩

/-- The calibrated martingale `A + B X` on a new time interval. -/
noncomputable def putAffine.{u} {T T' : ℝ} {μ ν : ℝ → Measure ℝ} (m : CalibratedMartingale.{u} T μ)
    (hT' : 0 ≤ T') (e : Set.Icc (0 : ℝ) T' ≃o Set.Icc (0 : ℝ) T) (A B : ℝ)
    (hν : ∀ t : Set.Icc (0 : ℝ) T', (μ (e t)).map (fun x => A + B * x) = ν t) :
    CalibratedMartingale.{u} T' ν where
  horizon_nonneg := hT'
  Ω := m.Ω
  P := m.P
  𝓕 := putReindex m.𝓕 e
  usual := putReindex_usual m.usual e
  X t ω := A + B * m.X (e t) ω
  martingale := by
    have h := (martingale_const m.𝓕 m.P A).add (m.martingale.smul B)
    exact ⟨fun t => h.1 (e t), fun s t hst => h.2 _ _ (e.monotone hst)⟩
  cadlag := by
    filter_upwards [m.cadlag] with ω hω
    exact (putReindex_cadlag hω e).continuous_comp (g := fun x => A + B * x) (by fun_prop)
  marginal t := by
    have h := m.marginal (e t)
    refine ⟨(h.aemeasurable.const_mul B).const_add A, ?_⟩
    rw [← hν t, ← h.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) h.aemeasurable]
    rfl

theorem putMap_le {T T' : ℝ} (e : Set.Icc (0 : ℝ) T' ≃o Set.Icc (0 : ℝ) T)
    (r : WithTop (Set.Icc (0 : ℝ) T)) (t : Set.Icc (0 : ℝ) T') :
    WithTop.map e.symm r ≤ t ↔ r ≤ e t := by
  induction r using WithTop.recTopCoe with
  | top => simp
  | coe s =>
    rw [WithTop.map_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact e.symm_apply_le

/-! ### Paths -/

/-- A càdlàg path that is nonnegative on a dense set of times and at the last time is
nonnegative. -/
theorem putPath_nonneg {T : ℝ} (hT : 0 ≤ T) {f : Set.Icc (0 : ℝ) T → ℝ} (hf : IsCadlag f)
    {D : Set (Set.Icc (0 : ℝ) T)} (hD : Dense D) (h : ∀ t ∈ D, 0 ≤ f t)
    (hlast : 0 ≤ f ⟨T, Set.right_mem_Icc.2 hT⟩) (t : Set.Icc (0 : ℝ) T) : 0 ≤ f t := by
  rcases t.2.2.eq_or_lt with ht | ht
  · have : t = ⟨T, Set.right_mem_Icc.2 hT⟩ := Subtype.ext ht
    rwa [this]
  by_contra hneg
  have h1 : ∀ᶠ s in 𝓝[>] t, f s < 0 := (hf.isRightContinuous t).eventually_lt_const (not_le.1 hneg)
  have hlt : t < ⟨T, Set.right_mem_Icc.2 hT⟩ := ht
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hlt).1 h1
  obtain ⟨s, hs, hsD⟩ := hD.inter_open_nonempty _ (isOpen_Ioo (a := t) (b := b))
    (Set.nonempty_Ioo.2 hb)
  exact absurd (h s hsD) (not_le.2 (hb' hs))

/-! ### Mean time left -/

theorem putTimeLeft_iff {T : ℝ} (r : WithTop (Set.Icc (0 : ℝ) T)) {x : ℝ} (hx : 0 < x) :
    x ≤ timeLeft T r ↔ ∃ t : Set.Icc (0 : ℝ) T, r = t ∧ (t : ℝ) ≤ T - x := by
  induction r using WithTop.recTopCoe with
  | top =>
    refine ⟨fun h => absurd h (not_le.2 hx), ?_⟩
    rintro ⟨t, ht, -⟩
    exact absurd ht.symm WithTop.coe_ne_top
  | coe s =>
    change x ≤ max (T - (s : ℝ)) 0 ↔ _
    rw [le_max_iff]
    constructor
    · rintro (h | h)
      · exact ⟨s, rfl, by linarith⟩
      · exact absurd h (not_le.2 hx)
    · rintro ⟨t, ht, h⟩
      obtain rfl := WithTop.coe_injective ht
      exact Or.inl (by linarith)

theorem putTimeLeft_nonneg {T : ℝ} (r : WithTop (Set.Icc (0 : ℝ) T)) : 0 ≤ timeLeft T r := by
  induction r using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe s => exact le_max_right _ _

theorem putTimeLeft_le {T : ℝ} (hT : 0 ≤ T) (r : WithTop (Set.Icc (0 : ℝ) T)) :
    timeLeft T r ≤ T := by
  induction r using WithTop.recTopCoe with
  | top => exact hT
  | coe s => exact max_le (by linarith [s.2.1]) hT

theorem putStop_set {T : ℝ} (r : WithTop (Set.Icc (0 : ℝ) T)) (s : Set.Icc (0 : ℝ) T) :
    (∃ t : Set.Icc (0 : ℝ) T, r = t ∧ (t : ℝ) ≤ s) ↔ r ≤ s := by
  constructor
  · rintro ⟨t, rfl, h⟩
    exact WithTop.coe_le_coe.2 h
  · intro h
    obtain ⟨t, ht, h'⟩ := WithTop.le_coe_iff.1 h
    exact ⟨t, ht, h'⟩

/-- The mean time left at a stop is the integral of the distribution function of the stop. -/
theorem putTimeLeft_integral.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {T : ℝ} (hT : 0 ≤ T) {ρ : Ω → WithTop (Set.Icc (0 : ℝ) T)}
    (hρ : ∀ t : Set.Icc (0 : ℝ) T, MeasurableSet {ω | ρ ω ≤ t}) :
    Integrable (fun ω => timeLeft T (ρ ω)) P ∧ ∫ ω, timeLeft T (ρ ω) ∂P =
      ∫ u in (0 : ℝ)..T, P.real {ω | ∃ t : Set.Icc (0 : ℝ) T, ρ ω = t ∧ (t : ℝ) ≤ u} := by
  have hm : Measurable fun ω => timeLeft T (ρ ω) := by
    refine measurable_of_Ici fun x => ?_
    rcases le_or_gt x 0 with hx | hx
    · have : (fun ω => timeLeft T (ρ ω)) ⁻¹' Set.Ici x = Set.univ :=
        Set.eq_univ_of_forall fun ω => hx.trans (putTimeLeft_nonneg _)
      rw [this]; exact MeasurableSet.univ
    rcases le_or_gt x T with hxT | hxT
    · convert hρ ⟨T - x, by linarith, by linarith⟩ using 1
      ext ω
      exact (putTimeLeft_iff _ hx).trans (putStop_set _ ⟨T - x, by linarith, by linarith⟩)
    · have : (fun ω => timeLeft T (ρ ω)) ⁻¹' Set.Ici x = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω h =>
          absurd (h.trans (putTimeLeft_le hT _)) (not_le.2 hxT)
      rw [this]; exact MeasurableSet.empty
  have hi : Integrable (fun ω => timeLeft T (ρ ω)) P := by
    refine Integrable.mono' (integrable_const T) hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (putTimeLeft_nonneg _)]
    exact putTimeLeft_le hT _
  refine ⟨hi, ?_⟩
  rw [hi.integral_eq_integral_Ioc_meas_le (M := T)
    (Eventually.of_forall fun ω => putTimeLeft_nonneg _)
    (Eventually.of_forall fun ω => putTimeLeft_le hT _),
    ← intervalIntegral.integral_of_le hT]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
    (fun u => P.real {ω | ∃ t : Set.Icc (0 : ℝ) T, ρ ω = t ∧ (t : ℝ) ≤ u}) T
  rw [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
  rw [Set.uIoc_of_le hT] at hx
  congr 1
  ext ω
  exact putTimeLeft_iff _ hx.1

/-! ### Optional sampling -/

/-- Let `τ` be a time with `H ∩ {τ ≤ t}` in the σ-algebra at time `t` for every `t`, such that
`|X t| ≤ K` on `H` for `t ≥ τ`. Then `X_τ` and the last value of `X` have the same integral over
`H`. -/
theorem putSampling.{u} {T : ℝ} (hT : 0 < T) {ν : ℝ → Measure ℝ} (m : CalibratedMartingale.{u} T ν)
    {H : Set m.Ω} (hH : MeasurableSet H) {τ : m.Ω → Set.Icc (0 : ℝ) T}
    (hτ : ∀ t, MeasurableSet[m.𝓕 t] (H ∩ {ω | τ ω ≤ t})) {K : ℝ}
    (hb : ∀ᵐ ω ∂m.P, ω ∈ H → ∀ t, τ ω ≤ t → |m.X t ω| ≤ K) :
    AEStronglyMeasurable (fun ω => m.X (τ ω) ω) (m.P.restrict H) ∧
      ∫ ω in H, m.X (τ ω) ω ∂m.P =
        ∫ ω in H, m.X ⟨T, Set.right_mem_Icc.2 hT.le⟩ ω ∂m.P := by
  let g : ℕ → ℕ → Set.Icc (0 : ℝ) T := fun n k =>
    ⟨min (T * k / (n + 1)) T, le_min (by positivity) hT.le, min_le_right _ _⟩
  let κ : ℕ → m.Ω → ℕ := fun n ω => ⌈(n + 1) * (τ ω : ℝ) / T⌉₊
  have hκ : ∀ n k ω, κ n ω ≤ k ↔ τ ω ≤ g n k := fun n k ω => by
    have hn : (0 : ℝ) < n + 1 := by positivity
    change ⌈(n + 1) * (τ ω : ℝ) / T⌉₊ ≤ k ↔ (τ ω : ℝ) ≤ min (T * k / (n + 1)) T
    rw [Nat.ceil_le, le_min_iff, div_le_iff₀ hT, le_div_iff₀ hn]
    constructor
    · exact fun h => ⟨by linarith, (τ ω).2.2⟩
    · exact fun h => by linarith [h.1]
  have hκN : ∀ n ω, κ n ω ≤ n + 1 := fun n ω => by
    rw [hκ]
    change (τ ω : ℝ) ≤ min (T * (n + 1 : ℕ) / (n + 1)) T
    have : T * ((n + 1 : ℕ) : ℝ) / (n + 1) = T := by push_cast; field_simp
    rw [this, min_self]
    exact (τ ω).2.2
  have hA : ∀ n k, MeasurableSet[m.𝓕 (g n k)] (H ∩ {ω | κ n ω = k}) := by
    intro n k
    cases k with
    | zero =>
      convert hτ (g n 0) using 1
      ext ω
      refine and_congr_right fun _ => ?_
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hκ, Nat.le_zero]
    | succ k =>
      have hle : g n k ≤ g n (k + 1) := by
        change min (T * (k : ℕ) / (n + 1)) T ≤ min (T * ((k + 1 : ℕ) : ℝ) / (n + 1)) T
        gcongr
        simp
      convert (hτ (g n (k + 1))).diff (m.𝓕.mono hle _ (hτ (g n k))) using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, ← hκ]
      constructor
      · exact fun h => ⟨⟨h.1, h.2.le⟩, fun h' => by omega⟩
      · exact fun h => ⟨h.1.1, by
          have := h.1.2
          have : ¬ κ n ω ≤ k := fun h' => h.2 ⟨h.1.1, h'⟩
          omega⟩
  have hA' : ∀ n k, MeasurableSet (H ∩ {ω | κ n ω = k}) := fun n k => m.𝓕.le _ _ (hA n k)
  have hU : ∀ n, H = ⋃ k ∈ Finset.range (n + 2), H ∩ {ω | κ n ω = k} := fun n => by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨κ n ω, Nat.lt_succ_of_le (hκN n ω), h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  have hdisj : ∀ n, Set.Pairwise (↑(Finset.range (n + 2)))
      (Function.onFun Disjoint fun k => H ∩ {ω | κ n ω = k}) := fun n i _ j _ hij => by
    refine Set.disjoint_left.2 fun ω h1 h2 => hij ?_
    exact h1.2.symm.trans h2.2
  have hpiece : ∀ n k, IntegrableOn (fun ω => m.X (g n (κ n ω)) ω) (H ∩ {ω | κ n ω = k}) m.P :=
    fun n k => ((m.martingale.integrable (g n k)).integrableOn).congr_fun
      (fun ω h => by simp only [show κ n ω = k from h.2]) (hA' n k)
  have hint : ∀ n, IntegrableOn (fun ω => m.X (g n (κ n ω)) ω) H m.P := fun n => by
    rw [hU n]
    exact integrableOn_finset_iUnion.2 fun k _ => hpiece n k
  have heq : ∀ n, ∫ ω in H, m.X (g n (κ n ω)) ω ∂m.P =
      ∫ ω in H, m.X ⟨T, Set.right_mem_Icc.2 hT.le⟩ ω ∂m.P := fun n => by
    conv_lhs => rw [hU n]
    conv_rhs => rw [hU n]
    rw [integral_biUnion_finset _ (fun k _ => hA' n k) (hdisj n) fun k _ => hpiece n k,
      integral_biUnion_finset _ (fun k _ => hA' n k) (hdisj n)
        fun k _ => (m.martingale.integrable _).integrableOn]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← m.martingale.setIntegral_eq (g n k).2.2 (hA n k)]
    exact setIntegral_congr_fun (hA' n k) fun ω h => by simp only [show κ n ω = k from h.2]
  have hge : ∀ n ω, τ ω ≤ g n (κ n ω) := fun n ω => (hκ n _ ω).1 le_rfl
  have hlim : ∀ ω, Tendsto (fun n => g n (κ n ω)) atTop (𝓝[≥] τ ω) := fun ω => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hge n ω⟩
    rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun n : ℕ => (τ ω : ℝ) + T * (1 / ((n : ℝ) + 1))) atTop (𝓝 (τ ω : ℝ)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T).const_add (τ ω : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => hge n ω)
      fun n => ?_
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h2 := Nat.ceil_lt_add_one (a := (n + 1) * (τ ω : ℝ) / T)
      (div_nonneg (mul_nonneg hn.le (τ ω).2.1) hT.le)
    refine (min_le_left _ _).trans ?_
    rw [div_le_iff₀ hn]
    calc T * (κ n ω : ℝ) ≤ T * ((n + 1) * (τ ω : ℝ) / T + 1) := by gcongr
      _ = _ := by field_simp
  have hae : ∀ᵐ ω ∂m.P.restrict H,
      Tendsto (fun n => m.X (g n (κ n ω)) ω) atTop (𝓝 (m.X (τ ω) ω)) := by
    filter_upwards [ae_restrict_of_ae m.cadlag] with ω hω
    exact (continuousWithinAt_Ioi_iff_Ici.1 (hω.isRightContinuous (τ ω))).tendsto.comp (hlim ω)
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hint n).aestronglyMeasurable) hae, ?_⟩
  have := tendsto_integral_of_dominated_convergence (fun _ => K)
    (fun n => (hint n).aestronglyMeasurable) (integrable_const K) (fun n => by
      filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem hH] with ω hω hωH
      exact hω hωH _ (hge n ω)) hae
  simp only [heq] at this
  exact (tendsto_nhds_unique this tendsto_const_nhds)

end AmericanPutPremiumCalibratedNearExpiry
