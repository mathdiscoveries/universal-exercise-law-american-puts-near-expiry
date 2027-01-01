/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.PutLowerAux
public import AmericanPutPremiumCalibratedNearExpiry.LossLaw
public import AmericanPutPremiumCalibratedNearExpiry.Realise
public import AmericanPutPremiumCalibratedNearExpiry.Laws

/-!
# The put model of a marked family

For `σ, r, K, T, S > 0` a marked family for the laws `lossLaw ε` on `[0, S]`, with `ε = σ √(T / S)`,
gives a calibrated put model on `[0, T]`: the stock is `K (1 - ε Y)`, exercised at the mark or else
at maturity. This file bounds its gain from below. For `S = lateHorizon`, small `ε > 0` and `θ ≥ 0`
it also bounds the mass that `lossLaw ε S` gives to `[0, θ)`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- The mass of `[0, θ)` under the loss law at the horizon is `O(ε + θ)`. -/
theorem putLoss_small : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀, ∀ θ : ℝ, 0 ≤ θ →
    (lossLaw ε lateHorizon).real (Set.Ico 0 θ) ≤ C * (ε + θ) := by
  obtain ⟨C₀, ε₀, hC, hε₀, H⟩ := lawsClose_loss.{0}
  refine ⟨2 * C₀ + 1, ε₀, by positivity, hε₀, fun ε hε θ hθ => ?_⟩
  have hS := lateHorizon_gt
  have hS0 : 0 < lateHorizon := by linarith
  set μ := lossLaw ε lateHorizon with hμ
  have := isProbabilityMeasure_lossLaw ε lateHorizon
  have hlaw : ∀ t ∈ Set.Icc 0 lateHorizon,
      HasLaw (fun z : ℝ => (1 - Real.exp (ε * √t * z - ε ^ 2 * t / 2)) / ε) (lossLaw ε t)
        (gaussianReal 0 1) := fun t _ => ⟨by fun_prop, rfl⟩
  have h := (H ε hε ℝ (gaussianReal 0 1) _ hlaw).tail lateHorizon ⟨hS0, le_rfl⟩
  have e : ∀ y : ℝ, (gaussianReal 0 1).real {z : ℝ |
      y < (1 - Real.exp (ε * √lateHorizon * z - ε ^ 2 * lateHorizon / 2)) / ε} =
        μ.real (Set.Ioi y) := fun y =>
    (hlaw lateHorizon ⟨hS0.le, le_rfl⟩).measureReal_eq (p := fun x => y < x) measurableSet_Ioi
  have h0 := h 0 le_rfl
  have h1 := h θ hθ
  rw [e, gaussianReal_Ioi hS0] at h0 h1
  have hg : stdCdf (-(0 / √lateHorizon)) - stdCdf (-(θ / √lateHorizon)) ≤ θ := by
    have h2 := integral_gaussDensity hS0 (-θ) 0
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -θ) (b := 0)
      (f := fun z => gaussDensity lateHorizon z) (C := 1) fun y _ => by
        rw [Real.norm_eq_abs, abs_of_pos (gaussDensity_pos hS0 y)]
        refine (gaussDensity_le hS0 y).trans ?_
        have : 1 ≤ √lateHorizon := Real.one_le_sqrt.2 hS.le
        rw [div_le_one (by positivity)]
        linarith
    rw [h2, Real.norm_eq_abs, zero_sub, neg_neg, abs_of_nonneg hθ, one_mul] at h3
    have h4 := (le_abs_self _).trans h3
    rw [zero_div] at h4
    rw [zero_div, neg_zero, ← neg_div]
    exact h4
  have hatom : μ.real {0} = 0 := by
    have : μ {0} = 0 := by
      rw [hμ, lossLaw_eq_withDensity hε.1 hS0]
      exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
    rw [measureReal_def, this, ENNReal.toReal_zero]
  have hsplit : μ.real (Set.Ico 0 θ) ≤ μ.real {0} + (μ.real (Set.Ioi 0) - μ.real (Set.Ioi θ)) := by
    rw [← measureReal_sdiff (Set.Ioi_subset_Ioi hθ) measurableSet_Ioi]
    refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
    rcases hx.1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · exact Or.inr ⟨h0, not_lt.2 hx.2.le⟩
  have := (abs_le.1 h0).2
  have := (abs_le.1 h1).1
  have := hε.1
  nlinarith

theorem putLoss_map {σ K T S u : ℝ} (hσ : 0 < σ) (hT : 0 < T) (hS : 0 < S) :
    (lossLaw (σ * √(T / S)) (S / T * u)).map (fun x => K + -(K * (σ * √(T / S))) * x) =
      blackScholesLaw σ K u := by
  have hε : 0 < σ * √(T / S) := by positivity
  rw [lossLaw, Measure.map_map (by fun_prop) (by fun_prop), blackScholesLaw]
  congr 1
  funext z
  have h1 : √(T / S) * √(S / T * u) = √u := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have h2 : √(T / S) ^ 2 = T / S := Real.sq_sqrt (by positivity)
  have h3 : σ * √(T / S) * √(S / T * u) * z - (σ * √(T / S)) ^ 2 * (S / T * u) / 2 =
      σ * √u * z - σ ^ 2 * u / 2 := by
    rw [← h1, mul_pow, h2]
    field_simp
  simp only [Function.comp_apply]
  rw [h3]
  field_simp
  ring

/-- The put model of a marked family, with a lower bound for its gain. -/
theorem putGain_exists.{u} {σ r K T S : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hK : 0 < K) (hT : 0 < T)
    (hS : 0 < S) {α : ℝ → Measure ℝ} (h : MarkFamily S (lossLaw (σ * √(T / S))) α) :
    ∃ q : StoppedPutModel.{u} σ K T,
      K * Real.exp (-r * T) * r * (T / S * ∫ t in (0 : ℝ)..S, (α t).real Set.univ) -
        K * r * T * (lossLaw (σ * √(T / S)) S).real (Set.Ico 0 (r * T / (σ * √(T / S)))) ≤
          q.gain r := by
  set ε := σ * √(T / S) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨m, ρ, hρ, hpos, hmass⟩ := realise.{u} h
  let e := putScale hS hT
  let last : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.2 hT.le⟩
  have hlast : ∀ t, t ≤ last := fun t => t.2.2
  let m0 : CalibratedMartingale.{u} T (blackScholesLaw σ K) :=
    putAffine m hT.le e K (-(K * ε)) fun t => putLoss_map hσ hT hS
  have hX : ∀ t ω, m0.X t ω = K + -(K * ε) * m.X (e t) ω := fun _ _ => rfl
  have hnn : ∀ᵐ ω ∂m0.P, ∀ t, 0 ≤ m0.X t ω := by
    obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ) T)
    have h1 : ∀ t, ∀ᵐ ω ∂m0.P, 0 ≤ m0.X t ω := fun t => by
      have h2 : m.P {ω | 1 / ε ≤ m.X (e t) ω} = 0 := by
        rw [(m.marginal (e t)).measure_eq (p := fun x => 1 / ε ≤ x) measurableSet_Ici]
        exact lossLaw_Ici_top hε
      have h3 : ∀ᵐ ω ∂m.P, m.X (e t) ω < 1 / ε := by
        rw [ae_iff]; simpa using h2
      have h4 : ∀ᵐ ω ∂m0.P, m.X (e t) ω < 1 / ε := h3
      filter_upwards [h4] with ω hω
      have hω : m.X (e t) ω < 1 / ε := hω
      rw [lt_div_iff₀ hε] at hω
      rw [hX]
      nlinarith
    filter_upwards [(ae_ball_iff hDc).2 fun t _ => h1 t, h1 last, m0.cadlag] with ω h2 h3 h4
    exact putPath_nonneg hT.le h4 hD h2 h3
  let ρ' : m0.Ω → WithTop (Set.Icc (0 : ℝ) T) := fun ω => WithTop.map e.symm (ρ ω)
  have hρ' : ∀ t, MeasurableSet[m0.𝓕 t] {ω | ρ' ω ≤ t} := fun t => by
    have h1 : {ω | ρ' ω ≤ t} = {ω | ρ ω ≤ e t} := Set.ext fun ω => putMap_le e _ _
    rw [h1]
    exact hρ (e t)
  let τ : m0.Ω → Set.Icc (0 : ℝ) T := fun ω => (ρ' ω).untopD last
  have hτtop : ∀ ω, ρ' ω = ⊤ → τ ω = last := fun ω hω => by simp only [τ, hω, WithTop.untopD_top]
  have hτcoe : ∀ ω (t : Set.Icc (0 : ℝ) T), ρ' ω = (t : WithTop _) → τ ω = t := fun ω t hω => by
    simp only [τ, hω, WithTop.untopD_coe]
  have hle : ∀ ω (t : Set.Icc (0 : ℝ) T), ρ' ω ≤ (t : WithTop _) → τ ω ≤ t := fun ω t ht => by
    obtain ⟨s, hs, hst⟩ := WithTop.le_coe_iff.1 ht
    rwa [hτcoe ω s hs]
  have hτst : IsStoppingTime m0.𝓕 fun ω => (τ ω : WithTop (Set.Icc (0 : ℝ) T)) := fun t => by
    rcases (hlast t).eq_or_lt with rfl | ht
    · have : {ω | (τ ω : WithTop (Set.Icc (0 : ℝ) T)) ≤ (last : WithTop _)} = Set.univ :=
        Set.eq_univ_of_forall fun ω => WithTop.coe_le_coe.2 (hlast _)
      rw [this]
      exact @MeasurableSet.univ _ (m0.𝓕 last)
    · convert hρ' t using 1
      ext ω
      refine ⟨fun h1 => ?_, fun h1 => WithTop.coe_le_coe.2 (hle ω t h1)⟩
      have h1 : τ ω ≤ t := WithTop.coe_le_coe.1 h1
      by_cases htop : ρ' ω = ⊤
      · rw [hτtop ω htop] at h1
        exact absurd h1 (not_le.2 ht)
      · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 htop
        rw [hτcoe ω s hs.symm] at h1
        change ρ' ω ≤ _
        rw [← hs]
        exact WithTop.coe_le_coe.2 h1
  let q : StoppedPutModel.{u} σ K T := { m0 with nonneg := hnn, τ := τ, isStoppingTime := hτst }
  refine ⟨q, ?_⟩
  let H : Set m0.Ω := {ω | ρ' ω ≤ last}
  have hH : MeasurableSet H := m0.𝓕.le _ _ (hρ' last)
  have hHne : ∀ ω, ω ∉ H → ρ' ω = ⊤ := fun ω hω => by
    by_contra hne
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hne
    refine hω ?_
    change ρ' ω ≤ _
    rw [← hs]
    exact WithTop.coe_le_coe.2 (hlast s)
  have hHco : ∀ ω, ω ∈ H → ρ' ω = τ ω := fun ω hω => by
    obtain ⟨s, hs, -⟩ := WithTop.le_coe_iff.1 (show ρ' ω ≤ last from hω)
    rw [hτcoe ω s hs, hs]
  have hHτ : ∀ t, MeasurableSet[m0.𝓕 t] (H ∩ {ω | τ ω ≤ t}) := fun t => by
    convert hρ' t using 1
    ext ω
    constructor
    · rintro ⟨h1, h2⟩
      change ρ' ω ≤ _
      rw [hHco ω h1]
      exact WithTop.coe_le_coe.2 h2
    · exact fun h1 => ⟨le_trans (show ρ' ω ≤ t from h1) (WithTop.coe_le_coe.2 (hlast t)),
        hle ω t h1⟩
  have hpos' : ∀ᵐ ω ∂m0.P, ∀ t : Set.Icc (0 : ℝ) S, ρ ω ≤ t → 0 ≤ m.X t ω := hpos
  have hY : ∀ᵐ ω ∂m0.P, ω ∈ H → ∀ t, τ ω ≤ t → 0 ≤ m.X (e t) ω := by
    filter_upwards [hpos'] with ω hω hωH t ht
    refine hω (e t) ((putMap_le e (ρ ω) t).1 ?_)
    change ρ' ω ≤ _
    rw [hHco ω hωH]
    exact WithTop.coe_le_coe.2 ht
  have hb : ∀ᵐ ω ∂m0.P, ω ∈ H → ∀ t, τ ω ≤ t → |m0.X t ω| ≤ K := by
    filter_upwards [hY, hnn] with ω h1 h2 hωH t ht
    rw [abs_of_nonneg (h2 t), hX]
    have := mul_nonneg (mul_nonneg hK.le hε.le) (h1 hωH t ht)
    linarith
  obtain ⟨hmeas, hsamp⟩ := putSampling hT m0 hH hHτ hb
  obtain ⟨hti, htl⟩ := putTimeLeft_integral m0.P hT.le fun t => m0.𝓕.le _ _ (hρ' t)
  -- the time left is `T - τ`
  have htτ : ∀ ω, timeLeft T (ρ' ω) = T - τ ω := fun ω => by
    by_cases hω : ω ∈ H
    · rw [hHco ω hω]
      exact max_eq_left (by linarith [(τ ω).2.2])
    · rw [hτtop ω (hHne ω hω), hHne ω hω]
      exact (sub_self T).symm
  have hmassint : ∫ ω, timeLeft T (ρ' ω) ∂m0.P =
      T / S * ∫ t in (0 : ℝ)..S, (α t).real Set.univ := by
    rw [htl]
    have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := T)
      (fun t => (α t).real Set.univ) (c := S / T) (by positivity)
    have h2 : S / T * T = S := by field_simp
    rw [mul_zero, h2, inv_div, smul_eq_mul] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hT.le] at hx
    have h3 := hmass (e ⟨x, hx⟩)
    rw [putScale_apply] at h3
    rw [← h3]
    change m.P.real _ = m.P.real _
    congr 1
    ext ω
    exact (putStop_set (ρ' ω) ⟨x, hx⟩).trans (putMap_le e _ _)
  set θ := r * T / ε with hθ
  let B : Set m0.Ω := {ω | m.X (e last) ω ∈ Set.Ico 0 θ}
  have hBn : NullMeasurableSet B m0.P :=
    (m.marginal (e last)).aemeasurable.nullMeasurableSet_preimage measurableSet_Ico
  have heS : (e last : ℝ) = S := by
    rw [putScale_apply]
    change S / T * T = S
    field_simp
  have hB : m0.P.real B = (lossLaw ε S).real (Set.Ico 0 θ) := by
    have h1 := (m.marginal (e last)).measureReal_eq (p := fun x => x ∈ Set.Ico 0 θ)
      measurableSet_Ico
    rw [heS] at h1
    exact h1
  have iT : Integrable (m0.X last) m0.P := m0.martingale.integrable last
  have iτ : IntegrableOn (fun ω => m0.X (τ ω) ω) H m0.P := by
    refine Integrable.mono' (integrable_const K) hmeas ?_
    filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem hH] with ω h1 h2
    exact h1 h2 _ le_rfl
  have iτ' : Integrable (H.indicator fun ω => m0.X (τ ω) ω) m0.P := iτ.integrable_indicator hH
  have iT' : Integrable (H.indicator (m0.X last)) m0.P := iT.integrableOn.integrable_indicator hH
  have iB : Integrable (B.indicator fun _ => (1 : ℝ)) m0.P :=
    (integrable_const _).indicator₀ hBn
  have hXτ : (fun ω => m0.X (τ ω) ω) =
      fun ω => H.indicator (fun ω => m0.X (τ ω) ω) ω + Hᶜ.indicator (m0.X last) ω := by
    funext ω
    by_cases hω : ω ∈ H
    · rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hω), add_zero]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hω, zero_add, hτtop ω (hHne ω hω)]
  have mXτ : AEStronglyMeasurable (fun ω => m0.X (τ ω) ω) m0.P := by
    rw [hXτ]
    exact iτ'.aestronglyMeasurable.add
      (iT.integrableOn.integrable_indicator hH.compl).aestronglyMeasurable
  have mτ : AEStronglyMeasurable (fun ω => (τ ω : ℝ)) m0.P := by
    have : (fun ω => (τ ω : ℝ)) = fun ω => T - timeLeft T (ρ' ω) := by
      funext ω; rw [htτ]; ring
    rw [this]
    exact aestronglyMeasurable_const.sub hti.aestronglyMeasurable
  have i1 : Integrable (fun ω => max (K * Real.exp (-r * (τ ω : ℝ)) - m0.X (τ ω) ω) 0) m0.P := by
    have mexp : AEStronglyMeasurable (fun ω => K * Real.exp (-r * (τ ω : ℝ))) m0.P :=
      (by fun_prop : Continuous fun x : ℝ => K * Real.exp (-r * x)).comp_aestronglyMeasurable mτ
    refine Integrable.mono' (integrable_const K)
      ((by fun_prop : Continuous fun x : ℝ => max x 0).comp_aestronglyMeasurable
        (mexp.sub mXτ)) ?_
    filter_upwards [hnn] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have h1 : Real.exp (-r * (τ ω : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by
      nlinarith [(τ ω).2.1])
    exact max_le (by nlinarith [hω (τ ω)]) hK.le
  have i2 : Integrable (fun ω => max (K * Real.exp (-r * T) - m0.X last ω) 0) m0.P :=
    ((integrable_const _).sub iT).pos_part
  have hgain : q.gain r = ∫ ω, (max (K * Real.exp (-r * (τ ω : ℝ)) - m0.X (τ ω) ω) 0 -
      max (K * Real.exp (-r * T) - m0.X last ω) 0) ∂m0.P := (integral_sub i1 i2).symm
  have i3 : Integrable (fun ω => K * Real.exp (-r * T) * r * timeLeft T (ρ' ω)) m0.P :=
    hti.const_mul _
  have i4 : Integrable (fun ω => H.indicator (fun ω => m0.X (τ ω) ω) ω -
      H.indicator (m0.X last) ω) m0.P := iτ'.sub iT'
  have i5 : Integrable (fun ω => K * r * T * B.indicator (fun _ => (1 : ℝ)) ω) m0.P :=
    iB.const_mul _
  have hlow : K * Real.exp (-r * T) * r * (T / S * ∫ t in (0 : ℝ)..S, (α t).real Set.univ) -
      K * r * T * (lossLaw ε S).real (Set.Ico 0 θ) =
      ∫ ω, (K * Real.exp (-r * T) * r * timeLeft T (ρ' ω) -
        (H.indicator (fun ω => m0.X (τ ω) ω) ω - H.indicator (m0.X last) ω) -
          K * r * T * B.indicator (fun _ => (1 : ℝ)) ω) ∂m0.P := by
    have i6 : Integrable (fun ω => K * Real.exp (-r * T) * r * timeLeft T (ρ' ω) -
        (H.indicator (fun ω => m0.X (τ ω) ω) ω - H.indicator (m0.X last) ω)) m0.P := i3.sub i4
    rw [integral_sub i6 i5, integral_sub i3 i4, integral_sub iτ' iT', integral_const_mul,
      integral_const_mul, integral_indicator hH, integral_indicator hH, hsamp, hmassint,
      integral_indicator₀ hBn, ← hB]
    simp [last]
  rw [hgain, hlow]
  refine integral_mono_ae (i3.sub i4 |>.sub i5) (i1.sub i2) ?_
  filter_upwards [hnn, hY] with ω h0 hY
  have hrT : 0 < r * T := by positivity
  have hexp : 1 - r * T ≤ Real.exp (-r * T) := by
    have := Real.add_one_le_exp (-r * T); linarith
  by_cases hω : ω ∈ H
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, htτ]
    have hYl := hY hω last (hlast _)
    have hsplit : max (K * Real.exp (-r * T) - m0.X last ω) 0 =
        K * Real.exp (-r * T) - m0.X last ω + max (m0.X last ω - K * Real.exp (-r * T)) 0 := by
      rcases le_total (m0.X last ω) (K * Real.exp (-r * T)) with h1 | h1
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), add_zero]
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hlast' : max (m0.X last ω - K * Real.exp (-r * T)) 0 ≤
        K * r * T * B.indicator (fun _ => (1 : ℝ)) ω := by
      by_cases hωB : ω ∈ B
      · rw [Set.indicator_of_mem hωB, mul_one]
        refine max_le ?_ (by positivity)
        rw [hX]
        nlinarith [mul_nonneg (mul_nonneg hK.le hε.le) hYl]
      · rw [Set.indicator_of_notMem hωB, mul_zero]
        refine max_le ?_ le_rfl
        have h1 : θ ≤ m.X (e last) ω := by
          by_contra hn
          exact hωB ⟨hYl, not_le.1 hn⟩
        rw [hθ, div_le_iff₀ hε] at h1
        rw [hX]
        nlinarith
    have hdisc : K * Real.exp (-r * T) * r * (T - τ ω) ≤
        K * Real.exp (-r * (τ ω : ℝ)) - K * Real.exp (-r * T) := by
      have h1 : Real.exp (-r * (τ ω : ℝ)) =
          Real.exp (-r * T) * Real.exp (r * (T - τ ω)) := by
        rw [← Real.exp_add]; ring_nf
      have h2 := Real.add_one_le_exp (r * (T - τ ω))
      have h3 : 0 < K * Real.exp (-r * T) := by positivity
      rw [h1]
      nlinarith
    have := le_max_left (K * Real.exp (-r * (τ ω : ℝ)) - m0.X (τ ω) ω) 0
    linarith
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, htτ, hτtop ω (hHne ω hω)]
    have h1 : 0 ≤ B.indicator (fun _ => (1 : ℝ)) ω := Set.indicator_nonneg (by simp) _
    have h2 : 0 ≤ K * r * T * B.indicator (fun _ => (1 : ℝ)) ω := by positivity
    simp only [last, sub_self, mul_zero, zero_sub]
    linarith

end AmericanPutPremiumCalibratedNearExpiry
