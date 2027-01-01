/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.TransferAux

/-!
# Marked families for the rescaled lognormal laws

For `0 < ε ≤ 1 / √S` a marked family on `[0, S]` for the centred normal laws is moved to the laws
`lossLaw ε`, at the cost of at most a factor `e^{-10 √S ε}` in the marked mass. The family without
marks is also a marked family.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- For measures of mass at most `1` with bounded second moments, weak continuity on a set extends
to integrals of continuous functions of linear growth. -/
theorem transfer_continuousOn {A : Set ℝ} {m : ℝ → Measure ℝ} {B C : ℝ} (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hfin : ∀ t ∈ A, IsFiniteMeasure (m t))
    (hm : ∀ t ∈ A, (m t).real Set.univ ≤ 1)
    (hi : ∀ t ∈ A, Integrable (fun y : ℝ => y ^ 2) (m t)) (hb : ∀ t ∈ A, ∫ y, y ^ 2 ∂m t ≤ B)
    (hw : ∀ f : BoundedContinuousFunction ℝ ℝ, ContinuousOn (fun t => ∫ y, f y ∂m t) A)
    {F : ℝ → ℝ} (hF : Continuous F) (hg : ∀ y, |F y| ≤ C * (1 + |y|)) :
    ContinuousOn (fun t => ∫ y, F y ∂m t) A := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨e, he, heu⟩ := Metric.mem_uniformity_dist.1 hu
  set δ : ℝ := e / (2 * (C + 1) * (1 + 2 * B)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hFδ : Continuous fun y => F y / (1 + δ * |y|) :=
    hF.div (by fun_prop) fun y => by positivity
  have hbd : ∀ y, |F y / (1 + δ * |y|)| ≤ C * (1 + 1 / δ) := fun y => by
    have h1 : 0 < 1 + δ * |y| := by positivity
    rw [abs_div, abs_of_pos h1, div_le_iff₀ h1]
    refine (hg y).trans ?_
    have : 1 + |y| ≤ (1 + 1 / δ) * (1 + δ * |y|) := by
      have : (1 + 1 / δ) * (1 + δ * |y|) = 1 + |y| + (δ * |y| + 1 / δ) := by field_simp; ring
      rw [this]
      have : 0 ≤ δ * |y| + 1 / δ := by positivity
      linarith
    nlinarith
  let G : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hFδ _ fun y => by
      rw [Real.norm_eq_abs]; exact hbd y
  refine ⟨fun t => ∫ y, G y ∂m t, hw G, fun t ht => heu ?_⟩
  have := hfin t ht
  have hiq : Integrable (fun y : ℝ => C * δ * (1 + 2 * y ^ 2)) (m t) :=
    ((integrable_const _).add ((hi t ht).const_mul 2)).const_mul _
  have hiF : Integrable F (m t) := by
    refine Integrable.mono' (g := fun y : ℝ => C * (2 + y ^ 2))
      (((integrable_const _).add (hi t ht)).const_mul _) hF.aestronglyMeasurable
      (Eventually.of_forall fun y => (hg y).trans ?_)
    have : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1), abs_nonneg y]
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  rw [Real.dist_eq, ← integral_sub hiF (G.integrable _)]
  have h1 : ∀ y, ‖F y - G y‖ ≤ C * δ * (1 + 2 * y ^ 2) := fun y => by
    have h1 : 0 < 1 + δ * |y| := by positivity
    have e1 : F y - G y = F y * (δ * |y| / (1 + δ * |y|)) := by
      change F y - F y / (1 + δ * |y|) = _
      field_simp
      ring
    have h2 : δ * |y| / (1 + δ * |y|) ≤ δ * |y| := div_le_self (by positivity) (by
      have : 0 ≤ δ * |y| := by positivity
      linarith)
    rw [e1, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ * |y| / (1 + δ * |y|))]
    calc |F y| * (δ * |y| / (1 + δ * |y|)) ≤ C * (1 + |y|) * (δ * |y|) :=
          mul_le_mul (hg y) h2 (by positivity) (by positivity)
      _ = C * δ * ((1 + |y|) * |y|) := by ring
      _ ≤ _ := by
          gcongr
          nlinarith [sq_abs y, sq_nonneg (|y| - 1), abs_nonneg y]
  calc |∫ y, F y - G y ∂m t| ≤ ∫ y, C * δ * (1 + 2 * y ^ 2) ∂m t :=
        norm_integral_le_of_norm_le hiq (Eventually.of_forall h1)
    _ = C * δ * ((m t).real Set.univ + 2 * ∫ y, y ^ 2 ∂m t) := by
        rw [integral_const_mul, integral_add (integrable_const _) ((hi t ht).const_mul 2),
          integral_const_mul]
        simp
    _ ≤ C * δ * (1 + 2 * B) := by
        have := hm t ht
        have := hb t ht
        gcongr
    _ < (C + 1) * δ * (1 + 2 * B) := by
        gcongr
        linarith
    _ = e / 2 := by rw [hδ]; field_simp
    _ < e := by linarith

theorem transfer_loss_sq_continuousOn {ε S : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun t => ∫ y, y ^ 2 ∂lossLaw ε t) (Set.Icc 0 S) := by
  have : ContinuousOn (fun t : ℝ => (Real.exp (ε ^ 2 * t) - 1) / ε ^ 2) (Set.Icc 0 S) := by
    fun_prop
  exact this.congr fun t ht => integral_sq_lossLaw hε ht.1

theorem transfer_loss_call_mono {ε s v : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) (hv : s ≤ v) (k : ℝ) :
    0 ≤ call (lossLaw ε v) k - call (lossLaw ε s) k := by
  rw [call_loss_sub hε hs hv]
  exact intervalIntegral.integral_nonneg hv fun z _ => lossRate_nonneg ε z k

theorem transfer_call_zero (k : ℝ) : call 0 k = 0 := by simp [call]

/-- The rescaled lognormal laws with no marks. -/
theorem zero_family {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    MarkFamily T (lossLaw ε) fun _ => 0 where
  horizon_pos := hT
  prob t _ := isProbabilityMeasure_lossLaw ε t
  le t _ := Measure.zero_le _
  supp t _ := by simp
  sq_integrable t ht := integrable_sq_lossLaw hε ht.1
  sq_continuous := transfer_loss_sq_continuousOn hε
  mean t ht := by rw [integral_lossLaw hε ht.1, integral_lossLaw hε le_rfl]
  weak f := (lossLaw_weak f).mono fun _ ht => ht.1
  weak_mark f := by simpa using continuousOn_const
  step := ⟨1, one_pos, fun s v hs hv _ _ => ⟨0, le_rfl, by simp, by simp, fun k => by
    have := transfer_loss_call_mono hε hs hv k
    simp only [transfer_call_zero]
    exact ⟨by simp, by linarith⟩⟩⟩

/-- The marked family moved to the rescaled lognormal laws. -/
theorem transfer {S : ℝ} (hS : 0 < S) {α : ℝ → Measure ℝ}
    (h : MarkFamily S (fun t => gaussianReal 0 t.toNNReal) α) {ε : ℝ} (hε : 0 < ε)
    (hεS : ε ≤ 1 / √S) : ∃ α' : ℝ → Measure ℝ, MarkFamily S (lossLaw ε) α' ∧
      ∀ t ∈ Set.Icc 0 S, Real.exp (-10 * √S * ε) * (α t).real Set.univ ≤ (α' t).real Set.univ := by
  set q := Real.exp (-10 * √S * ε) with hq
  have q0 : 0 < q := Real.exp_pos _
  have fin : ∀ t ∈ Set.Icc 0 S, ∀ ν : Measure ℝ, ν ≤ α t →
      IsFiniteMeasure ν ∧ ν (Set.Iio 0) = 0 ∧ Integrable (fun y : ℝ => y) ν := by
    intro t ht ν hν
    have hle := hν.trans (h.le t ht)
    have hf : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hle
    refine ⟨hf, le_antisymm ((hν _).trans (h.supp t ht).le) zero_le, ?_⟩
    have h2 : MemLp (fun y : ℝ => y) 2 ν :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
        ((h.sq_integrable t ht).mono_measure hle)
    exact h2.integrable one_le_two
  have mean0 : ∀ t ∈ Set.Icc 0 S, 0 ≤ ∫ y, y ∂α t := fun t ht =>
    integral_nonneg_of_ae (trMap_ae_nonneg (h.supp t ht))
  refine ⟨fun t => trMap q ε (α t), ?_, fun t ht => ?_⟩
  · refine { zero_family hS hε with le := ?_, supp := ?_, weak_mark := ?_, step := ?_ }
    · intro t ht
      refine (trMap_mono q ε ?_).trans (trMap_gauss_le ht.1 ht.2 hS hε hεS)
      refine Measure.le_iff.2 fun B hB => ?_
      rw [Measure.restrict_apply hB]
      calc α t B ≤ α t (B ∩ Set.Ici 0) + α t (Set.Iio 0) := by
            refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
            rcases le_or_gt 0 x with h0 | h0
            exacts [Or.inl ⟨hx, h0⟩, Or.inr h0]
        _ = α t (B ∩ Set.Ici 0) := by rw [h.supp t ht, add_zero]
        _ ≤ _ := h.le t ht _
    · exact fun t ht => trMap_supp hε.le (h.supp t ht)
    · intro f
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.sq_continuous
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hS.le⟩)
      have hden : ∀ y : ℝ, 0 < 1 + ε * max y 0 := fun y => by positivity
      have key : ContinuousOn (fun t => ∫ y, q * (1 + ε * max y 0) *
          f (max y 0 / (1 + ε * max y 0)) ∂α t) (Set.Icc 0 S) := by
        refine transfer_continuousOn (B := B) (C := q * (1 + ε) * ‖f‖) hB0 (by positivity)
          (fun t ht => (fin t ht _ le_rfl).1) (fun t ht => ?_)
          (fun t ht => (h.sq_integrable t ht).mono_measure (h.le t ht)) (fun t ht => ?_)
          h.weak_mark ?_ fun y => ?_
        · have : IsProbabilityMeasure (gaussianReal 0 t.toNNReal) := h.prob t ht
          refine (ENNReal.toReal_mono (measure_ne_top _ _) (h.le t ht Set.univ)).trans ?_
          simp
        · refine (integral_mono_measure (h.le t ht) (Eventually.of_forall fun y => sq_nonneg y)
            (h.sq_integrable t ht)).trans ((le_abs_self _).trans (hB t ht))
        · have : Continuous fun y : ℝ => max y 0 / (1 + ε * max y 0) :=
            Continuous.div (by fun_prop) (by fun_prop) fun y => (hden y).ne'
          have := f.continuous.comp this
          simp only [Function.comp_def] at this
          fun_prop
        · have h1 := hden y
          rw [abs_mul, abs_of_pos (by positivity : 0 < q * (1 + ε * max y 0))]
          have h2 := f.norm_coe_le_norm (max y 0 / (1 + ε * max y 0))
          rw [Real.norm_eq_abs] at h2
          have h3 : max y 0 ≤ |y| := max_le (le_abs_self y) (abs_nonneg y)
          have h4 : 1 + ε * max y 0 ≤ (1 + ε) * (1 + |y|) := by
            nlinarith [mul_le_mul_of_nonneg_left h3 hε.le, abs_nonneg y]
          calc q * (1 + ε * max y 0) * |f (max y 0 / (1 + ε * max y 0))|
              ≤ q * ((1 + ε) * (1 + |y|)) * ‖f‖ := by gcongr
            _ = _ := by ring
      refine key.congr fun t ht => ?_
      simp only
      rw [integral_moved q0.le hε.le (h.supp t ht) f.continuous.measurable]
      refine integral_congr_ae ?_
      filter_upwards [trMap_ae_nonneg (h.supp t ht)] with y hy
      rw [max_eq_left hy]
    · obtain ⟨δ, hδ, H⟩ := h.step
      refine ⟨δ, hδ, fun s v hs hv hvS hsv => ?_⟩
      obtain ⟨J, hJ, hmass, hmean, hcall⟩ := H s v hs hv hvS hsv
      have hsm : s ∈ Set.Icc 0 S := ⟨hs, hv.trans hvS⟩
      have hvm : v ∈ Set.Icc 0 S := ⟨hs.trans hv, hvS⟩
      obtain ⟨fs, ps, is⟩ := fin s hsm _ le_rfl
      obtain ⟨fv, pv, iv⟩ := fin v hvm _ le_rfl
      obtain ⟨fJ, pJ, iJ⟩ := fin v hvm _ hJ
      refine ⟨trMap q ε J, trMap_mono q ε hJ, ?_, ?_, fun z => ?_⟩
      · rw [trMap_univ q0.le hε.le ps is, trMap_univ q0.le hε.le pv iv,
          trMap_univ q0.le hε.le pJ iJ, hmass, hmean]
        ring
      · rw [trMap_mean q0.le hε.le ps, trMap_mean q0.le hε.le pv, trMap_mean q0.le hε.le pJ, hmean]
        ring
      have hR := transfer_loss_call_mono hε hs hv z
      rcases le_or_gt z 0 with hz | hz
      · rw [trMap_call_nonpos q0.le hε.le ps is hz, trMap_call_nonpos q0.le hε.le pv iv hz,
          trMap_call_nonpos q0.le hε.le pJ iJ hz, hmass, hmean]
        refine ⟨le_of_eq (by ring), le_trans (le_of_eq (by ring)) hR⟩
      rcases le_or_gt (1 / ε) z with hz' | hz'
      · rw [trMap_call_top q0.le hε ps hz', trMap_call_top q0.le hε pv hz',
          trMap_call_top q0.le hε pJ hz']
        exact ⟨by simp, by simpa using hR⟩
      have h1 : 0 < 1 - ε * z := by
        rw [lt_div_iff₀ hε] at hz'
        linarith
      obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ z = k / (1 + ε * k) := by
        refine ⟨z / (1 - ε * z), by positivity, ?_⟩
        have hne := h1.ne'
        have e : 1 + ε * (z / (1 - ε * z)) = 1 / (1 - ε * z) := by
          rw [eq_div_iff hne, add_mul, mul_assoc, div_mul_cancel₀ _ hne]
          ring
        rw [e, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hne]
      have hk1 : 0 < 1 + ε * k := by positivity
      rw [trMap_call q0.le hε.le ps hk, trMap_call q0.le hε.le pv hk, trMap_call q0.le hε.le pJ hk]
      have hc : 0 ≤ q / (1 + ε * k) := by positivity
      obtain ⟨c1, c2⟩ := hcall k
      refine ⟨by nlinarith, ?_⟩
      rw [call_gauss_sub hs hv] at c2
      rw [call_loss_sub hε hs hv]
      calc _ = q / (1 + ε * k) * (call (α v) k - call (α s) k - call J k) := by ring
        _ ≤ q / (1 + ε * k) * ∫ t in s..v, gaussDensity t k / 2 := by gcongr
        _ = ∫ t in s..v, q / (1 + ε * k) * (gaussDensity t k / 2) :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ _ := by
            refine intervalIntegral.integral_mono_on_of_le_Ioo hv
              (((intervalIntegrable_gaussDensity s v k hs (hs.trans hv)).div_const 2).const_mul _)
              (intervalIntegrable_lossRate hε hs (hs.trans hv) _) fun t ht => ?_
            exact trMap_rate_le (hs.trans_lt ht.1) (ht.2.le.trans hvS) hε hεS hk
  · obtain ⟨ft, pt, it⟩ := fin t ht _ le_rfl
    simp only
    rw [trMap_univ q0.le hε.le pt it]
    have := mean0 t ht
    have : 0 ≤ ε * ∫ y, y ∂α t := by positivity
    gcongr
    linarith

end AmericanPutPremiumCalibratedNearExpiry
