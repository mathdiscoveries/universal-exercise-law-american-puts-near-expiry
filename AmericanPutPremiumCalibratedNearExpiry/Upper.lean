/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.UpperAux5
public import AmericanPutPremiumCalibratedNearExpiry.Dual

/-!
# The abstract upper bound with stability

Let `C₀ > 0`, `0 ≤ ε ≤ 1` and `κ ≥ 1`. For a marked model that satisfies `LawsClose C₀ ε`, the
penalised integral of the marked mass is at most the integral of `massLaw` plus `A (ε + 1 / κ)`, and
the distance of the marked mass from `massLaw` on `[0, S]` is at most `A √(D + A (ε + 1 / κ))`. Here
`D` is the integral of `massLaw` minus the penalised integral, and `A` depends only on `C₀`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-- The grid error `δ + 2 δ ∑_{i < N} 1 / (i + 1)` with `δ = S / N` tends to `0`. -/
theorem upper_grid_error : Tendsto (fun N : ℕ => lateHorizon / N +
    2 * (lateHorizon / N) * ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => lateHorizon / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 := upper_harmonic.const_mul (2 * lateHorizon)
  rw [mul_zero] at h2
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun N => ?_
  rw [div_eq_mul_inv]
  ring

/-- The upper bound for large penalties, with the constants of a fixed certificate. -/
theorem upper_large_penalty {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} {H : ℝ → Set Ω} {V g : ℝ → ℝ → ℝ}
    {Λ C₀ ε κ C₁ D : ℝ} {K Km : NNReal} (hM : MarkedModel P Y H) (hD : DualCertificate V g Λ)
    (hL : LawsClose C₀ ε P Y) (hC : 0 ≤ C₀) (hε : 0 ≤ ε)
    (hK : LipschitzOnWith K upperEdge (Set.Icc 0 lateHorizon))
    (hKm : LipschitzOnWith Km massLaw (Set.Icc 0 lateHorizon))
    (hκ : 2 * Λ * (1 + upperEdge lateHorizon) ≤ κ)
    (hC₁ : C₁ = lateHorizon * C₀ + 2 * C₀ * (Λ * upperEdge lateHorizon) *
      (1 + Λ * upperEdge lateHorizon))
    (hDe : D = (∫ t in (0 : ℝ)..lateHorizon, massLaw t) -
      ((∫ t in (0 : ℝ)..lateHorizon, P.real (H t)) -
        κ * ∫ ω in H lateHorizon, max (-Y lateHorizon ω) 0 ∂P)) :
    0 ≤ D + C₁ * (ε + 1 / κ) ∧ (D + (C₁ + 1) * (ε + 1 / κ) < 1 →
      ∀ t ∈ Set.Icc 0 lateHorizon, |P.real (H t) - massLaw t| ≤
        (upperConst C₀ K + 2 * C₀ + 2 * Km + 8) * √(D + (C₁ + 1) * (ε + 1 / κ))) := by
  have hS := upper_horizon_pos
  have hS5 := lateHorizon_le
  have hr := upper_edge_pos ⟨hS.le, le_rfl⟩
  have hΛ := hD.slope_pos
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hκi : 0 < 1 / κ := by positivity
  have hd := switchD_bounds
  have hd0 : 0 < switchD := by linarith [hd.1]
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have key : ∀ N : ℕ, 0 < N →
      lateHorizon / N * (∑ i ∈ Finset.range N, upperMiss P Y H ((i + 1) * (lateHorizon / N))) +
        1 / switchD * (∑ i ∈ Finset.range N,
          upperGain P Y H (i * (lateHorizon / N)) ((i + 1) * (lateHorizon / N))) ≤
      D + C₁ * (ε + 1 / κ) + (lateHorizon / N +
        2 * (lateHorizon / N) * ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1)) := fun N hN => by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [hDe, hC₁]
    exact upper_defect hM hD hL hC hε hκ (div_pos hS hN') N (mul_div_cancel₀ _ hN'.ne')
  have hmiss : ∀ N : ℕ, 0 ≤ lateHorizon / N *
      (∑ i ∈ Finset.range N, upperMiss P Y H ((i + 1) * (lateHorizon / N))) := fun N =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => upperMiss_nonneg _)
  have hgain : ∀ N : ℕ, 0 < N → 0 ≤ ∑ i ∈ Finset.range N,
      upperGain P Y H (i * (lateHorizon / N)) ((i + 1) * (lateHorizon / N)) := fun N hN => by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hδ : 0 < lateHorizon / N := div_pos hS hN'
    refine Finset.sum_nonneg fun i hi => upperGain_nonneg hM (by positivity) (by linarith) ?_
    calc ((i : ℝ) + 1) * (lateHorizon / N) ≤ N * (lateHorizon / N) := by
          have : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hi
          gcongr
      _ = lateHorizon := mul_div_cancel₀ _ hN'.ne'
  have hnn : 0 ≤ D + C₁ * (ε + 1 / κ) := by
    have ht := upper_grid_error.const_add (D + C₁ * (ε + 1 / κ))
    rw [add_zero] at ht
    refine ge_of_tendsto ht ((eventually_gt_atTop 0).mono fun N hN => ?_)
    have h1 := mul_nonneg (one_div_pos.2 hd0).le (hgain N hN)
    exact (add_nonneg (hmiss N) h1).trans (key N hN)
  refine ⟨hnn, fun hlt t ht => ?_⟩
  set q := D + (C₁ + 1) * (ε + 1 / κ) with hq
  have hqe : q = D + C₁ * (ε + 1 / κ) + (ε + 1 / κ) := by rw [hq]; ring
  have hq0 : 0 < q := by linarith
  have hsq : √q ^ 2 = q := Real.sq_sqrt hq0.le
  have h1 : Tendsto (fun N : ℕ => lateHorizon / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N, hN, hN1, hN2⟩ := ((eventually_gt_atTop 0).and
    ((h1.eventually_lt_const hq0).and (upper_grid_error.eventually_lt_const hq0))).exists
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have k := key N hN
  have k1 := hmiss N
  have k2 := hgain N hN
  have k3 := mul_nonneg (one_div_pos.2 hd0).le k2
  have hE : ∫ ω in H lateHorizon, max (-Y lateHorizon ω) 0 ∂P ≤ 6 * √q ^ 2 := by
    have m1 : ∫ t in (0 : ℝ)..lateHorizon, P.real (H t) ≤ lateHorizon := by
      calc _ ≤ ∫ _ in (0 : ℝ)..lateHorizon, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hS.le (MonotoneOn.intervalIntegrable (by
              rw [Set.uIcc_of_le hS.le]
              exact upper_mass_mono hM)) intervalIntegrable_const fun t _ => measureReal_le_one
        _ = _ := by simp
    have m2 : 0 ≤ ∫ t in (0 : ℝ)..lateHorizon, massLaw t :=
      intervalIntegral.integral_nonneg hS.le fun t ht => by
        rw [← massLaw_zero]
        exact massLaw_monotoneOn ⟨le_rfl, hS.le⟩ ht ht.1
    have m3 : 0 ≤ C₁ * (ε + 1 / κ) := by positivity
    have m4 : κ * ∫ ω in H lateHorizon, max (-Y lateHorizon ω) 0 ∂P ≤ 6 := by linarith
    have m5 : ∫ ω in H lateHorizon, max (-Y lateHorizon ω) 0 ∂P ≤ 6 * (1 / κ) := by
      rw [mul_one_div, le_div_iff₀ hκ0, mul_comm]
      exact m4
    rw [hsq]
    linarith
  refine upper_stability hM hL hC hε hK hKm (div_pos hS hN') (Real.sqrt_pos.2 hq0)
    (Real.sqrt_le_one.2 hlt.le) ?_ ?_ N (mul_div_cancel₀ _ hN'.ne') ?_ ?_ hE ht
  · rw [hsq]; linarith
  · rw [hsq]; exact hN1.le
  · rw [hsq]; linarith
  · rw [hsq]
    have k4 : 1 / switchD * (∑ i ∈ Finset.range N,
        upperGain P Y H (i * (lateHorizon / N)) ((i + 1) * (lateHorizon / N))) ≤ 2 * q := by
      linarith
    rw [one_div_mul_eq_div, div_le_iff₀ hd0] at k4
    nlinarith [hd.2]

/-- **The abstract upper bound with stability.** -/
theorem abstract_upper.{u} (C₀ : ℝ) (hC : 0 < C₀) : ∃ A : ℝ, 0 < A ∧ ∀ ε ∈ Set.Icc (0 : ℝ) 1,
    ∀ κ : ℝ, 1 ≤ κ → ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Y : ℝ → Ω → ℝ) (H : ℝ → Set Ω), MarkedModel P Y H → LawsClose C₀ ε P Y →
      let J := (∫ t in (0 : ℝ)..lateHorizon, P.real (H t)) -
        κ * ∫ ω in H lateHorizon, max (-Y lateHorizon ω) 0 ∂P
      J ≤ (∫ t in (0 : ℝ)..lateHorizon, massLaw t) + A * (ε + 1 / κ) ∧
        ∀ t ∈ Set.Icc 0 lateHorizon, |P.real (H t) - massLaw t| ≤
          A * √((∫ t in (0 : ℝ)..lateHorizon, massLaw t) - J + A * (ε + 1 / κ)) := by
  obtain ⟨V, g, Λ, hD⟩ := exists_dual
  obtain ⟨K, hK⟩ := upperEdge_lipschitz
  obtain ⟨Km, hKm⟩ := massLaw_lipschitz
  have hS := upper_horizon_pos
  have hS5 := lateHorizon_le
  have hr := upper_edge_pos ⟨hS.le, le_rfl⟩
  have hΛ := hD.slope_pos
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = lateHorizon * C₀ + 2 * C₀ * (Λ * upperEdge lateHorizon) *
      (1 + Λ * upperEdge lateHorizon) := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = 2 * Λ * (1 + upperEdge lateHorizon) := ⟨_, rfl⟩
  have hκ₀0 : 0 < κ₀ := by rw [hκ₀]; positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = upperConst C₀ K + 2 * C₀ + 2 * (Km : ℝ) + 8 := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by
    have := upperConst_nonneg (K := K) hC.le K.coe_nonneg
    have := Km.coe_nonneg
    rw [hC₂]
    linarith
  refine ⟨C₁ + 1 + C₂ + 6 * κ₀, by positivity, ?_⟩
  intro ε hε κ hκ1 Ω _ P _ Y H hM hL J
  set A := C₁ + 1 + C₂ + 6 * κ₀ with hA
  set D := (∫ t in (0 : ℝ)..lateHorizon, massLaw t) - J with hDe
  have hκ0 : 0 < κ := by linarith
  have hκi : 0 < 1 / κ := by positivity
  have hsum : 0 < ε + 1 / κ := by linarith [hε.1]
  have hA1 : 1 ≤ A := by linarith
  have hm0 : ∀ t ∈ Set.Icc 0 lateHorizon, 0 ≤ massLaw t := fun t ht => by
    rw [← massLaw_zero]
    exact massLaw_monotoneOn ⟨le_rfl, hS.le⟩ ht ht.1
  have hm1 : ∀ t ∈ Set.Icc 0 lateHorizon, massLaw t ≤ 1 := fun t ht => by
    have := massLaw_monotoneOn ht ⟨hS.le, le_rfl⟩ ht.2
    rw [massLaw_horizon] at this
    linarith
  -- a defect of order one leaves nothing to prove
  have triv : 1 ≤ D + A * (ε + 1 / κ) → ∀ t ∈ Set.Icc 0 lateHorizon,
      |P.real (H t) - massLaw t| ≤ A * √(D + A * (ε + 1 / κ)) := fun h t ht => by
    have h1 : 1 ≤ √(D + A * (ε + 1 / κ)) := Real.one_le_sqrt.2 h
    have h2 : |P.real (H t) - massLaw t| ≤ 1 := by
      have h3 : 0 ≤ P.real (H t) := measureReal_nonneg
      have h4 : P.real (H t) ≤ 1 := measureReal_le_one
      rw [abs_le]
      constructor <;> linarith [hm0 t ht, hm1 t ht]
    nlinarith
  rcases lt_or_ge κ κ₀ with hκ | hκ
  · have m1 : ∫ t in (0 : ℝ)..lateHorizon, P.real (H t) ≤ lateHorizon := by
      calc _ ≤ ∫ _ in (0 : ℝ)..lateHorizon, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hS.le (MonotoneOn.intervalIntegrable (by
              rw [Set.uIcc_of_le hS.le]
              exact upper_mass_mono hM)) intervalIntegrable_const fun t _ => measureReal_le_one
        _ = _ := by simp
    have m2 : 0 ≤ ∫ t in (0 : ℝ)..lateHorizon, massLaw t :=
      intervalIntegral.integral_nonneg hS.le hm0
    have m3 : 0 ≤ κ * ∫ ω in H lateHorizon, max (-Y lateHorizon ω) 0 ∂P :=
      mul_nonneg hκ0.le (integral_nonneg fun ω => le_max_right _ _)
    have m4 : 6 ≤ A * (ε + 1 / κ) := by
      have h1 : 1 ≤ κ₀ * (1 / κ) := by
        rw [mul_one_div, one_le_div hκ0]
        exact hκ.le
      have h2 : 6 * κ₀ * (1 / κ) ≤ A * (ε + 1 / κ) :=
        mul_le_mul (by linarith) (by linarith [hε.1]) hκi.le (by linarith)
      linarith
    have m5 : J ≤ lateHorizon := by
      simp only [J]
      linarith
    exact ⟨by linarith, triv (by linarith)⟩
  · rw [hκ₀] at hκ
    obtain ⟨u1, u2⟩ := upper_large_penalty (D := D) hM hD hL hC.le hε.1 hK hKm hκ hC₁ rfl
    have h1 : C₁ * (ε + 1 / κ) ≤ A * (ε + 1 / κ) :=
      mul_le_mul_of_nonneg_right (by linarith) hsum.le
    have h2 : (C₁ + 1) * (ε + 1 / κ) ≤ A * (ε + 1 / κ) :=
      mul_le_mul_of_nonneg_right (by linarith) hsum.le
    refine ⟨by linarith, ?_⟩
    rcases lt_or_ge (D + (C₁ + 1) * (ε + 1 / κ)) 1 with hlt | hge
    · intro t ht
      refine (u2 hlt t ht).trans ?_
      rw [← hC₂]
      exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
        (by linarith)
    · exact triv (by linarith)

end AmericanPutPremiumCalibratedNearExpiry
