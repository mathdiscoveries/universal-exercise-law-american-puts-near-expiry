/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.UpperAux4

/-!
# Stability of the marked mass

Let `0 < r ≤ 1`. If the grid step, the missed tails, the kink gains, the penalty and the errors of
the laws are of order `r²`, then the marked mass is within order `r` of `massLaw`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {H : ℝ → Set Ω}
  {C₀ ε : ℝ}

/-- The constant of the capped call estimate. -/
noncomputable def upperConst (C₀ K : ℝ) : ℝ :=
  3 + 2 * K + 5 * (K * (K / upperEdge 0 + 2 * C₀) + 3 * C₀)

theorem upperConst_nonneg {K : ℝ} (hC : 0 ≤ C₀) (hK : 0 ≤ K) : 0 ≤ upperConst C₀ K := by
  have hR00 : 0 < upperEdge 0 := upper_edge_pos ⟨le_rfl, upper_horizon_pos.le⟩
  unfold upperConst
  positivity

/-- The increments of `massLaw` on the grid are at most those of the marked mass, plus the missed
tail at the later time and a term of order `r`. -/
theorem upper_grid_increment [IsProbabilityMeasure P] (hM : MarkedModel P Y H)
    (hL : LawsClose C₀ ε P Y) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) {K : NNReal}
    (hK : LipschitzOnWith K upperEdge (Set.Icc 0 lateHorizon)) {δ r : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hεr : ε ≤ r ^ 2) (hδr : δ ≤ r ^ 2) (N : ℕ)
    (hN : N * δ = lateHorizon)
    (h1 : δ * (∑ i ∈ Finset.range N, upperMiss P Y H ((i + 1) * δ)) ≤ 2 * r ^ 2)
    (h2 : ∑ i ∈ Finset.range N, upperGain P Y H (i * δ) ((i + 1) * δ) ≤ 3 * r ^ 2)
    (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ N) :
    massLaw (k * δ) - massLaw (j * δ) ≤ P.real (H (k * δ)) - P.real (H (j * δ)) +
      upperMiss P Y H (k * δ) + upperConst C₀ K * r := by
  have h := upper_cap_bound hM hL hC hε hK hδ ⟨hr, hr1⟩ N hN j k hjk hk
  have hR00 : 0 < upperEdge 0 := upper_edge_pos ⟨le_rfl, upper_horizon_pos.le⟩
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have a1 := mul_le_mul_of_nonneg_left h1 hK0
  have a2 : lateHorizon * (K * (K * δ / upperEdge 0 + 2 * (C₀ * ε)) + C₀ * r * (r + ε + δ)) ≤
      5 * (K * (K * r ^ 2 / upperEdge 0 + 2 * (C₀ * r ^ 2)) + C₀ * r * (r + r + r)) := by
    have := lateHorizon_le
    have := upper_horizon_pos
    gcongr <;> linarith
  have a3 : r * (massLaw (k * δ) - massLaw (j * δ)) ≤
      r * (P.real (H (k * δ)) - P.real (H (j * δ)) + upperMiss P Y H (k * δ) +
        upperConst C₀ K * r) := by
    have e : r * (upperConst C₀ K * r) = 3 * r ^ 2 + K * (2 * r ^ 2) +
        5 * (K * (K * r ^ 2 / upperEdge 0 + 2 * (C₀ * r ^ 2)) + C₀ * r * (r + r + r)) := by
      unfold upperConst
      ring
    linarith
  exact le_of_mul_le_mul_left a3 hr

/-- The marked mass and the missed tail at the horizon. -/
theorem upper_final_mass [IsProbabilityMeasure P] (hM : MarkedModel P Y H)
    (hL : LawsClose C₀ ε P Y) (hC : 0 ≤ C₀) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hεr : ε ≤ r ^ 2) (h3 : ∫ ω in H lateHorizon, max (-Y lateHorizon ω) 0 ∂P ≤ 6 * r ^ 2) :
    P.real (H lateHorizon) + upperMiss P Y H lateHorizon ≤ 1 / 2 + (2 * C₀ + 6) * r := by
  have hSm : lateHorizon ∈ Set.Icc 0 lateHorizon := ⟨upper_horizon_pos.le, le_rfl⟩
  have hYi := hM.integrable _ hSm
  have hH := hM.measurableSet _ hSm
  have hY := hYi.aestronglyMeasurable.aemeasurable
  have hR := upper_edge_pos hSm
  have t0 := (abs_le.1 (hL.tail lateHorizon ⟨upper_horizon_pos, le_rfl⟩ 0 le_rfl)).2
  have t1 := hL.near_zero r ⟨hr.le, hr1⟩
  have iN : Integrable (fun ω => max (-Y lateHorizon ω) 0) P := by
    simpa using upper_integrable_kink hYi.neg 0
  have g0 : (gaussianReal 0 lateHorizon.toNNReal).real (Set.Ioi 0) = 1 / 2 := by
    rw [gaussianReal_Ioi upper_horizon_pos, zero_div, neg_zero, stdCdf_zero]
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := P.restrict (H lateHorizon))
    (Eventually.of_forall fun ω => le_max_right (-Y lateHorizon ω) 0) iN.integrableOn r
  rw [measureReal_def, Measure.restrict_apply' hH, ← measureReal_def] at mk
  set X := Y lateHorizon with hX
  have hE : NullMeasurableSet ((H lateHorizon)ᶜ ∩ {ω | upperEdge lateHorizon < X ω}) P :=
    hH.compl.nullMeasurableSet.inter (nullMeasurableSet_lt aemeasurable_const hY)
  have hdis : Disjoint (H lateHorizon) ((H lateHorizon)ᶜ ∩ {ω | upperEdge lateHorizon < X ω}) :=
    Set.disjoint_left.2 fun ω h1 h2 => h2.1 h1
  have u : P.real (H lateHorizon) + upperMiss P Y H lateHorizon =
      P.real (H lateHorizon ∪ ((H lateHorizon)ᶜ ∩ {ω | upperEdge lateHorizon < X ω})) := by
    rw [measureReal_union₀ hE hdis.aedisjoint]
    rfl
  have v : P.real (H lateHorizon ∪ ((H lateHorizon)ᶜ ∩ {ω | upperEdge lateHorizon < X ω})) ≤
      P.real {ω | 0 < X ω} + P.real {ω | -r ≤ X ω ∧ X ω ≤ 0} +
        P.real ({ω | r ≤ max (-X ω) 0} ∩ H lateHorizon) := by
    refine (measureReal_mono (s₂ := ({ω | 0 < X ω} ∪ {ω | -r ≤ X ω ∧ X ω ≤ 0}) ∪
      ({ω | r ≤ max (-X ω) 0} ∩ H lateHorizon)) ?_).trans ((measureReal_union_le _ _).trans
        (add_le_add_left (measureReal_union_le _ _) _))
    rintro ω (h | h)
    · rcases lt_or_ge 0 (X ω) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt (-r) (X ω) with h2 | h2
        · exact Or.inl (Or.inr ⟨h2, h1⟩)
        · have h4 : r ≤ -X ω := by linarith
          exact Or.inr ⟨h4.trans (le_max_left _ _), h⟩
    · exact Or.inl (Or.inl (hR.trans h.2))
  have w : P.real ({ω | r ≤ max (-X ω) 0} ∩ H lateHorizon) ≤ 6 * r := by
    refine le_of_mul_le_mul_left ?_ hr
    calc _ ≤ _ := mk
      _ ≤ 6 * r ^ 2 := h3
      _ = _ := by ring
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have x := mul_le_mul_of_nonneg_left (hεr.trans hr2) hC
  rw [u]
  linarith

/-- **Stability.** All constants depend only on `C₀` and on the Lipschitz constants of `upperEdge`
and `massLaw`. -/
theorem upper_stability [IsProbabilityMeasure P] (hM : MarkedModel P Y H)
    (hL : LawsClose C₀ ε P Y) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) {K Km : NNReal}
    (hK : LipschitzOnWith K upperEdge (Set.Icc 0 lateHorizon))
    (hKm : LipschitzOnWith Km massLaw (Set.Icc 0 lateHorizon)) {δ r : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hεr : ε ≤ r ^ 2) (hδr : δ ≤ r ^ 2) (N : ℕ)
    (hN : N * δ = lateHorizon)
    (h1 : δ * (∑ i ∈ Finset.range N, upperMiss P Y H ((i + 1) * δ)) ≤ 2 * r ^ 2)
    (h2 : ∑ i ∈ Finset.range N, upperGain P Y H (i * δ) ((i + 1) * δ) ≤ 3 * r ^ 2)
    (h3 : ∫ ω in H lateHorizon, max (-Y lateHorizon ω) 0 ∂P ≤ 6 * r ^ 2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 lateHorizon) :
    |P.real (H t) - massLaw t| ≤ (upperConst C₀ K + 2 * C₀ + 2 * Km + 8) * r := by
  have hinc := upper_grid_increment hM hL hC hε hK hδ hr hr1 hεr hδr N hN h1 h2
  have hc := upperConst_nonneg (K := K) hC K.coe_nonneg
  have hKm0 : (0 : ℝ) ≤ Km := Km.coe_nonneg
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hle : ∀ i : ℕ, i ≤ N → i * δ ∈ Set.Icc 0 lateHorizon := fun i hi => by
    refine ⟨by positivity, ?_⟩
    rw [← hN]
    have : (i : ℝ) ≤ N := by exact_mod_cast hi
    gcongr
  have hlip : ∀ x ∈ Set.Icc 0 lateHorizon, ∀ y ∈ Set.Icc 0 lateHorizon, x ≤ y →
      massLaw y ≤ massLaw x + Km * (y - x) := fun x hx y hy hxy => by
    have := hKm.dist_le_mul _ hy _ hx
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)] at this
    linarith [le_abs_self (massLaw y - massLaw x)]
  have htN : t / δ ≤ N := by
    rw [div_le_iff₀ hδ, hN]
    exact ht.2
  have hC₀r : 0 ≤ C₀ * r := by positivity
  have hcr : 0 ≤ upperConst C₀ K * r := by positivity
  have hKr : 0 ≤ Km * r := by positivity
  rw [abs_le]
  constructor
  · -- lower bound for the marked mass
    have hfl : (⌊t / δ⌋₊ : ℝ) * δ ≤ t := by
      rw [← le_div_iff₀ hδ]
      exact Nat.floor_le (div_nonneg ht.1 hδ.le)
    have hfu : t < ((⌊t / δ⌋₊ : ℝ) + 1) * δ := by
      rw [← div_lt_iff₀ hδ]
      exact Nat.lt_floor_add_one _
    have hfN : ⌊t / δ⌋₊ ≤ N := Nat.floor_le_of_le htN
    have hql : r ≤ (⌈r / δ⌉₊ : ℝ) * δ := by
      rw [← div_le_iff₀ hδ]
      exact Nat.le_ceil _
    have hqu : (⌈r / δ⌉₊ : ℝ) * δ ≤ 2 * r := by
      have := Nat.ceil_lt_add_one (div_nonneg hr.le hδ.le)
      have h' : (⌈r / δ⌉₊ : ℝ) * δ < (r / δ + 1) * δ := by gcongr
      rw [add_mul, div_mul_cancel₀ _ hδ.ne'] at h'
      linarith
    have hq1 : 0 < ⌈r / δ⌉₊ := Nat.ceil_pos.2 (div_pos hr hδ)
    generalize ⌊t / δ⌋₊ = f at hfl hfu hfN
    generalize ⌈r / δ⌉₊ = q at hql hqu hq1
    rcases lt_or_ge f q with hfq | hfq
    · have h4 : ((f : ℝ) + 1) * δ ≤ q * δ := by
        have : (f : ℝ) + 1 ≤ q := by exact_mod_cast hfq
        gcongr
      have h5 := hlip 0 ⟨le_rfl, upper_horizon_pos.le⟩ t ht ht.1
      rw [massLaw_zero] at h5
      have h6 : Km * (t - 0) ≤ Km * (2 * r) := by gcongr; linarith
      have h7 : 0 ≤ P.real (H t) := measureReal_nonneg
      linarith
    · obtain ⟨i, hi, hin⟩ : ∃ i ∈ Finset.Ico (f - q) f,
          upperMiss P Y H ((i + 1) * δ) ≤ 2 * r := by
        by_contra hcon
        push Not at hcon
        have hsub : Finset.Ico (f - q) f ⊆ Finset.range N := fun i hi =>
          Finset.mem_range.2 ((Finset.mem_Ico.1 hi).2.trans_le hfN)
        have s1 : ∑ _i ∈ Finset.Ico (f - q) f, 2 * r <
            ∑ i ∈ Finset.Ico (f - q) f, upperMiss P Y H ((i + 1) * δ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Ico.2 (by omega)) hcon
        have s2 : ∑ i ∈ Finset.Ico (f - q) f, upperMiss P Y H ((i + 1) * δ) ≤
            ∑ i ∈ Finset.range N, upperMiss P Y H ((i + 1) * δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => upperMiss_nonneg _
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_sub_self hfq] at s1
        have s3 := mul_lt_mul_of_pos_left (s1.trans_le s2) hδ
        have s4 := mul_le_mul_of_nonneg_right hql (by positivity : 0 ≤ 2 * r)
        nlinarith
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have h4 := hinc 0 (i + 1) (Nat.zero_le _) (by omega)
      have h5 := hle (i + 1) (by omega)
      have h6 : ((i + 1 : ℕ) : ℝ) * δ ≤ f * δ := by
        have : ((i + 1 : ℕ) : ℝ) ≤ f := by exact_mod_cast hi2
        gcongr
      have h7 : (f : ℝ) * δ ≤ i * δ + q * δ := by
        rw [← add_mul]
        have : (f : ℝ) ≤ i + q := by exact_mod_cast (by omega : f ≤ i + q)
        gcongr
      push_cast at h4 h5 h6
      rw [zero_mul, massLaw_zero] at h4
      have h8 := hlip _ h5 t ht (h6.trans hfl)
      have h9 : Km * (t - (i + 1) * δ) ≤ Km * (2 * r) := by gcongr; linarith
      have h10 := upper_mass_mono hM h5 ht (h6.trans hfl)
      have h11 : 0 ≤ P.real (H 0) := measureReal_nonneg
      dsimp only at h10
      linarith
  · -- upper bound for the marked mass
    have hcl : t ≤ (⌈t / δ⌉₊ : ℝ) * δ := by
      rw [← div_le_iff₀ hδ]
      exact Nat.le_ceil _
    have hcu : (⌈t / δ⌉₊ : ℝ) * δ ≤ t + δ := by
      have := Nat.ceil_lt_add_one (div_nonneg ht.1 hδ.le)
      have h' : (⌈t / δ⌉₊ : ℝ) * δ < (t / δ + 1) * δ := by gcongr
      rw [add_mul, div_mul_cancel₀ _ hδ.ne'] at h'
      linarith
    have hcN : ⌈t / δ⌉₊ ≤ N := Nat.ceil_le.2 htN
    generalize ⌈t / δ⌉₊ = q at hcl hcu hcN
    have h4 := hinc q N hcN le_rfl
    rw [hN, massLaw_horizon] at h4
    have h5 := upper_final_mass hM hL hC hr hr1 hεr h3
    have h6 := hlip t ht _ (hle q hcN) hcl
    have h7 : Km * (q * δ - t) ≤ Km * r := by gcongr; linarith
    have h8 := upper_mass_mono hM ht (hle q hcN) hcl
    dsimp only at h8
    linarith

end AmericanPutPremiumCalibratedNearExpiry
