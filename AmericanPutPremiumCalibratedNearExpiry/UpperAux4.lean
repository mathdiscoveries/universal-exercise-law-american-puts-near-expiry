/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.UpperAux3

/-!
# Capped calls along the grid

The increments of the capped calls `(y - k)⁺ - (y - k - z)⁺` at the moving edge `k = R(s)` are split
into a marked and an unmarked part. The marked part is controlled by the marked mass and the kink
gains, the unmarked part telescopes up to the motion of the edge.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {H : ℝ → Set Ω}
  {C₀ ε : ℝ}

/-- The capped call `(y - k)⁺ - (y - k - z)⁺`. -/
noncomputable def upperCap (z k y : ℝ) : ℝ := max (y - k) 0 - max (y - k - z) 0

theorem upperCap_nonneg {z : ℝ} (hz : 0 ≤ z) (k y : ℝ) : 0 ≤ upperCap z k y :=
  sub_nonneg.2 (max_le_max_right _ (by linarith))

theorem upperCap_le {z : ℝ} (hz : 0 ≤ z) (k y : ℝ) : upperCap z k y ≤ z := by
  unfold upperCap
  rcases max_cases (y - k) 0 with h | h <;> rcases max_cases (y - k - z) 0 with h' | h' <;> linarith

theorem upperCap_eq_zero {z k y : ℝ} (hz : 0 ≤ z) (h : y ≤ k) : upperCap z k y = 0 := by
  unfold upperCap
  rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]

/-- Moving the strike up by `k' - k` lowers the capped call by at most `k' - k`. -/
theorem upperCap_shift {z k k' : ℝ} (hk : k ≤ k') (y : ℝ) :
    upperCap z k y ≤ upperCap z k' y + (k' - k) := by
  unfold upperCap
  rcases max_cases (y - k) 0 with h | h <;> rcases max_cases (y - k - z) 0 with h' | h' <;>
    rcases max_cases (y - k') 0 with h1 | h1 <;> rcases max_cases (y - k' - z) 0 with h2 | h2 <;>
      linarith

theorem upperCap_integrable [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (z k : ℝ) :
    Integrable (fun ω => upperCap z k (X ω)) P := by
  have h := (upper_integrable_kink hX k).sub (upper_integrable_kink hX (k + z))
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.sub_apply, upperCap, sub_add_eq_sub_sub]

/-- The unmarked capped call `U(t, k) = E[1_{H_tᶜ} ((Y_t - k)⁺ - (Y_t - k - z)⁺)]`. -/
noncomputable def upperFree (P : Measure Ω) (Y : ℝ → Ω → ℝ) (H : ℝ → Set Ω) (z t k : ℝ) : ℝ :=
  ∫ ω in (H t)ᶜ, upperCap z k (Y t ω) ∂P

theorem upperFree_nonneg {z : ℝ} (hz : 0 ≤ z) (t k : ℝ) : 0 ≤ upperFree P Y H z t k :=
  integral_nonneg fun _ => upperCap_nonneg hz _ _

/-- The part of an unmarked integral above a level. -/
theorem upper_free_le [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {A : Set Ω}
    {f h : Ω → ℝ} (hf : Integrable f P) (hh : Integrable h P) {k x : ℝ}
    (hle : ∀ ω, k < X ω → f ω ≤ h ω + x) (h0 : ∀ ω, X ω ≤ k → f ω ≤ h ω) :
    ∫ ω in A, f ω ∂P ≤ (∫ ω in A, h ω ∂P) + x * P.real (A ∩ {ω | k < X ω}) := by
  have m1 : NullMeasurableSet {ω | k < X ω} P := nullMeasurableSet_lt aemeasurable_const hX
  have i1 : Integrable ({ω | k < X ω}.indicator (fun _ => x)) P :=
    (integrable_const x).indicator₀ m1
  calc _ ≤ ∫ ω in A, (h ω + {ω | k < X ω}.indicator (fun _ => x) ω) ∂P := by
        refine integral_mono hf.integrableOn (hh.add i1).integrableOn fun ω => ?_
        by_cases hω : k < X ω
        · simpa [Set.indicator_of_mem (show ω ∈ {ω | k < X ω} from hω)] using hle ω hω
        · simpa [Set.indicator_of_notMem (show ω ∉ {ω | k < X ω} from hω)] using h0 ω (not_lt.1 hω)
    _ = _ := by
        rw [integral_add hh.integrableOn i1.integrableOn, integral_indicator₀
          (m1.mono_ac Measure.restrict_le_self.absolutelyContinuous),
          Measure.restrict_restrict₀ (m1.mono_ac Measure.restrict_le_self.absolutelyContinuous),
          setIntegral_const, smul_eq_mul, mul_comm x, Set.inter_comm]

theorem upperFree_edge_le [IsFiniteMeasure P] (hM : MarkedModel P Y H) {z t : ℝ} (hz : 0 ≤ z)
    (ht : t ∈ Set.Icc 0 lateHorizon) :
    upperFree P Y H z t (upperEdge t) ≤ z * upperMiss P Y H t := by
  have h := upper_free_le (hM.integrable t ht).aestronglyMeasurable.aemeasurable
    (A := (H t)ᶜ) (upperCap_integrable (hM.integrable t ht) z (upperEdge t))
    (integrable_zero Ω ℝ P) (k := upperEdge t) (x := z)
    (fun ω _ => by simpa using upperCap_le hz _ _) fun ω hω => by
      simp [upperCap_eq_zero hz hω]
  simpa [upperFree, upperMiss] using h

/-- One step of the capped call estimate. -/
theorem upper_cap_step [IsProbabilityMeasure P] (hM : MarkedModel P Y H)
    (hL : LawsClose C₀ ε P Y) {s v z : ℝ} (hs : 0 ≤ s) (hv : s < v) (hS : v ≤ lateHorizon)
    (hz : 0 ≤ z) :
    (∫ ω, upperCap z (upperEdge s) (Y v ω) ∂P) - ∫ ω, upperCap z (upperEdge s) (Y s ω) ∂P ≤
      z * (P.real (H v) - P.real (H s)) + upperGain P Y H s v +
        (upperFree P Y H z v (upperEdge v) - upperFree P Y H z s (upperEdge s)) +
        (upperEdge v - upperEdge s) * (upperMiss P Y H v +
          (upperEdge v - upperEdge s) / upperEdge 0 + 2 * (C₀ * ε)) := by
  have hv0 : 0 < v := hs.trans_lt hv
  have hs' : s ∈ Set.Icc 0 lateHorizon := ⟨hs, hv.le.trans hS⟩
  have hv' : v ∈ Set.Icc 0 lateHorizon := ⟨hv0.le, hS⟩
  have h0' : (0 : ℝ) ∈ Set.Icc 0 lateHorizon := ⟨le_rfl, upper_horizon_pos.le⟩
  have hYs := hM.integrable s hs'
  have hYv := hM.integrable v hv'
  have hR := upperEdge_monotoneOn hs' hv' hv.le
  have hR0 := upperEdge_monotoneOn h0' hs' hs
  have hR00 := upper_edge_pos h0'
  have hRs := upper_edge_pos hs'
  have hRv := upper_edge_pos hv'
  have iv := upperCap_integrable hYv z (upperEdge s)
  have is := upperCap_integrable hYs z (upperEdge s)
  have iv' := upperCap_integrable hYv z (upperEdge v)
  have e1 := integral_add_compl (hM.measurableSet v hv') iv
  have e2 := integral_add_compl (hM.measurableSet s hs') is
  -- new marks
  have a1 : (∫ ω in H v, upperCap z (upperEdge s) (Y v ω) ∂P) -
      ∫ ω in H s, upperCap z (upperEdge s) (Y v ω) ∂P ≤ z * (P.real (H v) - P.real (H s)) := by
    have h := setIntegral_mono_set (μ := P) (s := H s) (t := H v)
      (f := fun ω => z - upperCap z (upperEdge s) (Y v ω))
      ((integrable_const z).sub iv).integrableOn
      (Eventually.of_forall fun ω => sub_nonneg.2 (upperCap_le hz _ _))
      (Eventually.of_forall (hM.mono s v hs hv.le hS))
    rw [integral_sub (integrable_const z) iv.integrableOn,
      integral_sub (integrable_const z) iv.integrableOn, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul] at h
    linarith
  -- old marks
  have a2 : (∫ ω in H s, upperCap z (upperEdge s) (Y v ω) ∂P) -
      ∫ ω in H s, upperCap z (upperEdge s) (Y s ω) ∂P ≤ upperGain P Y H s v := by
    have hj := hM.jensen s v hs hv.le hS _ (upper_convex_kink (upperEdge s + z))
      ⟨1, upper_lipschitz_kink _⟩
    have h : ∀ X : Ω → ℝ, Integrable X P → ∫ ω in H s, upperCap z (upperEdge s) (X ω) ∂P =
        (∫ ω in H s, max (X ω - upperEdge s) 0 ∂P) -
          ∫ ω in H s, max (X ω - (upperEdge s + z)) 0 ∂P := fun X hX => by
      rw [← integral_sub (upper_integrable_kink hX _).integrableOn
        (upper_integrable_kink hX _).integrableOn]
      simp only [upperCap, sub_add_eq_sub_sub]
    rw [upperGain_eq hM hs hv.le hS, h _ hYv, h _ hYs]
    linarith
  -- unmarked part
  have hYm := hYv.aestronglyMeasurable.aemeasurable
  have a3 : ∫ ω in (H v)ᶜ, upperCap z (upperEdge s) (Y v ω) ∂P ≤
      upperFree P Y H z v (upperEdge v) + (upperEdge v - upperEdge s) *
        P.real ((H v)ᶜ ∩ {ω | upperEdge s < Y v ω}) :=
    upper_free_le hYm iv iv'
      (fun ω _ => upperCap_shift hR _) fun ω hω => by
        rw [upperCap_eq_zero hz hω]
        exact upperCap_nonneg hz _ _
  have a4 : P.real ((H v)ᶜ ∩ {ω | upperEdge s < Y v ω}) ≤ upperMiss P Y H v +
      (upperEdge v - upperEdge s) / upperEdge 0 + 2 * (C₀ * ε) := by
    have m1 : NullMeasurableSet {ω | upperEdge v < Y v ω} P :=
      nullMeasurableSet_lt aemeasurable_const hYm
    have b1 : P.real ((H v)ᶜ ∩ {ω | upperEdge s < Y v ω}) ≤ upperMiss P Y H v +
        P.real ({ω | upperEdge s < Y v ω} \ {ω | upperEdge v < Y v ω}) := by
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      rintro ω ⟨h1, h2⟩
      by_cases h3 : upperEdge v < Y v ω
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h2, h3⟩
    have hsub : {ω | upperEdge v < Y v ω} ⊆ {ω | upperEdge s < Y v ω} := fun ω hω =>
      lt_of_le_of_lt hR hω
    have b2 : P.real ({ω | upperEdge s < Y v ω} \ {ω | upperEdge v < Y v ω}) =
        P.real {ω | upperEdge s < Y v ω} - P.real {ω | upperEdge v < Y v ω} := by
      have := measureReal_inter_add_sdiff₀ (μ := P) (s := {ω | upperEdge s < Y v ω}) m1
      rw [Set.inter_eq_self_of_subset_right hsub] at this
      linarith
    have b3 := (abs_le.1 (hL.tail v ⟨hv0, hS⟩ _ hRs.le)).2
    have b4 := (abs_le.1 (hL.tail v ⟨hv0, hS⟩ _ hRv.le)).1
    have b5 := upper_tail_strip hv0 hRs hR
    have b6 : (upperEdge v - upperEdge s) / upperEdge s ≤
        (upperEdge v - upperEdge s) / upperEdge 0 :=
      div_le_div_of_nonneg_left (sub_nonneg.2 hR) hR00 hR0
    linarith
  have a5 := mul_le_mul_of_nonneg_left a4 (sub_nonneg.2 hR)
  unfold upperFree at a3 ⊢
  linarith

/-- The capped call estimate summed over the steps from `j δ` to `k δ`. -/
theorem upper_cap_sum [IsProbabilityMeasure P] (hM : MarkedModel P Y H)
    (hL : LawsClose C₀ ε P Y) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) {K : NNReal}
    (hK : LipschitzOnWith K upperEdge (Set.Icc 0 lateHorizon)) {δ z : ℝ} (hδ : 0 < δ)
    (hz : z ∈ Set.Ioc (0 : ℝ) 1) (j k : ℕ) (hjk : j ≤ k) (hk : k * δ ≤ lateHorizon) :
    z * (massLaw (k * δ) - massLaw (j * δ)) ≤
      z * (P.real (H (k * δ)) - P.real (H (j * δ))) +
        (∑ i ∈ Finset.Ico j k, upperGain P Y H (i * δ) ((i + 1) * δ)) +
        (upperFree P Y H z (k * δ) (upperEdge (k * δ)) -
          upperFree P Y H z (j * δ) (upperEdge (j * δ))) +
        K * δ * (∑ i ∈ Finset.Ico j k, upperMiss P Y H ((i + 1) * δ)) +
        (k * δ - j * δ) * (K * (K * δ / upperEdge 0 + 2 * (C₀ * ε)) +
          C₀ * z * (z + ε + δ)) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    push_cast at hk ⊢
    have hk0 : 0 ≤ k * δ := by positivity
    have hlt : k * δ < (k + 1) * δ := by linarith
    have h := ih (hlt.le.trans hk)
    have h1 := upper_cap_step hM hL hk0 hlt hk hz.1.le
    have h2 := hL.increment (k * δ) ((k + 1) * δ) hk0 hlt.le hk z hz
    have hs' : k * δ ∈ Set.Icc 0 lateHorizon := ⟨hk0, hlt.le.trans hk⟩
    have hv' : (k + 1) * δ ∈ Set.Icc 0 lateHorizon := ⟨hk0.trans hlt.le, hk⟩
    have hR := upperEdge_monotoneOn hs' hv' hlt.le
    have hR00 : 0 < upperEdge 0 := upper_edge_pos ⟨le_rfl, upper_horizon_pos.le⟩
    have e : (k + 1) * δ - k * δ = δ := by ring
    have h3 : upperEdge ((k + 1) * δ) - upperEdge (k * δ) ≤ K * δ := by
      have := hK.dist_le_mul _ hv' _ hs'
      rw [Real.dist_eq, Real.dist_eq, e, abs_of_pos hδ] at this
      exact (le_abs_self _).trans this
    have h4 : (upperEdge ((k + 1) * δ) - upperEdge (k * δ)) * (upperMiss P Y H ((k + 1) * δ) +
          (upperEdge ((k + 1) * δ) - upperEdge (k * δ)) / upperEdge 0 + 2 * (C₀ * ε)) ≤
        K * δ * (upperMiss P Y H ((k + 1) * δ) + K * δ / upperEdge 0 + 2 * (C₀ * ε)) := by
      have := upperMiss_nonneg (P := P) (Y := Y) (H := H) ((k + 1) * δ)
      have h5 := sub_nonneg.2 hR
      have h6 := div_le_div_of_nonneg_right h3 hR00.le
      have h7 := div_nonneg h5 hR00.le
      have h8 : 0 ≤ C₀ * ε := mul_nonneg hC hε
      exact mul_le_mul h3 (by linarith) (by linarith) (h5.trans h3)
    rw [Finset.sum_Ico_succ_top hjk, Finset.sum_Ico_succ_top hjk]
    rw [e] at h2
    unfold upperCap at h1
    linarith

/-- **The capped call estimate** between two grid times. -/
theorem upper_cap_bound [IsProbabilityMeasure P] (hM : MarkedModel P Y H)
    (hL : LawsClose C₀ ε P Y) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) {K : NNReal}
    (hK : LipschitzOnWith K upperEdge (Set.Icc 0 lateHorizon)) {δ z : ℝ} (hδ : 0 < δ)
    (hz : z ∈ Set.Ioc (0 : ℝ) 1) (N : ℕ) (hN : N * δ = lateHorizon) (j k : ℕ) (hjk : j ≤ k)
    (hk : k ≤ N) :
    z * (massLaw (k * δ) - massLaw (j * δ)) ≤
      z * (P.real (H (k * δ)) - P.real (H (j * δ))) +
        (∑ i ∈ Finset.range N, upperGain P Y H (i * δ) ((i + 1) * δ)) +
        z * upperMiss P Y H (k * δ) +
        K * (δ * (∑ i ∈ Finset.range N, upperMiss P Y H ((i + 1) * δ))) +
        lateHorizon * (K * (K * δ / upperEdge 0 + 2 * (C₀ * ε)) + C₀ * z * (z + ε + δ)) := by
  have hle : ∀ i : ℕ, i ≤ N → i * δ ≤ lateHorizon := fun i hi => by
    rw [← hN]
    have : (i : ℝ) ≤ N := by exact_mod_cast hi
    gcongr
  have h := upper_cap_sum hM hL hC hε hK hδ hz j k hjk (hle k hk)
  have hsub : Finset.Ico j k ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.2 ((Finset.mem_Ico.1 hi).2.trans_le hk)
  have h1 : ∑ i ∈ Finset.Ico j k, upperGain P Y H (i * δ) ((i + 1) * δ) ≤
      ∑ i ∈ Finset.range N, upperGain P Y H (i * δ) ((i + 1) * δ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
      upperGain_nonneg hM (by positivity) (by linarith) (by
        have := hle (i + 1) (Finset.mem_range.1 hi)
        push_cast at this
        exact this)
  have h2 : ∑ i ∈ Finset.Ico j k, upperMiss P Y H ((i + 1) * δ) ≤
      ∑ i ∈ Finset.range N, upperMiss P Y H ((i + 1) * δ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => upperMiss_nonneg _
  have h3 := upperFree_edge_le hM hz.1.le (t := k * δ) ⟨by positivity, hle k hk⟩
  have h4 := upperFree_nonneg (P := P) (Y := Y) (H := H) hz.1.le (j * δ) (upperEdge (j * δ))
  have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg K.coe_nonneg hδ.le)
  have hR00 : 0 < upperEdge 0 := upper_edge_pos ⟨le_rfl, upper_horizon_pos.le⟩
  have hz0 := hz.1
  have h6 : (k * δ - j * δ) * (K * (K * δ / upperEdge 0 + 2 * (C₀ * ε)) +
      C₀ * z * (z + ε + δ)) ≤
      lateHorizon * (K * (K * δ / upperEdge 0 + 2 * (C₀ * ε)) + C₀ * z * (z + ε + δ)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := hle k hk
    have h7 : 0 ≤ j * δ := by positivity
    linarith
  linarith

end AmericanPutPremiumCalibratedNearExpiry
