/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.UpperAux

/-!
# The dual bound on a uniform grid

For a marked model that satisfies `LawsClose` and a dual certificate, the expected marked value of
`V` is followed along the grid `i δ`. This bounds the integral of the marked mass plus `δ`
times the sum of the missed upper tails at the right endpoints and `1 / d` times the sum of the kink
gains.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {H : ℝ → Set Ω}
  {V g : ℝ → ℝ → ℝ} {Λ C₀ ε : ℝ}

/-- `n(t) = P(H_tᶜ, Y_t > R(t))`. -/
noncomputable def upperMiss (P : Measure Ω) (Y : ℝ → Ω → ℝ) (H : ℝ → Set Ω) (t : ℝ) : ℝ :=
  P.real ((H t)ᶜ ∩ {ω | upperEdge t < Y t ω})

/-- `Z_{sv} = E[1_{H_s} ((Y_v - R(s))⁺ - (Y_s - R(s))⁺)]`. -/
noncomputable def upperGain (P : Measure Ω) (Y : ℝ → Ω → ℝ) (H : ℝ → Set Ω) (s v : ℝ) : ℝ :=
  ∫ ω in H s, (max (Y v ω - upperEdge s) 0 - max (Y s ω - upperEdge s) 0) ∂P

theorem upperMiss_nonneg (t : ℝ) : 0 ≤ upperMiss P Y H t := measureReal_nonneg

theorem upper_lipschitz_kink (k : ℝ) : LipschitzWith 1 fun y : ℝ => max (y - k) 0 :=
  (LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]).max_const 0

theorem upper_convex_kink (k : ℝ) : ConvexOn ℝ Set.univ fun y : ℝ => max (y - k) 0 := by
  have h1 : ConvexOn ℝ Set.univ fun y : ℝ => y - k := by
    exact ⟨convex_univ, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]
      exact le_of_eq (by linear_combination k * hab)⟩
  exact h1.sup (convexOn_const 0 convex_univ)

/-- A Lipschitz function of an integrable variable is integrable for a finite measure. -/
theorem upper_integrable_lipschitz [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f) : Integrable (fun ω => f (X ω)) P := by
  refine Integrable.mono' ((hX.norm.const_mul (K : ℝ)).add (integrable_const |f 0|))
    (hf.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  have h := hf.dist_le_mul (X ω) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
  have h2 := abs_sub_abs_le_abs_sub (f (X ω)) (f 0)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  linarith

theorem upper_integrable_kink [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (k : ℝ) :
    Integrable (fun ω => max (X ω - k) 0) P :=
  upper_integrable_lipschitz hX (upper_lipschitz_kink k)

theorem upperGain_eq [IsFiniteMeasure P] (hM : MarkedModel P Y H) {s v : ℝ} (hs : 0 ≤ s)
    (hv : s ≤ v) (hS : v ≤ lateHorizon) :
    upperGain P Y H s v = (∫ ω in H s, max (Y v ω - upperEdge s) 0 ∂P) -
      ∫ ω in H s, max (Y s ω - upperEdge s) 0 ∂P :=
  integral_sub (upper_integrable_kink (hM.integrable v ⟨hs.trans hv, hS⟩) _).integrableOn
    (upper_integrable_kink (hM.integrable s ⟨hs, hv.trans hS⟩) _).integrableOn

theorem upperGain_nonneg [IsFiniteMeasure P] (hM : MarkedModel P Y H) {s v : ℝ} (hs : 0 ≤ s)
    (hv : s ≤ v) (hS : v ≤ lateHorizon) : 0 ≤ upperGain P Y H s v := by
  rw [upperGain_eq hM hs hv hS]
  exact sub_nonneg.2 (hM.jensen s v hs hv hS _ (upper_convex_kink _) ⟨1, upper_lipschitz_kink _⟩)

theorem upper_mass_mono [IsFiniteMeasure P] (hM : MarkedModel P Y H) :
    MonotoneOn (fun t => P.real (H t)) (Set.Icc 0 lateHorizon) := fun _ hs _ hv hsv =>
  measureReal_mono (hM.mono _ _ hs.1 hsv hv.2)

theorem upper_lipschitz_dual (hD : DualCertificate V g Λ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 lateHorizon) : LipschitzWith Λ.toNNReal (V t) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hD.slope_pos.le]
    exact hD.lipschitz t ht x y

instance upper_finite_uIoc (s v : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc s v)) :=
  ⟨by rw [Measure.restrict_apply_univ, Set.uIoc]; exact measure_Ioc_lt_top⟩

theorem upper_integrable_g [IsFiniteMeasure P] (hD : DualCertificate V g Λ) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (s v : ℝ) :
    Integrable (Function.uncurry fun (z : ℝ) (ω : Ω) => g z (X ω))
      ((volume.restrict (Set.uIoc s v)).prod P) := by
  refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun p => ?_)
  · have h : AEMeasurable (fun p : ℝ × Ω => (p.1, X p.2))
        ((volume.restrict (Set.uIoc s v)).prod P) :=
      measurable_fst.aemeasurable.prodMk hX.comp_snd
    exact (hD.g_measurable.comp_aemeasurable h).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Function.uncurry, abs_of_nonneg (hD.g_nonneg _ _)]
    exact hD.g_le_one _ _

/-- One step of the dual bound, before the laws are used. -/
theorem upper_value_step [IsFiniteMeasure P] (hM : MarkedModel P Y H)
    (hD : DualCertificate V g Λ) {s v : ℝ} (hs : 0 ≤ s) (hv : s ≤ v) (hS : v ≤ lateHorizon) :
    (∫ ω in H s, V s (Y s ω) ∂P) + (∫ z in s..v, (P.real (H s) - ∫ ω in H s, g z (Y v ω) ∂P)) +
      1 / switchD * upperGain P Y H s v ≤ ∫ ω in H v, V v (Y v ω) ∂P := by
  have hs' : s ∈ Set.Icc 0 lateHorizon := ⟨hs, hv.trans hS⟩
  have hv' : v ∈ Set.Icc 0 lateHorizon := ⟨hs.trans hv, hS⟩
  have hYs := hM.integrable s hs'
  have hYv := hM.integrable v hv'
  have iss := (upper_integrable_lipschitz hYs (upper_lipschitz_dual hD hs')).integrableOn (s := H s)
  have isv := (upper_integrable_lipschitz hYv (upper_lipschitz_dual hD hs')).integrableOn (s := H s)
  have ivv := upper_integrable_lipschitz hYv (upper_lipschitz_dual hD hv')
  have a1 : ∫ ω in H s, V v (Y v ω) ∂P ≤ ∫ ω in H v, V v (Y v ω) ∂P :=
    setIntegral_mono_set ivv.integrableOn (Eventually.of_forall fun ω => hD.nonneg _ _)
      (Filter.Eventually.of_forall (hM.mono s v hs hv hS))
  have ig := upper_integrable_g (P := P.restrict (H s)) hD
    hYv.aestronglyMeasurable.aemeasurable.restrict s v
  have ig1 : Integrable (Function.uncurry fun (z : ℝ) (ω : Ω) => 1 - g z (Y v ω))
      ((volume.restrict (Set.uIoc s v)).prod (P.restrict (H s))) :=
    (integrable_const (1 : ℝ)).sub ig
  have a2 : (∫ z in s..v, (P.real (H s) - ∫ ω in H s, g z (Y v ω) ∂P)) ≤
      (∫ ω in H s, V v (Y v ω) ∂P) - ∫ ω in H s, V s (Y v ω) ∂P := by
    have e : (∫ z in s..v, (P.real (H s) - ∫ ω in H s, g z (Y v ω) ∂P)) =
        ∫ z in s..v, ∫ ω in H s, (1 - g z (Y v ω)) ∂P := by
      refine intervalIntegral.integral_congr fun z _ => ?_
      rw [integral_sub (integrable_const _) ?_]
      · simp
      · refine Integrable.of_bound (C := 1) ((hD.g_mono z).measurable.comp_aemeasurable
          hYv.aestronglyMeasurable.aemeasurable.restrict).aestronglyMeasurable
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hD.g_nonneg _ _)]
        exact hD.g_le_one _ _
    rw [e, intervalIntegral_integral_swap ig1, ← integral_sub ivv.integrableOn isv]
    refine integral_mono ?_ (ivv.integrableOn.sub isv) fun ω =>
      hD.increment s v hs hv hS (Y v ω)
    simp_rw [intervalIntegral.integral_of_le hv]
    rw [Set.uIoc_of_le hv] at ig1
    exact ig1.integral_prod_right
  have a3 := hM.jensen s v hs hv hS _ (hD.kink_convex s hs')
    ⟨_, (upper_lipschitz_dual hD hs').sub ((lipschitzWith_smul (1 / switchD)).comp
      (upper_lipschitz_kink (upperEdge s)))⟩
  have iks := ((upper_integrable_kink hYs (upperEdge s)).const_mul (1 / switchD)).integrableOn
    (s := H s)
  have ikv := ((upper_integrable_kink hYv (upperEdge s)).const_mul (1 / switchD)).integrableOn
    (s := H s)
  rw [integral_sub iss iks, integral_sub isv ikv, integral_const_mul, integral_const_mul] at a3
  rw [upperGain_eq hM hs hv hS]
  linarith

/-- On `H_s` the function `g(z, ·)` misses the unmarked upper tail at time `v`. -/
theorem upper_g_bound [IsProbabilityMeasure P] (hM : MarkedModel P Y H)
    (hD : DualCertificate V g Λ) (hL : LawsClose C₀ ε P Y) (hC : 0 ≤ C₀) (hε : 0 ≤ ε)
    {s v z q : ℝ} (hs : 0 ≤ s) (hz : s < z) (hv : z ≤ v) (hS : v ≤ lateHorizon) (hq : 0 ≤ q)
    (hqz : ∀ y : ℝ, 0 ≤ y → (gaussianReal 0 v.toNNReal).real (Set.Ioi y) ≤
      (gaussianReal 0 z.toNNReal).real (Set.Ioi y) + q) :
    ∫ ω in H s, g z (Y v ω) ∂P ≤
      (∫ y, g z y ∂gaussianReal 0 z.toNNReal) + C₀ * ε + q - upperMiss P Y H v := by
  have hv0 : 0 < v := (hs.trans_lt hz).trans_le hv
  have hv' : v ∈ Set.Icc 0 lateHorizon := ⟨hv0.le, hS⟩
  have hY := (hM.integrable v hv').aestronglyMeasurable.aemeasurable
  have hHv := hM.measurableSet v hv'
  have ig : Integrable (fun ω => g z (Y v ω)) P := by
    refine Integrable.of_bound (C := 1) ((hD.g_mono z).measurable.comp_aemeasurable
      hY).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hD.g_nonneg _ _)]
    exact hD.g_le_one _ _
  have b1 : ∫ ω in H s, g z (Y v ω) ∂P ≤ ∫ ω in H v, g z (Y v ω) ∂P :=
    setIntegral_mono_set ig.integrableOn (Eventually.of_forall fun ω => hD.g_nonneg _ _)
      (Filter.Eventually.of_forall (hM.mono s v hs (hz.le.trans hv) hS))
  have b2 := integral_add_compl hHv ig
  have hE : NullMeasurableSet ((H v)ᶜ ∩ {ω | upperEdge v < Y v ω}) P :=
    hHv.compl.nullMeasurableSet.inter (nullMeasurableSet_lt aemeasurable_const hY)
  have b3 : upperMiss P Y H v ≤ ∫ ω in (H v)ᶜ, g z (Y v ω) ∂P := by
    calc upperMiss P Y H v = ∫ ω in (H v)ᶜ ∩ {ω | upperEdge v < Y v ω}, g z (Y v ω) ∂P := by
          rw [setIntegral_congr_ae₀ (g := fun _ => (1 : ℝ)) hE (Eventually.of_forall
            fun ω hω => hD.g_above z ⟨(hs.trans_lt hz).le, hv.trans hS⟩ _ ?_)]
          · simp [upperMiss]
          · exact (upperEdge_monotoneOn ⟨(hs.trans_lt hz).le, hv.trans hS⟩ hv' hv).trans_lt hω.2
      _ ≤ _ := setIntegral_mono_set ig.integrableOn (Eventually.of_forall fun ω => hD.g_nonneg _ _)
          (Filter.Eventually.of_forall Set.inter_subset_left)
  have b4 := upper_layer (μ := P.map (Y v)) (ν := gaussianReal 0 z.toNNReal) (hD.g_mono z)
    (hD.g_nonneg z) (hD.g_le_one z) (hD.g_nonpos z) (e := C₀ * ε + q) (by positivity)
    fun y hy => by
      have h1 := (abs_le.1 (hL.tail v ⟨hv0, hS⟩ y hy)).2
      have h2 := hqz y hy
      rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Ioi]
      have : (Y v) ⁻¹' Set.Ioi y = {ω | y < Y v ω} := rfl
      rw [this]
      linarith
  rw [integral_map hY (hD.g_mono z).measurable.aestronglyMeasurable] at b4
  linarith

/-- The Gaussian expectations of `g(z, ·)` are interval integrable. -/
theorem upper_intervalIntegrable_gauss (hD : DualCertificate V g Λ) (s v : ℝ) :
    IntervalIntegrable (fun z => ∫ y, g z y ∂gaussianReal 0 z.toNNReal) volume s v := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    (upper_measurable_gauss hD.g_measurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [norm_one, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => hD.g_nonneg z y)]
  calc _ ≤ ∫ _, (1 : ℝ) ∂gaussianReal 0 z.toNNReal :=
        integral_mono (upper_integrable_mono (hD.g_mono z) (hD.g_nonneg z) (hD.g_le_one z))
          (integrable_const _) fun y => hD.g_le_one z y
    _ = 1 := by simp

/-- One step of the dual bound. -/
theorem upper_value_step' [IsProbabilityMeasure P] (hM : MarkedModel P Y H)
    (hD : DualCertificate V g Λ) (hL : LawsClose C₀ ε P Y) (hC : 0 ≤ C₀) (hε : 0 ≤ ε)
    {s v q : ℝ} (hs : 0 ≤ s) (hv : s ≤ v) (hS : v ≤ lateHorizon) (hq : 0 ≤ q)
    (hqz : ∀ z ∈ Set.Ioo s v, ∀ y : ℝ, 0 ≤ y → (gaussianReal 0 v.toNNReal).real (Set.Ioi y) ≤
      (gaussianReal 0 z.toNNReal).real (Set.Ioi y) + q) :
    (∫ ω in H s, V s (Y s ω) ∂P) +
        (v - s) * (P.real (H s) + upperMiss P Y H v - C₀ * ε - q) -
        (∫ z in s..v, ∫ y, g z y ∂gaussianReal 0 z.toNNReal) +
      1 / switchD * upperGain P Y H s v ≤ ∫ ω in H v, V v (Y v ω) ∂P := by
  have h := upper_value_step hM hD hs hv hS
  have hv' : v ∈ Set.Icc 0 lateHorizon := ⟨hs.trans hv, hS⟩
  have hY := (hM.integrable v hv').aestronglyMeasurable.aemeasurable
  have hG := upper_intervalIntegrable_gauss hD s v
  have i1 : IntervalIntegrable (fun z => ∫ ω in H s, g z (Y v ω) ∂P) volume s v := by
    rw [intervalIntegrable_iff]
    exact (upper_integrable_g (P := P.restrict (H s)) hD hY.restrict s v).integral_prod_left
  have k := intervalIntegral.integral_mono_on_of_le_Ioo hv
    ((intervalIntegrable_const (c := P.real (H s) + upperMiss P Y H v - C₀ * ε - q)).sub hG)
    ((intervalIntegrable_const (c := P.real (H s))).sub i1) (fun z hz => by
      have := upper_g_bound hM hD hL hC hε hs hz.1 hz.2.le hS hq (hqz z hz)
      linarith)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hG,
    intervalIntegral.integral_const, smul_eq_mul] at k
  linarith

/-- On the step from `i δ` to `(i + 1) δ` the tails move by at most `2 / (i + 1)`. -/
theorem upper_grid_tail {δ : ℝ} (hδ : 0 < δ) (i : ℕ) {z : ℝ}
    (hz : z ∈ Set.Ioo (i * δ) ((i + 1) * δ)) (y : ℝ) (hy : 0 ≤ y) :
    (gaussianReal 0 ((i + 1) * δ).toNNReal).real (Set.Ioi y) ≤
      (gaussianReal 0 z.toNNReal).real (Set.Ioi y) + 2 * (1 / ((i : ℝ) + 1)) := by
  have hz0 : 0 < z := lt_of_le_of_lt (by positivity) hz.1
  rcases Nat.eq_zero_or_pos i with hi | hi
  · have h1 : (gaussianReal 0 ((i + 1) * δ).toNNReal).real (Set.Ioi y) ≤ 1 := measureReal_le_one
    have h2 : 0 ≤ (gaussianReal 0 z.toNNReal).real (Set.Ioi y) := measureReal_nonneg
    have h3 : (2 : ℝ) * (1 / ((i : ℝ) + 1)) = 2 := by
      rw [hi]
      norm_num
    linarith
  · have h := upper_tail_time hz0 hz.2.le hy
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have h2 : ((i + 1) * δ - z) / z ≤ 2 * (1 / ((i : ℝ) + 1)) := by
      rw [mul_one_div, div_le_div_iff₀ hz0 (by linarith)]
      have h3 : (i + 1) * δ - z ≤ δ := by linarith [hz.1]
      have h4 : ((i + 1) * δ - z) * (i + 1) ≤ δ * (i + 1) :=
        mul_le_mul_of_nonneg_right h3 (by linarith)
      have h5 : δ * (i + 1) ≤ 2 * (i * δ) := by nlinarith
      linarith [hz.1]
    linarith

/-- The dual bound summed over the first `k` steps of the grid. -/
theorem upper_value_sum [IsProbabilityMeasure P] (hM : MarkedModel P Y H)
    (hD : DualCertificate V g Λ) (hL : LawsClose C₀ ε P Y) (hC : 0 ≤ C₀) (hε : 0 ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (hk : k * δ ≤ lateHorizon) :
    δ * (∑ i ∈ Finset.range k, P.real (H (i * δ))) +
        δ * (∑ i ∈ Finset.range k, upperMiss P Y H ((i + 1) * δ)) - k * δ * (C₀ * ε) -
        2 * δ * (∑ i ∈ Finset.range k, 1 / ((i : ℝ) + 1)) -
        (∫ z in (0 : ℝ)..(k * δ), ∫ y, g z y ∂gaussianReal 0 z.toNNReal) +
      1 / switchD * (∑ i ∈ Finset.range k, upperGain P Y H (i * δ) ((i + 1) * δ)) ≤
      ∫ ω in H (k * δ), V (k * δ) (Y (k * δ) ω) ∂P := by
  induction k with
  | zero =>
    simpa using integral_nonneg fun ω => hD.nonneg 0 (Y 0 ω)
  | succ k ih =>
    push_cast at hk ⊢
    have hk' : k * δ ≤ (k + 1) * δ := by linarith
    have h := ih (hk'.trans hk)
    have h' := upper_value_step' hM hD hL hC hε (by positivity) hk' hk
      (by positivity : 0 ≤ 2 * (1 / ((k : ℝ) + 1))) fun z hz => upper_grid_tail hδ k hz
    have hI := intervalIntegral.integral_add_adjacent_intervals
      (upper_intervalIntegrable_gauss hD 0 (k * δ))
      (upper_intervalIntegrable_gauss hD (k * δ) ((k + 1) * δ))
    simp only [Finset.sum_range_succ]
    have e : (k + 1) * δ - k * δ = δ := by ring
    rw [e] at h'
    rw [← hI]
    linarith

/-- The integral of the marked mass over the first `k` steps, against its left sums. -/
theorem upper_mass_sum [IsProbabilityMeasure P] (hM : MarkedModel P Y H) {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) (hk : k * δ ≤ lateHorizon) :
    ∫ t in (0 : ℝ)..(k * δ), P.real (H t) ≤
      δ * (∑ i ∈ Finset.range k, P.real (H (i * δ))) + δ * P.real (H (k * δ)) := by
  have hii : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ lateHorizon →
      IntervalIntegrable (fun t => P.real (H t)) volume a b := fun a b ha hab hb =>
    MonotoneOn.intervalIntegrable ((upper_mass_mono hM).mono (by
      rw [Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc ha hb))
  induction k with
  | zero => simpa using mul_nonneg hδ.le measureReal_nonneg
  | succ k ih =>
    push_cast at hk ⊢
    have hk0 : 0 ≤ k * δ := by positivity
    have hk' : k * δ ≤ (k + 1) * δ := by linarith
    have h := ih (hk'.trans hk)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 (k * δ) le_rfl hk0
      (hk'.trans hk)) (hii _ _ hk0 hk' hk), Finset.sum_range_succ]
    have h2 : ∫ t in (k * δ)..((k + 1) * δ), P.real (H t) ≤ δ * P.real (H ((k + 1) * δ)) := by
      calc _ ≤ ∫ _ in (k * δ)..((k + 1) * δ), P.real (H ((k + 1) * δ)) :=
            intervalIntegral.integral_mono_on hk' (hii _ _ hk0 hk' hk) intervalIntegrable_const
              fun t ht => upper_mass_mono hM ⟨hk0.trans ht.1, ht.2.trans hk⟩
                ⟨hk0.trans hk', hk⟩ ht.2
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith

/-- **The dual bound on the grid of `N` steps.** -/
theorem upper_grid_bound [IsProbabilityMeasure P] (hM : MarkedModel P Y H)
    (hD : DualCertificate V g Λ) (hL : LawsClose C₀ ε P Y) (hC : 0 ≤ C₀) (hε : 0 ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) (hN : N * δ = lateHorizon) :
    (∫ t in (0 : ℝ)..lateHorizon, P.real (H t)) +
        δ * (∑ i ∈ Finset.range N, upperMiss P Y H ((i + 1) * δ)) +
        1 / switchD * (∑ i ∈ Finset.range N, upperGain P Y H (i * δ) ((i + 1) * δ)) ≤
      (∫ ω in H lateHorizon, V lateHorizon (Y lateHorizon ω) ∂P) +
        (∫ z in (0 : ℝ)..lateHorizon, ∫ y, g z y ∂gaussianReal 0 z.toNNReal) +
        lateHorizon * (C₀ * ε) + δ + 2 * δ * ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1) := by
  have h1 := upper_value_sum hM hD hL hC hε hδ N hN.le
  have h2 := upper_mass_sum hM hδ N hN.le
  rw [hN] at h1 h2
  have h3 : δ * P.real (H lateHorizon) ≤ δ := mul_le_of_le_one_right hδ.le measureReal_le_one
  linarith

end AmericanPutPremiumCalibratedNearExpiry
