/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.UpperAux2

/-!
# The terminal value and the defect inequality

Take a marked model that satisfies `LawsClose`, and `κ ≥ 2 Λ (1 + R(S))`. The marked terminal value
minus the penalty is at most the Gaussian integral of `V(S, ·)` over `(0, ∞)`, up to order
`ε + 1 / κ`. With the grid bound and the value of the certificate this bounds `δ` times the sum of
the missed tails at the right endpoints plus `1 / d` times the sum of the kink gains by the defect
of the model, up to the same order and a grid error.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {H : ℝ → Set Ω}
  {V g : ℝ → ℝ → ℝ} {Λ C₀ ε κ : ℝ}

theorem upper_horizon_pos : 0 < lateHorizon := one_pos.trans lateHorizon_gt

theorem upper_edge_pos {t : ℝ} (ht : t ∈ Set.Icc 0 lateHorizon) : 0 < upperEdge t :=
  (Real.sqrt_nonneg t).trans_lt (sqrt_lt_upperEdge ht)

/-- `min ((y / r)⁺) 1`. -/
noncomputable def upperRamp (r y : ℝ) : ℝ := min (max (y / r) 0) 1

theorem upperRamp_mono {r : ℝ} (hr : 0 < r) : Monotone (upperRamp r) := fun x y h => by
  unfold upperRamp
  have : x / r ≤ y / r := div_le_div_of_nonneg_right h hr.le
  exact min_le_min_right _ (max_le_max_right _ this)

theorem upperRamp_nonneg (r y : ℝ) : 0 ≤ upperRamp r y :=
  le_min (le_max_right _ _) zero_le_one

theorem upperRamp_le_one (r y : ℝ) : upperRamp r y ≤ 1 := min_le_right _ _

theorem upperRamp_nonpos {r : ℝ} (hr : 0 < r) (y : ℝ) (hy : y ≤ 0) : upperRamp r y = 0 := by
  unfold upperRamp
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hy hr.le), min_eq_left zero_le_one]

theorem upperRamp_pos {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 < y) :
    r * (1 - upperRamp r y) = max (r - y) 0 := by
  unfold upperRamp
  rw [max_eq_left (div_pos hy hr).le]
  rcases le_total y r with h | h
  · rw [min_eq_left ((div_le_one hr).2 h), max_eq_left (by linarith)]
    field_simp
  · rw [min_eq_right ((one_le_div hr).2 h), max_eq_right (by linarith)]
    ring

/-- The payoff `Λ (r - y)⁺ - κ y⁻` against its part on `y > 0` and a strip below `0`. -/
theorem upper_terminal_pointwise {r : ℝ} (hr : 0 < r) (hΛ : 0 < Λ) (hκ : 2 * Λ ≤ κ) (y : ℝ) :
    Λ * max (r - y) 0 - κ * max (-y) 0 ≤
      Λ * r * ((Set.Ioi (0 : ℝ)).indicator 1 y - upperRamp r y) +
        Λ * r * (Set.Icc (-(2 * Λ * r / κ)) 0).indicator 1 y := by
  have hκ0 : 0 < κ := by linarith
  rcases lt_or_ge 0 y with hy | hy
  · rw [Set.indicator_of_mem (show y ∈ Set.Ioi 0 from hy), Set.indicator_of_notMem
      (fun h => absurd h.2 (not_le.2 hy)), max_eq_right (by linarith : -y ≤ 0),
      ← upperRamp_pos hr hy]
    simp only [Pi.one_apply]
    linarith
  · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi 0 from not_lt.2 hy), upperRamp_nonpos hr y hy,
      max_eq_left (by linarith : 0 ≤ -y), max_eq_left (by linarith : 0 ≤ r - y)]
    by_cases h : -(2 * Λ * r / κ) ≤ y
    · rw [Set.indicator_of_mem (show y ∈ Set.Icc _ _ from ⟨h, hy⟩)]
      simp only [Pi.one_apply]
      nlinarith
    · rw [Set.indicator_of_notMem fun h' => h h'.1]
      have h1 : κ * (2 * Λ * r / κ) = 2 * Λ * r := by field_simp
      have h2 : κ * (2 * Λ * r / κ) ≤ κ * (-y) :=
        mul_le_mul_of_nonneg_left (by linarith [not_le.1 h]) hκ0.le
      nlinarith

/-- The terminal estimate. -/
theorem upper_terminal [IsProbabilityMeasure P] (hM : MarkedModel P Y H)
    (hD : DualCertificate V g Λ) (hL : LawsClose C₀ ε P Y) (hC : 0 ≤ C₀) (hε : 0 ≤ ε)
    (hκ : 2 * Λ * (1 + upperEdge lateHorizon) ≤ κ) :
    (∫ ω in H lateHorizon, V lateHorizon (Y lateHorizon ω) ∂P) -
        κ * ∫ ω in H lateHorizon, max (-Y lateHorizon ω) 0 ∂P ≤
      (∫ y in Set.Ioi 0, V lateHorizon y ∂gaussianReal 0 lateHorizon.toNNReal) +
        2 * C₀ * (Λ * upperEdge lateHorizon) * (1 + Λ * upperEdge lateHorizon) *
          (ε + 1 / κ) := by
  have hSm : lateHorizon ∈ Set.Icc 0 lateHorizon := ⟨upper_horizon_pos.le, le_rfl⟩
  have hr : 0 < upperEdge lateHorizon := upper_edge_pos hSm
  have hΛ := hD.slope_pos
  have hYi := hM.integrable _ hSm
  have hY := hYi.aestronglyMeasurable.aemeasurable
  have hV : ∀ y, V lateHorizon y = Λ * max (upperEdge lateHorizon - y) 0 := hD.terminal
  have hLip := upper_lipschitz_dual hD hSm
  have iV := upper_integrable_lipschitz hYi hLip
  have iN : Integrable (fun ω => max (-Y lateHorizon ω) 0) P := by
    simpa using upper_integrable_kink hYi.neg 0
  have t0 := hL.tail lateHorizon ⟨upper_horizon_pos, le_rfl⟩
  set γ := gaussianReal 0 lateHorizon.toNNReal with hγ
  set X := Y lateHorizon with hX
  set r := upperEdge lateHorizon with hrdef
  have hκ2 : 2 * Λ ≤ κ := by nlinarith
  have hκr : 2 * Λ * r ≤ κ := by nlinarith
  have hκ0 : 0 < κ := by linarith
  set θ := 2 * Λ * r / κ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hκ0).2 hκr
  have iR : Integrable (fun ω => upperRamp r (X ω)) P :=
    Integrable.of_bound ((upperRamp_mono hr).measurable.comp_aemeasurable
      hY).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (upperRamp_nonneg _ _)]
        exact upperRamp_le_one _ _)
  have m1 : NullMeasurableSet {ω | 0 < X ω} P := nullMeasurableSet_lt aemeasurable_const hY
  have m2 : NullMeasurableSet {ω | -θ ≤ X ω ∧ X ω ≤ 0} P :=
    (nullMeasurableSet_le aemeasurable_const hY).inter (nullMeasurableSet_le hY aemeasurable_const)
  have e1 : ∀ ω, (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (X ω) =
      {ω | 0 < X ω}.indicator (1 : Ω → ℝ) ω := fun ω => rfl
  have e2 : ∀ ω, (Set.Icc (-θ) 0).indicator (1 : ℝ → ℝ) (X ω) =
      {ω | -θ ≤ X ω ∧ X ω ≤ 0}.indicator (1 : Ω → ℝ) ω := fun ω => rfl
  have i1 : Integrable ({ω | 0 < X ω}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator₀ m1
  have i2 : Integrable ({ω | -θ ≤ X ω ∧ X ω ≤ 0}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator₀ m2
  have iF : Integrable (fun ω => Λ * r * ({ω | 0 < X ω}.indicator (1 : Ω → ℝ) ω -
      upperRamp r (X ω)) + Λ * r * {ω | -θ ≤ X ω ∧ X ω ≤ 0}.indicator (1 : Ω → ℝ) ω) P :=
    ((i1.sub iR).const_mul _).add (i2.const_mul _)
  have hpt : ∀ ω, V lateHorizon (X ω) - κ * max (-X ω) 0 ≤
      Λ * r * ({ω | 0 < X ω}.indicator (1 : Ω → ℝ) ω - upperRamp r (X ω)) +
        Λ * r * {ω | -θ ≤ X ω ∧ X ω ≤ 0}.indicator (1 : Ω → ℝ) ω := fun ω => by
    rw [hV, ← e1, ← e2]
    exact upper_terminal_pointwise hr hΛ hκ2 (X ω)
  have hF0 : ∀ ω, 0 ≤ Λ * r * ({ω | 0 < X ω}.indicator (1 : Ω → ℝ) ω - upperRamp r (X ω)) +
        Λ * r * {ω | -θ ≤ X ω ∧ X ω ≤ 0}.indicator (1 : Ω → ℝ) ω := fun ω => by
    have h1 : 0 ≤ {ω | -θ ≤ X ω ∧ X ω ≤ 0}.indicator (1 : Ω → ℝ) ω :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h2 : 0 ≤ {ω | 0 < X ω}.indicator (1 : Ω → ℝ) ω - upperRamp r (X ω) := by
      rw [← e1]
      rcases lt_or_ge 0 (X ω) with h | h
      · rw [Set.indicator_of_mem (show X ω ∈ Set.Ioi 0 from h)]
        exact sub_nonneg.2 (upperRamp_le_one _ _)
      · rw [Set.indicator_of_notMem (show X ω ∉ Set.Ioi 0 from not_lt.2 h),
          upperRamp_nonpos hr _ h, sub_zero]
    positivity
  have iD : Integrable (fun ω => {ω | 0 < X ω}.indicator (1 : Ω → ℝ) ω - upperRamp r (X ω)) P :=
    i1.sub iR
  have ind : ∀ A : Set Ω, NullMeasurableSet A P →
      ∫ ω, A.indicator (1 : Ω → ℝ) ω ∂P = P.real A := fun A hA => by
    rw [integral_indicator₀ hA]
    simp
  have c1 : (∫ ω in H lateHorizon, V lateHorizon (X ω) ∂P) -
      κ * ∫ ω in H lateHorizon, max (-X ω) 0 ∂P ≤
      Λ * r * (P.real {ω | 0 < X ω} - ∫ ω, upperRamp r (X ω) ∂P) +
        Λ * r * P.real {ω | -θ ≤ X ω ∧ X ω ≤ 0} := by
    rw [← integral_const_mul, ← integral_sub iV.integrableOn (iN.const_mul κ).integrableOn]
    calc _ ≤ ∫ ω in H lateHorizon, (Λ * r * ({ω | 0 < X ω}.indicator (1 : Ω → ℝ) ω -
          upperRamp r (X ω)) + Λ * r * {ω | -θ ≤ X ω ∧ X ω ≤ 0}.indicator (1 : Ω → ℝ) ω) ∂P :=
          integral_mono (iV.integrableOn.sub (iN.const_mul κ).integrableOn) iF.integrableOn hpt
      _ ≤ ∫ ω, (Λ * r * ({ω | 0 < X ω}.indicator (1 : Ω → ℝ) ω -
          upperRamp r (X ω)) + Λ * r * {ω | -θ ≤ X ω ∧ X ω ≤ 0}.indicator (1 : Ω → ℝ) ω) ∂P :=
          setIntegral_le_integral iF (Eventually.of_forall hF0)
      _ = _ := by
          rw [integral_add (iD.const_mul _) (i2.const_mul _), integral_const_mul,
            integral_const_mul, integral_sub i1 iR, ind _ m1,
            ind _ m2]
  have c2 : ∫ y in Set.Ioi 0, V lateHorizon y ∂γ =
      Λ * r * (γ.real (Set.Ioi 0) - ∫ y, upperRamp r y ∂γ) := by
    have iG := upper_integrable_mono (μ := γ) (upperRamp_mono hr) (upperRamp_nonneg r)
      (upperRamp_le_one r)
    have h1 : ∫ y in Set.Ioi 0, V lateHorizon y ∂γ =
        ∫ y in Set.Ioi 0, Λ * r * (1 - upperRamp r y) ∂γ :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy => by
        rw [hV, mul_assoc, upperRamp_pos hr hy]
    have h2 : ∫ y in Set.Ioi 0, upperRamp r y ∂γ = ∫ y, upperRamp r y ∂γ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
        upperRamp_nonpos hr y (not_lt.1 hy)
    rw [h1, integral_const_mul, integral_sub (integrable_const _) iG.integrableOn, h2]
    simp
  have c3 := (abs_le.1 (t0 0 le_rfl)).2
  have c4 := upper_layer (μ := γ) (ν := P.map X) (upperRamp_mono hr) (upperRamp_nonneg r)
    (upperRamp_le_one r) (upperRamp_nonpos hr) (e := C₀ * ε) (by positivity) fun y hy => by
      have h1 := (abs_le.1 (t0 y hy)).1
      rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Ioi]
      have : X ⁻¹' Set.Ioi y = {ω | y < X ω} := rfl
      rw [this]
      linarith
  rw [integral_map hY (upperRamp_mono hr).measurable.aestronglyMeasurable] at c4
  have c5 : P.real {ω | -θ ≤ X ω ∧ X ω ≤ 0} ≤ C₀ * θ := hL.near_zero θ ⟨hθ0, hθ1⟩
  have hB : 0 < Λ * r := by positivity
  have c6 : θ = 2 * (Λ * r) * (1 / κ) := by rw [hθ]; ring
  have hκi : 0 < 1 / κ := by positivity
  rw [c2]
  set B := Λ * r with hBdef
  have d1 : B * (P.real {ω | 0 < X ω} - ∫ ω, upperRamp r (X ω) ∂P) ≤
      B * (γ.real (Set.Ioi 0) - (∫ y, upperRamp r y ∂γ) + 2 * (C₀ * ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) hB.le
  have d2 := mul_le_mul_of_nonneg_left c5 hB.le
  have d2' : B * (C₀ * θ) = 2 * (C₀ * B * B * (1 / κ)) := by rw [c6]; ring
  have d3 : 0 ≤ C₀ * B * (1 / κ) := by positivity
  have d4 : 0 ≤ C₀ * B * B * ε := by positivity
  nlinarith

/-- **The defect inequality.** With `J` the penalised integral of the marked mass, `δ` times the sum
of the missed tails at the right endpoints plus `1 / d` times the sum of the kink gains is at most
`∫ m_* - J` up to order `ε + 1 / κ` and a grid error. -/
theorem upper_defect [IsProbabilityMeasure P] (hM : MarkedModel P Y H)
    (hD : DualCertificate V g Λ) (hL : LawsClose C₀ ε P Y) (hC : 0 ≤ C₀) (hε : 0 ≤ ε)
    (hκ : 2 * Λ * (1 + upperEdge lateHorizon) ≤ κ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    (hN : N * δ = lateHorizon) :
    δ * (∑ i ∈ Finset.range N, upperMiss P Y H ((i + 1) * δ)) +
        1 / switchD * (∑ i ∈ Finset.range N, upperGain P Y H (i * δ) ((i + 1) * δ)) ≤
      (∫ t in (0 : ℝ)..lateHorizon, massLaw t) - ((∫ t in (0 : ℝ)..lateHorizon, P.real (H t)) -
          κ * ∫ ω in H lateHorizon, max (-Y lateHorizon ω) 0 ∂P) +
        (lateHorizon * C₀ + 2 * C₀ * (Λ * upperEdge lateHorizon) *
          (1 + Λ * upperEdge lateHorizon)) * (ε + 1 / κ) +
        (δ + 2 * δ * ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1)) := by
  have h1 := upper_grid_bound hM hD hL hC hε hδ N hN
  have h2 := upper_terminal hM hD hL hC hε hκ
  have h3 := hD.value
  have hr := upper_edge_pos ⟨upper_horizon_pos.le, le_rfl⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le (by have := hD.slope_pos; positivity) hκ
  have h4 : 0 ≤ lateHorizon * C₀ * (1 / κ) := by
    have := upper_horizon_pos
    positivity
  linarith

end AmericanPutPremiumCalibratedNearExpiry
