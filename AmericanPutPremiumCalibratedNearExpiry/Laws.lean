/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Late
public import AmericanPutPremiumCalibratedNearExpiry.LawsAux

/-!
# The normal laws and the loss laws satisfy `LawsClose`

`lawsClose_gauss` treats the centred normal laws, with `ε = 0`, and `lawsClose_loss` the laws
`lossLaw ε t` for small `ε > 0`, with one constant for all small `ε`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

theorem laws_switchC_le_upperEdge {t : ℝ} (ht : t ∈ Set.Icc 0 lateHorizon) :
    switchC ≤ upperEdge t := by
  have h := upperEdge_monotoneOn (Set.left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  rwa [upperEdge_early zero_le_one, mul_zero, add_zero] at h

theorem laws_upperEdge_le {t : ℝ} (ht : t ∈ Set.Icc 0 lateHorizon) :
    upperEdge t ≤ upperEdge lateHorizon :=
  upperEdge_monotoneOn ht (Set.right_mem_Icc.2 (ht.1.trans ht.2)) ht.2

theorem laws_intervalIntegrable_massRate {s v : ℝ} (hs : 0 ≤ s) (hv : s ≤ v)
    (hS : v ≤ lateHorizon) :
    IntervalIntegrable (fun t => lawsSlope t (upperEdge t)) volume s v := by
  have hc : 0 < switchC := by linarith [switchC_bounds.1]
  obtain ⟨C, hC, h⟩ := laws_density_bounds hc
  obtain ⟨Kr, hKr⟩ := upperEdge_lipschitz
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hv]
  have hsub : Set.Ioc s v ⊆ Set.Icc 0 lateHorizon := fun t ht => ⟨hs.trans ht.1.le, ht.2.trans hS⟩
  have hR : ContinuousOn upperEdge (Set.Ioc s v) := hKr.continuousOn.mono hsub
  have hcont : ContinuousOn (fun t => lawsSlope t (upperEdge t)) (Set.Ioc s v) := by
    have hpos : ∀ t ∈ Set.Ioc s v, 0 < t := fun t ht => hs.trans_lt ht.1
    have h1 : ContinuousOn (fun t => gaussDensity t (upperEdge t)) (Set.Ioc s v) :=
      ContinuousOn.comp (g := fun p : ℝ × ℝ => gaussDensity p.1 p.2)
        (f := fun t => (t, upperEdge t)) continuousOn_gaussDensity (continuousOn_id.prodMk hR)
        fun t ht => ⟨hpos t ht, Set.mem_univ _⟩
    have h2 : ContinuousOn (fun t => upperEdge t / (2 * t)) (Set.Ioc s v) :=
      hR.div (by fun_prop) fun t ht => (mul_pos two_pos (hpos t ht)).ne'
    exact h2.mul h1
  refine IntegrableOn.of_bound (by simp) (hcont.aestronglyMeasurable measurableSet_Ioc)
    (upperEdge lateHorizon * C) ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
  have ht0 := hs.trans_lt ht.1
  have h1 := laws_switchC_le_upperEdge (hsub ht)
  have h2 := laws_upperEdge_le (hsub ht)
  have h3 := (h t _ ht0 h1).2.1
  have h4 : 0 < gaussDensity t (upperEdge t) / t := div_pos (gaussDensity_pos ht0 _) ht0
  have h5 : lawsSlope t (upperEdge t) = upperEdge t * (gaussDensity t (upperEdge t) / t) / 2 := by
    rw [lawsSlope]; field_simp
  have h6 : 0 < upperEdge t := hc.trans_le h1
  have h7 : upperEdge t * (gaussDensity t (upperEdge t) / t) ≤ upperEdge lateHorizon * C := by
    gcongr
    exact h6.le.trans h2
  have h8 : 0 < upperEdge t * (gaussDensity t (upperEdge t) / t) := mul_pos h6 h4
  rw [h5, Real.norm_of_nonneg (by linarith)]
  linarith

/-- The increment estimate for a family of laws whose call function has the time derivative `r`,
when the strike derivative `-G` of `r` is within `C ε` of that of `p_t / 2`. The constant `C'`
depends on `C` only. -/
theorem laws_increment {C : ℝ} (hC : 0 < C) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (ε : ℝ) (ν : ℝ → Measure ℝ) (r G : ℝ → ℝ → ℝ), 0 ≤ ε →
      (∀ t ∈ Set.Icc 0 lateHorizon, IsFiniteMeasure (ν t) ∧ Integrable (fun y : ℝ => y) (ν t)) →
      (∀ s v : ℝ, 0 ≤ s → s ≤ v → ∀ k : ℝ, call (ν v) k - call (ν s) k = ∫ z in s..v, r z k) →
      (∀ s v : ℝ, 0 ≤ s → s ≤ v → ∀ k : ℝ, IntervalIntegrable (fun z => r z k) volume s v) →
      (∀ t ∈ Set.Ioc 0 lateHorizon, ∀ k ∈ Set.Icc switchC (upperEdge lateHorizon + 1),
        HasDerivAt (r t) (-G t k) k ∧ |G t k - lawsSlope t k| ≤ C * ε) →
      ∀ s v : ℝ, 0 ≤ s → s ≤ v → v ≤ lateHorizon → ∀ z ∈ Set.Ioc (0 : ℝ) 1,
        z * (massLaw v - massLaw s) - C' * z * (v - s) * (z + ε + (v - s)) ≤
          (∫ y, (max (y - upperEdge s) 0 - max (y - upperEdge s - z) 0) ∂ν v) -
            ∫ y, (max (y - upperEdge s) 0 - max (y - upperEdge s - z) 0) ∂ν s := by
  have hc : 0 < switchC := by linarith [switchC_bounds.1]
  obtain ⟨L, hL, hLip⟩ := laws_slope_lipschitz hc
  obtain ⟨Kr, hKr⟩ := upperEdge_lipschitz
  refine ⟨C + L + L * Kr, by positivity, ?_⟩
  intro ε ν r G hε hν hcall hint hG s v hs hv hS z hz
  have hsI : s ∈ Set.Icc 0 lateHorizon := ⟨hs, hv.trans hS⟩
  have hvI : v ∈ Set.Icc 0 lateHorizon := ⟨hs.trans hv, hS⟩
  have hsplit : ∀ t ∈ Set.Icc 0 lateHorizon,
      ∫ y, (max (y - upperEdge s) 0 - max (y - upperEdge s - z) 0) ∂ν t =
        call (ν t) (upperEdge s) - call (ν t) (upperEdge s + z) := fun t ht => by
    obtain ⟨_, hi⟩ := hν t ht
    have h1 : ∀ k : ℝ, Integrable (fun y : ℝ => max (y - k) 0) (ν t) := fun k =>
      (hi.sub (integrable_const k)).pos_part
    simp_rw [sub_sub]
    exact integral_sub (h1 _) (h1 _)
  rw [hsplit v hvI, hsplit s hsI]
  have e1 := hcall s v hs hv (upperEdge s)
  have e2 := hcall s v hs hv (upperEdge s + z)
  have e3 : call (ν v) (upperEdge s) - call (ν v) (upperEdge s + z) -
      (call (ν s) (upperEdge s) - call (ν s) (upperEdge s + z)) =
        ∫ t in s..v, (r t (upperEdge s) - r t (upperEdge s + z)) := by
    rw [intervalIntegral.integral_sub (hint s v hs hv _) (hint s v hs hv _), ← e1, ← e2]
    ring
  set E : ℝ := (C + L + L * Kr) * z * (z + ε + (v - s)) with hE
  have hM := laws_intervalIntegrable_massRate hs hv hS
  have e4 : z * (massLaw v - massLaw s) - (C + L + L * Kr) * z * (v - s) * (z + ε + (v - s)) =
      ∫ t in s..v, (z * lawsSlope t (upperEdge t) - E) := by
    rw [intervalIntegral.integral_sub (hM.const_mul z) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, massLaw_sub hs hv hS,
      smul_eq_mul, hE]
    simp only [lawsSlope]
    ring
  rw [e3, e4]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hv
    ((hM.const_mul z).sub intervalIntegrable_const)
    ((hint s v hs hv _).sub (hint s v hs hv _)) fun t ht => ?_
  have ht0 : 0 < t := hs.trans_lt ht.1
  have htI : t ∈ Set.Icc 0 lateHorizon := ⟨ht0.le, ht.2.le.trans hS⟩
  have c1 := laws_switchC_le_upperEdge hsI
  have c2 := laws_upperEdge_le hsI
  have hGt := hG t ⟨ht0, htI.2⟩
  have hmem : ∀ k ∈ Set.Icc (upperEdge s) (upperEdge s + z),
      k ∈ Set.Icc switchC (upperEdge lateHorizon + 1) := fun k hk =>
    ⟨c1.trans hk.1, hk.2.trans (add_le_add c2 hz.2)⟩
  obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope (r t) (fun k => -G t k)
    (show upperEdge s < upperEdge s + z by linarith [hz.1])
    (fun k hk => (hGt k (hmem k hk)).1.continuousAt.continuousWithinAt)
    (fun k hk => (hGt k (hmem k ⟨hk.1.le, hk.2.le⟩)).1)
  have hxI : x ∈ Set.Icc (upperEdge s) (upperEdge s + z) := ⟨hx.1.le, hx.2.le⟩
  have hdiff : r t (upperEdge s) - r t (upperEdge s + z) = z * G t x := by
    rw [add_sub_cancel_left, eq_div_iff hz.1.ne'] at hslope
    linarith
  have d1 := (abs_le.1 (hGt x (hmem x hxI)).2).1
  have d2 := (abs_le.1 (hLip t x (upperEdge t) ht0 (hmem x hxI).1
    (laws_switchC_le_upperEdge htI))).1
  have d3 : |x - upperEdge t| ≤ z + Kr * (v - s) := by
    have h1 := hKr.dist_le_mul t htI s hsI
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)] at h1
    have h2 := abs_le.1 h1
    have h3 : (Kr : ℝ) * (t - s) ≤ Kr * (v - s) := by
      have := ht.2.le
      gcongr
    have h4 := hz.1
    have h5 : (0 : ℝ) ≤ Kr * (t - s) := mul_nonneg Kr.2 (sub_pos.2 ht.1).le
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, h2.1, h2.2]
  have d4 : L * |x - upperEdge t| ≤ L * (z + Kr * (v - s)) := by gcongr
  have d5 : lawsSlope t (upperEdge t) - (C + L + L * Kr) * (z + ε + (v - s)) ≤ G t x := by
    have hz0 := hz.1
    have hvs := sub_nonneg.2 hv
    have hK0 : (0 : ℝ) ≤ Kr := Kr.2
    have p1 : 0 ≤ C * (z + (v - s)) := by positivity
    have p2 : 0 ≤ L * (ε + (v - s)) := by positivity
    have p3 : 0 ≤ L * Kr * (z + ε) := by positivity
    linarith
  rw [hdiff, hE]
  calc z * lawsSlope t (upperEdge t) - (C + L + L * Kr) * z * (z + ε + (v - s))
      = z * (lawsSlope t (upperEdge t) - (C + L + L * Kr) * (z + ε + (v - s))) := by ring
    _ ≤ z * G t x := mul_le_mul_of_nonneg_left d5 hz.1.le

/-- `LawsClose` for a process, from the same estimates for its one-time laws. -/
theorem laws_transfer.{u} {C₀ ε : ℝ} {ν : ℝ → Measure ℝ}
    (tail : ∀ t ∈ Set.Ioc 0 lateHorizon, ∀ y : ℝ, 0 ≤ y →
      |(ν t).real (Set.Ioi y) - (gaussianReal 0 t.toNNReal).real (Set.Ioi y)| ≤ C₀ * ε)
    (near_zero : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (ν lateHorizon).real (Set.Icc (-θ) 0) ≤ C₀ * θ)
    (increment : ∀ s v : ℝ, 0 ≤ s → s ≤ v → v ≤ lateHorizon → ∀ z ∈ Set.Ioc (0 : ℝ) 1,
      z * (massLaw v - massLaw s) - C₀ * z * (v - s) * (z + ε + (v - s)) ≤
        (∫ y, (max (y - upperEdge s) 0 - max (y - upperEdge s - z) 0) ∂ν v) -
          ∫ y, (max (y - upperEdge s) 0 - max (y - upperEdge s - z) 0) ∂ν s)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ}
    (hY : ∀ t ∈ Set.Icc 0 lateHorizon, HasLaw (Y t) (ν t) P) : LawsClose C₀ ε P Y where
  tail t ht y hy := by
    have h := (hY t ⟨ht.1.le, ht.2⟩).measureReal_eq (p := fun x => y < x) measurableSet_Ioi
    exact h ▸ tail t ht y hy
  near_zero θ hθ := by
    have h := (hY lateHorizon ⟨by linarith [lateHorizon_gt], le_rfl⟩).measureReal_eq
      (p := fun x => -θ ≤ x ∧ x ≤ 0) measurableSet_Icc
    exact h ▸ near_zero θ hθ
  increment s v hs hv hS z hz := by
    have h : ∀ t ∈ Set.Icc 0 lateHorizon,
        ∫ ω, (max (Y t ω - upperEdge s) 0 - max (Y t ω - upperEdge s - z) 0) ∂P =
          ∫ y, (max (y - upperEdge s) 0 - max (y - upperEdge s - z) 0) ∂ν t := fun t ht =>
      (hY t ht).integral_comp
        (f := fun y => max (y - upperEdge s) 0 - max (y - upperEdge s - z) 0) (by fun_prop)
    rw [h v ⟨hs.trans hv, hS⟩, h s ⟨hs, hv.trans hS⟩]
    exact increment s v hs hv hS z hz

theorem lawsClose_gauss.{u} : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℝ → Ω → ℝ),
    (∀ t ∈ Set.Icc 0 lateHorizon, HasLaw (Y t) (gaussianReal 0 t.toNNReal) P) →
      LawsClose C₀ 0 P Y := by
  obtain ⟨C, hC, h⟩ := laws_increment one_pos
  have hS0 : 0 < lateHorizon := by linarith [lateHorizon_gt]
  refine ⟨C + 1, by positivity, fun Ω _ P _ Y hY => laws_transfer ?_ ?_ ?_ hY⟩
  · intro t _ y _
    simp
  · intro θ hθ
    rw [gaussianReal_eq_withDensity hS0]
    refine (laws_near_zero (fun y _ => ?_) hθ.1).trans ?_
    · refine (gaussDensity_le hS0 y).trans ?_
      have : 1 ≤ √lateHorizon := Real.one_le_sqrt.2 lateHorizon_gt.le
      rw [div_le_one (by positivity)]
      linarith
    · nlinarith [hθ.1]
  · intro s v hs hv hS z hz
    have h1 := h 0 (fun t => gaussianReal 0 t.toNNReal) (fun t k => gaussDensity t k / 2)
      lawsSlope le_rfl
      (fun t _ => ⟨inferInstance, (memLp_id_gaussianReal 1).integrable le_rfl⟩)
      (fun s v hs hv k => call_gauss_sub hs hv k)
      (fun s v hs hv k => (intervalIntegrable_gaussDensity s v k hs (hs.trans hv)).div_const 2)
      (fun t ht k _ => ⟨((hasDerivAt_gaussDensity ht.1 k).div_const 2).congr_deriv (by
        rw [lawsSlope]; field_simp), by simp⟩) s v hs hv hS z hz
    have h2 : 0 ≤ z * (v - s) * (z + 0 + (v - s)) := by
      have := hz.1
      have := sub_nonneg.2 hv
      positivity
    linarith

theorem lawsClose_loss.{u} : ∃ C₀ ε₀ : ℝ, 0 < C₀ ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Y : ℝ → Ω → ℝ), (∀ t ∈ Set.Icc 0 lateHorizon, HasLaw (Y t) (lossLaw ε t) P) →
      LawsClose C₀ ε P Y := by
  have hS0 : 0 < lateHorizon := by linarith [lateHorizon_gt]
  have hc : 0 < switchC := by linarith [switchC_bounds.1]
  have hR : 0 < upperEdge lateHorizon :=
    hc.trans_le (laws_switchC_le_upperEdge (Set.right_mem_Icc.2 hS0.le))
  obtain ⟨C₁, ε₀, hC₁, hε₀, hclose⟩ :=
    laws_lossSlope_close hc (show 0 < upperEdge lateHorizon + 1 by linarith)
  obtain ⟨C, hC, h⟩ := laws_increment hC₁
  refine ⟨C + 7, ε₀, by positivity, hε₀, fun ε hε Ω _ P _ Y hY => laws_transfer ?_ ?_ ?_ hY⟩
  · intro t ht y hy
    refine (laws_loss_tail hε.1 ht.1 (ht.2.trans lateHorizon_le) hy).trans ?_
    nlinarith [hε.1]
  · intro θ hθ
    rw [lossLaw_eq_withDensity hε.1 hS0]
    refine (laws_near_zero (fun y hy => ?_) hθ.1).trans ?_
    · have h1 : ε * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.1.le hy
      have h2 : 1 ≤ √lateHorizon := Real.one_le_sqrt.2 lateHorizon_gt.le
      have h3 := stdPdf_le (lossInv ε lateHorizon y)
      have h4 : 1 ≤ (1 - ε * y) * √lateHorizon := by nlinarith
      have h5 : 1 - ε * y ≠ 0 := by linarith
      rw [ite_eq_right (by linarith), lossRate_eq (by linarith)]
      have h6 : 2 * ((1 - ε * y) / 2 * (stdPdf (lossInv ε lateHorizon y) / √lateHorizon)) /
          (1 - ε * y) ^ 2 =
            stdPdf (lossInv ε lateHorizon y) / ((1 - ε * y) * √lateHorizon) := by
        field_simp
      rw [h6, div_le_one (by linarith)]
      linarith
    · nlinarith [hθ.1]
  · intro s v hs hv hS z hz
    have h1 := h ε (lossLaw ε) (lossRate ε)
      (fun t k => ε / 2 * gaussDensity t (lossPoint ε t k) + lawsSlope t (lossPoint ε t k))
      hε.1.le
      (fun t _ => ⟨have := isProbabilityMeasure_lossLaw ε t; inferInstance,
        integrable_id_lossLaw ε t⟩)
      (fun s v hs hv k => call_loss_sub hε.1 hs hv k)
      (fun s v hs hv k => intervalIntegrable_lossRate hε.1 hs (hs.trans hv) k)
      (fun t ht k hk => by
        obtain ⟨a, b⟩ := hclose ε t k hε.1 hε.2 ht.1 (ht.2.trans lateHorizon_le) hk.1 hk.2
        exact ⟨hasDerivAt_lossRate hε.1 ht.1 a, b⟩) s v hs hv hS z hz
    have h2 : 0 ≤ z * (v - s) * (z + ε + (v - s)) := by
      have := hz.1
      have := hε.1
      have := sub_nonneg.2 hv
      positivity
    linarith

end AmericanPutPremiumCalibratedNearExpiry
