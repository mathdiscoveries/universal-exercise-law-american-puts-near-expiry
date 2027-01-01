/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Strassen
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# One step of a marked martingale

For a marked family and two close times `s ≤ v`, a Markov kernel on `ℝ × Bool` that carries the
marked law at `s` to the marked law at `v`, preserves the mean of the first coordinate and keeps
the marks.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- The marked law on `ℝ × Bool`: `α` on the marked copy of the line, `ρ` on the unmarked copy. -/
noncomputable def dyadicMark (α ρ : Measure ℝ) : Measure (ℝ × Bool) :=
  α.map (fun y => (y, true)) + ρ.map (fun y => (y, false))

theorem dyadic_measurable_mk (b : Bool) : Measurable (fun y : ℝ => (y, b)) := by fun_prop

theorem dyadicMark_fst (α ρ : Measure ℝ) : (dyadicMark α ρ).map Prod.fst = α + ρ := by
  rw [dyadicMark, Measure.map_add _ _ measurable_fst,
    Measure.map_map measurable_fst (dyadic_measurable_mk _),
    Measure.map_map measurable_fst (dyadic_measurable_mk _)]
  simp [Function.comp_def]

theorem dyadicMark_true (α ρ : Measure ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    dyadicMark α ρ {z | z.1 ∈ B ∧ z.2 = true} = α B := by
  have hS : MeasurableSet {z : ℝ × Bool | z.1 ∈ B ∧ z.2 = true} :=
    (measurable_fst hB).inter (measurable_snd (measurableSet_singleton true))
  rw [dyadicMark, Measure.add_apply, Measure.map_apply (dyadic_measurable_mk _) hS,
    Measure.map_apply (dyadic_measurable_mk _) hS]
  simp

/-- The kernel that marks a point at `y` with probability `g y`, for `g ≤ 1`. -/
noncomputable def dyadicMarker (g : ℝ → ℝ≥0∞) (hg : Measurable g) : Kernel ℝ (ℝ × Bool) where
  toFun y := g y • Measure.dirac (y, true) + (1 - g y) • Measure.dirac (y, false)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
    have h (b : Bool) : Measurable fun y : ℝ => S.indicator (1 : ℝ × Bool → ℝ≥0∞) (y, b) :=
      (measurable_one.indicator hS).comp (dyadic_measurable_mk b)
    exact (hg.mul (h _)).add ((measurable_const.sub hg).mul (h _))

theorem dyadicMarker_apply (g : ℝ → ℝ≥0∞) (hg : Measurable g) (y : ℝ) :
    dyadicMarker g hg y = g y • Measure.dirac (y, true) + (1 - g y) • Measure.dirac (y, false) :=
  rfl

theorem dyadicMarker_markov (g : ℝ → ℝ≥0∞) (hg : Measurable g) (h1 : ∀ y, g y ≤ 1) :
    IsMarkovKernel (dyadicMarker g hg) :=
  ⟨fun y => ⟨by simp [dyadicMarker_apply, add_tsub_cancel_of_le (h1 y)]⟩⟩

theorem dyadicMarker_fst (g : ℝ → ℝ≥0∞) (hg : Measurable g) (h1 : ∀ y, g y ≤ 1) (y : ℝ) :
    (dyadicMarker g hg y).map Prod.fst = Measure.dirac y := by
  rw [dyadicMarker_apply, Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst, ← add_smul,
    add_tsub_cancel_of_le (h1 y), one_smul] <;> exact measurable_fst.aemeasurable

/-- Marking `γ + J` with the density of `J` gives `J` marked and `γ` unmarked. -/
theorem dyadic_exists_marker (J γ : Measure ℝ) [IsFiniteMeasure J] [IsFiniteMeasure γ] :
    ∃ L : Kernel ℝ (ℝ × Bool), IsMarkovKernel L ∧ (∀ y, (L y).map Prod.fst = Measure.dirac y) ∧
      (γ + J).bind L = dyadicMark J γ := by
  have hle : J ≤ γ + J := Measure.le_add_left le_rfl
  set η := γ + J with hη
  set g : ℝ → ℝ≥0∞ := fun y => min (J.rnDeriv η y) 1 with hgdef
  have hg : Measurable g := (Measure.measurable_rnDeriv J η).min measurable_const
  have h1 : ∀ y, g y ≤ 1 := fun y => min_le_right _ _
  have hgJ : η.withDensity g = J := by
    have h : g =ᵐ[η] J.rnDeriv η := by
      filter_upwards [Measure.rnDeriv_le_one_of_le hle] with y hy
      exact min_eq_left hy
    rw [withDensity_congr_ae h]
    exact Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hle)
  have hgγ : η.withDensity (fun y => 1 - g y) = γ := by
    have h : η.withDensity (fun y => 1 - g y) + J = γ + J := by
      conv_lhs => rw [← hgJ]
      rw [← withDensity_add_left (f := fun y => 1 - g y) (measurable_const.sub hg)]
      have : (fun y => 1 - g y) + g = 1 := by
        funext y
        simp [tsub_add_cancel_of_le (h1 y)]
      rw [this, withDensity_one]
    ext S hS
    have h2 := congrArg (fun m : Measure ℝ => m S) h
    simp only [Measure.add_apply] at h2
    exact (ENNReal.add_left_inj (measure_ne_top J S)).1 h2
  refine ⟨dyadicMarker g hg, dyadicMarker_markov g hg h1, dyadicMarker_fst g hg h1, ?_⟩
  ext S hS
  have hm (b : Bool) : MeasurableSet ((fun y : ℝ => (y, b)) ⁻¹' S) := dyadic_measurable_mk b hS
  have hi (f : ℝ → ℝ≥0∞) (b : Bool) (y : ℝ) : f y * S.indicator (1 : ℝ × Bool → ℝ≥0∞) (y, b) =
      ((fun y : ℝ => (y, b)) ⁻¹' S).indicator f y := by
    by_cases h : (y, b) ∈ S <;> simp [h]
  rw [Measure.bind_apply hS (Kernel.aemeasurable _), dyadicMark, Measure.add_apply,
    Measure.map_apply (dyadic_measurable_mk _) hS, Measure.map_apply (dyadic_measurable_mk _) hS]
  simp only [dyadicMarker_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hS]
  rw [lintegral_add_left]
  · simp_rw [hi g, hi (fun y => 1 - g y)]
    rw [lintegral_indicator (hm _), lintegral_indicator (hm _), ← withDensity_apply _ (hm _),
      ← withDensity_apply _ (hm _), hgJ, hgγ]
  · exact hg.mul ((measurable_one.indicator hS).comp (dyadic_measurable_mk _))

/-- A step kernel between two marked laws, built from a kernel for each group. -/
theorem dyadic_exists_kernel {α ρ β γ J : Measure ℝ} [IsFiniteMeasure α] [IsFiniteMeasure ρ]
    [IsFiniteMeasure β] [IsFiniteMeasure γ] [IsFiniteMeasure J]
    {κ₁ κ₀ : Kernel ℝ ℝ} [IsMarkovKernel κ₁] [IsMarkovKernel κ₀]
    (h₁ : α.bind κ₁ = β) (h₀ : ρ.bind κ₀ = γ + J)
    (m₁ : ∀ᵐ x ∂α, Integrable (fun y : ℝ => y) (κ₁ x) ∧ ∫ y, y ∂κ₁ x = x)
    (m₀ : ∀ᵐ x ∂ρ, Integrable (fun y : ℝ => y) (κ₀ x) ∧ ∫ y, y ∂κ₀ x = x) :
    ∃ κ : Kernel (ℝ × Bool) (ℝ × Bool), IsMarkovKernel κ ∧
      (dyadicMark α ρ).bind κ = dyadicMark (β + J) γ ∧
      (∀ᵐ x ∂dyadicMark α ρ, Integrable Prod.fst (κ x) ∧ ∫ z, z.1 ∂κ x = x.1) ∧
      ∀ x : ℝ × Bool, x.2 = true → ∀ᵐ z ∂κ x, z.2 = true := by
  obtain ⟨L, hL, hLf, hLb⟩ := dyadic_exists_marker J γ
  have hs : MeasurableSet {x : ℝ × Bool | x.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  classical
  set K₁ : Kernel ℝ (ℝ × Bool) := κ₁.map (fun y => (y, true)) with hK₁
  set K₀ : Kernel ℝ (ℝ × Bool) := L ∘ₖ κ₀ with hK₀
  have : IsMarkovKernel K₁ := Kernel.IsMarkovKernel.map _ (dyadic_measurable_mk _)
  set κ := Kernel.piecewise hs (K₁.comap Prod.fst measurable_fst)
    (K₀.comap Prod.fst measurable_fst) with hκ
  have k₁ (x : ℝ) : κ (x, true) = K₁ x := by simp [hκ, Kernel.piecewise_apply]
  have k₀ (x : ℝ) : κ (x, false) = K₀ x := by simp [hκ, Kernel.piecewise_apply]
  have f₁ (x : ℝ) : (K₁ x).map Prod.fst = κ₁ x := by
    rw [hK₁, Kernel.map_apply _ (dyadic_measurable_mk _),
      Measure.map_map measurable_fst (dyadic_measurable_mk _)]
    simp [Function.comp_def]
  have f₀ (x : ℝ) : (K₀ x).map Prod.fst = κ₀ x := by
    rw [hK₀, Kernel.comp_apply, Measure.map_bind L.aemeasurable measurable_fst.aemeasurable]
    simp_rw [hLf]
    exact Measure.bind_dirac
  have tr {m : Measure (ℝ × Bool)} {n : Measure ℝ} {x : ℝ} (hm : m.map Prod.fst = n)
      (hn : Integrable (fun y : ℝ => y) n ∧ ∫ y, y ∂n = x) :
      Integrable Prod.fst m ∧ ∫ z, z.1 ∂m = x := by
    subst hm
    refine ⟨(integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).1 hn.1, ?_⟩
    rw [← hn.2, integral_map measurable_fst.aemeasurable (by fun_prop)]
  refine ⟨κ, inferInstance, ?_, ?_, ?_⟩
  · have e₁ : (α.map fun y => (y, true)).bind κ = β.map fun y => (y, true) := by
      rw [Measure.bind_map (dyadic_measurable_mk _).aemeasurable κ.aemeasurable]
      simp only [k₁]
      rw [← h₁, Measure.map_bind κ₁.aemeasurable (dyadic_measurable_mk _).aemeasurable]
      congr 1
      funext x
      rw [hK₁, Kernel.map_apply _ (dyadic_measurable_mk _)]
    have e₀ : (ρ.map fun y => (y, false)).bind κ = dyadicMark J γ := by
      rw [Measure.bind_map (dyadic_measurable_mk _).aemeasurable κ.aemeasurable]
      simp only [k₀]
      rw [← hLb, ← h₀, Measure.bind_bind κ₀.aemeasurable L.aemeasurable]
      congr 1
    have e : (dyadicMark α ρ).bind κ =
        (α.map fun y => (y, true)).bind κ + (ρ.map fun y => (y, false)).bind κ :=
      Measure.comp_add
    rw [e, e₁, e₀, dyadicMark, dyadicMark, Measure.map_add _ _ (dyadic_measurable_mk _), add_assoc]
  · have hP : MeasurableSet {x : ℝ × Bool | Integrable Prod.fst (κ x) ∧ ∫ z, z.1 ∂κ x = x.1} := by
      refine (measurableSet_kernel_integrable (κ := κ)
        (f := fun _ z => z.1) ?_).inter ?_
      · exact (measurable_fst.comp measurable_snd).stronglyMeasurable
      · refine measurableSet_eq_fun ?_ measurable_fst
        exact (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
          (f := fun p => p.2.1) (by fun_prop)).measurable
    rw [dyadicMark, ae_add_measure_iff,
      ae_map_iff (dyadic_measurable_mk _).aemeasurable hP,
      ae_map_iff (dyadic_measurable_mk _).aemeasurable hP]
    constructor
    · filter_upwards [m₁] with x hx
      rw [k₁]
      exact tr (f₁ x) hx
    · filter_upwards [m₀] with x hx
      rw [k₀]
      exact tr (f₀ x) hx
  · rintro ⟨x, b⟩ hb
    obtain rfl : b = true := hb
    rw [k₁, hK₁, Kernel.map_apply _ (dyadic_measurable_mk _),
      ae_map_iff (dyadic_measurable_mk _).aemeasurable hs]
    exact Eventually.of_forall fun _ => rfl

theorem dyadic_call_add {m n : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (hm : Integrable (fun y : ℝ => y) m) (hn : Integrable (fun y : ℝ => y) n) (k : ℝ) :
    call (m + n) k = call m k + call n k := by
  have h {m : Measure ℝ} [IsFiniteMeasure m] (hm : Integrable (fun y : ℝ => y) m) :
      Integrable (fun y : ℝ => max (y - k) 0) m := (hm.sub (integrable_const k)).pos_part
  exact integral_add_measure (h hm) (h hn)

theorem dyadic_integrable_id {m : Measure ℝ} [IsFiniteMeasure m]
    (h : Integrable (fun y : ℝ => y ^ 2) m) : Integrable (fun y : ℝ => y) m := by
  refine (h.add (integrable_const (1 : ℝ))).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_abs y, sq_nonneg (|y| - 1)]

/-- The marked law of the family at time `t`. -/
noncomputable def dyadicLaw (μ α : ℝ → Measure ℝ) (t : ℝ) : Measure (ℝ × Bool) :=
  dyadicMark (α t) (μ t - α t)

/-- **One step.** For close times `s ≤ v` in `[0, T]`, a Markov kernel from the marked law at `s` to
the marked law at `v` that preserves the mean of the first coordinate and keeps the marks. -/
theorem dyadic_step {T : ℝ} {μ α : ℝ → Measure ℝ} (h : MarkFamily T μ α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s v : ℝ, 0 ≤ s → s ≤ v → v ≤ T → v - s ≤ δ →
      ∃ κ : Kernel (ℝ × Bool) (ℝ × Bool), IsMarkovKernel κ ∧
        (dyadicLaw μ α s).bind κ = dyadicLaw μ α v ∧
        (∀ᵐ x ∂dyadicLaw μ α s, Integrable Prod.fst (κ x) ∧ ∫ z, z.1 ∂κ x = x.1) ∧
        ∀ x : ℝ × Bool, x.2 = true → ∀ᵐ z ∂κ x, z.2 = true := by
  obtain ⟨δ, hδ, H⟩ := h.step
  refine ⟨δ, hδ, fun s v hs hsv hv hd => ?_⟩
  obtain ⟨J, hJ, hJm, hJe, hJc⟩ := H s v hs hsv hv hd
  have ms : s ∈ Set.Icc 0 T := ⟨hs, hsv.trans hv⟩
  have mv : v ∈ Set.Icc 0 T := ⟨hs.trans hsv, hv⟩
  have := h.prob s ms
  have := h.prob v mv
  have : IsFiniteMeasure (α s) := isFiniteMeasure_of_le _ (h.le s ms)
  have : IsFiniteMeasure (α v) := isFiniteMeasure_of_le _ (h.le v mv)
  have : IsFiniteMeasure J := isFiniteMeasure_of_le _ hJ
  have is : Integrable (fun y : ℝ => y) (μ s) := dyadic_integrable_id (h.sq_integrable s ms)
  have iv : Integrable (fun y : ℝ => y) (μ v) := dyadic_integrable_id (h.sq_integrable v mv)
  have ias := is.mono_measure (h.le s ms)
  have iav := iv.mono_measure (h.le v mv)
  have iJ := iav.mono_measure hJ
  have eβ : (α v - J) + J = α v := Measure.sub_add_cancel_of_le hJ
  have eρ : (μ s - α s) + α s = μ s := Measure.sub_add_cancel_of_le (h.le s ms)
  have eγ : (μ v - α v) + α v = μ v := Measure.sub_add_cancel_of_le (h.le v mv)
  have iβ := iav.mono_measure (Measure.sub_le (μ := α v) (ν := J))
  have iρ := is.mono_measure (Measure.sub_le (μ := μ s) (ν := α s))
  have iγ := iv.mono_measure (Measure.sub_le (μ := μ v) (ν := α v))
  unfold dyadicLaw
  set β := α v - J
  set ρ := μ s - α s
  set γ := μ v - α v
  have : IsFiniteMeasure β := isFiniteMeasure_of_le (α v) Measure.sub_le
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le (μ s) Measure.sub_le
  have : IsFiniteMeasure γ := isFiniteMeasure_of_le (μ v) Measure.sub_le
  have rβ : β.real Set.univ + J.real Set.univ = (α v).real Set.univ := by
    rw [← measureReal_add_apply, eβ]
  have rρ : ρ.real Set.univ + (α s).real Set.univ = 1 := by
    rw [← measureReal_add_apply, eρ, probReal_univ]
  have rγ : γ.real Set.univ + (α v).real Set.univ = 1 := by
    rw [← measureReal_add_apply, eγ, probReal_univ]
  have nβ : ∫ y, y ∂β + ∫ y, y ∂J = ∫ y, y ∂α v := by rw [← integral_add_measure iβ iJ, eβ]
  have nρ : ∫ y, y ∂ρ + ∫ y, y ∂α s = ∫ y, y ∂μ 0 := by
    rw [← integral_add_measure iρ ias, eρ, h.mean s ms]
  have nγ : ∫ y, y ∂γ + ∫ y, y ∂α v = ∫ y, y ∂μ 0 := by
    rw [← integral_add_measure iγ iav, eγ, h.mean v mv]
  have cβ (k : ℝ) : call β k + call J k = call (α v) k := by rw [← dyadic_call_add iβ iJ, eβ]
  have cρ (k : ℝ) : call ρ k + call (α s) k = call (μ s) k := by
    rw [← dyadic_call_add iρ ias, eρ]
  have cγ (k : ℝ) : call γ k + call (α v) k = call (μ v) k := by
    rw [← dyadic_call_add iγ iav, eγ]
  obtain ⟨κ₁, _, b₁, m₁⟩ := strassen_kernel (α s) β ias iβ (by linarith) (by linarith)
    fun k => by linarith [cβ k, (hJc k).1]
  obtain ⟨κ₀, _, b₀, m₀⟩ := strassen_kernel ρ (γ + J) iρ (iγ.add_measure iJ)
    (by rw [measureReal_add_apply]; linarith)
    (by rw [integral_add_measure iγ iJ]; linarith)
    fun k => by rw [dyadic_call_add iγ iJ]; linarith [cρ k, cγ k, (hJc k).2]
  have := dyadic_exists_kernel (β := β) (γ := γ) (J := J) b₁ b₀ m₁ m₀
  rwa [eβ] at this

end AmericanPutPremiumCalibratedNearExpiry
