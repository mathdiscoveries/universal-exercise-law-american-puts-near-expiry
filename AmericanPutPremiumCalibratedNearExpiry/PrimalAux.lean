/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Gauss
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Measures with a density, and weak continuity from call functions

1. Mass, first moment and call function of a measure with a density.
2. A family of measures on the positive half-line with masses at most `1` and finite first moments
   is weakly continuous when its masses and call functions are continuous and its tails and local
   masses are controlled uniformly.
3. Weak continuity, integrability and second moment of the centred normal laws.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Densities -/

/-- The measure on the line with density `g` (the positive part of `g`). -/
noncomputable def primalDens (g : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun y => ENNReal.ofReal (g y)

/-- A measurable nonnegative density on `(0, ∞)` with finite mass and finite first moment. -/
structure PrimalGood (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ y, 0 ≤ g y
  zero : ∀ y ≤ 0, g y = 0
  int : Integrable g
  int_mul : Integrable fun y => g y * y

theorem primal_integral {g : ℝ → ℝ} (hg : PrimalGood g) (f : ℝ → ℝ) :
    ∫ y, f y ∂primalDens g = ∫ y, g y * f y := by
  rw [primalDens, integral_withDensity_eq_integral_toReal_smul
    hg.meas.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (hg.nonneg _)]

theorem primal_isFinite {g : ℝ → ℝ} (hg : PrimalGood g) : IsFiniteMeasure (primalDens g) :=
  isFiniteMeasure_withDensity_ofReal hg.int.2

theorem primal_mass {g : ℝ → ℝ} (hg : PrimalGood g) :
    (primalDens g).real Set.univ = ∫ y, g y := by
  have := primal_integral hg fun _ => 1
  simpa using this

theorem primal_moment {g : ℝ → ℝ} (hg : PrimalGood g) :
    ∫ y, y ∂primalDens g = ∫ y, g y * y := primal_integral hg fun y => y

theorem primal_call {g : ℝ → ℝ} (hg : PrimalGood g) (k : ℝ) :
    call (primalDens g) k = ∫ y, g y * max (y - k) 0 := primal_integral hg _

theorem primal_int_call {g : ℝ → ℝ} (hg : PrimalGood g) (k : ℝ) :
    Integrable fun y => g y * max (y - k) 0 := by
  refine Integrable.mono' (hg.int_mul.norm.add (hg.int.mul_const |k|))
    (hg.meas.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
  rw [← mul_comm |k|, abs_of_nonneg (hg.nonneg y), mul_comm |k|, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hg.nonneg y)
  rw [abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (by positivity)
  linarith [le_abs_self y, neg_abs_le k]

/-- At a strike `k ≤ 0` the call function of a law on `(0, ∞)` is affine. -/
theorem primal_call_nonpos {g : ℝ → ℝ} (hg : PrimalGood g) {k : ℝ} (hk : k ≤ 0) :
    call (primalDens g) k = ∫ y, y ∂primalDens g - k * (primalDens g).real Set.univ := by
  rw [primal_call hg, primal_moment hg, primal_mass hg, ← integral_const_mul,
    ← integral_sub hg.int_mul (hg.int.const_mul k)]
  congr 1
  ext y
  rcases le_or_gt y 0 with hy | hy
  · simp [hg.zero y hy]
  · rw [max_eq_left (by linarith)]
    ring

theorem primal_call_zero {g : ℝ → ℝ} (hg : PrimalGood g) :
    call (primalDens g) 0 = ∫ y, y ∂primalDens g := by
  rw [primal_call_nonpos hg le_rfl]
  simp

theorem primal_good_sub {g h : ℝ → ℝ} (hg : PrimalGood g) (hh : PrimalGood h)
    (hle : ∀ y, g y ≤ h y) : PrimalGood fun y => h y - g y where
  meas := hh.meas.sub hg.meas
  nonneg y := sub_nonneg.2 (hle y)
  zero y hy := by rw [hg.zero y hy, hh.zero y hy, sub_zero]
  int := hh.int.sub hg.int
  int_mul := by
    have := hh.int_mul.sub hg.int_mul
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [sub_mul]

theorem primal_mass_sub {g h : ℝ → ℝ} (hg : PrimalGood g) (hh : PrimalGood h)
    (hle : ∀ y, g y ≤ h y) : (primalDens fun y => h y - g y).real Set.univ =
      (primalDens h).real Set.univ - (primalDens g).real Set.univ := by
  rw [primal_mass hg, primal_mass hh, primal_mass (primal_good_sub hg hh hle),
    integral_sub hh.int hg.int]

theorem primal_call_sub {g h : ℝ → ℝ} (hg : PrimalGood g) (hh : PrimalGood h)
    (hle : ∀ y, g y ≤ h y) (k : ℝ) : call (primalDens fun y => h y - g y) k =
      call (primalDens h) k - call (primalDens g) k := by
  rw [primal_call hg, primal_call hh, primal_call (primal_good_sub hg hh hle),
    ← integral_sub (primal_int_call hh k) (primal_int_call hg k)]
  simp [sub_mul]

theorem primal_dens_mono {g h : ℝ → ℝ} (hle : ∀ y, g y ≤ h y) : primalDens g ≤ primalDens h :=
  withDensity_mono (Eventually.of_forall fun y => ENNReal.ofReal_le_ofReal (hle y))

theorem primal_dens_supp {g : ℝ → ℝ} (h : ∀ y ≤ 0, g y = 0) : primalDens g (Set.Iic 0) = 0 := by
  rw [primalDens, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic (g := fun _ => 0)]
  · simp
  · intro y hy
    simp [h y hy]

theorem primal_dens_zero : primalDens (fun _ => 0) = 0 := by simp [primalDens]

/-! ### Weak continuity from call functions -/

/-- The mass of `(k, ∞)`, for `k > 0`, is continuous in the parameter when all call functions at
positive strikes are, and `(k, k + h]` has mass at most `h / k`. -/
theorem primal_tail_continuousOn {K : Set ℝ} {ν : ℝ → Measure ℝ}
    (hfin : ∀ t ∈ K, IsFiniteMeasure (ν t)) (hint : ∀ t ∈ K, Integrable (fun y : ℝ => y) (ν t))
    (hcall : ∀ k, 0 < k → ContinuousOn (fun t => call (ν t) k) K)
    (hbd : ∀ t ∈ K, ∀ k h : ℝ, 0 < k → 0 < h → (ν t).real (Set.Ioc k (k + h)) ≤ h / k)
    {k : ℝ} (hk : 0 < k) : ContinuousOn (fun t => (ν t).real (Set.Ioi k)) K := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨h, hh, hhε⟩ : ∃ h : ℝ, 0 < h ∧ h / k < ε :=
    ⟨ε * k / 2, by positivity, by rw [div_lt_iff₀ hk]; nlinarith [mul_pos hε hk]⟩
  refine ⟨fun t => (call (ν t) k - call (ν t) (k + h)) / h,
    ((hcall k hk).sub (hcall _ (by positivity))).div_const h, fun t ht => hεu ?_⟩
  have := hfin t ht
  have hi : ∀ x : ℝ, Integrable (fun y : ℝ => max (y - x) 0) (ν t) := fun x =>
    ((hint t ht).sub (integrable_const x)).pos_part
  have e : call (ν t) k - call (ν t) (k + h) =
      ∫ y, (max (y - k) 0 - max (y - (k + h)) 0) ∂ν t := by
    rw [integral_sub (hi _) (hi _)]; rfl
  have i1 : ∀ x : ℝ, Integrable ((Set.Ioi x).indicator fun _ => h) (ν t) := fun x =>
    (integrable_const h).indicator measurableSet_Ioi
  have j1 : ∀ x : ℝ, ∫ y, (Set.Ioi x).indicator (fun _ => h) y ∂ν t =
      h * (ν t).real (Set.Ioi x) := fun x => by
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]
  have up : call (ν t) k - call (ν t) (k + h) ≤ h * (ν t).real (Set.Ioi k) := by
    rw [e, ← j1]
    refine integral_mono ((hi _).sub (hi _)) (i1 _) fun y => ?_
    by_cases hy : k < y
    · simp only [Set.indicator, Set.mem_Ioi, hy, ite_true]
      rw [max_eq_left (by linarith)]
      linarith [le_max_left (y - (k + h)) 0]
    · simp only [Set.indicator, Set.mem_Ioi, hy, ite_false]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      simp
  have lo : h * (ν t).real (Set.Ioi (k + h)) ≤ call (ν t) k - call (ν t) (k + h) := by
    rw [e, ← j1]
    refine integral_mono (i1 _) ((hi _).sub (hi _)) fun y => ?_
    by_cases hy : k + h < y
    · simp only [Set.indicator, Set.mem_Ioi, hy, ite_true]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    · simp only [Set.indicator, Set.mem_Ioi, hy, ite_false]
      rw [max_eq_right (by linarith : y - (k + h) ≤ 0)]
      simp
  have sp : (ν t).real (Set.Ioi k) = (ν t).real (Set.Ioc k (k + h)) +
      (ν t).real (Set.Ioi (k + h)) := by
    rw [← measureReal_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi, Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
  have b := hbd t ht k h hk hh
  rw [Real.dist_eq, abs_lt]
  have c1 : (call (ν t) k - call (ν t) (k + h)) / h ≤ (ν t).real (Set.Ioi k) := by
    rw [div_le_iff₀ hh]; linarith
  have c2 : (ν t).real (Set.Ioi (k + h)) ≤ (call (ν t) k - call (ν t) (k + h)) / h := by
    rw [le_div_iff₀ hh]; linarith
  constructor <;> linarith

/-- Weak continuity of a family of measures on `(0, ∞)` with masses at most `1` and finite first
moments, from the continuity of its masses and call functions, with uniform bounds for the mass of
short intervals and for the tails. -/
theorem primal_weak {K : Set ℝ} {ν : ℝ → Measure ℝ}
    (hfin : ∀ t ∈ K, IsFiniteMeasure (ν t)) (hint : ∀ t ∈ K, Integrable (fun y : ℝ => y) (ν t))
    (hsupp : ∀ t ∈ K, ν t (Set.Iic 0) = 0)
    (hmass : ContinuousOn (fun t => (ν t).real Set.univ) K)
    (hle : ∀ t ∈ K, (ν t).real Set.univ ≤ 1)
    (hcall : ∀ k, 0 < k → ContinuousOn (fun t => call (ν t) k) K)
    (hbd : ∀ t ∈ K, ∀ k h : ℝ, 0 < k → 0 < h → (ν t).real (Set.Ioc k (k + h)) ≤ h / k)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ t ∈ K, (ν t).real (Set.Ioi N) ≤ ε)
    (f : BoundedContinuousFunction ℝ ℝ) : ContinuousOn (fun t => ∫ y, f y ∂ν t) K := by
  have htl : ∀ k : ℝ, 0 ≤ k → ContinuousOn (fun t => (ν t).real (Set.Ioi k)) K := by
    intro k hk
    rcases hk.eq_or_lt with rfl | hk
    · refine hmass.congr fun t ht => ?_
      have : (Set.Ioi (0 : ℝ)) =ᵐ[ν t] Set.univ := by
        rw [ae_eq_univ, Set.compl_Ioi]
        exact hsupp t ht
      exact measureReal_congr this
    · exact primal_tail_continuousOn hfin hint hcall hbd hk
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨N, hN⟩ := htail (ε / (4 * (‖f‖ + 1))) (by positivity)
  have hcomp : UniformContinuousOn f (Set.Icc 0 (max N 0 + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuousOn_iff.1 hcomp (ε / 4) (by positivity)
  set N' := max N 0 + 1 with hN'
  have hN'0 : 0 < N' := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (N' / δ)
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  set η := N' / n with hη
  have hη0 : 0 < η := by positivity
  have hηδ : η < δ := by
    rw [hη, div_lt_iff₀ hn0]; rw [div_lt_iff₀ hδ] at hn; linarith
  have hnη : n * η = N' := by rw [hη]; field_simp
  refine ⟨fun t => ∑ i ∈ Finset.range n, f (i * η) *
    ((ν t).real (Set.Ioi (i * η)) - (ν t).real (Set.Ioi ((i + 1 : ℕ) * η))),
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      ((htl _ (by positivity)).sub (htl _ (by positivity))), fun t ht => hεu ?_⟩
  have := hfin t ht
  have hfi : Integrable f (ν t) := f.integrable _
  have hdiff : ∀ i : ℕ, (ν t).real (Set.Ioi (i * η)) - (ν t).real (Set.Ioi ((i + 1 : ℕ) * η)) =
      (ν t).real (Set.Ioc (i * η) ((i + 1 : ℕ) * η)) := by
    intro i
    have hle' : (i : ℝ) * η ≤ (i + 1 : ℕ) * η := by push_cast; nlinarith
    rw [← Set.Ioc_union_Ioi_eq_Ioi hle', measureReal_union
      (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
    ring
  have hsum : ∑ i ∈ Finset.range n, ∫ y in (i * η)..((i + 1 : ℕ) * η), f y ∂ν t =
      ∫ y in (0 : ℝ)..N', f y ∂ν t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := ν t) (f := f)
      (a := fun i : ℕ => (i : ℝ) * η) (n := n) fun i _ => hfi.intervalIntegrable
    simpa [hnη] using this
  have hms : ∑ i ∈ Finset.range n, (ν t).real (Set.Ioc (i * η) ((i + 1 : ℕ) * η)) ≤ 1 := by
    simp_rw [← hdiff]
    rw [Finset.sum_range_sub' (fun i : ℕ => (ν t).real (Set.Ioi ((i : ℝ) * η)))]
    have h1 : (ν t).real (Set.Ioi (((0 : ℕ) : ℝ) * η)) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans (hle t ht)
    have h2 : 0 ≤ (ν t).real (Set.Ioi ((n : ℝ) * η)) := measureReal_nonneg
    linarith
  have hpiece : ∀ i ∈ Finset.range n, |∫ y in (i * η)..((i + 1 : ℕ) * η), f y ∂ν t -
      f (i * η) * (ν t).real (Set.Ioc (i * η) ((i + 1 : ℕ) * η))| ≤
        ε / 4 * (ν t).real (Set.Ioc (i * η) ((i + 1 : ℕ) * η)) := by
    intro i hi
    have hle' : (i : ℝ) * η ≤ (i + 1 : ℕ) * η := by push_cast; nlinarith
    have hin : ((i + 1 : ℕ) : ℝ) * η ≤ N' := by
      rw [← hnη]
      have : i + 1 ≤ n := Finset.mem_range.1 hi
      gcongr
    have hi0 : 0 ≤ (i : ℝ) * η := by positivity
    rw [intervalIntegral.integral_of_le hle']
    have e : ∫ y in Set.Ioc (i * η) ((i + 1 : ℕ) * η), f y ∂ν t -
        f (i * η) * (ν t).real (Set.Ioc (i * η) ((i + 1 : ℕ) * η)) =
        ∫ y in Set.Ioc (i * η) ((i + 1 : ℕ) * η), (f y - f (i * η)) ∂ν t := by
      rw [integral_sub hfi.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul,
        mul_comm (f _)]
    rw [e, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun y hy => ?_
    have := hf y ⟨hi0.trans hy.1.le, hy.2.trans hin⟩ (i * η) ⟨hi0, hle'.trans hin⟩ (by
      rw [Real.dist_eq, abs_lt]
      have h2 := hy.2
      push_cast at h2
      constructor <;> nlinarith [hy.1])
    rw [Real.dist_eq] at this
    exact this.le
  have hsplit : ∫ y, f y ∂ν t = ∫ y in (0 : ℝ)..N', f y ∂ν t + ∫ y in Set.Ioi N', f y ∂ν t := by
    rw [intervalIntegral.integral_of_le hN'0.le, ← setIntegral_union
      (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hfi.integrableOn hfi.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hN'0.le]
    symm
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    have : ∀ᵐ y ∂ν t, y ∉ Set.Iic (0 : ℝ) := measure_eq_zero_iff_ae_notMem.1 (hsupp t ht)
    filter_upwards [this] with y hy hy'
    exact absurd (not_lt.1 hy') hy
  have hrest : |∫ y in Set.Ioi N', f y ∂ν t| ≤ ε / 4 := by
    have h1 : ‖∫ y in Set.Ioi N', f y ∂ν t‖ ≤ ‖f‖ * (ν t).real (Set.Ioi N') :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun y _ => f.norm_coe_le_norm y
    have h2 : (ν t).real (Set.Ioi N') ≤ ε / (4 * (‖f‖ + 1)) :=
      (measureReal_mono (Set.Ioi_subset_Ioi (by
        rw [hN']; linarith [le_max_left N 0]))).trans (hN t ht)
    rw [← Real.norm_eq_abs]
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg f)).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg f]
  have hmain : |∫ y in (0 : ℝ)..N', f y ∂ν t - ∑ i ∈ Finset.range n, f (i * η) *
      (ν t).real (Set.Ioc (i * η) ((i + 1 : ℕ) * η))| ≤ ε / 4 := by
    rw [← hsum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpiece).trans ?_)
    rw [← Finset.mul_sum]
    nlinarith
  simp_rw [hdiff]
  rw [Real.dist_eq, hsplit]
  rw [abs_le] at hmain hrest
  rw [abs_lt]
  constructor <;> linarith [hmain.1, hmain.2, hrest.1, hrest.2]

/-! ### Centred normal laws -/

theorem primal_gauss_map (t : ℝ) :
    gaussianReal 0 t.toNNReal = (gaussianReal 0 1).map fun z => √t * z := by
  have := gaussianReal_map_const_mul (μ := 0) (v := 1) (√t)
  rw [this]
  congr 1
  · simp
  · ext
    rcases le_total 0 t with h | h
    · simp [Real.sq_sqrt h, h]
    · simp [Real.sqrt_eq_zero'.2 h, h]

theorem primal_gauss_weak (f : BoundedContinuousFunction ℝ ℝ) :
    Continuous fun t : ℝ => ∫ y, f y ∂gaussianReal 0 t.toNNReal := by
  have e : (fun t : ℝ => ∫ y, f y ∂gaussianReal 0 t.toNNReal) =
      fun t => ∫ z, f (√t * z) ∂gaussianReal 0 1 := by
    ext t
    rw [primal_gauss_map, integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  rw [e]
  refine continuous_of_dominated (bound := fun _ => ‖f‖)
    (fun t => (f.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun z => f.norm_coe_le_norm _) (integrable_const _)
    (Eventually.of_forall fun z => f.continuous.comp (by fun_prop))

theorem primal_gauss_sq_int (v : NNReal) :
    Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal 2).integrable_sq

theorem primal_gauss_id_int (v : NNReal) : Integrable (fun y : ℝ => y) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

theorem primal_gauss_sq {t : ℝ} (ht : 0 ≤ t) : ∫ y, y ^ 2 ∂gaussianReal 0 t.toNNReal = t := by
  have h := variance_id_gaussianReal (μ := 0) (v := t.toNNReal)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
  simpa [ht] using h

/-- `p_t(y) ≤ 1 / y` for `y > 0`. -/
theorem primal_gauss_le_inv {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    gaussDensity t y ≤ 1 / y := by
  have hs := Real.sqrt_pos.2 ht
  set x := y / √t with hx
  have hx0 : 0 < x := by positivity
  have h1 : x * stdPdf x ≤ 1 := by
    rw [stdPdf_eq, mul_div_assoc', div_le_one (by positivity)]
    have a : x ≤ Real.exp (x ^ 2 / 2) := by
      nlinarith [Real.add_one_le_exp (x ^ 2 / 2), sq_nonneg (x - 1)]
    have b : x * Real.exp (-x ^ 2 / 2) ≤ 1 := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact a
    have c : 1 ≤ √(2 * Real.pi) := by
      rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
    exact b.trans c
  rw [gaussDensity, ← hx, le_div_iff₀ hy]
  have : stdPdf x / √t * y = x * stdPdf x := by rw [hx]; ring
  linarith

end AmericanPutPremiumCalibratedNearExpiry
