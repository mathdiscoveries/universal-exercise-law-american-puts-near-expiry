/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.RedistributionAux3
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The moved potential at two times

An upper bound for its growth between two times, and conditions under which it does not decrease.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### The tangent gap `e_t` in space -/

theorem redist_hasDerivAt_E {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (earlyE t) ((x / t * gaussDensity t x - (switchC + switchD * t) / t *
      gaussDensity t (switchC + switchD * t)) / 2) x := by
  have h1 := ((((hasDerivAt_id x).sub_const (switchC + switchD * t)).const_mul
    ((switchC + switchD * t) / t * gaussDensity t (switchC + switchD * t))).const_sub
    (gaussDensity t (switchC + switchD * t))).sub (hasDerivAt_gaussDensity ht x)
  refine (h1.div_const 2).congr_deriv ?_
  ring

theorem redist_hasDerivAt_flux {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun x => x / t * gaussDensity t x)
      ((1 - x ^ 2 / t) / t * gaussDensity t x) x := by
  refine (((hasDerivAt_id x).div_const t).mul (hasDerivAt_gaussDensity ht x)).congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem redist_E_edge (t : ℝ) : earlyE t (switchC + switchD * t) = 0 := by
  unfold earlyE; ring

theorem redist_E_convex {t : ℝ} (ht : 0 < t) : ConvexOn ℝ (Set.Icc 0 √t) (earlyE t) := by
  refine redist_convexOn (fun x _ => redist_hasDerivAt_E ht x) ?_
  have h : AntitoneOn (fun x => -(x / t * gaussDensity t x)) (Set.Icc 0 √t) := by
    refine redist_antitoneOn (fun x _ => (redist_hasDerivAt_flux ht x).neg) fun x hx => ?_
    have h1 : x ^ 2 ≤ t := (Real.le_sqrt hx.1 ht.le).1 hx.2
    have h2 : 0 ≤ 1 - x ^ 2 / t := sub_nonneg.2 ((div_le_one ht).2 h1)
    exact neg_nonpos.2 (mul_nonneg (div_nonneg h2 ht.le) (gaussDensity_pos ht x).le)
  intro x hx y hy hxy
  have := h hx hy hxy
  simp only at this ⊢
  linarith

theorem redist_E_mono {t : ℝ} (ht : 0 < t) :
    MonotoneOn (earlyE t) (Set.Icc √t (switchC + switchD * t)) := by
  have h : AntitoneOn (fun x => x / t * gaussDensity t x)
      (Set.Icc √t (switchC + switchD * t)) := by
    refine redist_antitoneOn (fun x _ => redist_hasDerivAt_flux ht x) fun x hx => ?_
    have h1 : t ≤ x ^ 2 := (Real.sqrt_le_left ((Real.sqrt_nonneg t).trans hx.1)).1 hx.1
    have h2 : 1 - x ^ 2 / t ≤ 0 := sub_nonpos.2 ((one_le_div ht).2 h1)
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h2 ht.le)
      (gaussDensity_pos ht x).le
  have h' : AntitoneOn (fun x => -earlyE t x) (Set.Icc √t (switchC + switchD * t)) := by
    refine redist_antitoneOn (fun x _ => (redist_hasDerivAt_E ht x).neg) fun x hx => ?_
    have := h hx (Set.right_mem_Icc.2 (hx.1.trans hx.2)) hx.2
    simp only at this
    linarith
  intro x hx y hy hxy
  have := h' hx hy hxy
  simp only at this
  linarith

theorem redist_sqrt_lt {t : ℝ} (ht : 0 < t) : √t < switchC + switchD * t :=
  (Real.sqrt_lt' (redist_edge_pos ht)).2 (redist_edge_sq ht)

theorem redist_E_nonpos {t x : ℝ} (ht : 0 < t) (h1 : √t ≤ x) (h2 : x ≤ switchC + switchD * t) :
    earlyE t x ≤ 0 := by
  have := redist_E_mono ht ⟨h1, h2⟩ ⟨(redist_sqrt_lt ht).le, le_rfl⟩ h2
  rwa [redist_E_edge] at this

/-- If `e_t` is nonnegative at `A`, then on `[A, B]` it lies below its chord. -/
theorem redist_E_chord {t A x B : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A) (hA : 0 ≤ earlyE t A)
    (h1 : A ≤ x) (h2 : x ≤ B) (hB : B ≤ switchC + switchD * t) :
    (B - A) * earlyE t x ≤ (B - x) * earlyE t A + (x - A) * earlyE t B := by
  rcases le_or_gt x √t with hx | hx
  · rcases le_or_gt B √t with hBt | hBt
    · exact redist_chord (redist_E_convex ht) ⟨hA0, (h1.trans h2).trans hBt⟩
        ⟨(hA0.trans h1).trans h2, hBt⟩ h1 h2
    · rcases h1.eq_or_lt with rfl | h1
      · linarith
      have hc := redist_chord (redist_E_convex ht) (A := A) (x := x) (B := √t)
        ⟨hA0, h1.le.trans hx⟩ ⟨Real.sqrt_nonneg t, le_rfl⟩ h1.le hx
      have hr := redist_E_mono ht ⟨le_rfl, (redist_sqrt_lt ht).le⟩ ⟨hBt.le, hB⟩ hBt.le
      have hB0 := redist_E_nonpos ht hBt.le hB
      have hrA : 0 < √t - A := by linarith
      have hBA : 0 ≤ B - A := by linarith
      refine le_of_mul_le_mul_left ?_ hrA
      have k1 := mul_le_mul_of_nonneg_left hc hBA
      have k2 := mul_le_mul_of_nonneg_left hr (mul_nonneg hBA (sub_nonneg.2 h1.le))
      have k3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hBt.le) (sub_nonneg.2 h1.le))
        (sub_nonneg.2 (hB0.trans hA))
      linarith
  · have hxB := redist_E_mono ht ⟨hx.le, h2.trans hB⟩ ⟨hx.le.trans h2, hB⟩ h2
    have hB0 := redist_E_nonpos ht (hx.le.trans h2) hB
    have k1 := mul_le_mul_of_nonneg_left hxB (show 0 ≤ B - A by linarith)
    have k2 := mul_le_mul_of_nonneg_left (hB0.trans hA) (sub_nonneg.2 h2)
    linarith

/-- If `e_t` is positive at `ξ`, then it is positive on `[0, ξ]`. -/
theorem redist_E_pos {t x ξ : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxξ : x ≤ ξ)
    (hξR : ξ ≤ switchC + switchD * t) (hξ : 0 < earlyE t ξ) : 0 < earlyE t x := by
  have hs : ξ < √t := not_le.1 fun h => (redist_E_nonpos ht h hξR).not_gt hξ
  have hr := redist_E_nonpos ht le_rfl (redist_sqrt_lt ht).le
  have hc := redist_chord (redist_E_convex ht) (A := x) (x := ξ) (B := √t)
    ⟨hx, hxξ.trans hs.le⟩ ⟨Real.sqrt_nonneg t, le_rfl⟩ hxξ hs.le
  have k1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hxξ) hr
  have k2 := mul_pos (show 0 < √t - x by linarith) hξ
  exact pos_of_mul_pos_right (a := √t - ξ) (by linarith) (by linarith)

/-! ### Time integrals -/

theorem redist_continuousOn_gauss {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun z => gaussDensity z (f z)) (Set.Ioi 0) :=
  continuousOn_gaussDensity.comp (f := fun z : ℝ => (z, f z)) (by fun_prop)
    fun _ hz => ⟨hz, Set.mem_univ _⟩

/-- The tangent to `p_z` at `c + d z`, evaluated at `x`. -/
noncomputable def redistTan (z x : ℝ) : ℝ :=
  gaussDensity z (switchC + switchD * z) -
    (switchC + switchD * z) / z * gaussDensity z (switchC + switchD * z) *
      (x - (switchC + switchD * z))

theorem redist_continuousOn_tan (x : ℝ) : ContinuousOn (fun z => redistTan z x) (Set.Ioi 0) := by
  have h1 := redist_continuousOn_gauss (f := fun z => switchC + switchD * z) (by fun_prop)
  have h2 : ContinuousOn (fun z : ℝ => (switchC + switchD * z) / z) (Set.Ioi 0) :=
    ContinuousOn.div (by fun_prop) continuousOn_id fun z hz => ne_of_gt hz
  exact h1.sub ((h2.mul h1).mul (by fun_prop))

theorem redist_continuousOn_E (x : ℝ) : ContinuousOn (fun z => earlyE z x) (Set.Ioi 0) :=
  ((redist_continuousOn_tan x).sub (redist_continuousOn_gauss continuous_const)).div_const 2

theorem redist_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) {s v : ℝ} (hs : 0 < s)
    (hv : 0 < v) : IntervalIntegrable f volume s v :=
  (hf.mono fun _ hz => (lt_min hs hv).trans_le hz.1).intervalIntegrable

theorem redist_Q_sub {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (x : ℝ) :
    earlyQ v x - earlyQ s x = -∫ z in s..v, earlyE z x := by
  rw [← intervalIntegral.integral_neg]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => earlyQ s x)
    (f' := fun z => -earlyE z x) (fun z hz => ?_)
    (redist_integrable (redist_continuousOn_E x).neg hs hv)).symm
  exact hasDerivAt_earlyQ_time ((lt_min hs hv).trans_le hz.1) x

theorem redist_Q_sub' {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (x : ℝ) :
    earlyQ v x - earlyQ s x =
      (∫ z in s..v, gaussDensity z x / 2) - ∫ z in s..v, redistTan z x / 2 := by
  have h1 := redist_integrable ((redist_continuousOn_gauss (f := fun _ => x)
    continuous_const).div_const 2) hs hv
  have h2 := redist_integrable ((redist_continuousOn_tan x).div_const 2) hs hv
  rw [redist_Q_sub hs hv, ← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun z _ => ?_
  simp only [earlyE, redistTan]
  ring

theorem redist_gauss_int_nonneg {s v : ℝ} (hs : 0 < s) (hv : s ≤ v) (x : ℝ) :
    0 ≤ ∫ z in s..v, gaussDensity z x / 2 :=
  intervalIntegral.integral_nonneg hv fun _ hz =>
    div_nonneg (gaussDensity_pos (hs.trans_le hz.1) x).le zero_le_two

theorem redist_tan_nonneg {z x : ℝ} (hz : 0 < z)
    (h : (switchC + switchD * z) * (x - (switchC + switchD * z)) ≤ z) : 0 ≤ redistTan z x := by
  have hp := (gaussDensity_pos hz (switchC + switchD * z)).le
  have e : redistTan z x = gaussDensity z (switchC + switchD * z) *
      (1 - (switchC + switchD * z) * (x - (switchC + switchD * z)) / z) := by
    unfold redistTan; ring
  rw [e]
  exact mul_nonneg hp (sub_nonneg.2 ((div_le_one hz).2 h))

theorem redist_tan_int_nonneg {s v x : ℝ} (hs : 0 < s) (hv : s ≤ v)
    (h : ∀ z ∈ Set.Icc s v, (switchC + switchD * z) * (x - (switchC + switchD * z)) ≤ z) :
    0 ≤ ∫ z in s..v, redistTan z x / 2 :=
  intervalIntegral.integral_nonneg hv fun _ hz =>
    div_nonneg (redist_tan_nonneg (hs.trans_le hz.1) (h _ hz)) zero_le_two

/-- The time integral of the tangents is affine in space. -/
theorem redist_tan_int_affine {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    ∃ α β : ℝ, ∀ x, ∫ z in s..v, redistTan z x / 2 = α + β * x := by
  have h0 := redist_integrable ((redist_continuousOn_tan 0).div_const 2) hs hv
  have h1 := redist_integrable ((redist_continuousOn_tan 1).div_const 2) hs hv
  refine ⟨∫ z in s..v, redistTan z 0 / 2,
    (∫ z in s..v, redistTan z 1 / 2) - ∫ z in s..v, redistTan z 0 / 2, fun x => ?_⟩
  rw [← intervalIntegral.integral_sub h1 h0, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add h0 ((h1.sub h0).mul_const x)]
  refine intervalIntegral.integral_congr fun z _ => ?_
  simp only [redistTan]
  ring

/-- `|e_z| ≤ 5` on `[0, b]` for `0.45 ≤ z ≤ 1`. -/
theorem redist_E_bound {z x : ℝ} (hz : z ∈ Set.Icc (0.45 : ℝ) 1) (hx : x ∈ Set.Icc 0 switchB) :
    |earlyE z x| ≤ 5 := by
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
  have hb := switchB_bounds
  have hR0 := redist_edge_pos hz0
  have hRb : switchC + switchD * z ≤ switchB := by
    have := redist_edge_mono hz.2
    rwa [mul_one, switchC_add_switchD] at this
  have hs : (1 / 2 : ℝ) ≤ √z := Real.le_sqrt_of_sq_le (by linarith [hz.1])
  have hp : ∀ y, gaussDensity z y ≤ 1 := fun y => (gaussDensity_le hz0 y).trans
    ((div_le_one (by linarith)).2 (by linarith))
  have p0 := fun y => (gaussDensity_pos hz0 y).le
  set R := switchC + switchD * z with hR
  have hq0 : 0 ≤ R / z := by positivity
  have hq : R / z ≤ 3.1 := by
    rw [div_le_iff₀ hz0]
    linarith [hz.1]
  have h1 : |R / z * gaussDensity z R * (x - R)| ≤ 3.1 * 1 * 1.4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (p0 R)]
    refine mul_le_mul (mul_le_mul hq (hp R) (p0 R) (by norm_num)) ?_ (abs_nonneg _) (by norm_num)
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have h2 := abs_le.1 h1
  have e : earlyE z x = (gaussDensity z R - R / z * gaussDensity z R * (x - R) -
    gaussDensity z x) / 2 := rfl
  rw [e, abs_le]
  constructor <;> linarith [hp R, hp x, p0 R, p0 x]

theorem redist_Q_lipschitz {s v x : ℝ} (hs : s ∈ Set.Icc (0.45 : ℝ) 1)
    (hv : v ∈ Set.Icc (0.45 : ℝ) 1) (hx : x ∈ Set.Icc 0 switchB) :
    |earlyQ v x - earlyQ s x| ≤ 5 * |v - s| := by
  have h := (convex_Icc (0.45 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => earlyQ t x) (f' := fun t => -earlyE t x) (C := 5) (fun z hz =>
      (hasDerivAt_earlyQ_time (lt_of_lt_of_le (by norm_num) hz.1) x).hasDerivWithinAt)
    (fun z hz => by rw [norm_neg]; exact redist_E_bound hz hx) hs hv
  simpa [Real.norm_eq_abs] using h

/-! ### Growth of the moved potential -/

theorem redist_edge_le_b {t : ℝ} (ht : t ≤ 1) : switchC + switchD * t ≤ switchB := by
  have := redist_edge_mono ht
  rwa [mul_one, switchC_add_switchD] at this

/-- The envelope, extended by `0` beyond the edge, is convex on `[0, ∞)`. -/
theorem RedistGood.convex_ext {t A B : ℝ} (ht : 0 < t) (h : RedistGood t A B)
    (hQ : ∀ x ∈ Set.Icc 0 (switchC + switchD * t), 0 ≤ earlyQ t x) :
    ConvexOn ℝ (Set.Ici 0) fun x => earlyQ t (min x (switchC + switchD * t)) -
      redistMoved t A B (min x (switchC + switchD * t)) :=
  redist_convex_extend (f := fun x => earlyQ t x - redistMoved t A B x) (redist_edge_pos ht).le
    (h.convex ht) (h.envelope_nonneg hQ) (by rw [earlyQ_edge ht, h.zero_right le_rfl, sub_zero])

/-- The growth bound over a time step of length at most `0.3`. -/
theorem redist_le_step {s v A B A' B' : ℝ} (hs : 0.45 ≤ s) (hsv : s ≤ v) (hv : v ≤ 1)
    (hstep : v - s ≤ 0.3) (h : RedistGood s A B) (h' : RedistGood v A' B') (x : ℝ) :
    redistMoved v A' B' x - redistMoved s A B x ≤ ∫ z in s..v, gaussDensity z x / 2 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hv0 := hs0.trans_le hsv
  have hP := redist_gauss_int_nonneg hs0 hsv x
  have hcb := switchC_bounds
  have hdb := switchD_bounds
  have hRR := redist_edge_mono hsv
  have hQs := check_Q_nonneg s ⟨hs, hsv.trans hv⟩
  have hQv := check_Q_nonneg v ⟨hs.trans hsv, hv⟩
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [h.zero_left hx0, h'.zero_left hx0]; linarith
  rcases le_or_gt (switchC + switchD * v) x with hxv | hxv
  · rw [h.zero_right (hRR.trans hxv), h'.zero_right hxv]; linarith
  -- the values of `Q_v` between the two edges
  have hmid : ∀ k, switchC + switchD * s < k → k ≤ switchC + switchD * v →
      ∃ τ, s ≤ τ ∧ τ ≤ v ∧ switchC + switchD * τ = k ∧ earlyQ v k =
        (∫ z in τ..v, gaussDensity z k / 2) - ∫ z in τ..v, redistTan z k / 2 := by
    intro k h1 h2
    have hτ : switchC + switchD * ((k - switchC) / switchD) = k := by
      rw [mul_div_cancel₀ _ redist_d_pos.ne']; ring
    have hsτ : s ≤ (k - switchC) / switchD := by
      rw [le_div_iff₀ redist_d_pos]; linarith
    have hτv : (k - switchC) / switchD ≤ v := by
      rw [div_le_iff₀ redist_d_pos]; linarith
    refine ⟨_, hsτ, hτv, hτ, ?_⟩
    rw [← redist_Q_sub' (hs0.trans_le hsτ) hv0]
    have := earlyQ_edge (hs0.trans_le hsτ)
    rw [hτ] at this
    rw [this, sub_zero]
  rcases le_or_gt x (switchC + switchD * s) with hxs | hxs
  · obtain ⟨α, β, hαβ⟩ := redist_tan_int_affine hs0 hv0
    have hconv : ConvexOn ℝ (Set.Icc 0 (switchC + switchD * v)) fun k =>
        (earlyQ s (min k (switchC + switchD * s)) -
          redistMoved s A B (min k (switchC + switchD * s))) - (α + β * k) := by
      refine ((h.convex_ext hs0 hQs).subset Set.Icc_subset_Ici_self (convex_Icc _ _)).sub ?_
      refine ⟨convex_Icc _ _, fun p _ q _ a b _ _ hab => le_of_eq ?_⟩
      simp only [smul_eq_mul]
      linear_combination α * hab
    have hle := h'.envelope hconv (fun k hk => ?_) x ⟨hx0.le, hxv.le⟩
    · simp only [min_eq_left hxs] at hle
      have h1 := redist_Q_sub' hs0 hv0 x
      rw [hαβ] at h1
      linarith
    · rcases le_or_gt k (switchC + switchD * s) with hks | hks
      · simp only [min_eq_left hks]
        have h1 := redist_Q_sub' hs0 hv0 k
        rw [hαβ] at h1
        linarith [redist_gauss_int_nonneg hs0 hsv k, h.moved_nonneg k]
      · simp only [min_eq_right hks.le, earlyQ_edge hs0, h.zero_right le_rfl]
        obtain ⟨τ, h1, h2, h3, h4⟩ := hmid k hks hk.2
        have hτ0 := hs0.trans_le h1
        have h5 : 0 ≤ ∫ z in s..τ, redistTan z k / 2 := by
          refine redist_tan_int_nonneg hs0 h1 fun z hz => ?_
          have e : k - (switchC + switchD * z) = switchD * (τ - z) := by rw [← h3]; ring
          rw [e]
          have k0 : 0 ≤ τ - z := by linarith [hz.2]
          have k1 : switchC + switchD * z ≤ 1.3728 := by
            linarith [redist_edge_le_b (hz.2.trans (h2.trans hv)), switchB_bounds.2]
          have k2 : switchD * (τ - z) ≤ 1.0269 * 0.3 :=
            mul_le_mul hdb.2.le (by linarith [hz.1]) k0 (by norm_num)
          have k3 := mul_le_mul k1 k2 (mul_nonneg redist_d_pos.le k0) (by norm_num)
          linarith [hz.1]
        have h6 := intervalIntegral.integral_add_adjacent_intervals
          (redist_integrable ((redist_continuousOn_tan k).div_const 2) hs0 hτ0)
          (redist_integrable ((redist_continuousOn_tan k).div_const 2) hτ0 hv0)
        rw [hαβ] at h6
        linarith [redist_gauss_int_nonneg hτ0 h2 k]
  · obtain ⟨τ, h1, h2, h3, h4⟩ := hmid x hxs hxv.le
    have hτ0 := hs0.trans_le h1
    have h5 : 0 ≤ ∫ z in τ..v, redistTan z x / 2 := by
      refine redist_tan_int_nonneg hτ0 h2 fun z hz => ?_
      have k1 : x - (switchC + switchD * z) ≤ 0 := by
        rw [← h3]; linarith [redist_edge_mono hz.1]
      have k2 := redist_edge_pos (hτ0.trans_le hz.1)
      linarith [mul_nonpos_of_nonneg_of_nonpos k2.le k1, hτ0.trans_le hz.1]
    have h6 := intervalIntegral.integral_add_adjacent_intervals
      (redist_integrable ((redist_continuousOn_gauss (f := fun _ => x)
        continuous_const).div_const 2) hs0 hτ0)
      (redist_integrable ((redist_continuousOn_gauss (f := fun _ => x)
        continuous_const).div_const 2) hτ0 hv0)
    have h7 := h'.envelope_nonneg hQv x ⟨hx0.le, hxv.le⟩
    linarith [redist_gauss_int_nonneg hs0 h1 x, h.moved_nonneg x]

/-- The growth bound: the moved potential grows at most at the rate `p_z / 2`. -/
theorem redist_le {s v A B A' B' : ℝ} (hs : 0.45 ≤ s) (hsv : s ≤ v) (hv : v ≤ 1)
    (h : RedistGood s A B) (h' : RedistGood v A' B') (x : ℝ) :
    redistMoved v A' B' x - redistMoved s A B x ≤ ∫ z in s..v, gaussDensity z x / 2 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  obtain ⟨P, N, hm, -⟩ := redist_exists (t := (s + v) / 2) ⟨by linarith, by linarith⟩
  have h1 := redist_le_step hs (by linarith) (by linarith) (by linarith) h hm x
  have h2 := redist_le_step (by linarith) (by linarith) hv (by linarith) hm h' x
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (redist_integrable ((redist_continuousOn_gauss (f := fun _ => x)
      continuous_const).div_const 2) hs0 (show 0 < (s + v) / 2 by linarith))
    (redist_integrable ((redist_continuousOn_gauss (f := fun _ => x)
      continuous_const).div_const 2) (show 0 < (s + v) / 2 by linarith) (hs0.trans_le hsv))
  linarith

theorem redist_upper {s v A B A' B' : ℝ} (hs : 0.45 ≤ s) (hsv : s ≤ v) (hv : v ≤ 1)
    (h : RedistGood s A B) (h' : RedistGood v A' B') (x : ℝ) :
    redistMoved v A' B' x ≤ redistMoved s A B x + 10 * (v - s) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have h1 := redist_le hs hsv hv h h' x
  have h2 : ∫ z in s..v, gaussDensity z x / 2 ≤ ∫ z in s..v, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hsv (redist_integrable
      ((redist_continuousOn_gauss (f := fun _ => x) continuous_const).div_const 2) hs0
      (hs0.trans_le hsv)) (by simp) fun z hz => ?_
    have hz0 := hs0.trans_le hz.1
    have k1 : (1 / 2 : ℝ) ≤ √z := Real.le_sqrt_of_sq_le (by linarith [hz.1])
    have k2 := (gaussDensity_le hz0 x).trans ((div_le_one (by linarith)).2 (by linarith))
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  linarith

theorem redist_lower {s v A B A' B' : ℝ} (hs : 0.45 ≤ s) (hsv : s ≤ v) (hv : v ≤ 1)
    (h : RedistGood s A B) (h' : RedistGood v A' B') (x : ℝ) :
    redistMoved s A B x ≤ redistMoved v A' B' x + 10 * (v - s) := by
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) (hs.trans hsv)
  by_cases hx : x ∈ Set.Ioo A B
  · have hsm : s ∈ Set.Icc (0.45 : ℝ) 1 := ⟨hs, hsv.trans hv⟩
    have hvm : v ∈ Set.Icc (0.45 : ℝ) 1 := ⟨hs.trans hsv, hv⟩
    have hxR : x ∈ Set.Icc 0 (switchC + switchD * s) :=
      ⟨h.nonneg.trans hx.1.le, hx.2.le.trans h.le_edge⟩
    have hsub : Set.Icc 0 (switchC + switchD * s) ⊆ Set.Icc 0 (switchC + switchD * v) :=
      Set.Icc_subset_Icc le_rfl (redist_edge_mono hsv)
    have hbd : ∀ k ∈ Set.Icc 0 (switchC + switchD * s),
        |earlyQ v k - earlyQ s k| ≤ 5 * (v - s) := by
      intro k hk
      have := redist_Q_lipschitz hsm hvm ⟨hk.1, hk.2.trans (redist_edge_le_b hsm.2)⟩
      rwa [abs_of_nonneg (sub_nonneg.2 hsv)] at this
    have hconv : ConvexOn ℝ (Set.Icc 0 (switchC + switchD * s)) fun k =>
        earlyQ v k - redistMoved v A' B' k + -(5 * (v - s)) :=
      ((h'.convex hv0).subset hsub (convex_Icc _ _)).add_const (-(5 * (v - s)))
    have h1 := h.envelope hconv (fun k hk => ?_) x hxR
    · have := (abs_le.1 (hbd x hxR)).1
      linarith
    · have := (abs_le.1 (hbd k hk)).2
      linarith [h'.moved_nonneg k]
  · rw [redistMoved_off hx]
    linarith [h'.moved_nonneg x]

/-! ### Two conditions for monotonicity -/

/-- If the interval at time `v` lies in `[0, √s]`, the moved potential does not decrease from `s`
to `v`. -/
theorem redist_mono_early {s v A B A' B' : ℝ} (hs : 0 < s) (hsv : s ≤ v)
    (h : RedistGood s A B) (h' : RedistGood v A' B') (hB : B' ≤ √s) (x : ℝ) :
    redistMoved s A B x ≤ redistMoved v A' B' x := by
  have hv := hs.trans_le hsv
  have hconv := h'.convex_sub hs hv (hB.trans (redist_sqrt_lt hs).le) (fun y hy hy' => ?_) ?_
  · by_cases hx : x ∈ Set.Ioo A B
    · have := h.envelope hconv (fun k _ => sub_le_self _ (h'.moved_nonneg k)) x
        ⟨h.nonneg.trans hx.1.le, hx.2.le.trans h.le_edge⟩
      linarith
    · rw [redistMoved_off hx]
      exact h'.moved_nonneg x
  · by_contra hn
    exact (h'.gap_nonneg y ⟨hy.1, hy.2.trans_le (redist_edge_mono hsv)⟩ hy').not_gt
      (redist_persist hs hsv hy.2.le (not_le.1 hn))
  · refine redist_antitoneOn (fun y _ => (hasDerivAt_earlyM hs y).sub (hasDerivAt_earlyM hv y))
      fun y hy => ?_
    have hy0 : 0 ≤ y := h'.nonneg.trans hy.1
    have := redist_gauss_anti hs hsv ((Real.le_sqrt hy0 hs.le).1 (hy.2.trans hB))
    simp only [earlyGap]
    linarith

/-- If `e_z ≥ 0` at the left endpoint `A` of time `s` for all `s ≤ z ≤ v`, the moved potential does
not decrease from `s` to `v`. -/
theorem redist_mono_late {s v A B A' B' : ℝ} (hs : 0 < s) (hsv : s ≤ v)
    (h : RedistGood s A B) (h' : RedistGood v A' B')
    (hE : ∀ z ∈ Set.Icc s v, 0 ≤ earlyE z A) (x : ℝ) :
    redistMoved s A B x ≤ redistMoved v A' B' x := by
  have hv := hs.trans_le hsv
  by_cases hx : x ∈ Set.Ioo A B
  · have hBv := h.le_edge.trans (redist_edge_mono hsv)
    have hc := redist_chord (h'.convex hv) (A := A) (B := B) ⟨h.nonneg, h.le.trans hBv⟩
      ⟨h.nonneg.trans h.le, hBv⟩ hx.1.le hx.2.le
    have i := fun y => redist_integrable (redist_continuousOn_E y) hs hv
    have hI : (B - A) * ∫ z in s..v, earlyE z x ≤
        (B - x) * (∫ z in s..v, earlyE z A) + (x - A) * ∫ z in s..v, earlyE z B := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((i A).const_mul _) ((i B).const_mul _)]
      refine intervalIntegral.integral_mono_on hsv ((i x).const_mul _)
        (((i A).const_mul _).add ((i B).const_mul _)) fun z hz => ?_
      exact redist_E_chord (hs.trans_le hz.1) h.nonneg (hE z hz) hx.1.le hx.2.le
        (h.le_edge.trans (redist_edge_mono hz.1))
    have q := fun y => redist_Q_sub hs hv y
    have qA : earlyQ v A = earlyQ s A - ∫ z in s..v, earlyE z A := by linarith [q A]
    have qB : earlyQ v B = earlyQ s B - ∫ z in s..v, earlyE z B := by linarith [q B]
    have qx : earlyQ v x = earlyQ s x - ∫ z in s..v, earlyE z x := by linarith [q x]
    have mA := mul_nonneg (sub_nonneg.2 hx.2.le) (h'.moved_nonneg A)
    have mB := mul_nonneg (sub_nonneg.2 hx.1.le) (h'.moved_nonneg B)
    rw [qA, qB, qx, h.moment] at hc
    rw [redistMoved_on hx]
    refine le_of_mul_le_mul_left ?_ (show 0 < B - A by linarith [hx.1, hx.2])
    linarith
  · rw [redistMoved_off hx]
    exact h'.moved_nonneg x

end AmericanPutPremiumCalibratedNearExpiry
