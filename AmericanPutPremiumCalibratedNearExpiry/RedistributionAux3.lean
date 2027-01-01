/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.RedistributionAux2

/-!
# The balanced interval at one time

`RedistGood t A B` collects the conditions on the interval `(A, B)` at a time `t`. Then `Q_t` minus
the moved potential is the greatest convex minorant of `Q_t` on `[0, c + d t]`. Such an interval
exists for `0 < t ≤ 1`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

open scoped Classical in
/-- The potential moved on `(A, B)` at time `t`: the difference between `Q_t` and its tangent at
`B`, and `0` off the interval. -/
noncomputable def redistMoved (t A B x : ℝ) : ℝ :=
  if x ∈ Set.Ioo A B then earlyQ t x - earlyQ t B - earlyM t B * (B - x) else 0

/-- The conditions on `(A, B)` at time `t`: `D_t` has zero mass and zero first moment on `(A, B)`,
there is no deficit elsewhere in `(0, c + d t)`, and the moved potential is nonnegative. -/
structure RedistGood (t A B : ℝ) : Prop where
  nonneg : 0 ≤ A
  le : A ≤ B
  le_edge : B ≤ switchC + switchD * t
  mass : earlyM t A = earlyM t B
  moment : earlyQ t A = earlyQ t B + earlyM t B * (B - A)
  gap_nonneg : ∀ y ∈ Set.Ioo 0 (switchC + switchD * t), y ∉ Set.Ioo A B → 0 ≤ earlyGap t y
  moved : ∀ x ∈ Set.Ioo A B, 0 ≤ earlyQ t x - earlyQ t B - earlyM t B * (B - x)

theorem redistMoved_off {t A B x : ℝ} (h : x ∉ Set.Ioo A B) : redistMoved t A B x = 0 := by
  unfold redistMoved; exact ite_eq_right h

theorem redistMoved_on {t A B x : ℝ} (h : x ∈ Set.Ioo A B) :
    redistMoved t A B x = earlyQ t x - earlyQ t B - earlyM t B * (B - x) := by
  unfold redistMoved; exact ite_eq_left h

theorem RedistGood.moved_nonneg {t A B : ℝ} (h : RedistGood t A B) (x : ℝ) :
    0 ≤ redistMoved t A B x := by
  by_cases hx : x ∈ Set.Ioo A B
  · rw [redistMoved_on hx]; exact h.moved x hx
  · rw [redistMoved_off hx]

theorem RedistGood.zero_right {t A B x : ℝ} (h : RedistGood t A B)
    (hx : switchC + switchD * t ≤ x) : redistMoved t A B x = 0 :=
  redistMoved_off fun hx' => by linarith [hx'.2, h.le_edge]

theorem RedistGood.zero_left {t A B x : ℝ} (h : RedistGood t A B) (hx : x ≤ 0) :
    redistMoved t A B x = 0 :=
  redistMoved_off fun hx' => by linarith [hx'.1, h.nonneg]

theorem redist_continuous_Q {t : ℝ} (ht : 0 < t) : Continuous (earlyQ t) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_earlyQ ht x).continuousAt

theorem redist_continuous_gap {t : ℝ} (ht : 0 < t) : Continuous (earlyGap t) :=
  (continuous_iff_continuousAt.2 fun x => (hasDerivAt_gaussDensity ht x).continuousAt).sub
    continuous_frozenDensity

open scoped Classical in
/-- The moved potential is differentiable in space. -/
theorem RedistGood.hasDerivAt {t A B : ℝ} (ht : 0 < t) (h : RedistGood t A B) (x : ℝ) :
    HasDerivAt (redistMoved t A B)
      (if x ∈ Set.Ioo A B then earlyM t B - earlyM t x else 0) x := by
  set T : ℝ → ℝ := fun x => earlyQ t x - earlyQ t B - earlyM t B * (B - x) with hT
  have hTd : ∀ x, HasDerivAt T (earlyM t B - earlyM t x) x := by
    intro x
    have h1 := ((hasDerivAt_earlyQ ht x).sub_const (earlyQ t B)).sub
      (((hasDerivAt_id x).const_sub B).const_mul (earlyM t B))
    refine h1.congr_deriv ?_
    ring
  by_cases hx : x ∈ Set.Ioo A B
  · rw [ite_eq_left hx]
    refine (hTd x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact redistMoved_on hy
  rw [ite_eq_right hx]
  by_cases hx' : x ∈ Set.Icc A B
  · have hAB : x = A ∨ x = B := by
      rcases hx'.1.eq_or_lt with e | e
      · exact Or.inl e.symm
      · exact Or.inr (hx'.2.eq_or_lt.resolve_right fun e' => hx ⟨e, e'⟩)
    have hT0 : T x = 0 := by
      rcases hAB with rfl | rfl
      · simp only [hT]; linarith [h.moment]
      · simp only [hT]; ring
    have hT1 : HasDerivAt T 0 x := by
      refine (hTd x).congr_deriv ?_
      rcases hAB with rfl | rfl
      · linarith [h.mass]
      · ring
    have hle : ∀ y, |redistMoved t A B y| ≤ |T y| := by
      intro y
      by_cases hy : y ∈ Set.Ioo A B
      · rw [redistMoved_on hy]
      · rw [redistMoved_off hy, abs_zero]; exact abs_nonneg _
    rw [hasDerivAt_iff_isLittleO] at hT1 ⊢
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_of_le _ fun y => ?_) hT1
    simp only [redistMoved_off hx, hT0, smul_zero, sub_zero, Real.norm_eq_abs]
    exact hle y
  · refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx'] with y hy
    exact redistMoved_off fun hy' => hy ⟨hy'.1.le, hy'.2.le⟩

/-- `Q_s` minus the potential moved at time `t` is convex on `[0, c + d s]` when `B ≤ c + d s`,
`D_s ≥ 0` on `(0, c + d s)` off `(A, B)`, and `M_s - M_t` is nonincreasing on `[A, B]`. -/
theorem RedistGood.convex_sub {s t A B : ℝ} (hs : 0 < s) (ht : 0 < t) (h : RedistGood t A B)
    (hB : B ≤ switchC + switchD * s)
    (hD : ∀ y ∈ Set.Ioo 0 (switchC + switchD * s), y ∉ Set.Ioo A B → 0 ≤ earlyGap s y)
    (hM : AntitoneOn (fun x => earlyM s x - earlyM t x) (Set.Icc A B)) :
    ConvexOn ℝ (Set.Icc 0 (switchC + switchD * s))
      fun x => earlyQ s x - redistMoved t A B x := by
  classical
  refine redist_convexOn (fun x _ => (hasDerivAt_earlyQ hs x).sub (h.hasDerivAt ht x)) ?_
  have key : AntitoneOn (fun x => earlyM s x + if x ∈ Set.Ioo A B then earlyM t B - earlyM t x
      else 0) (Set.Icc 0 (switchC + switchD * s)) := by
    refine redist_antitone_paste h.nonneg h.le hB ?_ ?_ ?_
    · have h1 : AntitoneOn (earlyM s) (Set.Icc 0 A) :=
        redist_antitoneOn' (fun x _ => hasDerivAt_earlyM hs x) fun x hx =>
          neg_nonpos.2 (hD x ⟨hx.1, hx.2.trans_le (h.le.trans hB)⟩ fun hx' => hx'.1.not_gt hx.2)
      refine h1.congr fun x hx => ?_
      simp only [ite_eq_right (fun hx' : x ∈ Set.Ioo A B => hx'.1.not_ge hx.2), add_zero]
    · refine (hM.add_const (earlyM t B)).congr fun x hx => ?_
      by_cases hx' : x ∈ Set.Ioo A B
      · simp only [ite_eq_left hx']; ring
      · simp only [ite_eq_right hx']
        rcases hx.1.eq_or_lt with rfl | e
        · linarith [h.mass]
        · rw [hx.2.eq_or_lt.resolve_right fun e' => hx' ⟨e, e'⟩]; ring
    · have h1 : AntitoneOn (earlyM s) (Set.Icc B (switchC + switchD * s)) :=
        redist_antitoneOn' (fun x _ => hasDerivAt_earlyM hs x) fun x hx =>
          neg_nonpos.2 (hD x ⟨(h.nonneg.trans h.le).trans_lt hx.1, hx.2⟩
            fun hx' => hx'.2.not_gt hx.1)
      refine h1.congr fun x hx => ?_
      simp only [ite_eq_right (fun hx' : x ∈ Set.Ioo A B => hx'.2.not_ge hx.1), add_zero]
  intro x hx y hy hxy
  have := key hx hy hxy
  simp only at this ⊢
  linarith

/-- The envelope `Q_t - W_t` is convex on `[0, c + d t]`. -/
theorem RedistGood.convex {t A B : ℝ} (ht : 0 < t) (h : RedistGood t A B) :
    ConvexOn ℝ (Set.Icc 0 (switchC + switchD * t)) fun x => earlyQ t x - redistMoved t A B x :=
  h.convex_sub ht ht h.le_edge h.gap_nonneg fun x _ y _ _ => by simp

/-- Every convex minorant of `Q_t` on `[0, c + d t]` lies below the envelope. -/
theorem RedistGood.envelope {t A B : ℝ} (h : RedistGood t A B) {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Icc 0 (switchC + switchD * t)) g)
    (hle : ∀ x ∈ Set.Icc 0 (switchC + switchD * t), g x ≤ earlyQ t x) :
    ∀ x ∈ Set.Icc 0 (switchC + switchD * t), g x ≤ earlyQ t x - redistMoved t A B x := by
  intro x hx
  by_cases hx' : x ∈ Set.Ioo A B
  · have hA : A ∈ Set.Icc 0 (switchC + switchD * t) := ⟨h.nonneg, h.le.trans h.le_edge⟩
    have hB : B ∈ Set.Icc 0 (switchC + switchD * t) := ⟨h.nonneg.trans h.le, h.le_edge⟩
    have hc := redist_chord hg hA hB hx'.1.le hx'.2.le
    rw [redistMoved_on hx']
    have hAB : 0 < B - A := by linarith [hx'.1, hx'.2]
    have h1 := mul_le_mul_of_nonneg_left (hle A hA) (show 0 ≤ B - x by linarith [hx'.2])
    have h2 := mul_le_mul_of_nonneg_left (hle B hB) (show 0 ≤ x - A by linarith [hx'.1])
    refine le_of_mul_le_mul_left ?_ hAB
    rw [h.moment] at h1
    linarith
  · rw [redistMoved_off hx', sub_zero]
    exact hle x hx

/-- If `Q_t ≥ 0` then the envelope is nonnegative. -/
theorem RedistGood.envelope_nonneg {t A B : ℝ} (h : RedistGood t A B)
    (hQ : ∀ x ∈ Set.Icc 0 (switchC + switchD * t), 0 ≤ earlyQ t x) :
    ∀ x ∈ Set.Icc 0 (switchC + switchD * t), 0 ≤ earlyQ t x - redistMoved t A B x :=
  h.envelope (convexOn_const 0 (convex_Icc _ _)) hQ

/-- Where a chord of `Q_t` over `[u, v]` passes strictly below `Q_t`, the moved potential is
positive. -/
theorem RedistGood.pos_of_chord {t A B u v x : ℝ} (ht : 0 < t) (h : RedistGood t A B)
    (hu : 0 ≤ u) (hux : u < x) (hxv : x < v) (hv : v ≤ switchC + switchD * t)
    (hc : (v - x) * earlyQ t u + (x - u) * earlyQ t v < (v - u) * earlyQ t x) :
    0 < redistMoved t A B x := by
  have h1 := redist_chord (h.convex ht) ⟨hu, (hux.trans hxv).le.trans hv⟩
    ⟨hu.trans (hux.trans hxv).le, hv⟩ hux.le hxv.le
  have h2 := mul_nonneg (show 0 ≤ v - x by linarith) (h.moved_nonneg u)
  have h3 := mul_nonneg (show 0 ≤ x - u by linarith) (h.moved_nonneg v)
  have h4 : 0 < (v - u) * redistMoved t A B x := by linarith
  exact pos_of_mul_pos_right h4 (by linarith)

/-- The tangent to `Q_t` at `0` lies below `Q_t`. -/
theorem redist_tangent_zero {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∀ x ∈ Set.Icc 0 (switchC + switchD * t),
      earlyQ t 0 - earlyM t 0 * x ≤ earlyQ t x := by
  have hanti : AntitoneOn (fun x => earlyQ t 0 - earlyM t 0 * x - earlyQ t x)
      (Set.Icc 0 (switchC + switchD * t)) := by
    refine redist_antitoneOn (f' := fun x => earlyM t x - earlyM t 0) (fun x _ => ?_) fun x hx => ?_
    · refine ((((hasDerivAt_id x).const_mul (earlyM t 0)).const_sub (earlyQ t 0)).sub
        (hasDerivAt_earlyQ ht x)).congr_deriv ?_
      ring
    · have hxb : x ≤ switchB := by
        have := redist_edge_mono ht1
        rw [mul_one, switchC_add_switchD] at this
        exact hx.2.trans this
      have h1 := check_centre x ⟨hx.1, hxb⟩
      have h2 : stdCdf x ≤ stdCdf (x / √t) := by
        refine stdCdf_mono ?_
        rw [le_div_iff₀ (Real.sqrt_pos.2 ht)]
        exact mul_le_of_le_one_right hx.1 (Real.sqrt_le_one.2 ht1)
      have h3 : frozenMass ((0 - switchC) / switchD) = 0 := by
        unfold frozenMass
        exact ite_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [redist_c_pos])
          redist_d_pos.le)
      have h4 : stdCdf (0 / √t) = 1 / 2 := by rw [zero_div, stdCdf_zero]
      simp only [earlyM, h3, h4]
      linarith
  intro x hx
  have h := hanti ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  simp only [mul_zero, sub_zero, sub_self] at h
  linarith

/-- Existence of the interval when `Q_t ≥ 0` on `[0, c + d t]` and `D_t` is negative somewhere in
`(0, c + d t)`. The moved potential is positive on it. -/
theorem redist_exists_of_deficit {t x₀ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hQ : ∀ x ∈ Set.Icc 0 (switchC + switchD * t), 0 ≤ earlyQ t x)
    (hx₀ : x₀ ∈ Set.Ioo 0 (switchC + switchD * t)) (hD : earlyGap t x₀ < 0) :
    ∃ A B, RedistGood t A B ∧ ∀ x ∈ Set.Ioo A B, 0 < redistMoved t A B x := by
  set R := switchC + switchD * t with hR
  have hneg : ∀ y, 0 < y → y < R → earlyGap t y < 0 →
      ∃ ε, 0 < ε ∧ ε < min y (R - y) ∧ earlyQ t (y - ε) + earlyQ t (y + ε) < 2 * earlyQ t y := by
    intro y h0 h1 h2
    refine redist_strict_chord (lt_min h0 (by linarith)) (hasDerivAt_earlyQ ht)
      (h := earlyGap t) (fun x => ?_) (redist_continuous_gap ht) h2
    exact (hasDerivAt_earlyM ht x).neg.congr_deriv (neg_neg _)
  obtain ⟨ε, hε, hε', hch⟩ := hneg x₀ hx₀.1 hx₀.2 hD
  have e1 := hε'.trans_le (min_le_left _ _)
  have e2 := hε'.trans_le (min_le_right _ _)
  obtain ⟨μ, κ, hmin, hlt, hu, hv⟩ := redist_touching (u₁ := x₀ - ε) (v₁ := x₀ + ε) (R := R)
    (redist_continuous_Q ht) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by nlinarith)
  set F : ℝ → ℝ := fun x => earlyQ t x - (μ * x + κ) with hF
  have hFd : ∀ x, HasDerivAt F (-earlyM t x - μ) x := by
    intro x
    refine ((hasDerivAt_earlyQ ht x).sub
      (((hasDerivAt_id x).const_mul μ).add_const κ)).congr_deriv ?_
    ring
  have hFpos : ∀ y ∈ Set.Icc 0 R, 0 ≤ F y := fun y hy => sub_nonneg.2 (hmin y hy)
  obtain ⟨A, B, hA0, hAx, hxB, hBR, hFA, hFB, hpos⟩ := redist_nearest (R := R)
    (continuous_iff_continuousAt.2 fun x => (hFd x).continuousAt) (sub_pos.2 hlt) hFpos
    (hu.imp fun u h => ⟨h.1, sub_eq_zero.2 h.2⟩) (hv.imp fun u h => ⟨h.1, sub_eq_zero.2 h.2⟩)
  have hQA : earlyQ t A = μ * A + κ := sub_eq_zero.1 hFA
  have hQB : earlyQ t B = μ * B + κ := sub_eq_zero.1 hFB
  have hAB : A < B := hAx.trans hxB
  have hB0 : 0 < B := hA0.trans_lt hAB
  have hAR : A < R := hAB.trans_le hBR
  -- slope at `A`
  have hsA : earlyM t A = -μ := by
    have h1 : 0 ≤ -earlyM t A - μ := redist_deriv_nonneg (hFd A) hAR fun y hy => by
      rw [hFA]; exact hFpos y ⟨hA0.trans hy.1, hy.2⟩
    have h2 : -earlyM t A - μ ≤ 0 := by
      rcases hA0.eq_or_lt with h0 | h0
      · have h3 := redist_tangent_zero ht ht1 B ⟨hB0.le, hBR⟩
        rw [← h0] at hQA ⊢
        have h4 : 0 ≤ (earlyM t 0 + μ) * B := by linarith
        linarith [nonneg_of_mul_nonneg_left h4 hB0]
      · exact redist_deriv_nonpos (hFd A) h0 fun y hy => by
          rw [hFA]; exact hFpos y ⟨hy.1, hy.2.trans hAR.le⟩
    linarith
  -- slope at `B`
  have hsB : earlyM t B = -μ := by
    have h1 : -earlyM t B - μ ≤ 0 := redist_deriv_nonpos (hFd B) hB0 fun y hy => by
      rw [hFB]; exact hFpos y ⟨hy.1, hy.2.trans hBR⟩
    have h2 : 0 ≤ -earlyM t B - μ := by
      rcases hBR.eq_or_lt with h0 | h0
      · have h3 : earlyQ t B = 0 := by rw [h0]; exact earlyQ_edge ht
        have h4 : earlyM t B = 0 := by rw [h0]; exact earlyM_edge ht
        have h5 := hQ A ⟨hA0, hAR.le⟩
        have h6 : 0 ≤ (-μ) * (B - A) := by linarith
        linarith [nonneg_of_mul_nonneg_left h6 (by linarith)]
      · exact redist_deriv_nonneg (hFd B) h0 fun y hy => by
          rw [hFB]; exact hFpos y ⟨hB0.le.trans hy.1, hy.2⟩
    linarith
  have hTF : ∀ x, earlyQ t x - earlyQ t B - earlyM t B * (B - x) = F x := by
    intro x
    simp only [hF, hsB, hQB]
    ring
  -- no deficit at an inner contact point
  have hcontact : ∀ y, 0 < y → y < R → F y = 0 → 0 ≤ earlyGap t y := by
    intro y h0 h1 h2
    by_contra h3
    obtain ⟨ε, hε, hε', hch⟩ := hneg y h0 h1 (not_le.1 h3)
    have e1 := hε'.trans_le (min_le_left _ _)
    have e2 := hε'.trans_le (min_le_right _ _)
    have h4 := hmin (y - ε) ⟨by linarith, by linarith⟩
    have h5 := hmin (y + ε) ⟨by linarith, by linarith⟩
    have h6 : earlyQ t y = μ * y + κ := sub_eq_zero.1 h2
    linarith
  refine ⟨A, B, ⟨hA0, hAB.le, hBR, hsA.trans hsB.symm, ?_, ?_, ?_⟩, ?_⟩
  · rw [hsB, hQA, hQB]; ring
  · intro y hy hy'
    by_contra h
    push Not at h
    rcases le_or_gt y A with hyA | hyA
    · rcases hyA.eq_or_lt with e | hyA
      · rw [e] at h hy
        exact (hcontact A hy.1 hAR hFA).not_gt h
      · exact (hcontact A (hy.1.trans hyA) hAR hFA).not_gt
          (redist_deficit_between ht h hD hyA hAx hx₀.2)
    · have hyB : B ≤ y := not_lt.1 fun h' => hy' ⟨hyA, h'⟩
      rcases hyB.eq_or_lt with e | hyB
      · rw [← e] at h hy
        exact (hcontact B hy.1 hy.2 hFB).not_gt h
      · exact (hcontact B hB0 (hyB.trans hy.2) hFB).not_gt
          (redist_deficit_between ht hD h hxB hyB hy.2)
  · intro x hx
    rw [hTF]
    exact (hpos x hx).le
  · intro x hx
    rw [redistMoved_on hx, hTF]
    exact hpos x hx

/-- Without a deficit nothing is moved. -/
theorem redist_good_trivial {t : ℝ} (ht : 0 < t)
    (h : ∀ y ∈ Set.Ioo 0 (switchC + switchD * t), 0 ≤ earlyGap t y) : RedistGood t 0 0 where
  nonneg := le_rfl
  le := le_rfl
  le_edge := (redist_edge_pos ht).le
  mass := rfl
  moment := by ring
  gap_nonneg := fun y hy _ => h y hy
  moved := fun x hx => absurd (hx.1.trans hx.2) (lt_irrefl _)

/-- Existence of the interval for `0.45 ≤ t ≤ 1`. -/
theorem redist_exists {t : ℝ} (ht : t ∈ Set.Icc (0.45 : ℝ) 1) :
    ∃ A B, RedistGood t A B ∧ ∀ x ∈ Set.Ioo A B, 0 < redistMoved t A B x := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  by_cases h : ∀ y ∈ Set.Ioo 0 (switchC + switchD * t), 0 ≤ earlyGap t y
  · exact ⟨0, 0, redist_good_trivial ht0 h, fun x hx => absurd (hx.1.trans hx.2) (lt_irrefl _)⟩
  · push Not at h
    obtain ⟨x₀, hx₀, hD⟩ := h
    exact redist_exists_of_deficit ht0 ht.2 (check_Q_nonneg t ht) hx₀ hD

/-- At time `1` the interval `(a, b)` has all the properties. -/
theorem redist_good_one : RedistGood 1 switchA switchB := by
  have hac : switchA < switchC := by linarith [switchA_bounds.2, switchC_bounds.1]
  have hle : (switchA - switchC) / switchD ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) redist_d_pos.le
  have hb : switchC + switchD * 1 = switchB := by rw [mul_one, switchC_add_switchD]
  have hMb : earlyM 1 switchB = 0 := by rw [← hb]; exact earlyM_edge one_pos
  have hQb : earlyQ 1 switchB = 0 := by rw [← hb]; exact earlyQ_edge one_pos
  have hm1 : frozenMass 1 = lineMass 1 - stdCdf (-switchB) := by
    unfold frozenMass
    rw [ite_eq_right (by norm_num), hb, Real.sqrt_one, div_one]
  have hm0 : frozenMass ((switchA - switchC) / switchD) = 0 := by
    unfold frozenMass; exact ite_eq_left hle
  have hn0 : frozenMoment ((switchA - switchC) / switchD) = 0 := by
    unfold frozenMoment; exact ite_eq_left hle
  have hMa : earlyM 1 switchA = 0 := by
    simp only [earlyM, hb, Real.sqrt_one, div_one, hm0, hm1, lineMass_one, stdCdf_neg]
    ring
  have hQa : earlyQ 1 switchA = 0 := by
    simp only [earlyQ, hMa, hb, Real.sqrt_one, div_one, hn0, frozenMoment_one]
    ring
  have hA := switchA_bounds
  have hB := switchB_bounds
  refine ⟨by linarith, by linarith, hb.ge, hMa.trans hMb.symm, ?_, ?_, ?_⟩
  · rw [hQa, hQb, hMb]; ring
  · intro y hy hy'
    rw [hb] at hy
    have : y ≤ switchA := not_lt.1 fun h => hy' ⟨h, hy.2⟩
    exact (redist_gap_pos one_pos (by linarith)).le
  · intro x hx
    rw [hQb, hMb, zero_mul, sub_zero, sub_zero]
    exact check_Q_nonneg 1 ⟨by norm_num, le_rfl⟩ x ⟨by linarith [hx.1], by rw [hb]; exact hx.2.le⟩

end AmericanPutPremiumCalibratedNearExpiry
