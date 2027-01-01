/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.RedistributionAux4

/-!
# The redistribution interval

Existence of the curves `A ≤ B` of the structure `Redistribution`. The moved potential is shown to
be nondecreasing in time on `[0.45, 0.52]` by comparison of convex minorants, and on `[0.52, 1]` by
continuous induction. It vanishes before time `0.45`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### The times `0.45 ≤ t ≤ 0.52` -/

/-- If the interval at time `v` is empty or ends at most at `√s`, the moved potential does not
decrease from `s` to `v`. -/
theorem redist_mono_early' {s v A B A' B' : ℝ} (hs : 0 < s) (hsv : s ≤ v)
    (h : RedistGood s A B) (h' : RedistGood v A' B') (hB : A' < B' → B' ≤ √s) (x : ℝ) :
    redistMoved s A B x ≤ redistMoved v A' B' x := by
  rcases h'.le.eq_or_lt with e | e
  · have h0 : RedistGood v 0 0 := redist_good_trivial (hs.trans_le hsv) fun y hy =>
      h'.gap_nonneg y hy fun hy' => by linarith [hy'.1, hy'.2]
    have h1 := redist_mono_early hs hsv h h0 (Real.sqrt_nonneg s) x
    rw [redistMoved_off (A := 0) fun hx => by linarith [hx.1, hx.2]] at h1
    exact h1.trans (h'.moved_nonneg x)
  · exact redist_mono_early hs hsv h h' (hB e) x

/-- At time `0.52` the interval lies in `[0, √0.45]`. -/
theorem redist_star {A B : ℝ} (h : RedistGood 0.52 A B)
    (hpos : ∀ x ∈ Set.Ioo A B, 0 < redistMoved 0.52 A B x) (hAB : A < B) : B ≤ √0.45 := by
  have ht : (0 : ℝ) < 0.52 := by norm_num
  by_contra hB
  push Not at hB
  rcases lt_or_ge A √0.45 with hA | hA
  · have hconv : ConvexOn ℝ (Set.Icc 0 (switchC + switchD * 0.52)) fun x =>
        earlyQ 0.52 √0.45 + earlyM 0.52 √0.45 * (√0.45 - x) := by
      refine ⟨convex_Icc _ _, fun p _ q _ a b _ _ hab => le_of_eq ?_⟩
      simp only [smul_eq_mul]
      linear_combination -(earlyQ 0.52 √0.45 + earlyM 0.52 √0.45 * √0.45) * hab
    have h1 := h.envelope hconv check_tangent √0.45 ⟨Real.sqrt_nonneg _, hB.le.trans h.le_edge⟩
    have h2 := hpos _ ⟨hA, hB⟩
    simp only [sub_self, mul_zero, add_zero] at h1
    linarith
  · have hconv : ConvexOn ℝ (Set.Icc A B) (earlyQ 0.52) := by
      refine redist_convexOn (fun x _ => hasDerivAt_earlyQ ht x) ?_
      refine (redist_antitoneOn (fun x _ => hasDerivAt_earlyM ht x) fun x hx => ?_).neg
      exact neg_nonpos.2 (redist_right_no_deficit (hA.trans hx.1) (hx.2.trans h.le_edge))
    have hx : (A + B) / 2 ∈ Set.Ioo A B := ⟨by linarith, by linarith⟩
    have h1 := redist_chord hconv ⟨le_rfl, hAB.le⟩ ⟨hAB.le, le_rfl⟩ hx.1.le hx.2.le
    have h2 := hpos _ hx
    rw [redistMoved_on hx] at h2
    have h3 := mul_pos (sub_pos.2 hAB) h2
    rw [h.moment] at h1
    linarith

/-! ### Continuous induction -/

/-- Local growth from every time that already dominates the initial time gives global growth. -/
theorem redist_induction {W : ℝ → ℝ → ℝ} {s t : ℝ}
    (hc : ∀ x, ContinuousOn (fun u => W u x) (Set.Icc s t))
    (hloc : ∀ u ∈ Set.Ico s t, W s ≤ W u →
      ∃ δ, 0 < δ ∧ ∀ v, u ≤ v → v ≤ u + δ → v ≤ t → W u ≤ W v) :
    ∀ v ∈ Set.Icc s t, W s ≤ W v := by
  have hcl : IsClosed ({v | W s ≤ W v} ∩ Set.Icc s t) := by
    have e : {v | W s ≤ W v} ∩ Set.Icc s t =
        ⋂ x, Set.Icc s t ∩ (fun u => W u x) ⁻¹' Set.Ici (W s x) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
        Set.mem_Ici, Pi.le_def]
      exact ⟨fun h x => ⟨h.2, h.1 x⟩, fun h => ⟨fun x => (h x).2, (h 0).1⟩⟩
    rw [e]
    exact isClosed_iInter fun x => (hc x).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  refine hcl.Icc_subset_of_forall_exists_gt (le_refl (W s)) fun u hu y hy => ?_
  obtain ⟨δ, hδ, h⟩ := hloc u hu.2 hu.1
  have hut := hu.2.2
  have huy : u < y := hy
  have h1 : u < min (u + δ) (min t y) := lt_min (by linarith) (lt_min hut huy)
  exact ⟨_, le_trans hu.1 (h _ h1.le (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _))), h1,
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- Local growth from every time whose profile dominates `W s` makes `W` nondecreasing on
`[s, t]`. -/
theorem redist_monotoneOn {W : ℝ → ℝ → ℝ} {s t : ℝ}
    (hc : ∀ x, ContinuousOn (fun u => W u x) (Set.Icc s t))
    (hloc : ∀ u ∈ Set.Ico s t, W s ≤ W u →
      ∃ δ, 0 < δ ∧ ∀ v, u ≤ v → v ≤ u + δ → v ≤ t → W u ≤ W v) :
    MonotoneOn W (Set.Icc s t) := by
  have h0 := redist_induction hc hloc
  intro p hp q hq hpq
  refine redist_induction (s := p) (t := t)
    (fun x => (hc x).mono (Set.Icc_subset_Icc hp.1 le_rfl)) (fun u hu _ => ?_) q ⟨hpq, hq.2⟩
  have hu' : u ∈ Set.Ico s t := ⟨hp.1.trans hu.1, hu.2⟩
  exact hloc u hu' (h0 u ⟨hu'.1, hu'.2.le⟩)

/-- Local persistence of `e_z ≥ 0` at the left endpoint. -/
theorem redist_local {s A B ξ : ℝ} (hs : 0 < s) (h : RedistGood s A B)
    (hW : 0 < redistMoved s A B ξ) (hE : 0 < earlyE s ξ) :
    ∃ δ, 0 < δ ∧ ∀ z, s ≤ z → z ≤ s + δ → 0 ≤ earlyE z A := by
  have hξ : ξ ∈ Set.Ioo A B := by
    by_contra hn
    rw [redistMoved_off hn] at hW
    exact lt_irrefl _ hW
  have hA := redist_E_pos hs h.nonneg hξ.1.le (hξ.2.le.trans h.le_edge) hE
  have hc : ContinuousAt (fun z => earlyE z A) s :=
    (redist_continuousOn_E A).continuousAt (Ioi_mem_nhds hs)
  obtain ⟨δ, hδ, h'⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds hA))
  refine ⟨δ / 2, by linarith, fun z h1 h2 => (h' ?_).le⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### The curves -/

/-- A choice of the intervals at all times. -/
theorem redist_choice : ∃ A B : ℝ → ℝ,
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, RedistGood t (A t) (B t)) ∧
    (∀ t ∈ Set.Ico (0.45 : ℝ) 1, ∀ x ∈ Set.Ioo (A t) (B t), 0 < redistMoved t (A t) (B t) x) ∧
    (∀ t ≤ (0.45 : ℝ), A t = 0 ∧ B t = 0) ∧ A 1 = switchA ∧ B 1 = switchB := by
  have key : ∀ t : ℝ, ∃ p : ℝ × ℝ, (t ∈ Set.Ioc (0 : ℝ) 1 → RedistGood t p.1 p.2) ∧
      (t ∈ Set.Ico (0.45 : ℝ) 1 → ∀ x ∈ Set.Ioo p.1 p.2, 0 < redistMoved t p.1 p.2 x) ∧
      (t ≤ (0.45 : ℝ) → p.1 = 0 ∧ p.2 = 0) ∧ (t = 1 → p.1 = switchA ∧ p.2 = switchB) := by
    intro t
    rcases le_or_gt t 0.45 with h | h
    · refine ⟨(0, 0), fun ht => redist_good_trivial ht.1 fun y hy => redist_no_deficit ht.1 h hy.2,
        fun _ x hx => absurd (hx.1.trans hx.2) (lt_irrefl _), fun _ => ⟨rfl, rfl⟩, fun h1 => ?_⟩
      rw [h1] at h
      norm_num at h
    · by_cases h1 : t = 1
      · subst h1
        exact ⟨(switchA, switchB), fun _ => redist_good_one, fun h' => absurd h'.2 (lt_irrefl _),
          fun h' => absurd h (not_lt.2 h'), fun _ => ⟨rfl, rfl⟩⟩
      · by_cases ht : t ∈ Set.Icc (0.45 : ℝ) 1
        · obtain ⟨A, B, h2, h3⟩ := redist_exists ht
          exact ⟨(A, B), fun _ => h2, fun _ => h3, fun h' => absurd h (not_lt.2 h'),
            fun h' => absurd h' h1⟩
        · exact ⟨(0, 0), fun h' => absurd ⟨h.le, h'.2⟩ ht, fun h' => absurd ⟨h'.1, h'.2.le⟩ ht,
            fun _ => ⟨rfl, rfl⟩, fun h' => absurd h' h1⟩
  choose p h1 h2 h3 h4 using key
  exact ⟨fun t => (p t).1, fun t => (p t).2, h1, h2, h3, (h4 1 rfl).1, (h4 1 rfl).2⟩

/-- **The redistribution interval exists**, with all the properties listed in `Redistribution`. -/
theorem exists_redistribution : ∃ A B : ℝ → ℝ, Redistribution A B := by
  obtain ⟨A, B, hgood, hpos, hzero, hA1, hB1⟩ := redist_choice
  set W : ℝ → ℝ → ℝ := fun t => redistMoved t (A t) (B t) with hW
  have hWr : ∀ t x, redistributed A B t x = W t x := fun t x => rfl
  have hg : ∀ t ∈ Set.Icc (0.45 : ℝ) 1, RedistGood t (A t) (B t) := fun t ht =>
    hgood t ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2⟩
  have hW0 : ∀ t ≤ (0.45 : ℝ), ∀ x, W t x = 0 := by
    intro t ht x
    refine redistMoved_off fun hx => ?_
    rw [(hzero t ht).1, (hzero t ht).2] at hx
    linarith [hx.1, hx.2]
  have hWn : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x, 0 ≤ W t x := fun t ht => (hgood t ht).moved_nonneg
  -- continuity in time
  have hcont : ∀ x, ContinuousOn (fun t => W t x) (Set.Icc 0.45 1) := by
    intro x
    refine (LipschitzOnWith.of_dist_le_mul (K := 10) fun s hs v hv => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total s v with h | h
    · have h1 := redist_upper hs.1 h hv.2 (hg s hs) (hg v hv) x
      have h2 := redist_lower hs.1 h hv.2 (hg s hs) (hg v hv) x
      rw [abs_of_nonpos (sub_nonpos.2 h), abs_le]
      simp only [hW, NNReal.coe_ofNat]
      constructor <;> linarith
    · have h1 := redist_upper hv.1 h hs.2 (hg v hv) (hg s hs) x
      have h2 := redist_lower hv.1 h hs.2 (hg v hv) (hg s hs) x
      rw [abs_of_nonneg (sub_nonneg.2 h), abs_le]
      simp only [hW, NNReal.coe_ofNat]
      constructor <;> linarith
  -- the times up to `0.52`
  have m0 : MonotoneOn W (Set.Icc 0.45 0.52) := by
    have hmem : ∀ t ∈ Set.Icc (0.45 : ℝ) 0.52, t ∈ Set.Ico (0.45 : ℝ) 1 := fun t ht =>
      ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
    have hs52 : (0.52 : ℝ) ∈ Set.Icc (0.45 : ℝ) 0.52 := ⟨by norm_num, le_rfl⟩
    have hsq : ∀ t ∈ Set.Icc (0.45 : ℝ) 0.52, √0.45 ≤ √t := fun t ht => Real.sqrt_le_sqrt ht.1
    have hstar := redist_star (hg _ (Set.Ico_subset_Icc_self (hmem _ hs52))) (hpos _ (hmem _ hs52))
    have hB : ∀ t ∈ Set.Icc (0.45 : ℝ) 0.52, A t < B t → B t ≤ √0.45 := by
      intro t ht hAB
      by_contra hn
      push Not at hn
      obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hAB hn)
      have h1 := hpos t (hmem t ht) x ⟨(le_max_left _ _).trans_lt hx1, hx2⟩
      have h2 := redist_mono_early' (lt_of_lt_of_le (by norm_num) ht.1) ht.2
        (hg t (Set.Ico_subset_Icc_self (hmem t ht))) (hg _ (Set.Ico_subset_Icc_self (hmem _ hs52)))
        (fun h => (hstar h).trans (hsq t ht)) x
      rw [redistMoved_off (t := 0.52)] at h2
      · linarith
      · intro hx
        linarith [hstar (hx.1.trans hx.2), hx.2, (le_max_right (A t) √0.45).trans_lt hx1]
    intro s hs v hv hsv
    exact redist_mono_early' (lt_of_lt_of_le (by norm_num) hs.1) hsv
      (hg s (Set.Ico_subset_Icc_self (hmem s hs))) (hg v (Set.Ico_subset_Icc_self (hmem v hv)))
      fun h => (hB v hv h).trans (hsq s hs)
  -- local growth from a moved point with a positive tangent gap
  have hstep : ∀ u ∈ Set.Ico (0.45 : ℝ) 1, ∀ ξ, 0 < W u ξ → 0 < earlyE u ξ → ∀ t ≤ (1 : ℝ),
      ∃ δ, 0 < δ ∧ ∀ v, u ≤ v → v ≤ u + δ → v ≤ t → W u ≤ W v := by
    intro u hu ξ h1 h2 t ht
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    have hgu := hg u (Set.Ico_subset_Icc_self hu)
    obtain ⟨δ, hδ, h⟩ := redist_local hu0 hgu h1 h2
    exact ⟨δ, hδ, fun v h3 h4 h5 => redist_mono_late hu0 h3 hgu (hg v ⟨hu.1.trans h3, h5.trans ht⟩)
      fun z hz => h z hz.1 (hz.2.trans h4)⟩
  have m1 : MonotoneOn W (Set.Icc 0.52 0.6) := by
    refine redist_monotoneOn
      (fun x => (hcont x).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))) fun u hu hle => ?_
    obtain ⟨x₁, x₂, k1, k2, k3, k4, k5⟩ := check_noncontact_one
    have k6 := (hg 0.52 ⟨by norm_num, by norm_num⟩).pos_of_chord (by norm_num) k1 k2 k3 k4 k5
    exact hstep u ⟨le_trans (by norm_num) hu.1, hu.2.trans (by norm_num)⟩ 0.42
      (k6.trans_le (hle 0.42)) (check_tangent_one u ⟨hu.1, hu.2.le⟩) _ (by norm_num)
  have m2 : MonotoneOn W (Set.Icc 0.6 0.76) := by
    refine redist_monotoneOn
      (fun x => (hcont x).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))) fun u hu hle => ?_
    obtain ⟨x₁, x₂, k1, k2, k3, k4, k5⟩ := check_noncontact_two
    have k6 := (hg 0.6 ⟨by norm_num, by norm_num⟩).pos_of_chord (by norm_num) k1 k2 k3 k4 k5
    exact hstep u ⟨le_trans (by norm_num) hu.1, hu.2.trans (by norm_num)⟩ 0.403
      (k6.trans_le (hle 0.403)) (check_tangent_two u ⟨hu.1, hu.2.le⟩) _ (by norm_num)
  have m3 : MonotoneOn W (Set.Icc 0.76 1) := by
    refine redist_monotoneOn
      (fun x => (hcont x).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))) fun u hu _ => ?_
    have hu' : u ∈ Set.Ico (0.45 : ℝ) 1 := ⟨le_trans (by norm_num) hu.1, hu.2⟩
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    have hgu := hg u (Set.Ico_subset_Icc_self hu')
    refine hstep u hu' (switchA + 0.28 * (1 - u)) ?_ (check_tangent_three u hu) _ le_rfl
    have hanti := redist_antitone_of_convex (hgu.convex hu0) (hgu.envelope_nonneg
      (check_Q_nonneg u (Set.Ico_subset_Icc_self hu')))
      (by rw [earlyQ_edge hu0, hgu.zero_right le_rfl, sub_zero])
    have b1 := switchA_bounds
    have b2 := switchC_bounds
    have b3 := redist_edge_mono hu.1
    have b4 := switchD_bounds
    have h1 := hanti (a := switchA) (b := switchA + 0.28 * (1 - u))
      ⟨by linarith, by linarith⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith [hu.2])
    have h2 := check_value_near_one u hu
    have h3 := hgu.moved_nonneg switchA
    simp only at h1
    simp only [hW]
    linarith
  have m : MonotoneOn W (Set.Icc 0.45 1) := by
    have g : ∀ {p q r : ℝ}, p ≤ q → q ≤ r → MonotoneOn W (Set.Icc p q) →
        MonotoneOn W (Set.Icc q r) → MonotoneOn W (Set.Icc p r) := by
      intro p q r hpq hqr h1 h2
      have := h1.union_right h2 (isGreatest_Icc hpq) (isLeast_Icc hqr)
      rwa [Set.Icc_union_Icc_eq_Icc hpq hqr] at this
    exact g (by norm_num) (by norm_num) m0 (g (by norm_num) (by norm_num) m1
      (g (by norm_num) (by norm_num) m2 m3))
  refine ⟨A, B, fun t ht => (hgood t ht).nonneg, fun t ht => (hgood t ht).le,
    fun t ht => (hgood t ht).le_edge, fun t ht => (hgood t ht).mass,
    fun t ht => (hgood t ht).moment, fun t ht => (hgood t ht).gap_nonneg,
    fun t ht => (hzero t ht.2).1.trans (hzero t ht.2).2.symm, hA1, hB1, hWn, ?_, ?_⟩
  · intro s v hs hsv hv x
    rw [hWr, hWr]
    rcases le_or_gt s 0.45 with h | h
    · rw [hW0 s h]
      exact hWn v ⟨hs.trans_le hsv, hv⟩ x
    · exact m ⟨h.le, hsv.trans hv⟩ ⟨h.le.trans hsv, hv⟩ hsv x
  · intro s v hs hsv hv x
    rw [hWr, hWr]
    rcases le_or_gt s 0.45 with h | h
    · rcases le_or_gt v 0.45 with h' | h'
      · rw [hW0 s h, hW0 v h', sub_zero]
        exact redist_gauss_int_nonneg hs hsv x
      · have h1 := redist_le le_rfl h'.le hv (hg 0.45 ⟨le_rfl, by norm_num⟩) (hg v ⟨h'.le, hv⟩) x
        have h2 := hW0 0.45 le_rfl x
        have hc := (redist_continuousOn_gauss (f := fun _ => x) continuous_const).div_const 2
        have h3 := intervalIntegral.integral_add_adjacent_intervals
          (redist_integrable hc hs (show (0 : ℝ) < 0.45 by norm_num))
          (redist_integrable hc (show (0 : ℝ) < 0.45 by norm_num) (hs.trans_le hsv))
        have h4 := redist_gauss_int_nonneg hs h x
        rw [hW0 s h]
        simp only [hW] at h2 ⊢
        linarith
    · exact redist_le h.le hsv hv (hg s ⟨h.le, hsv.trans hv⟩) (hg v ⟨h.le.trans hsv, hv⟩) x

end AmericanPutPremiumCalibratedNearExpiry
