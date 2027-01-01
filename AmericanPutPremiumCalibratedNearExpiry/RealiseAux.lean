/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.Curves
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Paths on the dyadic times

A bounded function on the dyadic times with finitely many upcrossings of every rational interval
has one-sided limits along the dyadic times at every point. For `T > 0` its right limits, with its
own value at `T`, form a càdlàg function on `[0, T]`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Dyadic times -/

theorem realise_countable_dyadic (T : ℝ) : (dyadicTimes T).Countable := by
  have h : dyadicTimes T ⊆ Set.range fun p : ℕ × ℕ => T * (p.2 : ℝ) / 2 ^ p.1 := by
    rintro t ⟨n, k, -, rfl⟩
    exact ⟨(n, k), rfl⟩
  exact (Set.countable_range _).mono h

instance realise_countable (T : ℝ) : Countable (dyadicTimes T) :=
  (realise_countable_dyadic T).to_subtype

theorem realise_dyadic_mem {T : ℝ} (hT : 0 < T) (d : dyadicTimes T) :
    (d : ℝ) ∈ Set.Icc 0 T := by
  obtain ⟨t, n, k, hk, rfl⟩ := d
  have hk' : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  change T * k / 2 ^ n ≤ T
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hk' hT.le

/-- The last dyadic time `T`. -/
def realiseTop (T : ℝ) : dyadicTimes T := ⟨T, 0, 1, by simp, by simp⟩

theorem realise_le_top {T : ℝ} (hT : 0 < T) (d : dyadicTimes T) : d ≤ realiseTop T :=
  (realise_dyadic_mem hT d).2

theorem realise_exists_between {T : ℝ} (hT : 0 < T) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ T) : ∃ d : dyadicTimes T, s < d ∧ (d : ℝ) < t := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / (t - s)) (one_lt_two (α := ℝ))
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hstep : T / 2 ^ n < t - s := by
    rw [div_lt_iff₀ (sub_pos.2 hst)] at hn
    rw [div_lt_iff₀ h2]
    linarith
  have hx : 0 ≤ s * 2 ^ n / T := by positivity
  have h1 := Nat.lt_floor_add_one (s * 2 ^ n / T)
  have h3 := Nat.floor_le hx
  set k := ⌊s * 2 ^ n / T⌋₊
  rw [div_lt_iff₀ hT] at h1
  rw [le_div_iff₀ hT] at h3
  have h4 : s < T * ((k + 1 : ℕ) : ℝ) / 2 ^ n := by
    rw [lt_div_iff₀ h2]; push_cast; linarith
  have h5 : T * ((k + 1 : ℕ) : ℝ) / 2 ^ n < t := by
    have : T * ((k + 1 : ℕ) : ℝ) / 2 ^ n = k * T / 2 ^ n + T / 2 ^ n := by push_cast; ring
    rw [this]
    have : k * T / 2 ^ n ≤ s := by rwa [div_le_iff₀ h2]
    linarith
  refine ⟨⟨_, n, k + 1, ?_, rfl⟩, h4, h5⟩
  have h6 : T * ((k + 1 : ℕ) : ℝ) / 2 ^ n < T := h5.trans_le ht
  rw [div_lt_iff₀ h2] at h6
  have h7 : ((k + 1 : ℕ) : ℝ) < 2 ^ n := lt_of_mul_lt_mul_left h6 hT.le
  exact_mod_cast h7.le

/-- The dyadic times strictly after `t`, near `t`. -/
def realiseRight (T t : ℝ) : Filter (dyadicTimes T) := comap (fun d => (d : ℝ)) (𝓝[>] t)

/-- The dyadic times strictly before `t`, near `t`. -/
def realiseLeft (T t : ℝ) : Filter (dyadicTimes T) := comap (fun d => (d : ℝ)) (𝓝[<] t)

theorem realise_right_basis (T t : ℝ) :
    (realiseRight T t).HasBasis (fun s : ℝ => t < s) fun s => {d | (d : ℝ) ∈ Set.Ioo t s} :=
  (nhdsGT_basis t).comap _

theorem realise_left_basis (T t : ℝ) :
    (realiseLeft T t).HasBasis (fun s : ℝ => s < t) fun s => {d | (d : ℝ) ∈ Set.Ioo s t} :=
  (nhdsLT_basis t).comap _

theorem realise_right_neBot {T t : ℝ} (hT : 0 < T) (h0 : 0 ≤ t) (ht : t < T) :
    (realiseRight T t).NeBot := by
  rw [(realise_right_basis T t).neBot_iff]
  intro s hs
  obtain ⟨d, h1, h2⟩ := realise_exists_between hT h0 (lt_min hs ht) (min_le_right _ _)
  exact ⟨d, h1, h2.trans_le (min_le_left _ _)⟩

instance realise_right_countable (T t : ℝ) : (realiseRight T t).IsCountablyGenerated := by
  unfold realiseRight; infer_instance

/-! ### Upcrossing chains -/

/-- `m` successive upcrossings, from below `a` to above `b`, at dyadic times in `[l, r)`. -/
def RealiseChain {T : ℝ} (y : dyadicTimes T → ℝ) (a b : ℝ) : ℕ → ℝ → ℝ → Prop
  | 0, l, r => l ≤ r
  | m + 1, l, r => ∃ d e : dyadicTimes T, RealiseChain y a b m l d ∧ d < e ∧ (e : ℝ) < r ∧
      y d < a ∧ b < y e

theorem RealiseChain.mono_right {T : ℝ} {y : dyadicTimes T → ℝ} {a b l r r' : ℝ} {m : ℕ}
    (h : RealiseChain y a b m l r) (hr : r ≤ r') : RealiseChain y a b m l r' := by
  cases m with
  | zero => exact le_trans h hr
  | succ m =>
    obtain ⟨d, e, h1, h2, h3, h4⟩ := h
    exact ⟨d, e, h1, h2, h3.trans_le hr, h4⟩

theorem RealiseChain.mono_left {T : ℝ} {y : dyadicTimes T → ℝ} {a b l l' : ℝ} (hl : l' ≤ l)
    {m : ℕ} : ∀ {r : ℝ}, RealiseChain y a b m l r → RealiseChain y a b m l' r := by
  induction m with
  | zero => exact fun {r} h => le_trans hl h
  | succ m ih =>
    rintro r ⟨d, e, h1, h2⟩
    exact ⟨d, e, ih h1, h2⟩

theorem RealiseChain.prepend {T : ℝ} {y : dyadicTimes T → ℝ} {a b l u : ℝ} {d e : dyadicTimes T}
    (hl : l ≤ d) (hde : d < e) (heu : (e : ℝ) < u) (hd : y d < a) (he : b < y e) {m : ℕ} :
    ∀ {r : ℝ}, RealiseChain y a b m u r → RealiseChain y a b (m + 1) l r := by
  induction m with
  | zero => exact fun {r} h => ⟨d, e, hl, hde, heu.trans_le h, hd, he⟩
  | succ m ih =>
    rintro r ⟨d', e', h1, h2⟩
    exact ⟨d', e', ih h1, h2⟩

/-- A path on the dyadic times that is bounded and crosses each rational interval upwards only a
bounded number of times. -/
structure RealiseRegular {T : ℝ} (y : dyadicTimes T → ℝ) : Prop where
  bounded : ∃ C, ∀ d, |y d| ≤ C
  chains : ∀ a b : ℚ, a < b → ∃ m, ¬ RealiseChain y a b m 0 T

theorem RealiseRegular.exists_right {T : ℝ} {y : dyadicTimes T → ℝ}
    (h : RealiseRegular y) {t : ℝ} (h0 : 0 ≤ t) (ht : t < T) :
    ∃ x, Tendsto y (realiseRight T t) (𝓝 x) := by
  obtain ⟨C, hC⟩ := h.bounded
  refine tendsto_of_no_upcrossings (s := Set.range ((↑) : ℚ → ℝ))
    Rat.isDenseEmbedding_coe_real.dense ?_
    ⟨C, eventually_map.2 (.of_forall fun d => (abs_le.1 (hC d)).2)⟩
    ⟨-C, eventually_map.2 (.of_forall fun d => (abs_le.1 (hC d)).1)⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨h1, h2⟩
  rw [(realise_right_basis T t).frequently_iff] at h1 h2
  obtain ⟨m, hm⟩ := h.chains a b (by exact_mod_cast hab)
  have key : ∀ m : ℕ, ∃ l, t < l ∧ RealiseChain y a b m l T := by
    intro m
    induction m with
    | zero => exact ⟨T, ht, le_refl T⟩
    | succ m ih =>
      obtain ⟨u, hu, hc⟩ := ih
      obtain ⟨e, he, he'⟩ := h2 u hu
      obtain ⟨d, hd, hd'⟩ := h1 e he.1
      exact ⟨d, hd.1, hc.prepend le_rfl hd.2 he.2 hd' he'⟩
  obtain ⟨l, hl, hc⟩ := key m
  exact hm (RealiseChain.mono_left (h0.trans hl.le) hc)

theorem RealiseRegular.exists_left {T : ℝ} {y : dyadicTimes T → ℝ}
    (h : RealiseRegular y) {t : ℝ} (h0 : 0 < t) (ht : t ≤ T) :
    ∃ x, Tendsto y (realiseLeft T t) (𝓝 x) := by
  obtain ⟨C, hC⟩ := h.bounded
  refine tendsto_of_no_upcrossings (s := Set.range ((↑) : ℚ → ℝ))
    Rat.isDenseEmbedding_coe_real.dense ?_
    ⟨C, eventually_map.2 (.of_forall fun d => (abs_le.1 (hC d)).2)⟩
    ⟨-C, eventually_map.2 (.of_forall fun d => (abs_le.1 (hC d)).1)⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨h1, h2⟩
  rw [(realise_left_basis T t).frequently_iff] at h1 h2
  obtain ⟨m, hm⟩ := h.chains a b (by exact_mod_cast hab)
  have key : ∀ m : ℕ, ∃ r, r < t ∧ RealiseChain y a b m 0 r := by
    intro m
    induction m with
    | zero => exact ⟨0, h0, le_refl 0⟩
    | succ m ih =>
      obtain ⟨r, hr, hc⟩ := ih
      obtain ⟨d, hd, hd'⟩ := h1 r hr
      obtain ⟨e, he, he'⟩ := h2 d hd.2
      obtain ⟨r', hr1, hr2⟩ := exists_between he.2
      exact ⟨r', hr2, d, e, hc.mono_right hd.1.le, he.1, hr1, hd', he'⟩
  obtain ⟨r, hr, hc⟩ := key m
  exact hm (hc.mono_right (hr.le.trans ht))

/-! ### The path of right limits -/

/-- The right limit of `y` along the dyadic times at `t < T`, and `y T` at later times. -/
noncomputable def realisePath {T : ℝ} (y : dyadicTimes T → ℝ) (t : ℝ) : ℝ :=
  open scoped Classical in
  if t < T then limUnder (realiseRight T t) y else y (realiseTop T)

theorem realise_path_top {T : ℝ} (y : dyadicTimes T → ℝ) :
    realisePath y T = y (realiseTop T) := ite_eq_right (lt_irrefl T)

theorem RealiseRegular.tendsto_path {T : ℝ} {y : dyadicTimes T → ℝ}
    (h : RealiseRegular y) {t : ℝ} (h0 : 0 ≤ t) (ht : t < T) :
    Tendsto y (realiseRight T t) (𝓝 (realisePath y t)) := by
  rw [realisePath, ite_eq_left ht]
  exact tendsto_nhds_limUnder (h.exists_right h0 ht)

theorem RealiseRegular.path_mem {T : ℝ} (hT : 0 < T) {y : dyadicTimes T → ℝ}
    (h : RealiseRegular y) {p q u : ℝ} {C : Set ℝ} (hC : IsClosed C)
    (hy : ∀ d : dyadicTimes T, p < d → (d : ℝ) < q → y d ∈ C)
    (h0 : 0 ≤ u) (hu : u < T) (hpu : p ≤ u) (huq : u < q) : realisePath y u ∈ C := by
  have := realise_right_neBot hT h0 hu
  refine hC.mem_of_tendsto (h.tendsto_path h0 hu) ?_
  filter_upwards [(realise_right_basis T u).mem_of_mem huq] with d hd
  exact hy d (hpu.trans_lt hd.1) hd.2

theorem RealiseRegular.isCadlag {T : ℝ} (hT : 0 < T) {y : dyadicTimes T → ℝ}
    (h : RealiseRegular y) : IsCadlag fun t : Set.Icc (0 : ℝ) T => realisePath y t := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rcases t.2.2.lt_or_eq with ht | ht
    · refine (closed_nhds_basis (realisePath y t)).tendsto_right_iff.2 ?_
      rintro C ⟨hC, hC'⟩
      obtain ⟨s, hs, hs'⟩ := (realise_right_basis T t).mem_iff.1 (h.tendsto_path t.2.1 ht hC)
      have hU : Set.Ioo (t : ℝ) (min s T) ∈ 𝓝[>] (t : ℝ) := Ioo_mem_nhdsGT (lt_min hs ht)
      have hcoe : Tendsto ((↑) : Set.Icc (0 : ℝ) T → ℝ) (𝓝[>] t) (𝓝[>] (t : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_subtype_val.tendsto t |>.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun u hu => hu)
      filter_upwards [hcoe hU] with u hu
      exact h.path_mem hT hC' (fun d h1 h2 => hs' ⟨h1, h2⟩) u.2.1
        (hu.2.trans_le (min_le_right _ _)) hu.1.le (hu.2.trans_le (min_le_left _ _))
    · have : Set.Ioi t = ∅ := by
        ext u
        simp only [Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
        exact Subtype.coe_le_coe.1 (u.2.2.trans ht.ge)
      rw [ContinuousWithinAt, this, nhdsWithin_empty]
      exact tendsto_bot
  · rcases t.2.1.lt_or_eq with ht | ht
    · obtain ⟨x, hx⟩ := h.exists_left ht t.2.2
      refine ⟨x, (closed_nhds_basis x).tendsto_right_iff.2 ?_⟩
      rintro C ⟨hC, hC'⟩
      obtain ⟨s, hs, hs'⟩ := (realise_left_basis T t).mem_iff.1 (hx hC)
      have hU : Set.Ioo s (t : ℝ) ∈ 𝓝[<] (t : ℝ) := Ioo_mem_nhdsLT hs
      have hcoe : Tendsto ((↑) : Set.Icc (0 : ℝ) T → ℝ) (𝓝[<] t) (𝓝[<] (t : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_subtype_val.tendsto t |>.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun u hu => hu)
      filter_upwards [hcoe hU] with u hu
      exact h.path_mem hT hC' (fun d h1 h2 => hs' ⟨h1, h2⟩) u.2.1
        (hu.2.trans_le t.2.2) hu.1.le hu.2
    · have : Set.Iio t = ∅ := by
        ext u
        simp only [Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
        exact Subtype.coe_le_coe.1 (ht.ge.trans u.2.1)
      exact ⟨0, by rw [this, nhdsWithin_empty]; exact tendsto_bot⟩

end AmericanPutPremiumCalibratedNearExpiry
