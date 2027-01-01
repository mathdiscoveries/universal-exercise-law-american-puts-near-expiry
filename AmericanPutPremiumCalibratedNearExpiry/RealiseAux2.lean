/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.RealiseAux
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Martingale.Upcrossing

/-!
# Regularity of dyadic martingales

Almost every path of a martingale on the dyadic times is bounded and crosses each rational interval
upwards only a bounded number of times, by the maximal and the upcrossing inequality on the grids
`T k / 2 ^ n`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The grid point `T k / 2 ^ n`, stopped at `T`. -/
noncomputable def realiseGrid (T : ℝ) (n k : ℕ) : dyadicTimes T :=
  ⟨T * (min k (2 ^ n) : ℕ) / 2 ^ n, n, min k (2 ^ n), min_le_right _ _, rfl⟩

theorem realise_grid_mono {T : ℝ} (hT : 0 < T) (n : ℕ) : Monotone (realiseGrid T n) := by
  intro j k hjk
  have h : ((min j (2 ^ n) : ℕ) : ℝ) ≤ (min k (2 ^ n) : ℕ) := by
    exact_mod_cast min_le_min_right _ hjk
  change T * (min j (2 ^ n) : ℕ) / 2 ^ n ≤ T * (min k (2 ^ n) : ℕ) / 2 ^ n
  gcongr

theorem realise_grid_last (T : ℝ) (n : ℕ) : realiseGrid T n (2 ^ n) = realiseTop T := by
  apply Subtype.ext
  change T * ((min (2 ^ n) (2 ^ n) : ℕ) : ℝ) / 2 ^ n = T
  rw [min_self]
  push_cast
  field_simp

theorem realise_exists_grid {T : ℝ} (d : dyadicTimes T) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∃ k, k ≤ 2 ^ n ∧ realiseGrid T n k = d := by
  obtain ⟨t, n₀, k, hk, rfl⟩ := d
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h : k * 2 ^ j ≤ 2 ^ (n₀ + j) := by rw [pow_add]; gcongr
  refine ⟨k * 2 ^ j, h, Subtype.ext ?_⟩
  change T * ((min (k * 2 ^ j) (2 ^ (n₀ + j)) : ℕ) : ℝ) / 2 ^ (n₀ + j) = T * k / 2 ^ n₀
  rw [min_eq_left h]
  push_cast
  rw [pow_add]
  field_simp

/-- The filtration seen on the grid. -/
noncomputable def realiseGridFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ} (hT : 0 < T)
    (𝒢 : Filtration (dyadicTimes T) mΩ) (n : ℕ) : Filtration ℕ mΩ where
  seq k := 𝒢 (realiseGrid T n k)
  mono' _ _ h := 𝒢.mono (realise_grid_mono hT n h)
  le' _ := 𝒢.le _

theorem realise_grid_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℝ}
    (hT : 0 < T) {𝒢 : Filtration (dyadicTimes T) mΩ} {Y : dyadicTimes T → Ω → ℝ}
    (hY : Martingale Y 𝒢 P) (n : ℕ) :
    Martingale (fun k => Y (realiseGrid T n k)) (realiseGridFiltration hT 𝒢 n) P :=
  ⟨fun _ => hY.1 _, fun _ _ h => hY.2 _ _ (realise_grid_mono hT n h)⟩

/-- A chain of `m` upcrossings is seen by every fine grid. -/
theorem RealiseChain.le_upcrossingsBefore {T : ℝ} (hT : 0 < T) {Ω : Type*}
    {Y : dyadicTimes T → Ω → ℝ} {ω : Ω} {a b : ℝ} (hab : a < b) {l : ℝ} {m : ℕ} :
    ∀ {r : ℝ}, RealiseChain (fun d => Y d ω) a b m l r → ∃ n₀, ∀ n, n₀ ≤ n → ∀ N,
      r ≤ realiseGrid T n N →
        m ≤ upcrossingsBefore a b (fun k => Y (realiseGrid T n k)) N ω := by
  induction m with
  | zero => exact fun _ => ⟨0, fun _ _ _ _ => Nat.zero_le _⟩
  | succ m ih =>
    rintro r ⟨d, e, hc, hde, her, hd, he⟩
    obtain ⟨n₁, h₁⟩ := ih hc
    obtain ⟨n₂, h₂⟩ := realise_exists_grid d
    obtain ⟨n₃, h₃⟩ := realise_exists_grid e
    refine ⟨max n₁ (max n₂ n₃), fun n hn N hN => ?_⟩
    obtain ⟨i, -, rfl⟩ := h₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    obtain ⟨j, -, rfl⟩ := h₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have hij : i ≤ j := ((realise_grid_mono hT n).reflect_lt hde).le
    have hjN : j < N := (realise_grid_mono hT n).reflect_lt
      (Subtype.coe_lt_coe.1 (her.trans_le hN))
    have h := h₁ n ((le_max_left _ _).trans hn) i le_rfl
    have h' := upcrossingsBefore_lt_of_exists_upcrossing
      (f := fun k => Y (realiseGrid T n k)) (ω := ω) hab (le_refl i) hd hij he
    exact (Nat.succ_le_of_lt (h.trans_lt h')).trans (upcrossingsBefore_mono hab hjN ω)

theorem realise_mul_measure_liminf_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {A : ℕ → Set Ω} {r C : ℝ≥0∞} (h : ∀ n, r * P (A n) ≤ C) : r * P (liminf A atTop) ≤ C := by
  rw [liminf_eq_iSup_iInf_of_nat, Set.iSup_eq_iUnion, Monotone.measure_iUnion, ENNReal.mul_iSup]
  · refine iSup_le fun n => le_trans ?_ (h n)
    gcongr
    exact iInf₂_le n le_rfl
  · intro n m hnm
    exact le_iInf₂ fun i hi => iInf₂_le i (le_trans hnm hi)

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ}
  {𝒢 : Filtration (dyadicTimes T) mΩ} {Y : dyadicTimes T → Ω → ℝ}

theorem realise_ae_chains (hT : 0 < T) (hY : Martingale Y 𝒢 P) {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂P, ∃ m, ¬ RealiseChain (fun d => Y d ω) a b m 0 T := by
  set U : ℕ → Ω → ℕ := fun n =>
    upcrossingsBefore a b (fun k => Y (realiseGrid T n k)) (2 ^ n) with hU
  have hM := fun n => (realise_grid_martingale hT hY n).submartingale
  have hmeas : ∀ n, Measurable (U n) := fun n =>
    (hM n).stronglyAdapted.measurable_upcrossingsBefore hab
  have hint : ∀ n, Integrable (fun ω => (U n ω : ℝ)) P := fun n =>
    (hM n).stronglyAdapted.integrable_upcrossingsBefore hab
  set C : ℝ := (∫ ω, (Y (realiseTop T) ω - a)⁺ ∂P) / (b - a) with hC
  have hb : ∀ n, ∫⁻ ω, (U n ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal C := by
    intro n
    have h := (hM n).mul_integral_upcrossingsBefore_le_integral_pos_part a b (2 ^ n)
    rw [realise_grid_last, mul_comm, ← le_div_iff₀ (sub_pos.2 hab)] at h
    have h2 := ofReal_integral_eq_lintegral_ofReal (hint n) (.of_forall fun ω => Nat.cast_nonneg _)
    simp only [ENNReal.ofReal_natCast] at h2
    rw [← h2]
    exact ENNReal.ofReal_le_ofReal h
  have hf : ∫⁻ ω, liminf (fun n => (U n ω : ℝ≥0∞)) atTop ∂P ≤ ENNReal.ofReal C :=
    (lintegral_liminf_le fun n => measurable_from_top.comp (hmeas n)).trans
      (liminf_le_of_le (by isBoundedDefault) fun x hx => by
        obtain ⟨n, hn⟩ := hx.exists
        exact hn.trans (hb n))
  have hlt := ae_lt_top (.liminf fun n => measurable_from_top.comp (hmeas n))
    (hf.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hlt] with ω hω
  by_contra! hcon
  refine hω.ne (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_)
  obtain ⟨m, hm⟩ := exists_nat_ge r
  obtain ⟨n₀, hn₀⟩ := (hcon m).le_upcrossingsBefore hT hab
  refine le_trans (b := (m : ℝ≥0∞)) (by exact_mod_cast hm)
    (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have h : m ≤ U n ω := hn₀ n hn (2 ^ n) (by rw [realise_grid_last]; exact le_refl T)
  change (m : ℝ≥0∞) ≤ (U n ω : ℝ≥0∞)
  exact_mod_cast h

theorem realise_ae_bounded (hT : 0 < T) (hY : Martingale Y 𝒢 P) :
    ∀ᵐ ω ∂P, ∃ C, ∀ d, |Y d ω| ≤ C := by
  set A : ℝ≥0 → ℕ → Set Ω := fun r n =>
    {ω | (r : ℝ) ≤ (Finset.range (2 ^ n + 1)).sup' Finset.nonempty_range_add_one
      fun k => |Y (realiseGrid T n k) ω|} with hA
  have hsub : ∀ n, Submartingale (fun k ω => |Y (realiseGrid T n k) ω|)
      (realiseGridFiltration hT 𝒢 n) P := fun n => by
    have h := realise_grid_martingale hT hY n
    exact h.submartingale.sup h.neg.submartingale
  set C : ℝ≥0∞ := ENNReal.ofReal (∫ ω, |Y (realiseTop T) ω| ∂P) with hC
  have hle : ∀ r n, r * P (A r n) ≤ C := by
    intro r n
    refine (maximal_ineq (hsub n) (fun _ _ => abs_nonneg _) (ε := r) (2 ^ n)).trans ?_
    simp only [realise_grid_last]
    exact ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hY.integrable _).abs
      (.of_forall fun _ => abs_nonneg _))
  have hsup : ∀ (d : dyadicTimes T) (r : ℝ≥0) ω, (r : ℝ) < |Y d ω| → ∀ᶠ n in atTop, ω ∈ A r n := by
    intro d r ω h
    obtain ⟨n₀, hn₀⟩ := realise_exists_grid d
    filter_upwards [eventually_ge_atTop n₀] with n hn
    obtain ⟨k, hk, rfl⟩ := hn₀ n hn
    exact h.le.trans (Finset.le_sup' (fun k => |Y (realiseGrid T n k) ω|)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
  have hlim : ∀ r : ℝ≥0, r * P {ω | ∃ d, (r : ℝ) < |Y d ω|} ≤ C := by
    intro r
    have h1 : {ω | ∃ d, (r : ℝ) < |Y d ω|} ⊆ liminf (A r) atTop := by
      rintro ω ⟨d, hd⟩
      rw [mem_liminf_iff_eventually_mem]
      exact hsup d r ω hd
    calc r * P {ω | ∃ d, (r : ℝ) < |Y d ω|} ≤ r * P (liminf (A r) atTop) := by gcongr
      _ ≤ C := realise_mul_measure_liminf_le (hle r)
  rw [ae_iff]
  by_contra hne
  have hmono : ∀ r : ℝ≥0, {ω | ¬∃ C, ∀ d, |Y d ω| ≤ C} ⊆ {ω | ∃ d, (r : ℝ) < |Y d ω|} := by
    intro r ω h
    by_contra! hcon
    exact h ⟨r, fun d => not_lt.1 fun hd => hcon ⟨d, hd⟩⟩
  have hall : ∀ r : ℝ≥0, r * P {ω | ¬∃ C, ∀ d, |Y d ω| ≤ C} ≤ C := fun r =>
    (mul_le_mul_right (measure_mono (hmono r)) _).trans (hlim r)
  have hfin : C / P {ω | ¬∃ C, ∀ d, |Y d ω| ≤ C} ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hfin
  refine hn.not_ge ?_
  rw [ENNReal.le_div_iff_mul_le (.inl hne) (.inl (measure_ne_top _ _))]
  exact_mod_cast hall n

/-- Almost every path of a dyadic martingale is regular. -/
theorem realise_ae_regular (hT : 0 < T) (hY : Martingale Y 𝒢 P) :
    ∀ᵐ ω ∂P, RealiseRegular fun d => Y d ω := by
  have h : ∀ᵐ ω ∂P, ∀ a b : ℚ, a < b → ∃ m, ¬ RealiseChain (fun d => Y d ω) a b m 0 T := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hab : a < b
    · filter_upwards [realise_ae_chains hT hY (a := a) (b := b) (by exact_mod_cast hab)] with ω h _
      exact h
    · exact .of_forall fun _ h => absurd h hab
  filter_upwards [h, realise_ae_bounded hT hY] with ω h1 h2
  exact ⟨h2, h1⟩

end

end AmericanPutPremiumCalibratedNearExpiry
