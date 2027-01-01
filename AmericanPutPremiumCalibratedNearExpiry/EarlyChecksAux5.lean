/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.EarlyChecksAux4

/-!
# Verified positivity of the potential on boxes

A Boolean check that implies `earlyQ t x > 0` on a box, and its evaluation for `0.45 ≤ t ≤ 0.675`
and `0.325 ≤ x ≤ 0.4375`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

namespace Iv

/-- Enclosure of `earlyQ` on a box. -/
def ckBoxI (T X : Iv) : Iv := ((ckEarlyQI T.ckMid X.ckMid).sub
    ((ckEI T X.ckMid).mul (T.sub T.ckMid))).sub
  ((ckEarlyMI T X).mul (X.sub X.ckMid))

/-- `earlyQ > 0` is verified on a box. -/
def ckBoxOk (T X : Iv) : Bool := (ckPosB T && ckGB T X.ckMid) &&
  ((ckEarlyB T.ckMid X.ckMid && ckEarlyB T X) && decide (0 < (ckBoxI T X).lo))

theorem ck_boxOk_sound {T : Iv} {t : ℝ} (ht : T.Has t) (X : Iv) (h : ckBoxOk T X = true) (x : ℝ)
    (hx : X.Has x) : 0 < earlyQ t x := by
  simp only [ckBoxOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  have h0 : 0 < T.lo := by
    simp only [ckPosB, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1
  obtain ⟨s, z, hs, hz, e⟩ := ck_early_two_step h0 ht hx ht.ck_mem_midR hx.ck_mem_midR
  rw [e]
  exact (((ck_has_earlyQI (ck_has_mid T) (ck_has_mid X) h3).sub
      ((ck_has_eI hs (ck_has_mid X) h1 h2).mul
    (ht.sub (ck_has_mid T)))).sub ((ck_has_earlyMI ht hz h4).mul (hx.sub (ck_has_mid X)))).pos h5

/-- `earlyQ > 0` is verified for `t` in a cell and `x` in `n + 1` cells of width `1 / N` that start
at `i / N`, with bisections nested at most twice. -/
def ckRowOk (N i n : ℕ) (T : Iv) : Bool := ckGrid (ckBisect (ckBoxOk T) 2) N i n

theorem ck_rowOk_sound {N : ℕ} (hN : 0 < N) (i n : ℕ) (T : Iv) (h : ckRowOk N i n T = true) (t : ℝ)
    (ht : T.Has t) : ∀ x : ℝ, (i : ℝ) / N ≤ x → x ≤ ((i : ℝ) + n + 1) / N → 0 < earlyQ t x :=
  fun x h1 h2 => ck_grid_sound (ck_bisect_sound (ck_boxOk_sound ht) 2) hN n i h x h1 h2

theorem ck_comp_box_one : ckGrid (ckRowOk 80 26 8) 80 36 17 = true := by decide +kernel

end Iv

end AmericanPutPremiumCalibratedNearExpiry
