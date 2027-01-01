/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutPremiumCalibratedNearExpiry.EarlyChecksAux5

/-!
# Positivity of the potential on two boxes

`earlyQ t x > 0` for `0.45 ≤ t ≤ 0.9` and `0.325 ≤ x ≤ 0.43`, and for `0.9 ≤ t ≤ 1` and
`0.36 ≤ x ≤ 0.43`.
-/

@[expose] public section

namespace AmericanPutPremiumCalibratedNearExpiry

open MeasureTheory ProbabilityTheory Filter Topology

namespace Iv

theorem ck_comp_box_two : ckGrid (ckRowOk 80 26 8) 80 54 17 = true := by decide +kernel
theorem ck_comp_box_three : ckGrid (ckRowOk 100 36 6) 100 90 9 = true := by decide +kernel

end Iv

/-- `earlyQ t x > 0` for `0.45 ≤ t ≤ 0.9` and `0.325 ≤ x ≤ 0.43`. -/
theorem ck_earlyQ_pos_box {t x : ℝ} (h0 : 0.45 ≤ t) (h1 : t ≤ 0.9) (hx0 : 0.325 ≤ x)
    (hx1 : x ≤ 0.43) : 0 < earlyQ t x := by
  norm_num at h0 h1 hx0 hx1
  rcases le_total t (27 / 40) with h | h
  · exact Iv.ck_grid_sound (Iv.ck_rowOk_sound (by norm_num) 26 8) (by norm_num) _ _
      Iv.ck_comp_box_one t
      (by norm_num; linarith) (by norm_num; linarith) x (by norm_num; linarith)
        (by norm_num; linarith)
  · exact Iv.ck_grid_sound (Iv.ck_rowOk_sound (by norm_num) 26 8) (by norm_num) _ _
      Iv.ck_comp_box_two t
      (by norm_num; linarith) (by norm_num; linarith) x (by norm_num; linarith)
        (by norm_num; linarith)

/-- `earlyQ t x > 0` for `0.9 ≤ t ≤ 1` and `0.36 ≤ x ≤ 0.43`. -/
theorem ck_earlyQ_pos_box_late {t x : ℝ} (h0 : 0.9 ≤ t) (h1 : t ≤ 1) (hx0 : 0.36 ≤ x)
    (hx1 : x ≤ 0.43) : 0 < earlyQ t x := by
  norm_num at h0 hx0 hx1
  exact Iv.ck_grid_sound (Iv.ck_rowOk_sound (by norm_num) 36 6) (by norm_num) _ _
      Iv.ck_comp_box_three t
    (by norm_num; linarith) (by norm_num; linarith) x (by norm_num; linarith)
      (by norm_num; linarith)

end AmericanPutPremiumCalibratedNearExpiry
