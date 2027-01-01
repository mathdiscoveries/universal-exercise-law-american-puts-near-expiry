# Formalization status

**No barrier remains. All 5 compared theorems are proved, with no cited hypothesis.**

The proofs are in `AmericanPutPremiumCalibratedNearExpiry/`. They contain no `sorry` and no `native_decide`, and depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. `Verify.lean` in that folder prints the axioms of the public theorems.

| # | Compared theorem | Status | Module of the final proof |
|---|---|---|---|
| 1 | `switch_equations_unique_root` | proved | `Root` |
| 2 | `exercise_law_well_defined` | proved | `Late` |
| 3 | `gaussian_optimal_value` | proved | `Main` |
| 4 | `gaussian_sharp_stability` | proved | `Main` |
| 5 | `calibrated_upper_exercise_law` | proved | `Main` |

## Results that Mathlib lacked

- **Strassen's martingale coupling theorem.** `strassen_kernel` proves it for finite measures on the line with finite first moments, equal masses, equal means and ordered call functions.
- **Càdlàg martingales with prescribed one-time laws.** `realise` builds one, with a stopping time, from a family of laws and marked sub-laws that satisfies `MarkFamily`.

## Outside the theorems

The package says nothing about the joint law of the stock, the smallest calibrated premium, the premium in the Black–Scholes model itself, or the largest premium at a fixed maturity beyond the bounds of the fifth theorem.
