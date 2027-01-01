# How the Lean proof follows the written proof

The five main theorems of `Challenge.lean` are proved in `AmericanPutPremiumCalibratedNearExpiry/`. No cited result is assumed. Where the written proof cites Strassen's coupling theorem, the library proves the case that it needs.

This file goes through `proof.md` from start to end. In the tables **proved** means that the named theorems state the written step. **Replaced** means that Lean takes another route, or proves a different statement that is enough. The last column then says what Lean proves. Theorem names omit the namespace `AmericanPutPremiumCalibratedNearExpiry`.

Notation: `a, b, c, d` are `switchA`, `switchB`, `switchC`, `switchD`. `S` is `lateHorizon`, `η` is `tangencyRoot`, `h` is `lateRate`, `R` is `upperEdge`, `L` is `lowerEdge`, `m_*` is `massLaw`, `p_t` is `gaussDensity t`, and `F` and `C` are `exerciseLaw` and `exerciseValue`. `call m k` is `∫ (y - k)⁺ dm(y)`.

## Where the routes differ

1. **Redistribution.** The written proof differentiates the endpoints `A(t), B(t)` in time and uses the resulting density identity. Lean never differentiates them. It works with the potential `Q(t, ·)`, whose second derivative is `D_t`, and shows that `Q` minus the moved potential is the greatest convex minorant of `Q`. Comparing minorants at two times gives growth in time.
2. **Convex order between two times.** The written identity for the call functions is replaced by two inequalities. For each strike `k ≥ 0` the potential `U_t(k)` and the difference between the call function of `N(0, t)` and `U_t(k)` are both nondecreasing in `t` on `[0, S]`.
3. **Marked steps.** The written proof shows that `β = α_v - ∫ J` is nonnegative. Lean proves the equivalent bound that the newly marked density is at most `α_v`, for steps of length at most `1/20`.
4. **Strassen's theorem** is proved on the line for finite measures with finite first moments, by maximising `∫ √(1 + y²)` over a compact set of couplings.
5. **Dual function.** `V` is written as `λ(t) (R(t) - y)⁺ + ∫_t^S λ'(z) (L(z) - y)⁺ dz` instead of through `ψ`.
6. **Upper bound.** The limit over partitions is replaced by uniform grids with an explicit error.
7. **Sharpness** uses delays that start at `s₀ = 1/2` and tests the discrepancy at `1/2 + h/2`.
8. **Arithmetic.** The interval arithmetic runs in the Lean kernel in units of `2⁻⁶⁴`. The sign tests and the decimal bounds for `C` use other certificates than `verify.py`.

## The Gaussian problem in loss coordinates

| Written step | Status | Lean |
|---|---|---|
| `Y_t = -√S W_{t/S}`, and `S J` is the integral over `[0, S]` of the marked mass | proved | `glue_reward` is the identity for the reward. `glue_marked` shows that an affine image of a calibrated martingale with increasing adapted marks is a marked model. The substitution is part of the proof of `gauss_upper` |

## Parameters and Section 1: the two boundaries and the early density

| Written step | Status | Lean |
|---|---|---|
| For `u < 1` the tangency equation has exactly one root `v > 1` | proved | `late_exists_root`, `late_root_unique`. `late_root_eq` identifies it with `η(u)`. The written proof takes `0 ≤ u < 1` |
| `η' = (uv - 1)/(v² - 1) < 0` and `uv < 1` | proved | `late_hasDerivAt_root`, `late_root_deriv_neg`, `late_mul_root_lt`, for `u < 1` |
| `η(a) = b` | proved | `late_root_switchA` |
| `t(u)` is a decreasing bijection from `[0, a]` to `[1, S]` | proved | `exercise_law_well_defined` |
| `R` is increasing and `R(t) > √t` | proved | `upperEdge_monotoneOn` (nondecreasing on `[0, S]`), `exists_edgeSlope` (positive slope on `[1, S]`), `sqrt_lt_upperEdge` on `[0, S]`. Before time `1` the slope is `d > 0` |
| The tangent to `p_t` at `R(t)` passes through `(L(t), p_t(L(t)))` | proved | `tangent_lowerEdge`, for `1 ≤ t ≤ S` |
| The general chord test up to the tangency point | replaced | Only one case is needed after time `1`: `primal_tangent_le` says that `p_t` is at least its tangent at `R(t)` on `[L(t), R(t)]`. Before time `1` chords of `Q(t, ·)` are used, see Section 2 |
| The frozen density `q`, the tentative density and its nonnegative entry density (1) | replaced | `frozenDensity` gives the early `q`. On `[0, S]` the tentative density is `primalBeta q`, for a `q` with `PrimalFrozen q`: it agrees with `frozenDensity` up to `b` and with `p_t` at `R(t)` for `0 < t ≤ S`. For such `q`, `primal_beta_mono` says that `primalBeta q` does not decrease in time on `[0, S]`. No time derivative is taken |
| `φ(z) = e^{-2cd} φ(w)` | proved | `stdPdf_edge` |
| The closed forms (2) for `P_t = ∫ q` and `N_t = ∫ y q` | replaced | `lineMass`, `frozenMass`, `frozenMoment` are defined by the closed forms. `hasDerivAt_frozenMass` and `hasDerivAt_frozenMoment` say that `frozenMass ((x - c)/d)` and `frozenMoment ((x - c)/d)` have the `x`-derivatives `q(x)` and `x q(x)`. Both functions vanish for `x ≤ c` |
| The derivatives of `B_t, P_t, N_t` and their zero limits at `0` | proved | `hasDerivAt_lineMass`, `hasDerivAt_frozenMass_pos`, `hasDerivAt_frozenMoment_pos` for `t > 0`, and the limits `tendsto_lineMass`, `tendsto_frozenMass`, `tendsto_frozenMoment` as `t ↓ 0` |
| `M` and `Q` as integrals of `D_t` | replaced | `earlyM` and `earlyQ` are closed forms. For `t > 0`, `hasDerivAt_earlyM` and `hasDerivAt_earlyQ` give the `x`-derivatives `-D_t(x)` and `-M(t, x)`, and `earlyM_edge` and `earlyQ_edge` give the value `0` at `R(t)` |
| The root equations are (3) | proved in the direction used | `ck_earlyM_one`, `ck_earlyQ_one`, `late_root_switchA` |

### The sign tests

| Written step | Status | Lean |
|---|---|---|
| The deficit set `D_t < 0` is empty or an interval in `(c, √t)` | replaced | `redist_deficit_between`: between two deficits below `R(t)` there are only deficits. The proof uses the signs of a cubic (`redist_cubic`), not concavity of `f`. `redist_c_lt` and `redist_deficit_sq` give `c < y` and `y² < t` at a deficit `y ≤ R(t)` |
| Deficits persist | proved | `redist_persist` |
| No deficit for `t ≤ 0.4` | proved, for `0 < t ≤ 0.45` | `redist_no_deficit`, from the kernel check `check_no_deficit` at time `0.45` |
| First part of (4): `∫_0^x D_t > 0` | replaced | `check_centre` gives `Φ(x) - 1/2 ≥ ∫ q` over `(c, x)` at time `1`, not strictly, for `0 ≤ x ≤ b`. From it `redist_tangent_zero` derives that the tangent to `Q(t, ·)` at `0` lies below `Q(t, ·)` on `[0, R(t)]`, for `0 < t ≤ 1` |
| Second part of (4): `Q(t, x) > 0` | replaced | `check_Q_nonneg` gives `Q(t, x) ≥ 0`, not strictly, for `0.45 ≤ t ≤ 1` and `0 ≤ x ≤ R(t)` |
| The time derivative (5) of `Q` | proved | `hasDerivAt_earlyQ_time`: the derivative is `-earlyE t x`, and `earlyE` is half the tangent at `R(t)` minus half of `p_t` |
| The curve `x_0(t)` of critical points | replaced | Not used. The sign of `earlyE` is found along a few fixed lines, see Section 8 |

## Section 2: the redistribution interval

| Written step | Status | Lean |
|---|---|---|
| Existence of the balanced interval (6) | replaced | `redist_exists` for `0.45 ≤ t ≤ 1`, `redist_good_trivial` when there is no deficit, `redist_good_one` for `(a, b)` at time `1`. Lean proves `0 ≤ A ≤ B ≤ R(t)`, the two balance equations, and `D_t ≥ 0` on `(0, R(t))` outside `(A, B)`. The strict inequalities of (6) are not stated |
| Uniqueness of the balanced pair | replaced | `RedistGood.convex` and `RedistGood.envelope`: `Q(t, ·)` minus the moved potential is convex and is the greatest convex minorant of `Q(t, ·)` on `[0, R(t)]`. So the moved potential does not depend on the choice of the interval |
| Differentiable endpoints, coalescence, the endpoint equations (7), expansion of the intervals | replaced | `exists_redistribution`: for `0 < s ≤ v ≤ 1` the moved potential does not decrease from `s` to `v`, and grows at most by the integral of `p_z / 2` over `[s, v]`. Its parts are `redist_mono_early'` and `redist_mono_late` (each under a condition on the intervals), `redist_monotoneOn` (continuation in time) and `redist_le` (for `s ≥ 0.45`) |
| `0 ≤ α_t ≤ p_t` | proved | `primal_alpha_nonneg`, `primal_alpha_le` for `t > 0` |
| The mass of `α_t` is `F(t/S)` | proved | `primal_alpha_mass_eq` with `exerciseLaw_eq_massLaw` |
| `L' < 0` and its formula | proved | `hasDerivWithinAt_lowerEdge`, `late_lowerEdge_slope_neg`, for `1 ≤ t ≤ S` |
| The density identity (8) and the call identity (9) | replaced | `primalU` is the difference of the call functions of `α_t` and of the tentative density. For strikes `k ≥ 0` and `0 ≤ s ≤ v ≤ S`, `primal_step` gives `0 ≤ U_v(k) - U_s(k) ≤ call N(0, v) k - call N(0, s) k`. `primal_U_strike_zero` gives `U_t(0) = 0` for `t ≤ S`, so the two first moments agree |
| `m_*' = -p_t'(R(t))/2`, a bounded rate | proved | `hasDerivAt_massLaw` on `(0, S)` with the value `R p_t(R) / (2t)`. `massLaw_sub` integrates it on `[0, S]`, and `massLaw_lipschitz` gives the bound. The form `∫ J_t` is not used |

## Section 3: realising the prescribed exercise

| Written step | Status | Lean |
|---|---|---|
| `β ≥ 0` on fine partitions | proved | `primal_incr_le`, for `0 ≤ s ≤ v ≤ S` with `v - s ≤ 1/20` |
| For `0 ≤ s ≤ v ≤ S` with `v - s ≤ 1/20`, both groups defined at `s` increase in convex order before the new marks `J` are assigned at `v` | proved | Field `step` of `MarkFamily`, for the normal laws in `primal_markFamily` |
| Strassen's coupling theorem (cited in the written proof) | proved | `strassen_kernel`, for finite measures on the line with finite first moments, equal masses, equal means and ordered call functions |
| One step with old marks kept and new marks added | proved | `dyadic_step` |
| Finite chains and the limit on the dyadic times | proved | `exists_dyadicChain`, `dyadic_limit`, `exists_dyadic`. The partition points are `T k / 2^n`, not a separate bisection of `[0, 1]` and `[1, S]` |
| One-sided limits of almost all paths, càdlàg extension | proved | `realise_ae_regular`, `RealiseRegular.isCadlag` |
| Prescribed laws, marked masses, sign, martingale property and usual conditions after the extension | proved | `RealiseData.hasLaw`, `RealiseData.measure_mark`, `RealiseData.ae_nonneg`, `RealiseData.martingale_path`, `RealiseData.usual`. The laws at all times come from weak continuity. Lean does not state that the values at the partition points are unchanged |
| The first mark is a stopping time, and the pair has the prescribed marked masses | proved | `realise`, for every `MarkFamily` |
| An admissible pair whose stop has distribution function `F` | proved | `gauss_optimiser`, which also gives its reward `C` |

## Section 4: a supporting convex function

| Written step | Status | Lean |
|---|---|---|
| `1.37 < η < 1.59` on `[0, a]` | proved | `late_root_bounds` |
| `R'` is positive and strictly decreasing on the late phase, and `R'(1+) < d` | replaced | `exists_edgeSlope` gives a positive, nonincreasing slope with `R'(1) < d`. Strict decrease is not needed |
| The equation (10) for `λ`, and `λ` increasing | replaced | `dual_ode` gives the solution on the late phase with `λ R' < 1`. `exists_dualSlope` gives `λ ≥ 1/d` and `lamC ≥ 0` on `[1, S]`, with `λ' = lamC` on `(1, S)` |
| `ψ`, `V`, convexity, the kink at `R(t)` and the bounds on `g` | replaced | `dualV` is the integral formula above. `DualSlope.certificate` proves the fields of `DualCertificate`: `V ≥ 0`, `V - (1/d)(y - R(t))⁺` convex, a Lipschitz bound in `y`, `0 ≤ g ≤ 1`, `g` nondecreasing in `y`, `g = 0` for `y ≤ 0`, `g = 1` above `R(t)`, and `V(v, y) - V(s, y) ≥ ∫_s^v (1 - g(z, y)) dz` for `0 ≤ s ≤ v ≤ S`. The kink used is `1/d`, not `λ(t)` |
| The dual inequality (11) as a limit over partitions | replaced | `upper_value_step` for one step and `upper_grid_bound` for the uniform grid with `N` steps, with an explicit error |
| The equality (12) | proved | Field `value` of `DualCertificate`, in `exists_dual`. It is computed from the closed forms |
| The value `∫_0^S m_* = S C` | proved | `integral_massLaw`, from `dual_integral_massLaw_early` and `dual_integral_massLaw_late` |
| Optimality of `C` | proved | `gauss_upper`, `gaussian_optimal_value` |

## Section 5: a quantitative consequence of the upper bound

| Written step | Status | Lean |
|---|---|---|
| The regularity assumption (13) | replaced | Field `increment` of `LawsClose`, an inequality for the increments of capped calls at the moving edge. `laws_increment` derives it from bounds on the strike derivative of the rate |
| (13) in the Gaussian case | replaced | `lawsClose_gauss`, with `ε = 0` |
| The two bounds (14) | replaced | For a model that satisfies `LawsClose` with constants `C₀ ≥ 0` and `ε ≥ 0`, `κ ≥ 2Λ(1 + R(S))` and a grid with `Nδ = S` and `δ > 0`, `upper_defect` bounds `δ ∑ n((i+1)δ) + (1/d) ∑ Z_{iδ,(i+1)δ}` over `0 ≤ i < N` by `∫ m_*` minus the penalised integral of `m`, plus errors of order `ε + 1/κ` and a grid error. For a model that satisfies `LawsClose` with constants `C₀ ≥ 0` and `ε`, `upper_final_mass` bounds `m(S) + n(S)` by `1/2 + (2 C₀ + 6) r`, when `ε ≤ r²`, `0 < r ≤ 1` and `E[1_{H_S} Y_S⁻] ≤ 6 r²` |
| The capped call bound for old marks, and (15) | replaced | `upper_cap_step` for one step and `upper_cap_sum` for a sum of grid steps |
| The increment bound (16) | replaced | `upper_cap_bound` and `upper_grid_increment`, between two grid times |
| The uniform bound (17) | replaced | `upper_stability` for a given grid, under grid versions of (14). `abstract_upper` has one constant for all models that satisfy `LawsClose` with the same `C₀ > 0`, for `0 ≤ ε ≤ 1` and penalties `κ ≥ 1` |
| The first stability assertion in the Gaussian case | proved | `gauss_upper` |
| Postponing the stops in `[s₀, s₀ + h)` | proved | `sharp_delay`, for every pair on `[0, 1]` and all `s₀, s₁` in `[0, 1]` |
| The discrepancy is of order `h` and the loss of order `h²`, for any fixed `s₀` | replaced | `sharp_pair` proves the two bounds needed, at `s₀ = 1/2` for small `h > 0`: the loss is at most `K h²`, and the discrepancy is at least `m h` at some point |
| No larger exponent works | proved | `sharp_power`, for every real `β > 1/2` |

## Section 6: the upper estimate with exact lognormal marginals

| Written step | Status | Lean |
|---|---|---|
| Loss coordinates, the adapted mark `H_t` and `m(t) = F_T(t/S)` | proved | `glue_loss_law` gives the lognormal laws in loss coordinates (`K, T > 0`), `glue_early_measurable` says that the exercises counted up to a time are known at that time, and `glue_marked` gives the marked model. The rescaling itself is part of the proof of `put_upper` |
| The gain bound (18) | proved | `glue_gain_le`, before rescaling, with `E[1_H (X_T - K)⁺]` as the subtracted term. It uses `glue_sampling` |
| Jensen's inequality on marked paths | proved | `glue_jensen`, for convex Lipschitz functions |
| The tail and the density (19) | proved | `lossLaw_Ioi` for `ε > 0`, `t > 0`, `ε y < 1`, and `lossLaw_eq_withDensity` for `ε > 0`, `t > 0` |
| The tails differ from the Gaussian ones by `O(ε)` | proved | `laws_loss_tail`: at most `7 ε`, for `ε > 0`, `0 < t ≤ 5` and `y ≥ 0` |
| Expectations of `g(t, ·)` differ by `O(ε)` | proved in the direction used | `upper_layer`: if the upper tails of one law at all `y ≥ 0` exceed those of another by at most `e ≥ 0`, then so do the integrals of a nondecreasing function with values in `[0, 1]` that vanishes on `(-∞, 0]`. `upper_g_bound` applies it to `g` |
| The call formula and its time derivative (20) | proved | `call_loss_formula` for `ε > 0`, `t > 0`, `ε k < 1`, and `hasDerivAt_call_loss` for `ε > 0`, `t > 0` |
| The spatial derivatives of (20) and `p_t/2` differ by `O(ε)`, which gives (13) | replaced | `laws_lossSlope_close` for strikes in `[c', K']` with `c', K' > 0`, `0 < t ≤ 5` and small `ε`. `lawsClose_loss` then gives `LawsClose` with one constant for all small `ε > 0` |
| The terminal term is `O(ε)` | replaced | `upper_terminal`: for `κ ≥ 2Λ(1 + R(S))`, where `V(S, y) = Λ (R(S) - y)⁺`, the terminal value minus `κ` times the marked negative part is at most the Gaussian value plus `O(ε + 1/κ)` |
| The upper estimate (21) | replaced | `put_upper`, for small `T`: the normalised gain is at most `C + A √T`, and the distribution function is within `A √(C - G_T/(rKT) + A √T)` of `F` |

## Section 7: the lower estimate

| Written step | Status | Lean |
|---|---|---|
| The map `𝒯`, its mass, first moment and call function | proved | For `q, ε ≥ 0` and measures that do not charge `(-∞, 0)`, `trMap_mean` gives the first moment of `trMap` and `trMap_call` its call function at `k/(1 + εk)` for `k ≥ 0`. `trMap_univ` gives the mass and also asks for a finite measure with a finite first moment |
| The logarithmic estimate with the constant `10 √S ε` | proved | `trMap_exponent`, for `0 < t ≤ S`, `0 < ε ≤ 1/√S` and `y ≥ 0` |
| The two density comparisons | proved | `trMap_density_le`, `trMap_rate_le`, in the same range. `trMap_gauss_le` is the comparison of the measures |
| The transferred family satisfies the conditions of the coupling | proved | `transfer`, for `0 < ε ≤ 1/√S`. The transferred mass is at least `e^{-10 √S ε}` times the old one |
| Full second moments `(e^{ε² t} - 1)/ε²` | proved | `integral_sq_lossLaw`, for `ε > 0` and `t ≥ 0` |
| The resulting stock model and the lower bound of its gain | replaced | `putGain_exists`, for `σ, r, K, T, S > 0` and a `MarkFamily S (lossLaw ε) α` with `ε = σ √(T/S)`. It uses `putSampling` for the parity step. After division by `rKT/S` Lean subtracts `S P(0 ≤ Y_S < rT/ε)`, which is slightly more than the written term |
| The last term is `O(ε)` | proved | `putLoss_small`: the probability of `0 ≤ Y_S < θ` is at most `C (ε + θ)` for `θ ≥ 0` and small `ε > 0`. It is used with `θ = rT/ε`, which is of order `√T` |
| The matching lower bound | proved | `put_lower`, for small `T`. `put_nonempty` gives a calibrated model for all `σ, K, T > 0` |
| The final choice of `Δ` and the uniform bound | replaced | `premium_rate` combines `put_upper` and `put_lower`. The bound on `m(S) + n(S)` is `upper_final_mass` |

The limits as `T ↓ 0` are `premium_tendsto` and `premium_interest_tendsto`. The statement for sequences is `premium_sequence`.

## Section 8: finite arithmetic

| Written step | Status | Lean |
|---|---|---|
| Interval arithmetic in units `10⁻³⁴`, with series for `e^z` and the normal integral | replaced | `Interval.lean` uses integers in units of `2⁻⁶⁴` with outward rounding. Each operation has a proof that its result contains the exact value, under sign and size conditions where it needs them. The final checks are evaluated by the kernel with `decide +kernel` |
| The switch equations: `W`, the contraction and the unique solution | proved | `rootMap_lipschitz` (constant `1/100` on the cube), `rootMap_centre` (the centre moves by at most `10⁻¹²`, where the written bound is `10⁻¹³`), `rootMap_mapsTo`, `rootMap_fixed_iff`, `switch_equations_unique_root` |
| First test in (4) on three slabs | replaced | `check_centre`, by a kernel computation |
| Second test in (4) along the curve `x_0(t)`, with the monotonicity argument near time `1` | replaced | `check_Q_nonneg`. For `x ≤ a` and for `x ≥ 0.43` it follows from monotonicity in time. Between them it is a kernel computation on boxes, with a second-order expansion near `(1, a)` |
| Further sign checks | added | `check_tangent`, `check_tangent_one`, `check_tangent_two`, `check_tangent_three`, `check_noncontact_one`, `check_noncontact_two` and `check_value_near_one`. They locate the endpoints of the redistribution interval and serve the comparison in time |
| The value of `C` by trapezoids on 8192 subintervals | replaced | With `x ∈ [-1, 1]` and `u = a(1 - x)/2`, two polynomials in `x`, whose coefficients are integers in units of `10⁻²⁰`, approximate `η(u)` and an antiderivative in `x` of `t(u) φ(u)/φ(a)`. The kernel bounds their residuals in the two differential equations. `value_root_err` then bounds the error for `η` by `10⁻⁹` with Grönwall's inequality, and `value_den_err` the relative error for `t(u) φ(u)/φ(a)` by `5 · 10⁻⁹` with the mean value inequality. `value_eq` and `exerciseValue_bounds` give `0.40030837 < C < 0.40030838` |

`verify.py` is the program of the written proof. No Lean theorem depends on it.
