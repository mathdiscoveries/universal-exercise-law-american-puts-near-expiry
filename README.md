# Exercise law at the largest American put premium near expiry (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Fix a volatility `σ > 0`, an interest rate `r > 0`, and an American put with strike `K > 0`, equal to the initial stock price. Take any model in which the discounted stock is a nonnegative martingale with càdlàg paths, for a filtration that satisfies the usual conditions, and in which the stock has the Black–Scholes law at every time up to the maturity `T`. Such a model reproduces every European price, but its joint laws and its filtration are free. The early exercise gain of a stopping time is its expected discounted payoff minus the European put price.

As `T` tends to `0`, the supremum of the gains over all these models and stopping times, divided by `r K T`, tends to a constant `C` with `0.40030837 < C < 0.40030838`. Any choice of models and stopping times with gains within `o(T)` of the supremum leads to the same limiting law of `τ / T`. The law counts only exercises before maturity that are strictly in the money.

## The five theorems

All are in the namespace `AmericanPutPremiumCalibratedNearExpiry`. They are stated in `Challenge.lean`, proved in the library, exported in `Solution.lean` and listed in `comparator.json`.

1. `switch_equations_unique_root`. The three equations for the parameters `(a, b, c)` have exactly one solution in the closed cube of radius `10⁻¹¹` in the maximum norm around the printed centre, and `switchPoint` is that solution.
2. `exercise_law_well_defined`. For `0 ≤ u ≤ a` the tangency equation has exactly one root `v > 1`. The function `t(u)` is a strictly decreasing bijection from `[0, a]` to `[1, S]`, with `S > 1`. The law `F` satisfies its three explicit formulas, and it is continuous and nondecreasing on `[0, 1]`, with `F(0) = 0` and `F(1) = 1/2`.
3. `gaussian_optimal_value`. Consider all càdlàg martingales `X` on `[0, 1]` with `X_t ∼ N(0, t)` at every time, for filtrations that satisfy the usual conditions, and stopping times `ρ` in `[0, 1] ∪ {∞}` such that almost surely `X ≤ 0` on `[ρ, 1]` when `ρ` is finite. The largest value of `E[(1 - ρ)⁺]`, where `ρ = ∞` earns zero, is attained and equals `C = ∫_0^1 F(s) ds`. Some maximiser has `P(ρ ≤ s) = F(s)` for `0 ≤ s ≤ 1`.
4. `gaussian_sharp_stability`. For all pairs `(X, ρ)` of the third theorem, with reward `J`, the distance `|P(ρ ≤ s) - F(s)|` is at most `A √(C - J)` for `0 ≤ s ≤ 1`, with one constant `A`. No power of `C - J` above `1/2` works with a uniform constant. Every maximiser has `P(ρ ≤ s) = F(s)` for `0 ≤ s ≤ 1` and `P(ρ = ∞) = 1/2`.
5. `calibrated_upper_exercise_law`. For all `σ, r, K > 0`, write `e(T)` for the supremum of the gains and `G` for the gain of a given model and stopping time.
   - For every `T > 0` calibrated models exist and their gains are bounded above.
   - There are `A, T₀ > 0` such that for `0 < T < T₀` the ratio `e(T) / (r K T)` is within `A √T` of `C`. For the same `T`, every calibrated model and stopping time have `|F_T(s) - F(s)| ≤ A √((e(T) - G) / (r K T) + √T)` for `0 ≤ s ≤ 1`, where `F_T(s) = P(τ ≤ T s, τ < T, X_τ < K e^{-rτ})` and `X` is the discounted stock.
   - As `T ↓ 0`, both `e(T) / (r K T)` and `e(T) / (K (1 - e^{-rT}))` tend to `C`.
   - For maturities `T_n > 0` tending to `0`, and models and stopping times with `e(T_n) - G_n = o(T_n)`, the functions `F_{T_n}` tend to `F` uniformly on `[0, 1]`, and the probability of no counted exercise tends to `1/2`.

The paper counts 10 claims in these theorems. Each of the first three theorems is one claim. The fourth holds three: the bound, the sharp exponent, and the uniqueness of the law among maximisers. The fifth holds four: the rate for the largest premium, the bound for the exercise times, the common limiting law, and the constant `C`, between `0.40030837` and `0.40030838`, as the limiting share of the interest on the strike.

Uniqueness is stated only for the limiting law of the counted exercise time. The law of the raw time `τ / T` need not be unique, because a stop with zero payoff can be moved to maturity at no cost. Nothing is stated about the joint law of the stock, about the smallest calibrated premium, or about the exact largest premium at a fixed maturity.

No cited result is assumed. Strassen's coupling theorem, which the written proof cites, is proved here on the line for finite measures with finite first moments. The library theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `native_decide`, and `sorry` appears only in `Challenge.lean`, as the placeholder for each of the five proofs.

## Layout

The library is in `AmericanPutPremiumCalibratedNearExpiry/`. A name with `*` stands for a module and its helper modules.

- `Defs`, `Curves`: definitions. `Defs` repeats those of `Challenge.lean`.
- `Interval`, `Root`: interval arithmetic in the kernel and the three equations.
- `Gauss`, `Late*`: normal densities, the root `η`, the time change and the two edges.
- `EarlyCalc`, `EarlyChecks*`: the closed forms before time `1` and their sign tests.
- `Redistribution*`, `Primal*`: the optimal family of exercised laws.
- `Strassen*`, `Dyadic*`, `Realise*`: from a family of laws to a càdlàg martingale with a stopping time.
- `Dual*`, `Upper*`: the dual function, the upper bound and its stability.
- `LossLaw*`, `Laws*`, `Transfer*`: the lognormal laws and the comparison with the normal laws.
- `Glue*`, `PutLower*`, `Sharp`, `Value*`: the bounds for both problems, sharpness and the decimal value.
- `Main`: the last three theorems.
- `Sanity`: witnesses for the hypotheses, and a passing and a failing test for every definition of `Challenge.lean`.
- `Verify`: prints the axioms of the public theorems.

`sources/lean-proof.md` compares the Lean proof with the written proof in `sources/proof.md`, step by step.

## Build

```sh
lake exe cache get
lake build
lake build AmericanPutPremiumCalibratedNearExpiry.Verify
```

Lean `v4.35.0` and Mathlib `v4.35.0`.

Companion page: https://mathdiscoveries.org/results/universal-exercise-law-american-puts-near-expiry

## Corrections to the search log

The dated search log `sources/litsearch.md` is kept as it was written. Two of its statements need a correction.

- Line 8, "Claim in its own terms", says that the law of `τ / T` has one limit `F`. This holds only for counted exercises, which come before maturity with strictly positive payoff. All other stops count as no early exercise. The limiting probability of a counted exercise is `1/2`.
- Line 195 says that only three zbMATH queries returned records. Four did, at lines 49, 54, 87 and 103. They returned 1, 4, 10 and 10 records.

## Prior Work and Antecedents

- **Volker Strassen**, *The Existence of Probability Measures with Given Marginals*, [Annals of Mathematical Statistics 36 (1965)](https://doi.org/10.1214/aoms/1177700153). Martingale coupling theorem, as quoted in Leskelä and Vihola, Theorem 1.1. The 1965 paper itself was not read. The written proof uses the theorem in Section 3, in the construction behind `gaussian_optimal_value`, `gaussian_sharp_stability` and `calibrated_upper_exercise_law`. Lean proves the step that is needed, `strassen_kernel`, by an argument of its own: two finite measures on the line with finite first moments, equal masses, equal means and ordered call functions are linked by a martingale kernel. The proof maximises an integral over a compact set of couplings. The converse and the theorem in higher dimensions are not proved.
- **Lasse Leskelä and Matti Vihola**, *Conditional convex orders and measurable martingale couplings*, [arXiv:1404.0999](https://arxiv.org/abs/1404.0999). Theorem 1.1 there states Strassen's martingale coupling theorem, which the written proof uses in Section 3, in the construction behind `gaussian_optimal_value`, `gaussian_sharp_stability` and `calibrated_upper_exercise_law`. Lean proves the step that is needed, `strassen_kernel`, by an argument of its own. It is the direction from the convex order to the coupling, for two finite measures on the line with finite first moments, equal masses, equal means and ordered call functions. The converse, higher dimensions and the part on the increasing convex order are not proved. Theorem 1.3 there, on measurable families of couplings, is not proved or used.
- **David Hobson and Anthony Neuberger**, *On the value of being American*, [arXiv:1604.02269, Section 5.3](https://arxiv.org/abs/1604.02269). Upper bounds for American options in models calibrated to European prices. The continuous-time example has another payoff. Read in part.
- **Anthony Neuberger**, *Bounds on the American Option*, Working paper, Warwick Business School, 2007. Bounds on American options from European prices. Read in part.
- **David Hobson and Dominykas Norgilas**, *Robust bounds for the American Put*, [arXiv:1711.06466](https://arxiv.org/abs/1711.06466). The put is exercised at one of two dates.
- **Sven Karbach**, *Sharp upper bounds for Bermudan puts from European option smiles*, [arXiv:2612.26498](https://arxiv.org/abs/2612.26498). Finitely many exercise dates.
- **Ivan Guo and Jan Obłój**, *Robust Pricing and Hedging of American Options in Continuous Time*, [arXiv:2510.05463](https://arxiv.org/abs/2510.05463). Robust pricing and hedging duality in continuous time.
- **Martin Brückerhoff, Martin Huesmann and Nicolas Juillet**, *Shadow martingales – a stochastic mass transport approach to the peacock problem*, [arXiv:2006.10478](https://arxiv.org/abs/2006.10478). Unique solutions of continuous-time martingale transport problems for a fixed parametrization of the initial law. Read in part.
- **Sigrid Källblad, Xiaolu Tan and Nizar Touzi**, *Optimal Skorokhod embedding given full marginals and Azéma–Yor peacocks*, [Annals of Applied Probability 27 (2017)](https://doi.org/10.1214/16-aap1191). Optimal embedding with every one-time law prescribed. The solved case rewards the maximum of the process. Read in part, as arXiv:1503.00500.
- **Roland Mallier and Ghada Alobaidi**, *The American put option close to expiry*, Acta Math. Univ. Comenianae 73(2) (2004), 161–174. Expansions near expiry in one Black–Scholes model.
- **Erhan Bayraktar, Alexander Cox and Yavor Stoev**, *Martingale optimal transport with stopping*, [arXiv:1701.06231](https://arxiv.org/abs/1701.06231). Only the terminal law is fixed, and the payoff does not depend on time.
- **Alexandre Richard, Xiaolu Tan and Nizar Touzi**, *On the Root solution to the Skorokhod embedding problem given full marginals*, [arXiv:1810.10048](https://arxiv.org/abs/1810.10048). Root embedding with every one-time law prescribed. Abstract and opening sections read.
- **Tongseok Lim**, *Optimal exercise decision of American options under model uncertainty*, [arXiv:2310.14473](https://arxiv.org/abs/2310.14473). Two exercise dates.
- **David Hobson and Dominykas Norgilas**, *Model-independent upper bounds for the prices of Bermudan options with convex payoffs*, [arXiv:2503.13328](https://arxiv.org/abs/2503.13328). Two possible exercise dates.
- **José E. Figueroa-López and Ruoting Gong**, *Near-Maturity Asymptotics of Critical Prices of American Put Options under Exponential Lévy Models*, [arXiv:2512.17791](https://arxiv.org/abs/2512.17791). Exercise boundary near maturity in a fixed exponential Lévy model.
- **Luna Rigby, Rüdiger Frey and Erik Schlögl**, *If Not Now, Then When? Model Risk in the Optimal Exercise of American Options*, [arXiv:2603.19984](https://arxiv.org/abs/2603.19984). Numerical study of misspecified models.
- **Yongqing Xu**, *Robust bounds for American fixed-strike lookback puts*, [arXiv:2611.30980](https://arxiv.org/abs/2611.30980). Finitely many prescribed laws and a lookback payoff.
- **Timur Misirpashayev**, *Constructive Model-Free Lower Bound for Bermudan Options*, [arXiv:2611.38922](https://arxiv.org/abs/2611.38922). Lower bounds for finitely many exercise dates.
- **Ye Du, Shan Xue and Yanchu Liu**, *Robust upper bounds for American put options*, [Journal of Futures Markets 39](https://doi.org/10.1002/fut.21961). Price bounds from regret minimization. Abstract read.
- **Xinfu Chen and John Chadam**, *A Mathematical Analysis of the Optimal Exercise Boundary for American Put Options*, [SIAM Journal on Mathematical Analysis 38 (2007)](https://doi.org/10.1137/s0036141003437708). Proved expansions of the exercise boundary near expiry in one Black–Scholes model. Abstract and introduction read.
- **Tie Su and Jingjing Zhang**, *Model-free boundaries of option time value and early exercise premium*, [working paper, July 2009](https://moya.bus.miami.edu/~tsu/timevalue.pdf). The early exercise premium of a put is at most the discounted interest on the strike. Read in full.
- **Zhouding Liu**, *Backward Monge martingales and the value of history: Exact calibration, dynamic decisions and sharp exercise bounds*, [doi:10.5281/zenodo.25233825](https://doi.org/10.5281/zenodo.25233825). Finitely many dates. The gap between the upper price over all models and over Markov models. Read in part.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
