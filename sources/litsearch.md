# Search log

> This package omits the external scripts described here.

Claim: The unique limiting exercise law at the largest calibrated American put premium
Written with the external script (the literature-search skill).

## Restatements

Claim in its own terms: strike K = spot (the brief does not state the moneyness regime; at-the-money is the reading used here), constant r > 0, sigma > 0, maturity T -> 0. Over all filtered models whose European prices match Black-Scholes for every strike and every maturity in [0,T], take any sequence of model/exercise-rule pairs whose early exercise premium approaches the supremum to leading order. Then the law of tau/T has one limit F, the same for every such sequence, and the integral of F over [0,1] is about 0.40030837, the limit of (largest premium)/(interest rKT on the strike).

The two translations below were made by hand for searching. They were not proved here and are SEARCH LEADS, not established equivalences.

### Restatement A: martingale optimal transport / fake Brownian motion (probability)
- Objects: discounted log-price scaled by sigma*sqrt(T) -> process X on [0,1]; full calibration -> X is a martingale in some filtration with X_t ~ N(0,t) for EVERY t in [0,1] (a "fake Brownian motion" or a martingale fitting a peacock); exercise time -> stopping time tau in [0,1] for a possibly larger filtration; no loss of optionality to leading order -> X_tau <= 0 and X_1 <= 0 on {tau < 1}.
- Quantifiers: supremum over all such martingales, filtrations and stopping times of E[1 - tau]; the claim is value about 0.40030837 and that all maximizing sequences share one limiting law of tau.
- Normalization: horizon 1, variance t at time t, value = integral over [0,1] of P(tau <= t) dt.
- Uncertain: that the near-expiry limit commutes with the supremum.

### Restatement B: evolution of sub-densities under the heat flow / obstacle and free-boundary problems (PDE, potential theory)
- Objects: exercised population at time t -> sub-density beta_t with 0 <= beta_t <= g_t, where g_t is the centred Gaussian heat kernel of variance t; martingale transport after exercise -> beta increases in time in the convex-order sense plus newly added mass; terminal condition -> beta_1 supported on (-infinity,0]; the shadow (minimal balayage) of beta_s in g_t is the least admissible evolution.
- Quantifiers: maximize the time integral over [0,1] of the total mass m(t) of beta_t over all admissible evolutions; the claim is that the maximizing mass profile m is unique and has integral about 0.40030837.
- Normalization: heat flow with generator (1/2) d^2/dx^2, horizon 1, total mass of g_t equal to 1.
- Uncertain: that a sub-density evolution always lifts to a martingale with the full Gaussian marginals in continuous time.

### Restatement search outcomes
| restatement | source | actual query | outcome |
|---|---|---|---|
| A | Google Scholar (keyed) | fake Brownian motion martingale with Brownian marginals optimal stopping time maximal law martingale optimal transport | not run in sessions 1 and 2 (key file missing); run in session 3, see below |
| A | arXiv | all:"fake Brownian motion"; all:"full marginals" AND all:"martingale" AND all:"optimal"; all:"Brownian marginals" AND all:"stopping" | 5, 4 and 0 results; constructions and full-marginal transport, none maximizing expected time left after a stopping time |
| A | zbMATH | fake Brownian motion martingale marginals | 4 results, none on this optimization |
| B | CORE (keyed) | obstacle problem heat equation sub-density evolution shadow balayage Gaussian marginals maximal mass free boundary | not run in sessions 1 and 2 (key file missing); run in session 3, see below |
| A | Google Scholar (keyed, third session) | fake Brownian motion optimal stopping time maximal law martingale optimal transport | 10 results; titles are transport, embedding and fake Brownian constructions, no match |
| A | OpenAlex (third session) | fake Brownian motion optimal stopping martingale optimal transport full marginals | 10 of 20 returned; full-marginal embedding papers compared below, no match |
| B | CORE (keyed, third session) | obstacle problem heat equation sub-density shadow Gaussian marginals maximal mass free boundary | results are numerical free-boundary papers, no match |
| B | OpenAlex (third session) | obstacle problem heat flow shadow measure continuous time Gaussian marginals free boundary | 10 of 451 returned; off-topic, no match |
| B | arXiv | all:"shadow" AND all:"peacock" AND all:"martingale"; all:"supercooled Stefan" AND all:"optimal stopping" | 2 and 0 results; arXiv:2006.10478 read in part as the broadest candidate |
| B | web search | continuous-time shadow martingale coupling, full marginals, sub-density heat equation, obstacle free boundary | shadow couplings, Skorokhod embedding PDE, Stefan problem; no match in titles or snippets |

Specialization check: arXiv:2006.10478 gives a unique shadow martingale once a parametrization of the INITIAL law is fixed. Here the initial law is a point mass and the unknown is the rate at which mass is exercised over time, so its uniqueness theorem does not give uniqueness of the exercise law or the constant.

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-23T12:14:35Z | oeis |  |  | 4,0,0,3,0,8,3,7 | 0 | 0 | records/20261223T121435Z-oeis-4-0-0-3-0-8-3-7.json |
| 2026-12-23T12:14:36Z | hexagon |  |  | largest American put premium calibrated to Black-Scholes European prices near expiry | 0 | 0 | records/20261223T121436Z-hexagon-largest-american-put-premium-calibrated.json |
| 2026-12-23T12:14:36Z | arxiv |  |  | all:"American put" AND all:"model-independent" | 3 | 3 | records/20261223T121436Z-arxiv-all-american-put-and-all-model-independe.json |
| 2026-12-23T12:14:34Z | zbmath |  |  | American put robust upper bound European prices | 1 | 1 | records/20261223T121434Z-zbmath-american-put-robust-upper-bound-european.json |
| 2026-12-23T12:14:46Z | oeis |  |  | American put option | 3 | 3 | records/20261223T121446Z-oeis-american-put-option.json |
| 2026-12-23T12:14:46Z | arxiv |  |  | all:"American option" AND all:"martingale optimal transport" | 4 | 4 | records/20261223T121446Z-arxiv-all-american-option-and-all-martingale-o.json |
| 2026-12-23T12:14:46Z | hexagon |  |  | robust upper bound American put full marginals continuous time exercise time law | 0 | 0 | records/20261223T121446Z-hexagon-robust-upper-bound-american-put-full-mar.json |
| 2026-12-23T12:14:48Z | arxiv |  |  | all:"fake Brownian motion" | 5 | 5 | records/20261223T121448Z-arxiv-all-fake-brownian-motion.json |
| 2026-12-23T12:14:47Z | zbmath |  |  | fake Brownian motion martingale marginals | 4 | 4 | records/20261223T121447Z-zbmath-fake-brownian-motion-martingale-marginal.json |
| 2026-12-23T12:14:49Z | hexagon |  |  | martingale with Brownian marginals maximal stopping time optimal transport | 0 | 0 | records/20261223T121449Z-hexagon-martingale-with-brownian-marginals-maxim.json |
| 2026-12-23T12:14:37Z | datacite |  |  | Hobson AND (American OR Bermudan) | 1419 | 10 | records/20261223T121437Z-datacite-hobson-and-american-or-bermudan.json |
| 2026-12-23T12:14:54Z | arxiv |  |  | all:"early exercise premium" AND all:"robust" | 1 | 1 | records/20261223T121454Z-arxiv-all-early-exercise-premium-and-all-robus.json |
| 2026-12-23T12:15:00Z | arxiv |  |  | all:"shadow" AND all:"peacock" AND all:"martingale" | 2 | 2 | records/20261223T121500Z-arxiv-all-shadow-and-all-peacock-and-all-marti.json |
| 2026-12-23T12:14:57Z | zbmath |  |  | shadow martingale coupling continuous time |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-23T12:14:59Z | datacite |  |  | Karbach AND (Bermudan OR American) | 7 | 7 | records/20261223T121459Z-datacite-karbach-and-bermudan-or-american.json |
| 2026-12-23T12:15:26Z | datacite |  |  | Neuberger AND (American OR bounds) | 86 | 8 | records/20261223T121526Z-datacite-neuberger-and-american-or-bounds.json |
| 2026-12-23T12:16:54Z | s2 |  |  | robust American put upper bound continuous time full marginals |  | 0 | error: api.semanticscholar.org stopped until 2026-12-23T14:26:24Z: HTTP 429 stating no period: 10964 s (strike 5); nothing sent |
| 2026-12-23T12:16:54Z | openalex |  |  | fake Brownian motion optimal stopping martingale optimal transport full marginals |  | 0 | error: api.openalex.org stopped until 2026-12-24T07:00:00Z: HTTP 429, Retry-After: 73283; nothing sent |
| 2026-12-23T12:16:54Z | se/math |  |  | American put upper bound given European prices all strikes maturities | 0 | 0 | records/20261223T121654Z-se/math-american-put-upper-bound-given-european.json |
| 2026-12-23T12:16:55Z | s2 |  |  | martingale optimal transport full marginals Brownian stopping time |  | 0 | error: api.semanticscholar.org stopped until 2026-12-23T14:26:24Z: HTTP 429 stating no period: 10964 s (strike 5); nothing sent |
| 2026-12-23T12:16:55Z | openalex |  |  | obstacle problem heat flow shadow measure continuous time Gaussian marginals free boundary |  | 0 | error: api.openalex.org stopped until 2026-12-24T07:00:00Z: HTTP 429, Retry-After: 73283; nothing sent |
| 2026-12-23T12:16:56Z | openalex |  |  | model-free upper bound American put continuum of maturities |  | 0 | error: api.openalex.org stopped until 2026-12-24T07:00:00Z: HTTP 429, Retry-After: 73283; nothing sent |
| 2026-12-23T12:16:57Z | openalex |  |  | maximal American option premium near expiry calibrated European options exercise time distribution |  | 0 | error: api.openalex.org stopped until 2026-12-24T07:00:00Z: HTTP 429, Retry-After: 73283; nothing sent |
| 2026-12-23T12:16:21Z | datacite |  |  | American AND put AND premium AND (calibrated OR robust) | 10 | 10 | records/20261223T121621Z-datacite-american-and-put-and-premium-and-calibra.json |
| 2026-12-23T12:18:14Z | hexagon |  |  | American put | 1 | 1 | records/20261223T121814Z-hexagon-american-put.json |
| 2026-12-23T12:18:14Z | arxiv |  |  | all:"full marginals" AND all:"martingale" AND all:"optimal" | 4 | 4 | records/20261223T121814Z-arxiv-all-full-marginals-and-all-martingale-an.json |
| 2026-12-23T12:18:15Z | arxiv |  |  | all:"Brownian marginals" AND all:"stopping" | 0 | 0 | records/20261223T121815Z-arxiv-all-brownian-marginals-and-all-stopping.json |
| 2026-12-23T12:18:15Z | hexagon |  |  | Bermudan | 0 | 0 | records/20261223T121815Z-hexagon-bermudan.json |
| 2026-12-23T12:18:22Z | arxiv |  |  | all:"Bermudan" AND all:"model-independent" | 1 | 1 | records/20261223T121822Z-arxiv-all-bermudan-and-all-model-independent.json |
| 2026-12-23T12:18:14Z | zbmath |  |  | shadow martingale peacock |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-23T12:18:14Z | datacite |  |  | "American put" AND ("Black-Scholes" OR calibrated) AND (conjecture OR limit OR expiry) | 25 | 10 | records/20261223T121814Z-datacite-american-put-and-black-scholes-or-calibr.json |
| 2026-12-23T12:18:28Z | arxiv |  |  | all:"supercooled Stefan" AND all:"optimal stopping" | 0 | 0 | records/20261223T121828Z-arxiv-all-supercooled-stefan-and-all-optimal-s.json |
| 2026-12-23T12:18:25Z | hexagon |  |  | fake Brownian motion | 1 | 1 | records/20261223T121825Z-hexagon-fake-brownian-motion.json |
| 2026-12-23T12:18:35Z | datacite |  |  | He AND Zixuan AND (American OR Bermudan) | 2 | 2 | records/20261223T121835Z-datacite-he-and-zixuan-and-american-or-bermudan.json |
| 2026-12-23T12:18:35Z | arxiv |  |  | all:"American put" AND all:"European" AND all:"calibrated" AND all:"premium" | 1 | 1 | records/20261223T121835Z-arxiv-all-american-put-and-all-european-and-al.json |
| 2026-12-23T12:18:29Z | zbmath |  |  | martingale optimal transport full marginals |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-23T12:18:46Z | datacite |  |  | "fake Brownian" OR ("Brownian marginals" AND stopping) | 9 | 8 | records/20261223T121846Z-datacite-fake-brownian-or-brownian-marginals-and.json |
| 2026-12-23T12:18:48Z | zbmath |  |  | obstructed shadow Skorokhod free boundary heat equation |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-23T12:19:21Z | zbmath |  |  | American put maturity premium model-independent |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-23T12:20:53Z | openalex |  |  | model-free upper bound American put continuum of maturities |  | 0 | error: api.openalex.org stopped until 2026-12-24T07:00:00Z: HTTP 429, Retry-After: 73283; nothing sent |
| 2026-12-23T14:08:10Z | datacite |  |  | Mallier AND (American OR expiry) | 0 | 0 | records/20261223T140810Z-datacite-mallier-and-american-or-expiry.json |
| 2026-12-23T14:08:46Z | zbmath |  |  | American put option close to expiry | 11 | 10 | records/20261223T140846Z-zbmath-american-put-option-close-to-expiry.json |
| 2026-12-23T14:10:30Z | arxiv |  |  | all:"American put" AND all:"close to expiry" |  | 0 | error: export.arxiv.org stopped until 2026-12-23T14:20:15Z: HTTP 429 stating no period: 703 s; nothing sent |
| 2026-12-23T14:10:31Z | hexagon |  |  | American option model-independent | 0 | 0 | records/20261223T141031Z-hexagon-american-option-model-independent.json |
| 2026-12-23T14:10:36Z | zbmath |  |  | American put option close to expiry |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-23T20:36:54Z | openalex |  |  | model-free upper bound American put continuum of maturities | 6919 | 10 | records/20261223T203654Z-openalex-model-free-upper-bound-american-put-cont.json |
| 2026-12-23T20:36:56Z | s2 |  |  | robust American put upper bound continuous time full marginals |  | 0 | error: HTTP 429: Too Many Requests. Please wait and try again or apply for a key for higher rate limits. https://www.semanticscholar.org/product/api#api-key-form; api.semanticscholar.org stopped until 2026-12-23T20:40:29Z |
| 2026-12-23T20:39:37Z | arxiv |  |  | all:"American put" AND all:"close to expiry" | 0 | 0 | records/20261223T203937Z-arxiv-all-american-put-and-all-close-to-expiry.json |
| 2026-12-23T20:39:39Z | scholar |  | novelty | fake Brownian motion optimal stopping time maximal law martingale optimal transport |  | 10 | records/20261223T203939Z-scholar-fake-brownian-motion-optimal-stopping-ti.json |
| 2026-12-23T20:39:41Z | core |  | novelty | obstacle problem heat equation sub-density shadow Gaussian marginals maximal mass free boundary | 24231508 | 10 | records/20261223T203941Z-core-obstacle-problem-heat-equation-sub-densi.json |
| 2026-12-23T20:40:05Z | openalex |  |  | fake Brownian motion optimal stopping martingale optimal transport full marginals | 20 | 10 | records/20261223T204005Z-openalex-fake-brownian-motion-optimal-stopping-ma.json |
| 2026-12-23T20:40:06Z | openalex |  |  | obstacle problem heat flow shadow measure continuous time Gaussian marginals free boundary | 451 | 10 | records/20261223T204006Z-openalex-obstacle-problem-heat-flow-shadow-measur.json |
| 2026-12-23T20:40:08Z | openalex |  |  | maximal American option premium near expiry calibrated European options exercise time distribution | 35 | 10 | records/20261223T204008Z-openalex-maximal-american-option-premium-near-exp.json |
| 2026-12-23T20:40:10Z | openalex |  |  | cites:W2770064046 | 19 | 19 | records/20261223T204010Z-openalex-cites-w2770064046.json |
| 2026-12-23T20:40:11Z | scholar |  | novelty | largest American put premium given Black-Scholes European prices upper bound model-independent near expiry exercise time distribution |  | 10 | records/20261223T204011Z-scholar-largest-american-put-premium-given-black.json |
| 2026-12-23T20:40:13Z | scholar |  | novelty | "American option" "model-independent" upper bound continuum of maturities marginals Hobson Neuberger |  | 10 | records/20261223T204013Z-scholar-american-option-model-independent-upper.json |
| 2026-12-23T20:40:15Z | core |  | novelty | robust upper bound American put continuous time marginals exercise time law | 46453253 | 10 | records/20261223T204015Z-core-robust-upper-bound-american-put-continuo.json |
| 2026-12-23T20:40:21Z | zbmath |  |  | robust American put | 24 | 10 | records/20261223T204021Z-zbmath-robust-american-put.json |
| 2026-12-23T20:40:23Z | arxiv |  |  | all:"American" AND all:"put" AND all:"Black-Scholes" AND all:"model-free" AND all:"premium" | 0 | 0 | records/20261223T204023Z-arxiv-all-american-and-all-put-and-all-black-s.json |
| 2026-12-23T20:40:51Z | datacite |  |  | Zhouding AND Liu AND (martingale OR American OR exercise) | 10 | 10 | records/20261223T204051Z-datacite-zhouding-and-liu-and-martingale-or-ameri.json |
| 2026-12-23T20:41:06Z | openalex |  |  | cites:W2963578270 | 44 | 44 | records/20261223T204106Z-openalex-cites-w2963578270.json |
| 2026-12-23T20:41:08Z | openalex |  |  | Zhouding Liu American put exercise | 2 | 2 | records/20261223T204108Z-openalex-zhouding-liu-american-put-exercise.json |
| 2026-12-23T20:41:52Z | s2 |  |  | robust American put upper bound continuous time full marginals |  | 0 | error: HTTP 429: Too Many Requests. Please wait and try again or apply for a key for higher rate limits. https://www.semanticscholar.org/product/api#api-key-form; api.semanticscholar.org stopped until 2026-12-23T20:43:38Z |
| 2026-12-23T20:42:45Z | hexagon |  |  | exercise time law American put premium | 0 | 0 | records/20261223T204245Z-hexagon-exercise-time-law-american-put-premium.json |
| 2026-12-23T20:43:49Z | openalex |  |  | What price histories and European quotes determine about Bermudan puts | 2436 | 10 | records/20261223T204349Z-openalex-what-price-histories-and-european-quotes.json |
| 2026-12-23T20:43:51Z | scholar |  | novelty | "What price histories and European quotes determine about Bermudan puts" |  | 0 | records/20261223T204351Z-scholar-what-price-histories-and-european-quotes.json |

## Web searches (WebSearch tool; UTC date 2026-12-23)

| time_utc | query (shortened) | returned | outcome |
|---|---|---|---|
| 2026-12-23 | Neuberger Bounds on the American Option Warwick 2007 pdf | 10 | ok, paper located |
| 2026-12-23 | largest early exercise premium American put consistent with Black-Scholes prices near expiry 0.4003 | 10 | ok, no match |
| 2026-12-23 | model-independent American put upper bound continuum of maturities Black-Scholes marginals exercise time distribution | 9 | ok, finite-date works only |
| 2026-12-23 | fake Brownian motion, expected time remaining after last zero, Brownian marginals | 10 | ok, no match |
| 2026-12-23 | continuous-time shadow coupling full marginals heat equation obstacle | 10 | ok, no match |
| 2026-12-23 | What price histories and European quotes determine about Bermudan puts | 16 | ok, record not indexed |
| 2026-12-23 | Karbach American put robust upper bound continuous exercise limit near expiry | 9 | ok, only arXiv:2612.26498 |
| 2026-12-23 | full marginals martingale Brenier American option upper bound Brownian marginals | 10 | ok, no match |
| 2026-12-23 | maximal model-free premium small maturity asymptotics limiting distribution of exercise times | 9 | ok, fixed-model asymptotics only |

## arXiv (web search fallback)

| time_utc | query | returned | outcome |
|---|---|---|---|
| 2026-12-23T14:11Z | site arxiv.org: American put close to expiry asymptotic premium maximal over models calibrated European prices | 10 | 10 results |
| 2026-12-23T14:11Z | site arxiv.org: American options model-independent upper bound continuum of marginals martingale optimal transport stopping time | 10 | 10 results |

Second session, other web searches (2026-12-23, 14:07 to 14:12 UTC): Mallier-Alobaidi title (10 results, paper confirmed); maximal early exercise premium given all Black-Scholes put prices, unique exercise time distribution, small maturity (10, no match); largest premium, continuous exercise, exact asymptotics, exercise law uniqueness (9, no match); Su, Model-Free Boundaries of Option Time Value and Early Exercise Premium (10 and 10, no readable copy).

Comparison notes for the second session:
- Mallier-Alobaidi (2004): the paper at the operator's url is the named work. Introduction and discussion read, derivation skimmed. It expands the free boundary and price inside one Black-Scholes model with D <= r. It has no supremum over calibrated models, no exercise-time law and no premium-fraction constant, so it does not imply the claim.
- arXiv:1701.06231: optimizes over continuous martingales with only the TERMINAL law fixed, for f(M_tau) with f independent of time. The claim fixes every intermediate marginal and its reward is the time remaining, so the theorem does not specialize to it.
- arXiv:2603.19984: Heston against misspecified models, numerical; no supremum over calibrated models.
- arXiv:2612.26498: the root near 0.3889 in its Section 7 belongs to a three-date worked example and is unrelated to 0.40030837.

Third session, web searches (2026-12-23, 20:38 to 20:42 UTC): Su and Zhang title (paper located); Du-Xue-Liu title, twice (abstract located); maximal premium over models matching Black-Scholes, small maturity, exercise law (9, no match); martingale with Gaussian marginals and a nonpositivity constraint on the stopped value (10, no match); Liu Zenodo title (10, not indexed; read from Zenodo instead); 2026 preprints on full calibration (9, no match); arxiv.org and zenodo.org only, continuous-exercise limit of the Bermudan bound (10, no match).

Comparison notes for the third session:
- Su and Zhang (2009): the full 34-page 2009 version was obtained from the Internet Archive; abstract, Section IV, conclusions and Appendix C read. It bounds the American put premium by K(1 - exp(-rT)) from put-call parity. This is the denominator of the claim's fraction, not the attained maximum; no optimal model, near-expiry limit, exercise-time law or constant.
- Liu (Zenodo 25233825): abstract, introduction and the Section 8 example read, rest scanned by keyword. Finitely many exercise dates, rewards in [0,1], gap between general and Markov models. No Black-Scholes calibration and no near-expiry limit.
- Lim (arXiv:2310.14473): two dates. Its uniqueness statement concerns the exercise split for a fixed optimal model under a hypothesis, not one law shared by all near-optimal strategies.
- Kallblad-Tan-Touzi: abstract read; full marginals on [0,1], but the solved case rewards the maximum of the process, not time remaining. Its general duality gives no uniqueness of a stopping law or constant here.
- Richard-Tan-Touzi (arXiv:1810.10048): abstract and opening sections read; Root embedding given full marginals, uniqueness of a PDE solution for the potential, no early-exercise maximization.
- Du-Xue-Liu (2019): abstract only; regret-minimization price bounds, not calibration to all European prices.
- Hobson-Neuberger (arXiv:1604.02269) Section 5.3 reread: its continuous-time example has payoff |x - x0| + b(t) and pure-jump call prices, "intended merely to show how the ideas might extend". No Black-Scholes put limit.
- arXiv:2611.38922 Section 5.2.1 reread: lower bounds; the continuous-exercise limit is left open.
- He (Zenodo 25363295): full abstract reread; a finite-date algorithm for price-only information and a count of European quotes needed. No exercise-time law or limit.

## Candidates

| id | engine | source | title | relation | passage |
|---|---|---|---|---|---|
| C1 | arxiv | arXiv:2611.38922 | Constructive Model-Free Lower Bound for Bermudan Options | relative | This work considers the more general lower-bound problem for a Bermudan option exercisable on any of N dates |
| C2 | arxiv | arXiv:2612.26498 | Sharp upper bounds for Bermudan puts from European option smiles | relative | We maximize a concave function of the n − 1 cumulative probabilities of early exercise. |
| C3 | arxiv | arXiv:1604.02269 | On the value of being American | relative | the continuous setting brings new challenges which we will not attempt to overcome in this paper |
| C4 | web | Neuberger, Warwick Business School, 2007 | Bounds on the American Option | relative | for low interest rates and volatility (small values of rτ and σ√τ) the homogeneity property holds approximately. |
| C5 | arxiv | arXiv:1711.06466 | Robust bounds for the American Put | relative | Specifically we assume that the American put must be exercised at either T1 or T2 |
| C6 | arxiv | arXiv:2510.05463 | Robust Pricing and Hedging of American Options in Continuous Time | relative | We prove the robust pricing-hedging duality. |
| C7 | web | https://sites.pitt.edu/~chadam/papers/2CC9-30-05.pdf | A Mathematical Analysis of the Optimal Exercise Boundary for American Put Options | relative | expansions for the early exercise boundary near expiry |
| C8 | arxiv | arXiv:2512.17791 | Near-Maturity Asymptotics of Critical Prices of American Put Options under Exponential Levy Models | relative | optimal early-exercise price b(t) of an American put under an exponential Lévy model |
| C9 | datacite | doi:10.5281/zenodo.25363295 | What price histories and European quotes determine about Bermudan puts | relative | Take \(n\) dates with integrable real marginal laws in convex order and a common mean. |
| C10 | arxiv | arXiv:2006.10478 | Shadow martingales - a stochastic mass transport approach to the peacock problem | relative | the shadow martingale as the unique solution to a continuous-time version of the martingale optimal transport problem |
| C11 | web | arXiv:2503.13328 | Model-independent upper bounds for the prices of Bermudan options with convex payoffs | relative | the price of a Bermudan option with two possible exercise dates |
| C12 | arxiv | arXiv:2611.30980 | Robust bounds for American fixed-strike lookback puts | relative | Given finitely many marginals of the discounted price, we study the maximal expected discounted payoff of an American fixed-strike lookback put |
| C13 | web | Mallier and Alobaidi (2004), Acta Math. Univ. Comenianae 73(2), 161-174 | The American put option close to expiry | relative | Series solutions are obtained for the location of the free boundary and the price of the option in that limit. |
| C14 | web | arXiv:2603.19984 | If Not Now, Then When? Model Risk in the Optimal Exercise of American Options | relative | This paper analyzes model risk in the optimal exercise of an American put option using the benchmark methodology of Hull and Suo [2002]. |
| C15 | web | arXiv:1701.06231 | Martingale optimal transport with stopping | relative | One possible application of our results is the robust pricing of American options. |
| C16 | web | http://moya.bus.miami.edu/~tsu/timevalue.pdf | Model-Free Boundaries of Option Time Value and Early Exercise Premium | relative | The early exercise premium of an American put option is bounded between zero and the discount interest earned on the exercise price. |
| C17 | openalex | doi:10.5281/zenodo.25233825 | Backward Monge martingales and the value of history: Exact calibration, dynamic decisions and sharp exercise bounds | relative | We determine the sharp reduction in the upper price that can result from restricting the models to be Markov. |
| C18 | openalex | arXiv:2310.14473 | Optimal exercise decision of American options under model uncertainty | relative | a class of American options that must be exercised at either T_1 or T_2 |
| C19 | openalex | doi:10.1214/16-aap1191 | Optimal Skorokhod embedding given full marginals and Azema-Yor peacocks | relative | We then study the case where the reward function depends on the maximum of the embedding process |
| C20 | openalex | arXiv:1810.10048 | On the Root solution to the Skorokhod embedding problem given full marginals | relative | Our main result provides a characterization of the corresponding potential function by means of a convenient parabolic PDE. |
| C21 | openalex | doi:10.1002/fut.21961 | Robust upper bounds for American put options | relative | Our bounds have all of those appealing features of the upper bounds for European options provided in DeMarzo et al. |

## Unavailable

- core: the external script exit 4 at 2026-12-23T12:16:37Z: "request failed: cannot read key file ~/.config/ourotrix/search-keys/coreapi.key (FileNotFoundError)"
- scholar: the external script exit 4 at 2026-12-23T12:20:52Z: "request failed: cannot read key file ~/.config/ourotrix/search-keys/serpapi.key (FileNotFoundError)"
- scholar: the external script exit 4 at 2026-12-23T14:10:34Z: "request failed: cannot read key file ~/.config/ourotrix/search-keys/serpapi.key (FileNotFoundError)"
- core: the external script exit 4 at 2026-12-23T14:10:35Z: "request failed: cannot read key file ~/.config/ourotrix/search-keys/coreapi.key (FileNotFoundError)"

## Not searched

<!-- every source not reached: books in print, paywalled sources, sites that refused -->
- Stack Exchange comment text: unsearched by keyword (site search and the API index posts only; is:comment is a post search)

- Google Scholar and CORE: unavailable in sessions 1 and 2, reached in session 3 (see Searches). Only the first 10 results of each query were seen.
- OpenAlex: blocked in session 1, reached in session 3; all four earlier queries were rerun, plus works citing Hobson-Norgilas and Kallblad-Tan-Touzi. Semantic Scholar refused every query in all sessions, so its citation graph was not searched.
- zbMATH: several queries returned a server error or no results; only three queries returned records.
- Zenodo 25363295 (He): the deposit was deleted (HTTP 410). Only its DataCite abstract was read; the full text was not.
- The 2009 Neuberger working paper (WRAP 2936), the published Hobson-Neuberger article (Finance and Stochastics 2017) and the wider set of fake Brownian motion papers were not opened; the 2007 and arXiv versions were read in part.
- The eight listed works and the other opened papers were read by abstract, keyword scan and selected sections, not line by line; proofs were not checked.
- Paywalled journals, print monographs, theses and unindexed seminar notes were not searched.
- The brief does not state the moneyness regime. Restatements assume strike equal to spot; the comparison does not depend on this, since no work found gives any near-expiry limit of the calibrated maximum.
- Su and Zhang: the 2009 version was read from the Internet Archive; the 2025 Journal of Derivatives version was not read (sign-in page).
- Second session: arXiv API in cooldown, so two web searches restricted to arxiv.org were run instead; the arXiv API worked again in session 3.
- Du, Xue and Liu (2019) and Kallblad, Tan and Touzi (2017): abstracts only. Zenodo deposits by Z. Liu on finite-entropy martingale measures and on martingale extrema: titles only, their records carry no abstract.
- DataCite: two third-session queries for Bermudan put deposits hit a 40 s limit and returned nothing, so they are not in the Searches table; the OpenAlex and Scholar title searches for the He deposit were run instead.
