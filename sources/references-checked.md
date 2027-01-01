# Where Strassen's martingale coupling theorem is quoted

| Key | Citation | URL / Access | Read depth | Supported claim |
|---|---|---|---|---|
| `lv` | Lasse Leskelä and Matti Vihola, *Conditional convex orders and measurable martingale couplings*, `arXiv:1404.0999v3` (30 October 2015). | https://arxiv.org/abs/1404.0999v3 | Full text of the arXiv v3 PDF, 21 pages, read on 30 December 2026, proofs and appendices included (SHA-256 `53b118e3dc9c223efe110348c3fef7dd9894eea05808165b6dfd077681ea16e9`). | Theorem 1.1 quotes the coupling theorem of V. Strassen, *The Existence of Probability Measures with Given Marginals* (1965), for probability measures on `R^d` with finite first moments. The paper does not prove it again. The 1965 paper was not read. |

Section 3 of `proof.md` uses part (i) of this theorem, from the convex order to the coupling, for two laws on the line. `strassen_kernel` in `AmericanPutPremiumCalibratedNearExpiry/Strassen.lean` proves that direction for two finite measures on the line with finite first moments, equal masses, equal means and ordered call functions.

```json
{
 "standard": "cited-places v1",
 "places": [
  {
   "key": "lv",
   "place": "Theorem 1.1",
   "opened": "https://arxiv.org/abs/1404.0999v3",
   "edition": "v3 of 30 October 2015, p. 2",
   "words": "Theorem 1.1 (Strassen [31]). For any probability measures µ and ν on Rd with finite first moments: (i) µ ≤cx ν if and only if µ and ν admit a coupling λ ∈ M2 (Rd )"
  }
 ]
}
```
