# FR-03 numerics (evidence only — nothing here is a proof)

ρ(S) = max(λ_max(A_S), −λ_min(A_S))/√p, with A_S = (χ(x−y))_{x,y∈S}. The second term covers the non-residue dilate nS, since A_{nS} = −A_S.
FR-03 ⇔ limsup_p ρ_K(p) < 1, where ρ_K = max_{|S|≤K} ρ(S) (results.md Thm 2; Lean: Equivalence.lean).

**How to read these numbers.** Every search value is a **lower bound** on ρ_K at one local optimum of a heuristic.
The heuristics lose power as p grows; the round-2 annealing improved round-1 values by up to 0.06 at p = 20021.
"Best values decrease with p" is therefore **not** evidence of a uniform bound. It only says that no counterexample was found.
Machine: the box (1 CPU core during round 2), Python 3.13, NumPy/SciPy dense LAPACK eigensolvers. Exact certificates use rational arithmetic only.

## 1. Adversarial search, round 1 (scripts/search2.py → data/search3.json)
* Method: alternating projection onto {Fourier support ⊆ Q} ∩ {k-sparse}, 10 restarts; then swap local search (top-8 candidates × 4 removals,
  ≤ 3000 iterations).
* Primes: the first p ≡ 1 (mod 4) at or above each target.
* Command: `python3 search2.py 150,300,600,1000,1500,2500,4000,6000,9000,13000,20000,30000,45000,70000,100000 c2.0,a0.6 ../data/search3.json 6 10 3000`.

| p | k=⌊2√p⌉ | best ρ | k=⌊p^0.6⌋ | best ρ |
|---|---|---|---|---|
| 157 | 25 | 0.928 | 20 | 0.894 |
| 313 | 35 | 0.900 | 31 | 0.939 |
| 601 | 49 | 0.846 | 46 | 0.815 |
| 1009 | 64 | 0.784 | 63 | 0.767 |
| 1549 | 79 | 0.747 | 82 | 0.779 |
| 2521 | 100 | 0.693 | 109 | 0.715 |
| 4001 | 127 | 0.658 | 144 | 0.678 |
| 6029 | 155 | 0.618 | 185 | 0.655 |
| 9001 | 190 | 0.575 | 235 | 0.620 |
| 13001 | 228 | 0.548 | 294 | 0.599 |
| 20021 | 283 | 0.506 | 380 | 0.557 |
| 30013 | 346 | 0.462 | 485 | 0.533 |
| 45013 | 424 | 0.434 | 619 | 0.501 |
| 70001 | 529 | 0.398 | 807 | 0.478 |
| 100049 | 633 | 0.368 | 1000 | 0.442 |

* p = 313 shows the search is not exhaustive: it found a larger ρ at k = 31 than at k = 35, although ρ_K is monotone in K.
* **Exact certificates** (scripts/certify.py → data/search3_certificates.json): all 12 sets with p ≤ 2521 are certified, with ρ ∈ [L, U] and U − L ≤ 1e-4.
  The lower bound is an exact rational Rayleigh quotient. The upper bound comes from Bareiss positive-definiteness of U·I − A_S.
  The referee reproduced the p ≤ 313 certificates independently.

## 2. Exhaustive calibration at tiny p (scripts/exhaustive.py → data/exhaustive_*.json)
Exact ρ_K, using translation symmetry (0 ∈ S), compared with the heuristic:

| (p,k) | exact ρ_K | heuristic |
|---|---|---|
| (13,7) | 0.99708 | 0.99708 |
| (17,8) | 0.99745 | 0.99745 |
| (29,10) | 0.98389 | 0.98389 |
| (37,8) | 0.92155 | 0.92155 |
| (41,8) | 0.85460 | 0.85460 |
| (53,7) | 0.75976 | 0.75976 |

The heuristic is exact at these sizes. This says nothing about its power at k in the hundreds.

## 3. Structured families and simulated annealing, round 2 (scripts/struct_anneal.py)
* k = round(2√p).
* Families:
  * Q-interval: the first k residues.
  * QQ-run: the first k values x with χ(x) = χ(x+1) = 1.
  * squares: {t²}.
  * geometric: {g^i}, g a primitive root.
  * GAP2: rank-2 progressions {a + bm : a < L₁, b < L₂}, L₂ ∈ {2, 3, 4, 6, 8, √k, 2√k}, 25 random m each. (The JSON key says "best of 84"; the actual count is 175.)
  * interval-union: 2, 3, 4 or 8 progressions with random distinct steps, 10 trials each.
* Annealing: swap moves (one of the 10 smallest-|v| entries out, the best of 1500 random candidates in), Metropolis acceptance on λ_max with
  temperature 0.02√p·(1 − t/T). Seeds: the two best of the families and the round-1 set.
* Runs: 400 swaps → data/struct_anneal_c2.json/.log; 3000 swaps → data/struct_anneal_c2.0001.json and data/struct_anneal_long.log.

| p | k | Q-int | QQ-run | squares | geometric | GAP2 | int-union | round 1 | anneal 400 | anneal 3000 |
|---|---|---|---|---|---|---|---|---|---|---|
| 157 | 25 | 0.664 | 0.641 | 0.652 | 0.599 | 0.876 | 0.734 | 0.928 | 0.940 (200 swaps) | – |
| 313 | 35 | 0.630 | 0.607 | 0.610 | 0.594 | 0.844 | 0.664 | 0.900 | 0.909 (200 swaps) | – |
| 1009 | 64 | 0.601 | 0.496 | 0.478 | 0.512 | 0.846 | 0.692 | 0.784 | 0.850 (200 swaps) | **0.850** (certified [0.8496, 0.8497]) |
| 4001 | 127 | 0.425 | 0.358 | 0.355 | 0.340 | 0.570 | 0.390 | 0.658 | 0.725 | **0.727** (certified [0.7271, 0.7272]) |
| 9001 | 190 | 0.364 | 0.309 | 0.290 | 0.271 | 0.579 | 0.412 | 0.575 | 0.600 | – |
| 20021 | 283 | 0.275 | 0.254 | 0.230 | 0.297 | 0.352 | 0.267 | 0.506 | 0.515 | **0.570** |
| 45013 | 424 | 0.214 | 0.207 | 0.196 | 0.216 | 0.317 | 0.214 | 0.434 | 0.437 | – |
| 100049 | 633 | 0.189 | 0.174 | 0.159 | 0.187 | 0.288 | 0.186 | 0.368 | 0.374 | **0.395** |

The "200 swaps" entries for p ≤ 1009 come from a test run. Its JSON was overwritten by the next run, so those three values are only recorded here. The p = 2521 row of the 400-swap run is in data/struct_anneal_c2.log.

The p = 1009 int-union entry 0.692 is from that same overwritten test run, not from the file that is still on disk. The 3000-swap run in data/struct_anneal_c2.0001.json and data/struct_anneal_long.log is a different random draw and records interval-union 0.679 (0.6789). The other columns of the p = 1009 row match that later file.

**Findings.**
* Rank-2 GAPs are the strongest structured family in this table at small p. GAP2 beats round 1 at p = 1009 (0.846 vs 0.784), at p = 2521 (0.784 vs 0.693), and narrowly at p = 9001 (0.579 vs 0.575). It loses at p = 157 (0.876 vs 0.928) and at p = 313 (0.844 vs 0.900).
* All "quadratic-structure" families (Q-interval, QQ-run, squares, geometric) are weak.
* More annealing keeps finding larger ρ (20021: 0.506 → 0.570; 100049: 0.368 → 0.395). **The large-p values are therefore loose lower bounds.**

## 4. Intervals / single progressions (scripts/intervals.py → data/intervals.json, intervals.log)
* ρ(I) for I = [0, H) with H = ⌊p^α⌋. Every progression of length H is equivalent to an interval (by translation and dilation).
* Primes: the first p ≡ 1 (mod 4) at or above 24 targets, geometric from 200 to 1.2·10^5.
* Method: dense eigvalsh for H ≤ 1500; Lanczos (eigsh, tol 1e-6) with an FFT Toeplitz matvec above that.

| p | α=0.5 | 0.5625 | 0.6 | 0.7 | 0.8 |
|---|---|---|---|---|---|
| 229 | 0.505 | 0.578 | 0.615 | 0.820 | 0.999 |
| 1061 | 0.314 | 0.479 | 0.546 | 0.721 | 0.987 |
| 5641 | 0.467 | 0.592 | 0.668 | 0.781 | 0.991 |
| 12973 | 0.195 | 0.306 | 0.373 | 0.653 | 0.992 |
| 22621 | 0.312 | 0.431 | 0.531 | 0.819 | 0.993 |
| 39461 | 0.161 | 0.280 | 0.368 | 0.560 | 0.961 |
| 68813 | 0.131 | 0.227 | 0.293 | 0.542 | 0.920 |
| 90901 | 0.135 | 0.246 | 0.307 | 0.531 | 0.940 |
| 120017 | 0.146 | 0.227 | 0.303 | 0.568 | 0.956 |

(All 24 primes are in data/intervals.log.)
* Values fluctuate strongly with p. For example p = 5641 and 22621 are high, plausibly primes where small primes are mostly residues, which biases short character sums.
* For α ≤ 0.7 the trend is downward. This is consistent with the repository's theorem (α < 9/16) and suggests, but does not prove, that intervals
  stay well conditioned beyond 9/16.
* At α = 0.8, ρ ≈ 0.92–0.99 throughout, so κ is large at realistic p.

## 5. Multiplicative subgroups and cosets (scripts/subgroups.py → data/subgroups.json.gz)
* Exact spectra via FFT for 203,486 subgroups of Q, over 16,899 primes below 4·10^5, with α = log_p|H| ∈ [0.4, 0.8].
* For fixed α ≤ 0.65 the worst ρ decreases across p-decades. For example, α ∈ [0.5, 0.55]: 0.711, 0.674, 0.518, 0.387 for
  p in [13, 10³), [10³, 10⁴), [10⁴, 10⁵), [10⁵, 4·10⁵).
* ρ ≈ 0.97–1.0 occurs only for index m ≤ 16 (α ≳ 0.75). For a fixed m these sets have |H| ≈ p/m, so they leave every range cp^{1/2+ε} with ε < 1/2.
* Figure: figures/rho_vs_p.png.

## 6. What the numerics do and do not say
* No counterexample was found. Every certified value is < 1, and every exact tiny-p value is < 1 as well (it must be: full spark).
* The p-dependence of the best values found is confounded with the decreasing power of the search, so no decay rate is claimed.
* The interval data at α = 0.8 and the subgroup data at index ≤ 16 show that, at realistic p, κ can be large on supports of size about p^{0.75–0.8}.
