# FR-03 round 3: counterexample direction (heavy compute) — 2026-12-16, Asia/Shanghai (UTC+8)

**Bottom line.** No counterexample was found, and none of the candidate families looks like one. At every fixed size exponent
α ∈ [0.50, 0.70] tested, every family has a best ρ that falls with p, and the decay slopes are many standard errors below 0
(tables in REPORT_tables.md). The family that decays most slowly, and that gives the largest ρ at p ≤ 2·10^6, is
**intervals/APs at primes with a large least quadratic non-residue n_p**. An unconditional completion-plus-Burgess argument (§2)
proves that this family tends to 0 for every α < 3/4. Everything below is evidence, except §2, which is a proof sketch that still
needs an independent check.

Definitions: ρ(S) = max(λ_max, −λ_min)(A_S)/√p with A_S = (χ(x−y))_{x,y∈S}, and k = |S| = round(p^α).

## 1. What a counterexample must do (the admissibility question in the brief)
FR-03 asserts a bound for **some** ε>0. A disproof must therefore defeat **every** ε: for each ε there must be sets with
|S| ≤ c p^{1/2+ε} and ρ → 1. Sizes p^α with α<1 are admissible for suitable ε. But a family that works only at α = 0.8 kills only
ε ≥ 0.3, so it does not disprove FR-03. The decisive regime is α ↓ 1/2. In any case the interval data at α = 0.8
(ρ ≈ 0.88–0.95 for p ≤ 10^6, flat slope −0.024 ± 0.004) are a finite-size effect. The random-Toeplitz model
ρ ≈ √(2α log p · p^{α−1}) saturates at 1 until p ≈ 10^8 or more when α = 0.8. At α ≤ 0.75, Paley and random-circulant controls decay at
indistinguishable rates (T1).

## 2. Proposition (single AP / interval; unconditional). *Proof sketch, needs a referee check.*
For every δ>0 there are η>0 and C such that, for every prime p and every S contained in an arithmetic progression of length
L ≤ p^{3/4−δ}, ρ(S) ≤ C p^{−η}.

*Sketch.* Dilation and translation preserve ρ (dilation by d multiplies A by χ(d)), so take S ⊆ I = [0,L). By Cauchy interlacing,
ρ(S) ≤ ρ(I). A_I is Toeplitz with real symbol f(θ) = Σ_{0<|h|<L} χ(h)e(hθ), so |v*A_I v| = |∫|Σv_x e(xθ)|² f| ≤ sup|f|·‖v‖².
Complete: χ(h) = p^{−1/2}Σ_b χ(b)e(bh/p) (p≡1 mod 4), so f(θ) = p^{−1/2}Σ_b χ(b)D(θ+b/p), where D is the Dirichlet kernel of
length 2L−1. Split b into consecutive blocks of length M = p^{1/4+δ/2}.
(i) Main term: Σ_j D(b_j)Σ_{B_j}χ. Burgess (prime modulus, r large) gives |Σ_{B_j}χ| ≤ M p^{−η₁}, uniformly in position. Also
Σ_j |D(b_j)| ≪ L + (p/M) log p. Hence this term is ≪ (LM + p log p) p^{−η₁}.
(ii) Variation term: ≤ M · TV(D) ≪ M L log L ≤ p^{1−δ/2} log p.
Since LM ≤ p^{1−δ/2}, we get |f| ≪ p^{1/2−η} log p. ∎
Numerical check: for p = 33049, 100049, 515761 and α ∈ {0.55, 0.65}, sup f/√p is always ≥ ρ(I) (t2.py).
*Remarks.* This beats the repo's 9/16 only for S inside **one** AP (or several APs sharing a step and lying inside one short AP).
The 9/16 result covers unions of APs with different steps, whose cross blocks are linearly twisted sums (Heath-Brown–Pierce).
That is consistent with results.md §5. The argument is classical (Pólya–Vinogradov-style completion), so it is likely folklore.
Burgess's own limit means it cannot reach α ≥ 3/4.

## 3. Strongest family found: intervals at biased primes (Jobs C, C2; T3)
Primes p ≡ 1 mod 8 with χ(q) = +1 for all primes q < n_p (n_p up to 47 for p < 2·10^7) were found by Euler's criterion.
At these primes, short intervals are far more coherent than anything else tested:

| p | n_p | ρ(I), k=p^0.50 | k=p^0.55 | k=p^0.60 | next p≡1(4): ρ at p^0.55 |
|---|---|---|---|---|---|
| 87481 | 29 | **0.455** (k=296, certified ≥ 0.4550) | **0.594** (k=522, cert. ≥ 0.5936) | 0.733 | 0.191 |
| 515761 | 37 | 0.382 (k=718, cert. ≥ 0.3823) | 0.512 (k=1386, cert. ≥ 0.5124) | 0.656 | 0.231 |
| 1672609 | 37 | 0.324 (k=1293, cert. ≥ 0.3240) | 0.448 (k=2648, cert. ≥ 0.4480) | 0.593 | 0.132 |

* These sets are **stronger than every earlier adversarial search**. At k = √p (half the round-2 size 2√p), p = 87481 gives
  ρ ≥ 0.455 (certified), against 0.395 from round-2 annealing at p = 100049 with k = 2√p.
* Mechanism (checked): ρ(I) ≈ the Fejér-weighted mean of χ near frequency 0, i.e. the Rayleigh quotient of the constant vector
  ("fej" column, within 0.01 of ρ(I)). This in turn is driven by the density of n_p-smooth numbers in [1,L].
* Trend along record-biased primes (11 primes, 3·10^4 ≤ p ≤ 1.67·10^6), slope of log ρ against log p:
  α = 0.50: −0.094 ± 0.007; 0.52: −0.086 ± 0.008; 0.55: −0.077 ± 0.008; 0.60: −0.059 ± 0.008. Every slope is clearly negative, but the decay is slow.
* Asymptotics: §2 forces ρ → 0 for α < 3/4 unconditionally. Heuristically, under GRH (n_p ≤ 2 log²p), ρ(I) ≈ Ψ(L,n_p)/√p ≤ p^{−1/4+ε/2+o(1)}.
  The slow observed decay comes from the o(1) term (n_p grows only from 29 to 37 over this range).
* The local search does not improve on interval seeds at these primes; they are local optima (T5). From GAP2 or random seeds it
  stays far below them (e.g. 0.373 against 0.639 at p = 483289, α = 0.6). **The local search is much weaker than the right structured guess.**

## 4. Structured families, exact spectra, p ≤ 10^6 (Job A; T1, T2)
Families: intervals (60 primes); rank-2/3/4 GAPs; flat GAP2 with L2 ∈ {2,4,8}; Bohr truncations of the top eigenspace
(top-k |Σ cos(2π b_i x/p+φ_i)|, b_i ∈ Q, with 2/4/8 frequencies); common residue-neighbourhoods of random cliques (the pattern sets
{x: χ(x−c_i)=1 ∀i}); and random k-sets. Every family was run both on Paley and on a **random symmetric ±1 circulant control** with the
same algorithm and budget. Across 13 primes from 10^3 to 10^6 and α ∈ {0.55, 0.6, 0.65, 0.7}:
* Every family's best-of-trials ρ decays. Slopes for p ≥ 10^4 run from −0.105 to −0.237 (α=0.55: −0.19 to −0.24; α=0.7: −0.105 to −0.153),
  and the Paley and control values agree within trial noise.
* The only Paley excesses over control are at primes with small-prime bias, e.g. p = 177841 (n_p = 7): flat GAP2 gives 0.598 against 0.341
  for the control at α=0.65. This is the same mechanism as §3.
* At p = 10^6, α = 0.55, the best structured ρ is 0.155 (flat GAP2), and random sets give 0.089.

## 5. FFT-guided swap local search (Job B; T4) and calibration
New scalable search (lib3.local_search). Each step computes w = A u over all of Z_p with one FFT, swaps out the r smallest |u_x| for the r
largest |w_x| outside S, and recomputes the top eigenpair (dense for k ≤ 6000, otherwise FFT-Lanczos). Annealing kicks get it out of local optima.
Calibration: p=4001, k=2√p gives 0.739 in 3 s, above the round-2 0.727.
* At k = 2√p and at α = 0.55, Paley ≤ control, and both sit about 5–10% above the random-matrix max-subset heuristic 2√(k log(p/k)/p).
  So the found Paley values at these sizes look like generic ±1 behaviour.
* p = 200017 (n_p = 5), α = 0.6, GAP2 seed: ρ = 0.559, certified ≥ 0.5588 (k = 1516), against 0.448 for the control. The set keeps strong rank-2
  lattice structure (|1̂_S| peaks of 0.88k), i.e. it again exploits small-prime bias.
* At α ≥ 0.65 the control beats Paley (0.94 vs 0.70 at α=0.7). This is because the random circulant's spectrum is not flat, so it has
  frequency windows with eigenvalues above √p. The control is therefore only meaningful for α ≤ 0.6.
* Job B finished only p ∈ {50021 (c2), 100049, 200017} within budget, because the tasks run largest first. Its values are loose lower bounds.

## 6. Certificates (certify3.py → cert_inputs_certificates.json)
The lower bounds are **exact**: an integer vector v = round(10^4·eigvec), with the Rayleigh quotient v^T A_S v / v^T v computed in exact int64 arithmetic
(R_num, R_den stored), then ρ ≥ √(R²/p). The upper bounds are float Cholesky of (λ+0.01√p)I − A_S, with a margin far above the backward-error bound,
so they are validated but not fully rigorous. All 7 certified sets are listed in §3 and §5.

## 7. Assessment
* **No family shows ρ → 1 at any fixed α ∈ [0.5, 0.7].** All fitted slopes are negative. Most are ≥ 5σ from 0; the noisiest (flat GAP2 with L2=2, sensitive to biased primes) are only
  2.4–4σ. The most dangerous family, biased-prime intervals, is ≥ 7σ.
* Separating search weakness from real decay: (a) the structured families use exact spectra, so they have no search weakness. (b) The local search
  is demonstrably weak (it misses the biased-prime intervals), so local-search decay on its own proves little. (c) The decay that matters, along biased
  primes, is proved to continue (§2, α<3/4).
* Heuristically, ρ_K → 0 at K = p^{1/2+ε} for every ε < 1/2. This follows from the random-matrix model, which matches the generic-set data,
  together with the smooth-number model, which matches the biased-AP data. A counterexample would need a non-AP structure correlating with χ beyond
  Burgess/Weil. For prime p no such structure is known: the F_{q²} subfield mechanism has no analogue.
* For the theory track: the worst cases at accessible p are **multiplicatively biased short APs**, not random or additive-combinatorial sets.
  Any proof attempt or sharper numerics should test against intervals and rank-2 lattices at primes with a large least non-residue.
  The §2 argument handles single APs. Unions of APs with distinct steps at biased primes are the natural next stress test, because that is
  exactly where the repo's 9/16 barrier sits. Not run yet: flat GAP2 at biased primes only reached ρ slightly above the same-size interval at α=0.6.

## Files (all in this folder)
lib3.py (kernels, FFT matvec, Toeplitz, local search, families) · jobA_structured.py → data_structA.jsonl · jobB_search.py → data_searchB.jsonl ·
jobC_biased.py → data_biasedC.jsonl · jobC2_lowalpha.py → data_biasedC_lowalpha.jsonl · jobD_biased_search.py → data_biasedD.jsonl ·
certify3.py, make_cert_inputs.py → cert_inputs_certificates.json · make_tables.py → REPORT_tables.md (all tables) · analyzeA.py, analyzeBC.py,
t0–t3.py (checks) · job*.log. Run with OMP_NUM_THREADS=1.
