# Referee report — round-3 counterexample search (round3_search/)

Referee: independent check. I did not edit any author files. My outputs are in review/ only:
check_round3_search_certs.py/.log (certificates, n_p) and check_round3_search_theory.py/.log (symbol sanity check, record n_p scan).

Nothing here is fatal. One item adds to the result: §2 is correct, and the same argument with one more classical input
(Burgess's partial Gaussian sums) also removes the 9/16 barrier for **unions of common-step APs**. This contradicts
the remark in REPORT §2 and results.md §5. See 1.4.

---

## Item 1 — REPORT §2: one AP of length ≤ p^{3/4−δ} ⇒ ρ(S) ≤ C p^{−η}

**Verdict: (a) correct.** The twist e(kθ) for arbitrary real θ is handled legitimately.
Novelty: (b), meaning standard Pólya–Vinogradov duality plus Burgess, very likely folklore. I found no explicit statement of sup_θ bounds in the range
√p ≤ L ≤ p^{3/4} to cite. Cite it as "classical completion + Burgess (cf. Hildebrand 1986; Burgess, Partial Gaussian sums)".
**It is not a restatement of Heath-Brown–Pierce.** HBP beat the *trivial bound L* for twisted sums of short length (L ≲ p^{1/2+1/(4(r−1))}).
§2 beats *√p* for long sums L ≥ √p, by working on the dual side, which has length p/L ≥ p^{1/4+δ}. These are complementary regimes.
The 9/16 in the repo (PR #403) comes from using HBP on the primal side, where the bound HBP(L) ≤ √p·p^{−η} forces L ≤ p^{9/16−}.
Duality does not have that limitation.

### 1.1 Why the twist is harmless
Completion gives χ(h) = p^{−1/2} Σ_b χ(b) e(bh/p) (χ is real, and τ(χ)=√p for p≡1 mod 4). Then
f(θ) := Σ_{0<|h|<L} χ(h) e(hθ) = p^{−1/2} Σ_{b mod p} χ(b) D_L(θ + b/p), with D_L(φ) = Σ_{|h|<L} e(hφ) = sin((2L−1)πφ)/sin(πφ) **real**.
So θ only **translates** the kernel, putting its center at b₀ ≡ −θp. Burgess is uniform in the starting point, so no twisted Burgess is needed.
The residual oscillation of D_L in b has frequency about L/p per unit b. Over a block of length M, the phase moves by ML/p ≤ p^{−δ/2}.
That is exactly why the "M·L·log L" variation term is small. I checked each step below and they all hold.

### 1.2 Clean statement
**Proposition A (single AP, up to p^{3/4}).** Fix δ∈(0,1/4). There are C=C(δ) and η=η(δ)>0, for example η = min{(2δr−1)/(4r²), δ/2} − o(1) with r=⌈1/δ⌉,
such that for every prime p ≡ 1 mod 4 and every S contained in an arithmetic progression {a+dℓ : 0≤ℓ<L} with d≢0 and L ≤ p^{3/4−δ}:
max(λ_max, −λ_min)(A_S) ≤ C p^{1/2−η}. Hence ρ(S) ≤ C p^{−η}, and the frame-coherence quantity is ≤ C p^{−η} + √(|S|/p) → 0.

### 1.3 Proof
1. *Reductions.* Translation leaves A_S unchanged. Dilating by d^{−1} changes A_S by the global sign χ(d), which preserves the spectral radius.
   Cauchy interlacing gives ‖A_S‖ ≤ ‖A_I‖ for I=[0,L). A_I is Toeplitz with symbol f, so |v*A_I v| ≤ sup_θ|f(θ)|·‖v‖².
2. *Completion.* As in 1.1, |f(θ)| ≤ p^{−1/2}|Σ_b χ(b) g(b)| with g(b)=D_L(θ+b/p), |g| ≤ min(2L, 1/(2‖θ+b/p‖)),
   and Σ_b |g(b+1)−g(b)| ≤ ∫₀¹|D_L'| ≤ C L log L.
3. *Blocks.* Cut Z/p into intervals B_j of length M = ⌈p^{1/4+δ/2}⌉, plus one leftover piece of length < M. Choose the cut so the leftover sits at distance ≥ p/3 from b₀. There |g| ≤ 3/2, so it contributes ≤ 2M.
   Write Σ_{B_j} χ g = g(b_j) Σ_{B_j} χ + Σ_{B_j} χ(b)(g(b)−g(b_j)).
4. *Main term.* Burgess (prime p, any r≥2, uniform in the start): |Σ_{B_j}χ| ≤ C_r M^{1−1/r} p^{(r+1)/(4r²)} log p = M·p^{−η₁+o(1)},
   where η₁=(2δr−1)/(4r²)>0 for r>1/(2δ). Also Σ_j |g(b_j)| ≤ C(L + (p/M) log p). So the main term is ≤ (LM + p log p)·p^{−η₁+o(1)}.
5. *Variation.* Σ_j Σ_{B_j}|g(b)−g(b_j)| ≤ M·Σ_b|Δg| ≤ C M L log L.
6. *Conclusion.* LM ≤ p^{1−δ/2}, so |f| ≤ p^{−1/2}·[p^{1−η₁+o(1)} + C p^{1−δ/2} log p] = O(p^{1/2−η}). ∎

(REPORT's sketch does not say how it handles the leftover block. The placement argument in step 3 closes that gap.)

### 1.4 Relation to the repo, Thm 4/5 and Cor 8, and a correction to REPORT/results.md
* **Single AP.** The repo's 9/16 (PR #403) becomes 3/4 − δ. The family exponent improves from ε<1/16 to ε<1/4.
* **Unions of r APs with a common step and arbitrary offsets. REPORT §2 / results.md §5 say these "still need HBP, so 9/16 stays". That is wrong as stated.**
  The cross block has symbol Σ_{|h|<L} χ(c+h)e(hθ) = p^{−1/2} Σ_b χ(b) e(bc/p) D_L(θ+b/p). Run the same blocks, with
  Σ_{B_j} χ(b)e(bc/p) in place of Σ_{B_j}χ. Here c is an integer, so this is exactly Burgess's **partial Gaussian sum**
  (Burgess 1988/89: ≪ M^{1−1/r} p^{1/(4(r−1))} log²p, uniform in c and in the start). It saves a power of p once
  M = p^{1/4+δ'} and r−1 > 1/(4δ'). The variation term is unchanged because |χ(b)e(bc/p)| ≤ 1.
  So every block of A_S is O(p^{1/2−η}), and ‖A_S‖ ≤ r·C p^{1/2−η}. **Proposition A extends verbatim to S ⊂ ⋃_{i≤r}(c_i + d·[0,L)) with L ≤ p^{3/4−δ}, for any fixed r**
  (and in fact for r ≤ p^{η−}). This supersedes the repo's common-step 9/16 theorem completely. Results.md §5's claim that "improving 9/16 needs a better Burgess-type bound" should be withdrawn.
  The real twist θ from HBP is only needed on the primal side. On the dual side the twist is rational with denominator p, which classical Burgess covers.
  The barrier is now 3/4: the dual length p/L must exceed the Burgess range p^{1/4}.
  (Distinct steps d_i ≠ d_j: the cross blocks are not Toeplitz, so this is not covered.)
  Numerical sanity check (check_round3_search_theory.log): sup_θ|symbol|/√p at L=p^{0.7} is 0.50–0.62 for random c at p≈10⁶, and smaller than for c=0.
* **Thm 5 / Cor 5.3.** H0 now holds for one AP (or the union above) up to p^{3/4−δ}, with θ₀=Cp^{−η}. Lemma 5.1 needs H ≤ p/3, which holds.
  So Cor 5.3 covers "AP-union of length ≤ p^{3/4−δ} plus an arbitrary T with |T| ≤ τ₁√p".
* **Cor 8 (Freiman 2.4).** The admissible size becomes 1.4|S| ≤ p^{3/4−δ}.
* **Thm 4 (dichotomy / energy).** Unaffected, but its "structured" alternative is now harmless up to p^{3/4} instead of p^{9/16}.
* Suggest adding Proposition A plus its extension to results with the label "classical completion + Burgess; likely folklore".

## Item 2 — do the lower bounds certify?

**Verdict: yes, but 5 of the 7 quoted constants are rounded UP and must be truncated.** All 7 certificates reproduce exactly.
I recomputed the Legendre symbol independently (checked against Euler's criterion), recomputed the eigenvectors, and did an exact Python-integer Rayleigh quotient.
R_num/R_den is identical to cert_inputs_certificates.json in every case.

| p | k | exact Rayleigh bound | REPORT says | correct statement |
|---|---|---|---|---|
| 87481 | 296 | 0.455004 | ≥0.4550 | ok |
| **87481** | **522** | **0.593558** | ≥0.5936 | **≥0.5935** |
| 515761 | 718 | 0.382268 | ≥0.3823 | ≥0.3822 |
| 515761 | 1386 | 0.512409 | ≥0.5124 | ok |
| 1672609 | 1293 | 0.323991 | ≥0.3240 | ≥0.3239 |
| 1672609 | 2648 | 0.447962 | ≥0.4480 | ≥0.4479 |
| **200017** | **1516** | **0.558794** | ≥0.5588 | **≥0.5587** |

The overstatements are all < 1e−4, but a "certified ≥" must be rounded down.
* For these sets −λ_min/√p is only 0.07–0.21, so ρ=λ_max/√p and the bounds are certificates for ρ.
* The upper bounds in certify3.py come from a float Cholesky of (λ+0.01√p)I−A_S. They are float-validated, not rigorous, and they bound λ_max only, not ρ.
  Label them "numerical". To make them rigorous, use an LDLᵀ with interval arithmetic, or the exact-integer check from round 2.
* Least non-residues: 87481→29, 515761→37, 1672609→37, 177841→7, 200017→5 are all confirmed, and all these primes are ≡1 mod 8.
  **Minor:** REPORT §3 says "n_p up to 47 for p<2·10⁷". A full scan finds p=9257329 with n_p=53, which is a record and is prime and ≡1 mod 8. Change the text to 53, or say the search was not exhaustive.

## Item 3 — slopes, σ, and interpretations

**Verdict: the slopes are fine as descriptive statistics. The σ values are only indicative, and three interpretations overreach.**
* Method: OLS on log ρ vs log p with SE = √(SSR/(n−2)/Σ(x−x̄)²). This assumes independent, homoscedastic errors. Here the residuals are
  (i) maxima over random trials (best-of-trials gives a biased, skewed statistic whose bias depends on how many trials each p got),
  (ii) driven by the arithmetic of p (n_p and small-prime bias), which is heavy-tailed, and (iii) from only 8–11 points. Quote "±" as a rough spread,
  not a 1σ interval, or use leave-one-out/bootstrap over primes. Several rows (for example GAP2_L2=2 with an outlier of 0.598/0.661) show the SE is fragile.
* The biased series uses record primes, so n_p grows with p. This confounds bias with size. The effect probably pushes the slope toward 0, so the observed decay is conservative.
  But the series is still only a sample, not the worst set for each p.
* Decay of the *found* values says nothing about ρ_K, which is a max over all S. "Structured families show no search weakness" overreaches, because the parameters
  (GAP steps, Bohr frequencies) are sampled at random.
* "A counterexample would need non-AP structure correlated beyond Burgess/Weil; no such structure is known" is too strong. For multiplicative subgroups (Thm 3(c), the Bourgain-type problem),
  rank≥2 GAPs (TB2), and sumsets, the needed bound is **open**. These are not known counterexamples, but they are not known to be safe either. Say "no structure is known to
  produce one; several structured classes remain uncontrolled".
* GRH heuristic: Bach's n_p < 2log²p is correct, and Ψ(L,2log²p)=L^{1/2+o(1)} gives the stated p^{−1/4+…} size. But this models only the θ=0 / Fejér mean.
  GRH does not directly bound sup_θ of twisted sums. Label it a heuristic. For α<3/4 it is superseded by Proposition A anyway.
* §1: the claim that α=0.8 behaviour is a "finite-size effect" is unproven. Nothing is known for α≥3/4 by these methods. Also, the c=0 symbol at L=p^{0.7} is still ≈0.78√p at p≈10⁶,
  so convergence is slow and the numerics cannot separate the two cases.

## Summary
1. §2 is correct (folklore-level duality, not HBP). Clean proof above. **Its extension to common-step AP unions (via Burgess partial Gaussian sums) also lifts the repo's 9/16 to 3/4. Results.md §5 and REPORT §2 should be corrected.**
2. The certificates hold exactly. Truncate 5 constants (0.5935, 0.3822, 0.3239, 0.4479, 0.5587). The upper bounds are non-rigorous and cover λ_max only. The record n_p is 53, not 47.
3. Treat σ as indicative only, and soften the three interpretive claims. Nothing is fatal.
