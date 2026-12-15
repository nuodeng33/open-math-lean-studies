# FR-03 — round 4: common-step progression unions up to p^{3/4−δ}, 2026-12-16 (Asia/Shanghai)

**Status: FR-03 remains open.** Round 4 proves one new structured case (Theorem 9). It does not touch general supports S.
Notation as in results_round3.md: A_S = (χ(x−y))_{x,y∈S}, χ the Legendre symbol, e(x) = e^{2πix}, ‖x‖ = distance to the nearest
integer, ‖·‖ on matrices = spectral norm, ρ(S) = ‖A_S‖/√p, τ = Σ_b χ(b)e(b/p) with |τ| = √p.
The Gram deviation of (Φ_p)_S is ≤ ρ(S) + √(|S|/p) (results.md Thm 2.2), and κ₂² ≤ (1+Δ)/(1−Δ) when the deviation is Δ < 1.

**Sources.** The result was found during the round-3 counterexample search (round3_search/REPORT.md §2, single AP, sketch only).
Two referees independently checked it and extended it to common-step unions:
* review/REVIEW_round3_search.md §1;
* review/VERIFY_three_quarters.md, a complete proof via Burgess's partial Gaussian sums.

The proof below follows VERIFY_three_quarters.md §1.

| # | Statement | Type | Lean |
|---|---|---|---|
| Thm 9 | S in R common-step APs, each of length ≤ p^{3/4−δ} ⇒ ‖A_S‖ ≤ C R p^{1/2−η} log³p | **unconditional**, asymptotic; routine completion + Burgess | linear algebra fully formalized; Burgess/completion is the explicit hypothesis HB (PaleyFrame/Round4.lean) |
| Cor 9.1 | Cor 5.3 (Thm 5 + arbitrary T, |T| ≤ τ√p) with S₀ up to p^{3/4−δ} | unconditional, asymptotic | assembly from Round3.lean with the new H0 |
| Cor 9.2 | Small doubling (Freiman 2.4) up to 1.4|S| ≤ p^{3/4−δ} | unconditional, asymptotic | paper |
| §3 | Errata: the "9/16 stays / needs a better Burgess bound" claims are withdrawn | erratum | – |
| §5 | Round-3 counterexample search: summary and certified lower bounds | numerics | – |

---------------------------------------------------------------------------------------------------------------------------

## 1. Theorem 9

**Theorem 9 (unconditional).** Let 0 < δ < 1/4. Fix an integer r ≥ 2 with r > 1 + 1/(2δ), and put

  η := δ/(2r) − 1/(4r(r−1)) > 0.

There is a constant C = C(δ, r) with the following property. Let p be an odd prime, d ∈ F_p^×, R ≥ 1, and a₁, …, a_R ∈ F_p. Let L ≤ p^{3/4−δ}, and let

  S ⊆ ⋃_{s=1}^{R} {a_s + dℓ : 0 ≤ ℓ < L}.

Then

  ‖A_S‖ ≤ C·R·p^{1/2−η}·log³p,  hence ρ(S) ≤ C R p^{−η} log³p.

In particular, for p ≡ 1 (mod 4) and R = o(p^{η}/log³p) (e.g. R fixed), the Gram deviation of (Φ_p)_{S∪{∞}} is
≤ C R p^{−η}log³p + √(R p^{−1/4−δ} + 1/p) → 0, so κ₂ → 1 uniformly over such S.

Here r is the Burgess moment parameter; R (the number of progressions) is a different quantity.
Example: δ = 0.05 with r = 21 gives η ≈ 6.0·10⁻⁴. For small δ the choice r ≈ 1/δ gives η ≈ δ²/4.

### 1.1 Proof

**Lemma 1 (Toeplitz blocks).** Let I₁, I₂ be finite integer intervals and T = (t(i−j))_{i∈I₁, j∈I₂}. Put
F(θ) = Σ_{k∈I₁−I₂} t(k)e(kθ). Then ‖T‖ ≤ sup_θ |F(θ)|.

*Proof.* For u ∈ ℂ^{I₁} and v ∈ ℂ^{I₂}, let Û(θ) = Σ u_i e(iθ) and V̂(θ) = Σ v_j e(jθ). Then
∫₀¹ conj(Û)·F·V̂ dθ = Σ_{i,j,k} conj(u_i) t(k) v_j ∫₀¹ e((k+j−i)θ)dθ = u*Tv.
By Cauchy–Schwarz and Parseval, |u*Tv| ≤ ‖F‖_∞ ‖Û‖₂ ‖V̂‖₂ = ‖F‖_∞ ‖u‖ ‖v‖. ∎

The proof is identical for square and rectangular blocks. The discrete version, with θ restricted to the N-th roots of unity for
N ≥ |I₁| + |I₂| − 1, is what Lean checks (§4).

**Burgess-type input.** For 1 ≤ M < p, let B(M) := sup over integers a, N₀ and 1 ≤ H ≤ M of |Σ_{N₀<n≤N₀+H} χ(n) e(an/p)|.
* Burgess, "Partial Gaussian sums", Bull. London Math. Soc. 20 (1988) 589–592, proves
  Σ_{N₀<n≤N₀+H} χ(n)e(an/p) ≪_r H^{1−1/r} p^{1/(4(r−1))} log²p for every r ≥ 2 and all integers a, N₀, and H ∈ (0, p).
  Our source for this statement is the zbMATH review, as quoted in VERIFY_three_quarters.md.
* Heath-Brown–Pierce (arXiv:1404.1677), Thm 1.4, gives the same exponent for any real linear phase, with constants depending only on r
  and ε. Its condition H < p^{1/2+1/(4(r−1))} holds below because M ≈ p^{1/4+δ/2} < p^{1/2}.
* The bound increases with H, so B(M) ≪_r M^{1−1/r} p^{1/(4(r−1))} log²p, and this covers pieces shorter than M too.

With M = ⌈p^{1/4+κ}⌉ this reads B(M) ≤ C_r M p^{−η₁} log²p, where η₁ = κ/r − 1/(4r(r−1)).

**Lemma 2 (dual bound).** Let I be an integer interval of length N ≤ 2p^{3/4−δ}, and θ ∈ ℝ. Then
|Σ_{n∈I} χ(n) e(nθ)| ≤ C p^{1/2−η} log³p, with η as in Theorem 9.

*Proof.*
1. *Completion.* Σ_b χ(b)e(bn/p) = χ(n)τ holds for every integer n; at n ≡ 0 both sides vanish. Write I = {N₀, …, N₀+N−1} and
   E(x) = Σ_{0≤m<N} e(mx). Then
   Σ_{n∈I} χ(n)e(nθ) = τ^{−1} e(N₀θ) Σ_{b=0}^{p−1} ψ(b) g(b), with ψ(b) = χ(b)e(N₀b/p) and g(b) = E(θ + b/p).
   Here |E(x)| ≤ min(N, 1/(2‖x‖)).
2. *Variation.* |E′(x)| ≤ min(2πN², C(N/‖x‖ + 1/‖x‖²)), so ∫₀¹|E′| ≤ C N log(N+1). The points θ + b/p cut the circle into disjoint
   arcs, so the cyclic total variation satisfies V := Σ_b |g(b+1) − g(b)| ≤ C N log p.
3. *Blocks and Abel summation.* Split {0, …, p−1} into ⌈p/M⌉ consecutive blocks J = {u, …, v} of length ≤ M.
   - On each block, with Ψ(b) = Σ_{u≤t≤b} ψ(t), Abel summation gives |Σ_J ψg| ≤ B(M)(sup_J|g| + V_J).
   - Each |Ψ(b)| is a partial Gaussian sum (frequency a = N₀) of length ≤ M, so |Ψ(b)| ≤ B(M).
   - The last, shorter block needs no special treatment, because B(M) covers every length ≤ M.
4. *Sum of block maxima.*
   - Blocks containing a point with ‖θ + b/p‖ ≤ 2M/p: there are at most 6 of them (counted cyclically), each with sup ≤ N.
   - The remaining blocks, ordered on each side of the peak: the k-th one has all its points at distance ≥ kM/p, so sup_J|g| ≤ p/(2kM).
   - Hence Σ_J sup_J|g| ≤ 6N + (p/M)(1 + log p).
5. *Exponents.* Combine the steps with |τ| = √p and M = ⌈p^{1/4+κ}⌉:
   |Σ_{n∈I}χ(n)e(nθ)| ≤ p^{−1/2} B(M)[6N + (p/M)(1+log p) + C N log p]
     ≤ C_r log³p · [p^{1/2−η₁} + p^{−1/2}·M·N·p^{−η₁}]
     ≤ C_r log³p · [p^{1/2−η₁} + 4p^{1/2+κ−δ−η₁}].
   Take κ = δ/2. The second term is then ≤ p^{1/2−δ/2−η₁}, and η₁ = δ/(2r) − 1/(4r(r−1)) = η.
   η > 0 holds exactly when 2δ(r−1) > 1, i.e. r > 1 + 1/(2δ). ∎

**Proof of Theorem 9.**
1. Assign each x ∈ S to one progression s(x), with position ℓ(x) ∈ [0, L), so that S = ⊔_s S_s.
2. For x = a_s + dℓ and y = a_t + dℓ′, χ(x−y) = χ(d)·χ(c_{st} + ℓ − ℓ′), where c_{st} is an integer representative of (a_s − a_t)d^{−1}.
   So A_{S_s,S_t} is a submatrix of the Toeplitz block χ(d)(χ(c_{st} + ℓ − ℓ′))_{ℓ,ℓ′∈[0,L)}.
3. That block's symbol is F(θ) = Σ_{|k|<L} χ(c+k)e(kθ) = e(−cθ)Σ_{n∈(c−L, c+L)} χ(n)e(nθ).
   This is a twisted sum over an interval of length 2L − 1 ≤ 2p^{3/4−δ}.
4. Lemma 1 and Lemma 2 give ‖A_{S_s,S_t}‖ ≤ C p^{1/2−η}log³p for every pair (s, t), including s = t (where c = 0).
5. *Lemma 3 (block combination).* ‖A_S‖ ≤ ‖(‖A_{S_s,S_t}‖)_{s,t}‖ ≤ R·max_{s,t}‖A_{S_s,S_t}‖.
   (In quadratic-form terms: |fᵀA_S f| ≤ Σ_{s,t} B a_s a_t = B(Σ_s a_s)² ≤ R·B·Σ_s a_s² = R·B‖f‖², with a_s = ‖f|_{S_s}‖.)
6. The ∞ column contributes only the √(|S|/p) term (results.md Thm 2.2). ∎

This uses exactly the repository's framework (FR-03/progression-supports.md, PR #403): the same Toeplitz-symbol reduction and the same
block combination. Only the character-sum step changes: the symbol is bounded on the **dual** side, after completion.

### 1.2 Novelty (honest statement)
* The underlying principle is classical: completion plus Burgess on the dual sum, of length p/N (Pólya–Vinogradov/Burgess duality; cf.
  Hildebrand 1986 and Burgess 1988). **Theorem 9 is a routine application of it, not a new technique.**
* As far as we found, nobody has applied it to FR-03 or Paley frames before. We checked:
  - the upstream FR-03 files;
  - PR #403 (progression-supports.md);
  - Bandeira–Mixon–Moreira (arXiv:1410.6457);
  - Heath-Brown–Pierce;
  - web searches.

  The search was not exhaustive: forks and Satake's papers were not fully read.
* Its contribution to FR-03 is to raise the structured (common-step AP union) family from ε < 1/16 to ε < 1/4. It gives nothing for
  general S.

### 1.3 Why 9/16 was the method's choice, not a barrier
PR #403 applies Heath-Brown–Pierce Thm 1.4 to the **primal** symbol Σ_{|h|<H}χ(c+h)e(hθ), of length ≈ 2H.
* HBP gives H^{1−1/r}p^{1/(4(r−1))+ε}, and this must beat √p outright. That forces H < p^{(r/(r−1))(1/2 − 1/(4(r−1)))}:
  - r = 2 gives 1/2;
  - r = 3 gives 9/16;
  - r = 4 gives 5/9.

  So 9/16 is the optimum **of that route** (results.md §5).
* The dual route needs only *some* power saving on blocks of length p^{1/4+κ} after completion. Its only constraint is that the dual length
  p/L exceed the Burgess threshold p^{1/4}, i.e. L < p^{3/4}. Nothing in the dual route fails before 3/4.
* The real phase θ, which needed HBP on the primal side, becomes on the dual side a translation of the kernel plus a rational twist
  e(N₀b/p). Classical Burgess (1988) covers that twist.
* The new barrier is 3/4. Going beyond L = p^{3/4} on the dual side needs a sub-Burgess bound (blocks shorter than p^{1/4}).
  On the primal side, sums of length ≥ p^{3/4} would have to beat √p, which neither Pólya–Vinogradov nor Burgess gives.

### 1.4 Caveats
* **Asymptotic only.** η is minute: η ≈ δ²/4 for small δ, and ≤ 0.0125 even at δ → 1/4. C is not explicit, and the log³p factor
  dominates p^{−η} at every computable p. **Theorem 9 says nothing about any specific p.** Accordingly, the near-1 numerics in §6 do not
  contradict it.
* **Distinct steps remain open.** If d_s ≠ d_t, the cross blocks are not Toeplitz, and Theorem 9 does not apply. Unions of APs with
  different steps, and genuine rank-2 GAPs (Theorem 6 / TB2 in results_round3.md), remain open. So do multiplicative subgroups and sumsets.
* The range of R: the argument gives ρ → 0 only for R = o(p^{η}/log³p).

## 2. Consequences for earlier rounds

**Corollary 9.1 (Theorem 5 / Corollary 5.3 with the new range).** In results_round3.md Cor 5.3, replace "each of length ≤ p^{9/16−η}" by
"each of length ≤ p^{3/4−δ}" (0 < δ < 1/4, r fixed). The conclusion is unchanged: Δ = τ + 8^{1/4}√(rτ) + o(1), with τ_r as before
(τ₁ ≈ 0.2168, τ₂ ≈ 0.1329).
*Proof.* The hypothesis H0 (‖A_{S₀}‖ ≤ θ₀√p with θ₀ → 0) now holds with θ₀ = C r p^{−η}log³p by Theorem 9. The other steps of Cor 5.3
survive with H_j = ⌊p^{3/4−δ}⌋ after padding:
* Lemma 5.1 needs 3H_j ≤ p, which holds;
* W**(H_j)/√p = 2√2 + o(1);
* 2(H_j+1)/p ≤ 3p^{−1/4−δ} → 0;
* √(|S|/p) ≤ ((r p^{3/4−δ} + τ√p + 1)/p)^{1/2} → 0. ∎

All the round-3 caveats apply unchanged: asymptotic suprema, a non-effective p₀, and vacuity at p ≈ 10⁴.
The Lean assembly progression_plus_condLE_weighted (Round3.lean) is generic in H0, so it covers this case as is.

**Corollary 9.2 (small doubling).** In results_round3.md Cor 8, the admissible size becomes 1.4|S| ≤ p^{3/4−δ}. With T as in Cor 9.1,
Δ = τ + 8^{1/4}√τ + o(1); without T, κ → 1.
*Proof.* By Freiman's 2.4-theorem, S lies in one progression of length ≤ |2S| − |S| + 1 < 1.4|S|. Apply Theorem 9 with R = 1, then
Cor 9.1. ∎

**Proposition 7 (results_round3.md) is superseded where applicable.**
* For bounded R, and more generally R ≤ p^{η−o(1)}, Theorem 9 covers every common-step union with lengths up to p^{3/4−δ}.
  Prop 7 stopped at H ≤ p^{9/16}.
* Prop 7 remains stronger only in the regime of many short rows. Its condition R·H^{2/3} ≤ p^{3/8−2ε} allows, for example, R up to
  p^{1/24−2ε} at H = p^{1/2}, whereas Theorem 9 needs R ≤ p^{η} with η ≤ 0.0125.
* Its remark "it never exceeds the rank-1 size p^{9/16}" described only its own method. The rank-1 size is now p^{3/4−δ}.

**TB2 (results_round3.md §6).** The rank-1 specialisation of TB2 (L₂ = 1, or m₂ = (2L₁−1)m₁) is a linearly twisted sum over one interval of
length ≈ 4p^{1/2+κ₀}. Lemma 2 proves it for every κ₀ < 1/4, not only κ₀ < 1/16.
* So the round-3 sentence "TB2 with κ₀ ≥ 1/16 is stronger than everything known even in rank 1" is wrong. It is withdrawn by the erratum in
  results_round3.md.
* Genuine rank-2 TB2 stays open to my knowledge, because a rank-2 box does not complete to a 1-D dual sum of Burgess type.
* Whether the dual route extends to rank 2, via completion in both variables plus a rank-2 Burgess bound for partial Gaussian sums over
  boxes, is the natural next question. I have not checked it.

## 3. Errata (dated 2026-12-16)
* **results.md §5.** Withdrawn: "Improving 9/16 seems to need a better Burgess-type bound for linearly twisted short character sums".
  The 9/16 is optimal only for the primal-HBP route; Theorem 9 reaches 3/4−δ with classical Burgess on the dual side.
  The same correction applies to the remark after Theorem 4 that the exponent (ε < 1/16) "is not improved". It is now improved for these
  supports, by Theorem 9 rather than Theorem 4. A dated erratum note was added at the head of §5; the original text is kept.
* **results_round3.md.** Withdrawn:
  - "The exponent is unchanged: |S| ≍ p^{9/16−η}" in Cor 5.3;
  - Prop 7's "never exceeds the rank-1 size p^{9/16}" as a statement about what is provable;
  - Cor 8's limit p^{9/16−η};
  - TB2's "κ₀ ≥ 1/16 is stronger than everything known even in rank 1".

  A dated erratum block was added at the top, and short dated notes were added at those places. The original sentences are kept.
* **round3_search/REPORT.md §2.** Its remark that common-step unions "still need HBP, so 9/16 stays" is wrong for the same reason. That
  file is kept as the search record; this erratum supersedes the remark.

## 4. Lean (PaleyFrame/Round4.lean, imported by the root PaleyFrame.lean)
Fully proved, with no sorry:
* `orth`, `parseval_eN`: discrete orthogonality Σ_{ξ<N} e(mξ/N) = N·[m = 0] for |m| < N, and discrete Parseval.
* `toeplitz_bilin_le` — **Lemma 1, discrete version.** If n₁ + n₂ ≤ N + 1 (with n₁, n₂ ≤ N) and the symbol
  F(ξ) = Σ_{−n₂<k<n₁} t(k)e(kξ/N) satisfies |F(ξ)| ≤ M for all ξ < N, then
  |Σ_{i<n₁, j<n₂} conj(u_i) t(i−j) v_j| ≤ M‖u‖‖v‖ for all complex u, v.
  This is a genuine finite-dimensional proof, by Fourier orthogonality, Parseval and Cauchy–Schwarz. It is not a hypothesis.
* `Qf_blocks_le` — **block combination (Lemma 3 above).** If every block of A_S, for a partition of S into R pieces, satisfies
  |hᵀA_{S_s,S_t}f| ≤ B‖h‖‖f‖, then |fᵀA_S f| ≤ R·B‖f‖².
* `ap_block_le`: for S_s ⊆ a_s + d·[0,L) and S_t ⊆ a_t + d·[0,L) with d ≠ 0, the block is literally a Toeplitz block in the positions.
  The proof covers the reindexing and the factorisation χ(x−y) = χ(d)χ(c + ℓ − ℓ′) with c = (a_s − a_t)d^{−1}. Its norm is then bounded
  by the discrete symbol of k ↦ χ(c+k).
* `theorem9_condLE` — **assembly of Theorem 9.** Given σ, ℓ with x = a_{σ(x)} + d·ℓ(x) and ℓ(x) < L, and the hypothesis
  HB : |Σ_{−L<k<L} χ(c+k)e(kξ/N)| ≤ M for all c and all ξ < N (with 2L ≤ N + 1), and R·M < √p, we get
  CondLE((Φ_p)_S, √((1 + RM/√p)/(1 − RM/√p))).

**The analytic input is the explicit hypothesis HB.** It is supplied on paper by Lemma 2 (completion + Burgess 1988 / HBP Thm 1.4), with
M = C p^{1/2−η}log³p. HB only asks for the values at N-th roots of unity, so it is implied by the sup over θ that Lemma 2 bounds. Neither
Gauss-sum completion nor Burgess's bound is formalized (Burgess is not in Mathlib).

Build: plain `lake build` gives "Build completed successfully (7361 jobs)" (lean/build_round4.log). The only warnings are the two that were
already there (Calibration.lean:215, RealForm.lean:199).
Axioms (lean/axioms_round4.log): all 22 checked theorems (AxiomCheck, Round2, Round3 and Round4) depend only on
[propext, Classical.choice, Quot.sound]. `grep -rnE "sorry|admit|^axiom" PaleyFrame PaleyFrame.lean` finds nothing.

## 5. Round-3 counterexample search (round3_search/, refereed in review/REVIEW_round3_search.md)
**What was run.**
* Exact spectra for structured families at p ≤ 10⁶ and α ∈ {0.55, 0.6, 0.65, 0.7}:
  - intervals;
  - rank-2/3/4 GAPs;
  - flat GAP2;
  - Bohr truncations of the top eigenspace;
  - common residue neighbourhoods of cliques;
  - random sets.

  Each family was run against a random symmetric ±1 circulant control.
* An FFT-guided swap local search with annealing.
* Intervals at "biased" primes p ≡ 1 (mod 8) with a large least quadratic non-residue n_p.

**Findings.**
* **No counterexample was found.** At every fixed α ∈ [0.50, 0.70] tested, every family's best ρ decreases with p.
* The strongest family is short intervals at primes with large n_p. The mechanism is the density of n_p-smooth numbers.
  Theorem 9 (R = 1) proves that this family tends to 0 for every α < 3/4.
* The local search does not find these sets from GAP2 or random seeds. It is much weaker than the right structured guess.

**Certified lower bounds.** These come from an exact integer Rayleigh quotient; the referee reproduced all of them. Every value is
rounded down per the referee's table.

| p | n_p | k = |S| | certified ρ ≥ |
|---|---|---|---|
| 87481 | 29 | 296 | 0.4550 |
| 87481 | 29 | 522 | **0.5935** |
| 515761 | 37 | 718 | **0.3822** |
| 515761 | 37 | 1386 | 0.5124 |
| 1672609 | 37 | 1293 | **0.3239** |
| 1672609 | 37 | 2648 | **0.4479** |
| 200017 | 5 | 1516 (GAP2-seeded local search) | **0.5587** |

The bold values are the five that REPORT.md had rounded up; they are corrected here.
* The upper bounds in certify3.py use float Cholesky. They are numerical, not rigorous, and they bound λ_max only.
* The least non-residue record for p < 2·10⁷ is **n_p = 53, at p = 9257329** (prime, ≡ 1 mod 8; found by the referee's scan), not 47.

**Interpretations, softened as the referee asked.**
* The slopes of log ρ against log p are descriptive OLS fits on 8–11 best-of-trials maxima. Their "±" is a **rough spread, not a 1σ
  interval**. For example, along biased primes the slope is −0.094 at α = 0.50 and −0.059 at α = 0.60, and the structured families give
  −0.105 to −0.237 for p ≥ 10⁴.
* Decay of the values *found* says nothing rigorous about ρ_K, the maximum over all S.
* Multiplicative subgroups, rank ≥ 2 GAPs, sumsets, and AP unions with distinct steps are **not known to be safe**. No structure is known to
  produce a counterexample, but several structured classes remain uncontrolled.
* REPORT's claim that the α = 0.8 interval behaviour is a finite-size effect is **unproven**. Nothing is known for α ≥ 3/4 by these methods.
* The GRH estimate (n_p < 2log²p, so ρ(I) ≈ Ψ(L, n_p)/√p ≤ p^{−1/4+o(1)}) is **a heuristic**. It models only the θ = 0 (Fejér-mean)
  behaviour; GRH does not directly bound sup_θ of twisted sums. For α < 3/4 it is superseded by Theorem 9 anyway.

## 6. Numerics for Theorem 9 (review/verify34; uncertified floating point)
Columns:
* sup_diag: sup_θ|Σ_{|k|<L}χ(k)e(kθ)|/√p, on an FFT grid oversampled ≥ 16×.
* sup_cross: the maximum over 150 random offsets c of the cross symbol, divided by √p.
* ρ_single = ‖A_I‖/√p and ρ_union2 = ‖A_{I∪(c+I)}‖/√p, at the worst sampled c. These use float Lanczos with tolerance 10⁻⁶, so **none of
  these values is certified**.

| p | n_p | α | L | sup_diag | sup_cross | ρ_single | ρ_union2 |
|---|---|---|---|---|---|---|---|
| 10009 | 7 | 0.6 | 251 | 0.760 | 0.726 | 0.522 | 0.660 |
| 100049 | 3 | 0.6 | 1000 | 0.485 | 0.699 | 0.259 | 0.375 |
| 1000033 | 5 | 0.6 | 3981 | 0.356 | 0.330 | 0.212 | 0.304 |
| 3000017 | 3 | 0.6 | 7696 | 0.321 | 0.294 | 0.180 | 0.237 |
| 10000121 | 3 | 0.6 | 15849 | 0.227 | 0.291 | 0.132 | 0.188 |
| 10009 | 7 | 0.7 | 631 | 1.140 | 1.190 | 0.708 | 0.925 |
| 100049 | 3 | 0.7 | 3163 | 0.990 | 0.949 | 0.504 | 0.759 |
| 1000033 | 5 | 0.7 | 15849 | 0.782 | 0.760 | 0.453 | 0.677 |
| 3000017 | 3 | 0.7 | 34196 | 0.635 | 0.652 | 0.366 | 0.544 |
| 87481 | 29 | 0.7 | 2879 | 1.041 | 1.003 | 0.950 | 0.994 |
| 515761 | 37 | 0.7 | 9970 | 1.000 | 0.877 | 0.927 | 0.969 |

(Full rows, including p = 30013 and 300017, are in review/verify34/results.jsonl. The p = 10000121, α = 0.7 run did not finish.)
* For generic primes every column decreases with p. The symbol bound is not tight: ρ is about 0.55–0.65 of sup_symbol.
* **Near-1 values at large n_p.**
  - At p = 87481 (n_p = 29) and 515761 (n_p = 37) with α = 0.7, ρ_union2 is 0.97–0.99.
  - The follow-up review/verify34/tri.py found unions of three intervals at p = 87481 with |S| ≈ 8637 ≈ p^{0.80}. Starts
    [0, (p+1)/2, (p+1)/2 + L] reach **ρ ≈ 0.9999 (float Lanczos, uncertified)**, and random triples give 0.983–0.996.
  - These values are consistent with Theorem 9: its η ≈ 10⁻³ and its constants are not explicit, so it has no finite-p content.
    And |S| ≈ p^{0.8} is far above p^{1/2+ε} for small ε. A finite-p value near 1 says nothing about the limsup.
  - They do mark unions of a few long intervals at large-n_p primes as the natural place to push the counterexample search.
* With α fixed, the decay is far too slow to estimate η numerically. The numerics support the direction of Theorem 9, not its exponent.

## Files
* results_round4.md (this file).
* Errata in results.md §5 and results_round3.md.
* lean/PaleyFrame/Round4.lean, lean/AxiomCheckRound4.lean, lean/PaleyFrame.lean (root import), lean/ROUND4.md, lean/build_round4.log,
  lean/axioms_round4.log.
* review/VERIFY_three_quarters.md, review/REVIEW_round3_search.md, review/check_round3_search_*, review/verify34/.
* round3_search/ (the search code, data and reports).
