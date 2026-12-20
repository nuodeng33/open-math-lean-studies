# Independent verification of the "3/4 − δ" claim (single AP and common-step AP unions)

Referee: fresh independent executor, 2026-12-16 (UTC+8). Sources checked: REVIEW_round3_search.md §1.3–1.4, round3_search/REPORT.md §2,
upstream FR-03/progression-supports.md (PR #403, fetched raw from GitHub), Heath-Brown–Pierce arXiv:1404.1677, and Burgess, "Partial Gaussian sums",
Bull. LMS 20 (1988) 589–592 (statement via its zbMATH review, mirrored on MaRDI Q3819143). Numerics: review/verify34/num.py → results.jsonl.

## Verdicts

| Item | Verdict |
|---|---|
| (A) S in one AP of length L ≤ p^{3/4−δ} ⇒ ‖A_S‖ ≤ C_δ p^{1/2−η(δ)}, with η>0 for every δ∈(0,1/4) | **CORRECT** (full proof below). It uses only classical Burgess. Novelty: see §4. |
| (B) S in a union of r APs with a common step, each of length ≤ p^{3/4−δ} ⇒ ‖A_S‖ ≤ r·C_δ p^{1/2−η} | **CORRECT**. The needed uniform bound exists twice over: Burgess 1988 (partial Gaussian sums) and Heath-Brown–Pierce Thm 1.4. It strictly supersedes the upstream 9/16 theorem. |
| Why upstream stopped at 9/16 | It applied HBP Thm 1.4 to the **primal** sum of length ≈ 2H, which must beat √p outright. Optimising over r gives H ≤ p^{9/16} (r=3). The dual/completed route needs only *some* power saving on blocks of length p^{1/4+κ}, so its barrier is p/L ≥ p^{1/4}, i.e. L ≤ p^{3/4}. Nothing fails in the dual route. 9/16 was simply not optimal. |
| Numerics | Consistent with the theorem but not evidence of the rate. η is tiny (≈10⁻³ for δ=0.05), and at L=p^{0.7}, p≤3·10⁶, the symbols are still ≈0.6–1.2·√p, slowly decreasing for generic primes. |

The REPORT's sketch has a gap: it does not handle the leftover block, and it does not handle the twist for offsets c. The round-3 referee closed the leftover gap with a placement argument. That argument is unnecessary: Burgess-type bounds are monotone in H, so the short pieces are covered automatically (see Step 3 below). The REPORT/results.md §5 statement that the unions "still need HBP, 9/16 stays" is **wrong** and should be withdrawn, as the round-3 referee also said.

## 1. Clean proof

**Notation.** p is an odd prime and χ is the Legendre symbol (p ≡ 1 mod 4 is never used). e(x)=e^{2πix}, ‖x‖ is the distance to the nearest integer, and τ = Σ_b χ(b)e(b/p), with |τ| = √p.

**Lemma 1 (Toeplitz blocks).** Let I₁, I₂ be finite integer intervals and T = (t(i−j))_{i∈I₁, j∈I₂}. Put F(θ)=Σ_{k∈I₁−I₂} t(k)e(kθ). Then ‖T‖ ≤ sup_θ|F(θ)|.
*Proof.* For u∈C^{I₁}, v∈C^{I₂}, write Û(θ)=Σ u_i e(iθ) and V̂(θ)=Σ v_j e(jθ). Then ∫₀¹ conj(Û)·F·V̂ dθ = Σ_{i,j,k} conj(u_i) t(k) v_j ∫e((k+j−i)θ)dθ = u*Tv.
So |u*Tv| ≤ ‖F‖_∞‖Û‖₂‖V̂‖₂ = ‖F‖_∞‖u‖‖v‖ by Parseval. ∎ (This also covers the rectangular cross blocks.)

**Burgess-type input (B_M).** For 1 ≤ M < p, let B(M) = sup over integers a, N and over 1 ≤ H ≤ M of |Σ_{N<n≤N+H} χ(n)e(an/p)|.
* Burgess 1988 (zbMATH review, verbatim): "S_a(N,N+H) ≪ H^{1−1/r} p^{1/4(r−1)} log²p for any integers r≥2, a, N and H∈(0,p). This result yields a non-trivial estimate for the partial Gaussian sum … if H > p^{1/4+δ}."
* Independently, Heath-Brown–Pierce Thm 1.4: for linear real f, r≥2 and H < q^{1/2+1/(4(r−1))}, Σ_{N<n≤N+H} e(f(n))χ(n) ≪_{r,ε} H^{1−1/r} q^{1/(4(r−1))+ε}, uniformly in N. The constant depends only on r and ε, so the bound is uniform in f. HBP state that this generalizes their (1.5), which is the partial-Gaussian-sum bound.
* The bound H^{1−1/r}(…) increases with H, so B(M) ≪_r M^{1−1/r} p^{1/(4(r−1))} log²p, including for pieces shorter than M.
  With M = ⌈p^{1/4+κ}⌉ this gives B(M) ≤ C_r M p^{−η₁} log²p, where η₁ = κ/r − 1/(4r(r−1)) > 0 as soon as r > 1 + 1/(4κ).
  For a = 0 the classical Burgess bound (H^{1−1/r}p^{(r+1)/(4r²)} log p) suffices.

**Lemma 2 (dual bound).** Let I be an integer interval of length N ≤ 2p^{3/4−δ} with 0<δ<1/4, and let θ∈R. Then |Σ_{n∈I} χ(n)e(nθ)| ≤ C_δ p^{1/2−η} log³p, with η = η(δ) > 0.

*Proof.* Step 1 (completion). Σ_b χ(b)e(bn/p) = χ(n)τ holds for every integer n, including n ≡ 0, where both sides are 0. Write I = {N₀,…,N₀+N−1} and E(x) = Σ_{0≤m<N} e(mx). Then
Σ_{n∈I}χ(n)e(nθ) = τ^{−1} Σ_{b mod p} χ(b) Σ_{n∈I} e(n(θ+b/p)) = τ^{−1} e(N₀θ) Σ_{b=0}^{p−1} ψ(b) g(b),
where ψ(b) = χ(b)e(N₀b/p) and g(b) = E(θ+b/p). The integer twist N₀ goes into ψ. For a symmetric interval (case A) one can instead keep the real kernel D_L and take ψ = χ.
Here |E(x)| ≤ min(N, 1/(2‖x‖)).

Step 2 (variation of the kernel). E(x) = (e(Nx)−1)/(e(x)−1) and |e(x)−1| ≥ 4‖x‖ give |E'(x)| ≤ min(2πN², C(N/‖x‖ + 1/‖x‖²)).
Hence ∫₀¹|E'| ≤ C N log(N+1). The points θ+b/p, b = 0..p−1, cut the circle into disjoint arcs. So the cyclic total variation satisfies V := Σ_b |g(b+1)−g(b)| ≤ C N log p.

Step 3 (blocks + Abel). Split {0,…,p−1} into m = ⌈p/M⌉ consecutive blocks J of length ≤ M. The last block may be shorter; no special placement is needed because B(M) covers all lengths ≤ M.
On J = {u..v}, with Ψ(b) = Σ_{u≤t≤b} ψ(t), Abel summation gives
|Σ_J ψg| = |g(v)Ψ(v) − Σ_{b=u}^{v−1} Ψ(b)(g(b+1)−g(b))| ≤ B(M)·(sup_J|g| + V_J).
Summing over the blocks: |Σ_b ψ g| ≤ B(M)·(Σ_J sup_J|g| + V).

Step 4 (sum of block maxima). Let x_b = θ+b/p. Each block's points lie on an arc of length < M/p. Let x* be the point of the arc nearest 0 mod 1 (the kernel peak). At most 5 blocks contain a b with ‖x_b‖ ≤ 2M/p, and each of these has sup ≤ N. For the others, order them by their distance from the peak on each side. The k-th one has min‖x_b‖ ≥ kM/p, so sup_J|g| ≤ p/(2kM).
Hence Σ_J sup_J|g| ≤ 5N + (p/M)(1+log p).

Step 5 (exponents). Combining, with M = ⌈p^{1/4+κ}⌉:
|Σ_{n∈I}χ(n)e(nθ)| ≤ p^{−1/2} B(M)[5N + (p/M)(1+log p) + C N log p]
 ≤ C_r p^{−1/2} log³p · [ p^{1−η₁} + M N p^{−η₁} ]
 ≤ C_r log³p · [ p^{1/2−η₁} + 2p^{1/2+κ−δ−η₁} ].
Take κ = δ/2 and an integer r > 1 + 1/(2δ). Then η = η₁ = δ/(2r) − 1/(4r(r−1)) > 0, and the bound is O(p^{1/2−η} log³p). ∎
(Example: δ = 0.05, r = 21 gives η ≈ 6·10⁻⁴. With more care one can do slightly better; η → 0 as δ → 0, and η ≍ δ² overall.)

**Theorem (A+B).** Let 0<δ<1/4 and r ≥ 1. Suppose S ⊆ ⋃_{s=1}^r {a_s + dℓ : 0 ≤ ℓ < L} with d ≢ 0 and L ≤ p^{3/4−δ}. Then ‖A_S‖ ≤ r·C_δ p^{1/2−η} log³p.
In particular ρ(S) = ‖A_S‖/√p → 0 when r = O(p^{η/2}).
*Proof.* Partition S = ⊔ S_s with S_s ⊆ P_s. For x = a_s+dℓ and y = a_t+dℓ': χ(x−y) = χ(d)χ(c_{st} + ℓ − ℓ'), where c_{st} is an integer representative of (a_s−a_t)d^{−1} mod p. Since L < p, ℓ, ℓ' are integers in [0,L), and wrap-around is harmless.
So A_{S_s,S_t} is a submatrix of χ(d)·(χ(c+ℓ−ℓ'))_{ℓ,ℓ'∈[0,L)}, a Toeplitz block with symbol F(θ) = Σ_{|k|<L} χ(c+k)e(kθ) = e(−cθ) Σ_{n∈(c−L,c+L)} χ(n)e(nθ).
Lemma 1 and Lemma 2 (with N = 2L−1) give ‖A_{S_s,S_t}‖ ≤ C_δ p^{1/2−η} log³p for every pair (s,t), including s = t, where c = 0. Finally ‖A_S‖ ≤ ‖(‖A_{S_s,S_t}‖)_{s,t}‖ ≤ r·max. ∎
This is exactly the upstream framework (progression-supports.md uses the same Toeplitz-symbol reduction and the same block combination). Only the character-sum step is replaced.

Remarks.
* The ∞ column contributes only the √(|S₀|/p) term, as in the upstream statement. Nothing changes.
* *Distinct steps* d_s ≠ d_t are not covered, because the cross blocks are not Toeplitz.
* *No finite-p content.* η is minute and the constants are not explicit, so this says nothing about any specific p.
* *Barrier.* Dual length p/L must exceed the Burgess threshold p^{1/4}. Going past L = p^{3/4} on the dual side needs a sub-Burgess bound. On the primal side, L ≥ p^{3/4} sums would need to beat √p with length p^{3/4}, which PV/Burgess do not give.
* Scope for FR-03: this improves the structured family from ε < 1/16 to ε < 1/4 for (unions of) APs. It does **not** touch general S.

## 2. Answers to the specific questions
1. **Toeplitz norm ≤ sup of symbol.** Correct (Lemma 1), for square and rectangular blocks.
   **Gauss-sum normalization.** χ(n) = τ^{−1}Σ_bχ(b)e(bn/p), with |τ| = √p (τ = √p for p≡1 mod 4). The identity holds at n ≡ 0 too.
   **Peak and partial blocks.** Handled by the Abel bound with sup ≤ N, plus monotonicity of B(M).
   **Exponents.** η > 0 for every δ ∈ (0,1/4).
2. **Burgess for Σ_{n∈I}χ(n)e(an/p), uniform in a and I.** Yes: Burgess 1988, and HBP Thm 1.4 (which even allows real coefficients). The amplification survives the twist because the twist is linear. HBP Thm 1.4 handles any real linear phase, and Burgess 1988 handles the rational one directly.
3. **Why 9/16.** Upstream applies HBP Thm 1.4 with r = 3 to the primal symbol: (2H)^{2/3}p^{1/8+η/3} ≤ √p ⇔ H ≲ p^{9/16}. Optimising r: r=2 → 1/2, r=3 → 9/16, r=4 → 5/9. The dual approach is strictly better, so the 9/16 was suboptimal, not a barrier.
   **Literature.** I found no statement of the AP/interval 3/4 result in the FR-03/Paley literature:
   * the upstream FR-03 files;
   * BMM arXiv:1410.6457, which is conditional on a folklore conjecture and concerns general supports;
   * HBP;
   * web searches.
   The underlying "completion + Burgess on the dual of length p/N" principle is classical folklore (PV/Burgess duality), so I'd call the result **correct; a routine-but-new-to-this-problem application.** It should not be presented as a new number-theory method. Novelty is not exhaustively established (forks, and Satake's papers, were not fully read).
4. **Numerics.** Below.

## 3. Numerics (review/verify34/results.jsonl)
Columns:
* sup_diag = sup_θ|Σ_{|k|<L}χ(k)e(kθ)|/√p, on an FFT grid ≥16× oversampled;
* sup_cross = max over 150 random offsets c of the cross symbol /√p;
* ρ_single = ‖A_I‖/√p and ρ_union2 = ‖A_{I∪(c+I)}‖/√p (Lanczos, tol 1e-6), at the worst sampled c.

| p | n_p | α | L | sup_diag | sup_cross | ρ_single | ρ_union2 |
|---|---|---|---|---|---|---|---|
| 10009 | 7 | 0.6 | 251 | 0.760 | 0.726 | 0.522 | 0.660 |
| 30013 | 2 | 0.6 | 485 | 0.600 | 0.589 | 0.362 | 0.492 |
| 100049 | 3 | 0.6 | 1000 | 0.485 | 0.699 | 0.259 | 0.375 |
| 300017 | 3 | 0.6 | 1933 | 0.417 | 0.442 | 0.252 | 0.326 |
| 1000033 | 5 | 0.6 | 3981 | 0.356 | 0.330 | 0.212 | 0.304 |
| 3000017 | 3 | 0.6 | 7696 | 0.321 | 0.294 | 0.180 | 0.237 |
| 10009 | 7 | 0.7 | 631 | 1.140 | 1.190 | 0.708 | 0.925 |
| 30013 | 2 | 0.7 | 1361 | 1.068 | 1.074 | 0.589 | 0.850 |
| 100049 | 3 | 0.7 | 3163 | 0.990 | 0.949 | 0.504 | 0.759 |
| 300017 | 3 | 0.7 | 6823 | 0.832 | 0.864 | 0.461 | 0.649 |
| 1000033 | 5 | 0.7 | 15849 | 0.782 | 0.760 | 0.453 | 0.677 |
| 3000017 | 3 | 0.7 | 34196 | 0.635 | 0.652 | 0.366 | 0.544 |
| 87481 (large n_p) | 29 | 0.6 | 922 | 0.967 | 0.487 | 0.733 | 0.826 |
| 87481 (large n_p) | 29 | 0.7 | 2879 | 1.041 | 1.003 | 0.950 | 0.994 |
| 515761 (large n_p) | 37 | 0.6 | 2675 | 0.863 | 0.372 | 0.656 | 0.662 |
| 515761 (large n_p) | 37 | 0.7 | 9970 | 1.000 | 0.877 | 0.927 | 0.969 |
| 10000121 | 3 | 0.6 | 15849 | 0.227 | 0.291 | 0.132 | 0.188 |
(The p = 10000121, α = 0.7 run had not finished when this was written.)

Reading:
* For generic primes, every quantity decreases with p at both α. sup_diag at α=0.7 goes 1.14 → 0.63 over p = 10⁴ → 3·10⁶.
* The symbol bound is not tight: ρ ≈ 0.55–0.65 of sup_symbol.
* Symbols exceed √p at small p, and at primes with a large least non-residue (87481, 515761) ρ_union2 reaches 0.97–0.99 at α = 0.7. This does **not** contradict the theorem, which is asymptotic with η ≈ 10⁻³. It does show that **no finite-p or explicit-constant version should be claimed.** Follow-up (review/verify34/tri.py): at p = 87481, α = 0.7, unions of 3 intervals (|S| ≈ 8637 ≈ p^{0.80}) reach ρ = 0.9999 (float Lanczos, not certified) for starts [0, (p+1)/2, (p+1)/2+L] (the residue 1/2 and its neighbour). Random triples gave 0.983–0.996. So unions of a few long intervals at large-n_p primes are the natural place to push the counterexample search. Note, though, that |S| = p^{0.8} is far above p^{1/2+ε} for small ε, and a finite-p value near 1 says nothing about the limsup.
* The worst sampled c clustered near p/2 (≈ the residue 1/2), which is consistent with small-prime (χ(2)) structure.
* With α fixed, the decay rate is far too slow to estimate η numerically. The numerics support the direction, not the exponent.

## 4. Recommended wording for the repo
"Proposition (AP unions up to p^{3/4−δ}). For fixed 0<δ<1/4 and r, any S contained in r progressions with a common step and length ≤ p^{3/4−δ} has ρ(S) = O(r p^{−η(δ)} log³p). Proof: upstream Toeplitz reduction + completion + Burgess's partial-Gaussian-sum bound (Burgess 1988; HBP 2015 Thm 1.4) on dual blocks of length p^{1/4+δ/2}. This improves the 9/16 of PR #403, which applied HBP to the primal sum. Asymptotic only; η ≈ δ²-small; not explicit."
