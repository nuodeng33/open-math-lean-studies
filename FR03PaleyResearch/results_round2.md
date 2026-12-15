# FR-03 — round 2 results (2026-12-16, Asia/Shanghai)

Round-1 results (results.md, Thm 1–4) are unchanged in substance; the referee's fixes were applied there.
Status: **FR-03 is still open.** This round adds (R2.1) a machine-checked exact equivalence, (R2.2) a self-contained conditional
theorem with explicit constants, (R2.3) a precise barrier remark, and (R2.4) stronger numerics (numerics.md).
Notation: χ is the Legendre symbol, A_S = (χ(x−y))_{x,y∈S}, Q_S(f) = Σ_{x,y∈S} f(x)f(y)χ(x−y), and K = ⌊cp^{1/2+ε}⌋.

## R2.1 Exact equivalence on finite column sets (Lean: PaleyFrame/Equivalence.lean, no sorry)
**Definitions.**
* **RealFormBound:** there are ε∈(0,1/2), c>0, θ∈[0,1) and p₀ such that for every prime p ≥ p₀ with p ≡ 1 (mod 4), every S ⊆ F_p with
  |S| ≤ K and every real f: |Q_S(f)| ≤ θ√p‖f‖².
* **FR03fin:** the FR-03 statement restricted to column sets without ∞.

**Theorem R2.1.**
(a) FR03 ⇒ FR03fin.
(b) FR03fin ⇔ RealFormBound, with θ = 1 − 1/max(C²,1) in one direction and C = √((1+θ)/(1−θ)) in the other.
(c) FR03fin ⇒ FR03 (paper proof below; not formalized).
Hence FR03 ⇔ FR03fin ⇔ RealFormBound, with the same (ε, c).

*Status.* This is the standard reduction (BFMW 2013 `5; Satake; results.md Thm 2). What is new is that (a) and (b) are machine-checked,
so the Lean statement FR03 is now provably linked to the elementary ±1 quadratic-form problem.

*Proof of (b), the "⇒" direction (the key step; Lean `real_form_of_condLE`).*
1. For real f supported on S, put v = (f(x))_{x∈S}. Theorem 1 gives ‖Φ_S v‖² = ‖f‖² + (g/p)Q_S(f), with g = s√p and s = ±1,
   so ‖Φ_S v‖² = ‖f‖² + sQ_S(f)/√p.
2. CondLE gives a > 0 with a‖v‖² ≤ ‖Φ_S v‖² ≤ C²a‖v‖².
3. Testing a unit vector e_j (‖Φ_S e_j‖ = 1) gives a ≤ 1 ≤ C²a. Hence a ≥ 1/C², and so sQ_S(f)/√p ≥ (1/C² − 1)‖f‖².
4. Apply the same argument to nS (n a non-residue) with f'(y) = f(n⁻¹y). Since Q_{nS}(f') = −Q_S(f), this gives the opposite inequality.
5. Together: |Q_S(f)| ≤ (1 − 1/C²)√p‖f‖².

*Proof of (b), the "⇐" direction.* Use condLE_of_real_form (round 1) with Θ = θ√p.

*Proof of (c).* Let S = S₀ ∪ {∞} with |S| ≤ K, and v = (u, t).
1. The Gram matrix differs from that of S₀ only by the ∞ row and column, whose entries are p^{−1/2} (Thm 1). So
   |‖Φ_S v‖² − ‖v‖²| ≤ θ‖u‖² + 2|t|·p^{−1/2}‖u‖₁ ≤ θ‖u‖² + 2|t|√(K/p)‖u‖ ≤ (θ + √(K/p))‖v‖².
2. Since √(K/p) ≤ √c·p^{(ε−1/2)/2} → 0, for large p the deviation is ≤ (1+θ)/2 < 1.
3. condLE_of_gram_dev then gives κ ≤ √((3+θ)/(1−θ)). ∎

## R2.2 A conditional theorem with explicit constants (self-contained proof)
**Hypothesis H(ε₀, c₀) (a "log-saving Paley bilinear bound").** Here log is the natural logarithm, the same function as ln below. (With log₂ the threshold on c₀ would be different.) For all sufficiently large primes p ≡ 1 (mod 4) and all
A, B ⊆ F_p (not necessarily disjoint) with |A|, |B| ≤ p^{1/2+ε₀}:
  |Σ_{a∈A, b∈B} χ(a−b)| ≤ (c₀/log p)·√p·√(|A||B|).

**Theorem R2.2.** Let 0 < ε₀ < 1/2 and 0 < c₀ < (ln 2)/(2+12ε₀). Then H(ε₀, c₀) implies FR-03 with ε = ε₀, any c ≤ 1, and
  limsup ρ_K ≤ c₀(2+12ε₀)/ln 2 < 1.
The stronger hypothesis "saving p^{−γ}" in place of c₀/log p gives ρ_K → 0, i.e. κ → 1.

**Lemma R2.2 (flat ⇒ spectral, explicit).** Suppose that for all A, B ⊆ S, |Σ_{A×B} χ(a−b)| ≤ θ√p√(|A||B|), where |S| ≤ K and θ√p ≤ K.
Then for every real f on S:
  |Q_S(f)| ≤ θ√p·(8(J+1) + 2)·‖f‖², where J = max(0, ⌈log₂(K^{3/2}/(θ√p))⌉).

*Proof.* Normalise ‖f‖₂ = 1, so |f| ≤ 1.
1. **Level sets.** For σ ∈ {+,−} and j ≥ 0, let L_j^σ = {x : σf(x) ∈ (2^{−j−1}, 2^{−j}]}. Write f = h + g, where h is f restricted to the levels j ≤ J,
   so |g| ≤ 2^{−J−1}.
2. **Main part.** Fix levels L = L_j^σ and L' = L_l^τ. On L, σf = 2^{−j}u with u ∈ (1/2, 1], and u(x) = ∫₀¹ 1[u(x) > s] ds (layer cake); the same holds on L'.
   Then Σ_{x∈L, y∈L'} f(x)f(y)χ(x−y) = στ·2^{−j−l}∫∫ Σ_{x∈A_s, y∈B_t} χ(x−y) ds dt, with A_s ⊆ L and B_t ⊆ L'.
   So its absolute value is ≤ 2^{−j−l}θ√p√(|L||L'|).
3. Summing over σ, τ and j, l ≤ J, then applying Cauchy–Schwarz over the 2(J+1) pairs (σ, j):
   |Q(h)| ≤ θ√p·(Σ_{σ,j} 2^{−j}√|L_j^σ|)² ≤ θ√p·2(J+1)·Σ_{σ,j} 4^{−j}|L_j^σ| ≤ θ√p·2(J+1)·4.
   The last step uses f² > 4^{−j−1} on L_j^σ, so 4^{−j}|L_j^σ| ≤ 4Σ_{L_j^σ} f².
4. **Tail.** The trivial bound |Σ a(x)b(y)χ(x−y)| ≤ ‖a‖₁‖b‖₁, with ‖h‖₁ ≤ √K and ‖g‖₁ ≤ K·2^{−J−1}, gives
   |2Σ h(x)g(y)χ(x−y)| ≤ K^{3/2}2^{−J} ≤ θ√p.
   Also |Q(g)| ≤ K²4^{−J−1} ≤ (θ√p)²/(4K) ≤ θ√p, using θ√p ≤ K.
5. Since Q(f) = Q(h) + 2Σh(x)g(y)χ(x−y) + Q(g), the bound follows. ∎

*Proof of Theorem R2.2.*
1. Take K = ⌊cp^{1/2+ε₀}⌋ ≤ p^{1/2+ε₀} and θ = c₀/log p. If θ√p > K, the trivial bound |Q_S(f)| ≤ (K−1)‖f‖² < θ√p‖f‖² is already enough.
2. Otherwise J + 1 ≤ log₂(p^{1/4+3ε₀/2}·log p/c₀) + 2.
3. So θ(8(J+1)+2) ≤ (c₀/ln p)·8(1/4 + 3ε₀/2)(ln p/ln 2) + O(log log p/log p) = c₀(2+12ε₀)/ln 2 + o(1).
4. This gives RealFormBound with any θ' ∈ (c₀(2+12ε₀)/ln 2, 1), hence FR-03 by R2.1(b), (c). ∎

*Status and honesty notes.*
* H(ε₀, c₀) is **open**. It is a Paley-graph/bilinear character-sum conjecture beyond the square-root barrier, of the same kind as the
  conjectures used by Bandeira–Mixon–Moreira (2017) and Satake (2021). Lemma R2.2 is the standard flat-RIP decomposition
  (BDFKK 2011; BFMW 2013 Thm 13), written out with explicit constants and the ±1/layer-cake details.
* Taking A = B to be a clique of the Paley graph, H implies ω(G_p) ≤ 1 + c₀√p/ln p. That is an o(√p) clique bound, far beyond Hanson–Petridis (√(p/2) + 1).
* H allows overlapping A and B, so it is stronger than BFMW's flat restricted orthogonality for disjoint sets. It follows from that disjoint version only with a constant loss, by a random split of A ∩ B.
* Therefore R2.2 is **not new in substance**. Its value is that the exact quantifiers and the numerical threshold c₀ < ln 2/(2+12ε₀)
  are stated and proved.
* For contrast, FR-03 itself only needs a constant-factor (not 1/log p) saving, but along every f, not just indicators (R2.1).
  Whether a constant-factor flat bound suffices is open; the dyadic decomposition loses the factor J ≍ log p.
* Not formalized in Lean (the layer-cake and level-set bookkeeping is formalizable but was not done this round).

## R2.3 A Hölder-plus-Weil estimate that stops at √p
**Remark R2.3.** For f on S, A_S f = (Af)|_S, where (Af)(x) = Σ_{y∈S} f(y)χ(x−y) for x ∈ F_p.
1. Hölder gives ‖A_S f‖² ≤ K^{1−1/r}(Σ_{x∈F_p} |Af(x)|^{2r})^{1/r}.
2. Expanding the 2r-th moment and applying Weil to the off-diagonal tuples gives Σ_x|Af|^{2r} ≤ (2r−1)!!·p‖f‖^{2r} + 2r√p‖f‖₁^{2r}.
3. Hence ‖A_S‖² ≤ K^{1−1/r}((2r−1)!!·p + 2r√p·K^r)^{1/r}.
4. This is < (1−δ)²p only if K ≲_r √p, which is no better than the trivial bound ‖A_S‖ ≤ K − 1.

What is proved is only this estimate: Hölder from S to F_p, followed by bounding each off-diagonal tuple separately by Weil in absolute value, gets nothing beyond K ≍ √p. Arguments that use cancellation between tuples, or exact values of the complete moments, are not covered. Those moments are bounded below by K^{1−r}‖A_S f‖^{2r}, so they are not small in general, but this remark does not prove that they are useless.

The two energy-dichotomy bullets below are heuristic / to my knowledge, not a theorem:
* the **low-energy side** gets nothing from moments alone (for Sidon-type S, Hölder at exponent 4 reproduces exactly the Parseval bound);
* the **high-energy side** needs character-sum bounds over generalised progressions with *arbitrary weights*. To my knowledge, the input behind the repository's 9/16 result is the linear-phase bound on progressions (Heath-Brown–Pierce, rank 1). This does not rule out Chang's results on progressions and boxes.

I did not obtain a theorem on either side. In particular I did not prove anything for rank-2 GAPs; numerically they are the strongest
structured family at small p (numerics.md).

## R2.4 Numerics, summary (details and exact parameters in numerics.md)
* The interval/Toeplitz family is complete: ρ for an interval of length p^α decreases with p for α ≤ 0.7. At α = 0.8 it stays at 0.92–0.99
  up to p ≈ 1.2·10^5.
* New structured families tested: residue intervals, residue runs, squares, geometric progressions, rank-2 GAPs and unions of
  progressions with distinct steps.
  * Rank-2 GAPs do not beat the round-1 search at every prime up through 1009. They lose at p = 157 (0.876 vs 0.928) and at p = 313 (0.844 vs 0.900). They win at p = 1009 (0.846 vs 0.784), at p = 2521 (0.784 vs 0.693), and narrowly at p = 9001 (0.579 vs 0.575).
  * At large p, random choices of the GAP parameter m fall behind.
* Longer simulated annealing (3000 swaps) raised the best values: p = 20021, k = 283: 0.570 vs 0.506; p = 100049, k = 633: 0.395 vs 0.368.
  So the round-1 values were not near the true optimum, and **the search is a weak lower bound at large p**.
  The best values still decrease with p, but this is not evidence of a uniform bound.
