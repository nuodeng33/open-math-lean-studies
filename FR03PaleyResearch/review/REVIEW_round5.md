# Referee report — round 5 (results_round5.md, lean/PaleyFrame/Round5.lean)

My checks: review/check_round5.py with its log (brute force over p ∈ {11,13,19,23}, L ≤ 6, 23 cases), and review/axioms_round5_referee.log.
I did not edit any author files. **Nothing in round 5 is wrong. Everything is correct, with a few wording fixes below.**

| Item | Verdict |
|---|---|
| Thm 10(a) | **correct** |
| Thm 10(b) | **correct** |
| Thm 10(c) | **correct** |
| Cor 10.1–10.3 | **correct** (minor fix F1) |
| Prop 11 | **correct** (wording fix F2) |
| Prop 12 | **correct**; it is weaker than stated (F3) |
| §2.5 / §4.4 "proven" barriers | **fixable** overclaim (F4) |
| Novelty wording | **fine** (F5 optional) |
| Lean | **correct and faithful**; no sorry or axiom; axioms are standard |

## Details
**Thm 10(a).** Case analysis:
- The tuple counts per (h,g) class are L², L²(L−1), L²(L−1) and L²(L−1)².
- The g≠0 contribution is (Jacobsthal)² = 1 for h≠0 and (p−1)² for h=0.
- The g=0 counts are p²−p and p²−2p (two distinct parallel lines).
- Lemma 2.1's substitutions are bijections, including d=0, which is allowed because the sum runs over d∈F_p.
- Jacobsthal Σχ(z(z+h)) = −1 is correct.
- Bound: the total is p²(2L³−L²) − p(4L³−3L²) + L³(L−1) ≤ 2L³p² + L⁴. ✓
- The Markov steps (≤ (2L³+L⁴/p²)/λ⁴ ≤ 3L³/λ⁴) are correct.
- Brute force: the exact identity holds in all 23 cases.

**Thm 10(b).** f(a) is monic of degree 4.
- It is c·g² exactly when its roots pair off. The three pairings force i₁=i₂, j₁=j₂, or 2(i₂−i₁)≡0 (hence i₁=i₂, since p is odd and |i₂−i₁|<p).
- Weil gives at most 3√p per tuple. The exceptional tuples number L³+L³−L² ≤ 2L³, each contributing ≤ p. ✓

**Thm 10(c).**
- If a factor with j=0 vanishes, the whole sum is 0. Otherwise it is a nonzero constant times the j≠0 linear factors.
- The pairings give i₁=i₂, (a+i)(j₂−j₁)≡0, or (i₁−i₂)(j₁+j₂)≡0 with 0<j₁+j₂<2L<p. ✓
- The cases with one j equal to 0 are also correct.
- Brute force: max_d Σ_a T and max_a Σ_d T are below 2L³p+3L⁴√p in all cases, and T ≥ L(L−1)² holds everywhere (§2.5).

**Cor 10.1.**
- Arithmetic: 3L³λ^{−4} = 3p^{2−δ}, and dividing by p(p−1) ≥ p²/2 gives 6p^{−δ}. ✓
- Using Thm 9 with δ₉=1/12 is fine. The union bound 3R(R−1) ≤ 3R² is fine.
- (a,d) is uniform on F_p×F_p^×. ✓

**Cor 10.2.** 2L³/p + 3L⁴p^{−3/2} ≤ 5p^{1/2+4ε}, and ε+γ<1/8 gives o(p). ✓

**Cor 10.3.**
- x↦(x−b₁)/d₁ gives P₂ = −a + d[0,L). ✓
- Dilating by n (n<p, so n is a unit) gives nP₁ ⊂ [0, n(L−1)] and nP₂ = −na + m[0,L), both inside step-1 intervals of length ≤ HL. Then Thm 9 applies with R=2. ✓
- The counts in "(2K+1)²" and "H(d) ≤ p^{1/4−ε−δ}" are correct.

**Prop 11.**
- χ(a+i−dj) = χ(n)χ(c+ni−mj). ✓
- The integral representation and Cauchy–Schwarz are correct; this needs n≠0 and m≢0, and m≢0 holds because d≠0.
- Parseval gives sup|F|² ≥ #{k : f_k = ±1}.
- Each fiber is a line in the primitive direction (m',n'), which satisfies m'≡dn', so its length is ≤ ⌊(L−1)/H(d)⌋+1.
- At most L zero entries. Both displayed inequalities check (cases H≤L and H>L).
- The "all but O(p^{1−2ε}) ratios" count is correct.

**Prop 12.**
- Hölder exponent K^{1/2−1/(2r)} is correct.
- The pairing term is ≤ p(2r−1)!!‖β‖₂^{2r}, so C_r = ((2r−1)!!)^{1/(2r)}.
- For the non-square tuples, (2r−1)√p ≤ 2r√p.
- ‖β‖₁ ≤ √L‖β‖₂.
- Threshold θ<1/2: the first term is always o(√p), and the second needs θ<1/2. ✓

**Lean.**
- grep finds no sorry, admit, axiom or native_decide in Round5.lean.
- I re-ran \`lake env lean AxiomCheckRound5.lean\` myself. All four theorems depend only on [propext, Classical.choice, Quot.sound].
- The root PaleyFrame.lean imports Round5 (line 10).
- The statements match the paper:
  - bilin_pow_four_le is Lemma 1.2 in bilinear form.
  - card_ge_mul_le is Markov.
  - shift_square is the factorization.
  - joint_fourth_identity is Lemma 2.1, with j₁≠j₂ in F, which matches g≢0 because |g|<p.
- The case count for 10(a), Jacobsthal, Weil, 10(b)(c), and Props 11–12 are not formalized. §8 says so correctly.

## Exact fixes
- **F1 (Cor 10.1/10.3, minor).** Thm 10 is stated for odd p, but the FR-03 corollaries use Thm 9 and the Paley frame. Add "p ≡ 1 (mod 4)" to Cor 10.1–10.3.
  In Cor 10.1, replace "κ₂ → 1" by "with probability ≥ 1−6p^{−δ}: ρ(S) ≤ Cp^{−η}log³p + p^{−δ/2} for all S ⊆ P₁∪P₂". Asymptotic language for a statement that holds at each fixed p is confusing.
- **F2 (§3).** Make three wording changes:
  - Replace "the symbol route covers exactly the band H(d) ≲ p^{3/4}/L" with "covers H(d) ≲ p^{3/4−δ}/L and is provably useless for H(d) ≳ p/L; the band in between is open".
  - Replace "for generic d (H(d) ≈ √p) and L ≥ 2√p" with "if H(d) ≥ c√p and L ≥ (2/c)√p + 1".
  - Replace "no room for generic d" with "no room for generic d within the class of 1-D symbol majorants θ ↦ (nθ, mθ)". Prop 11 does not cover other operator bounds.
- **F3 (Prop 12).** Add one line: when θ<1/2, the trivial bound ‖A‖ ≤ √(KL) = p^θ is already o(√p). So the complete-moment bound **never beats the trivial bound** in this normalization, which is a stronger and cleaner statement of the barrier.
- **F4 (§2.5 and §4.4 "Method barriers (proven)").** Only these are proven: T ≥ L(L−1)² (so p^{2/3}), Prop 11 and Prop 12. Two claims are not proven:
  - "sixth moment gives L < p^{7/12}"
  - "one-parameter averaging leaves exceptional sets ≳ √p"

  These are sketches or bound-level remarks, not lower bounds. §4.3 is itself labelled heuristic but is listed under "proven". Relabel all three as "heuristic/sketch".
- **F5 (optional novelty).** The wording "elementary, may be folklore" and "no prior treatment found" with the search list is appropriate. Keep "Cor 10.3 is a one-line corollary of Thm 9". The §6 erratum is accurate (upstream assumes a common step).
