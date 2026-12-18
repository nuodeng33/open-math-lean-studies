# Referee report, round 2 — FR-03 package (/workspace/fr03)

Referee: independent subagent, 2026-12-16 ~00:50 (Asia/Shanghai, UTC+8). No author files were edited.
New check script and log: review/check_round2.py, review/check_round2.log.

## Overall verdict
**No mathematical error found in round 2.** R2.1 and R2.2 are correct as proved, including every constant in R2.2.
R2.3 is a correct computation, but its stated scope is broader than what it proves, so it must be narrowed (required fix F1).
All round-1 fixes were applied correctly.
Remaining required fixes are wording/consistency fixes (F1–F5). After those, the package is safe to commit as a "partial result".

| Item | Verdict |
|---|---|
| R2.1 equivalence (paper + Lean) | Correct; Lean faithful, builds, standard axioms only |
| R2.2 conditional theorem, Lemma R2.2, constants | Correct; two clarifications (F2, F3) |
| R2.3 barrier remark | Computation correct; **scope overstated** (F1, required) |
| R2.4 / numerics.md | Reproducible; two small inconsistencies (F4) |
| Round-1 fixes | All applied correctly; one dangling phrase (F5, cosmetic) |

## R2.1 — CORRECT
* (b) ⇒: ‖Φ_S v‖² = ‖f‖² + sQ_S(f)/√p (Thm 1, g = s√p). a ≤ 1 ≤ C²a comes from the unit columns, which gives sQ/√p ≥ (1/C² − 1)‖f‖².
  The dilate nS with f'(y) = f(n⁻¹y) flips the sign, and |nS| = |S| keeps it in range. Correct.
  θ = 1 − 1/max(C²,1) ∈ [0,1). C² ≥ 1 is forced anyway (one_le_C_sq).
* (b) ⇐: condLE_of_real_form with Θ = θ√p < √p. Correct.
* (c) (∞ column, paper only): the cross term 2|t|p^{-1/2}‖u‖₁ ≤ 2|t|√(K/p)‖u‖ ≤ √(K/p)(|t|² + ‖u‖²). The deviation is ≤ θ + √(K/p) ≤ (1+θ)/2
  for large p, and κ² ≤ (3+θ)/(1−θ). Correct. (For complex u it uses the real/imaginary split; this is valid because A_S is real symmetric,
  and Lean's complex_form_eq proves it.) "Same (ε, c)" is right; only p₀ and C change.
* **Lean.** lake build PaleyFrame.Equivalence: "Build completed successfully (7357 jobs)". A fresh lake env lean PaleyFrame/Equivalence.lean
  gives no errors and no warnings. Full lake build still passes (7358 jobs). No sorry/admit/axiom/native_decide/extern/unsafe in PaleyFrame/.
  AxiomCheckRound2: all 4 theorems use only [propext, Classical.choice, Quot.sound].
* **Faithfulness.**
  * RealFormBound matches the paper: ε ∈ (0, 1/2) real, c > 0, 0 ≤ θ < 1, ∃p₀, ∀ prime p ≡ 1 (4), ∀ S with |S| ≤ ⌊cp^{1/2+ε}⌋,
    ∀ real f: |Qf S f| ≤ θ√p·n2 S f. Qf and n2 only read f on S, so this is exactly the quadratic form of A_S.
  * FR03fin is FR03 with S replaced by S.map some; the cardinality condition is the same.
  * FR03fin_iff_realForm and FR03_imp_realForm state what results_round2.md claims. Neither side is vacuous: θ < 1 is strict, and C is the
    explicit √((1+θ)/(1−θ)).
  * The README accurately says FR03fin ⇒ FR03 is not formalized.
* Note (recommended, not required): PaleyFrame.lean (the root) does not import Equivalence, so a plain lake build / CI never checks it.
  Add import PaleyFrame.Equivalence to the root before committing. The README documents this, so it is not misleading as is.

## R2.2 — CORRECT (proof and constants checked line by line)
* **Level sets.** ‖f‖₂ = 1 ⇒ |f| ≤ 1, so the levels j ≥ 0 cover supp f. The tail g has |g| ≤ 2^{−J−1}.
* **Main part.** Layer cake on u ∈ (1/2, 1]. A_s ⊆ L ⊆ S and B_t ⊆ L' ⊆ S; L = L' is allowed, which is why H must allow non-disjoint A, B.
  This gives 2^{−j−l}θ√p√(|L||L'|). The sum is θ√p(Σ2^{−j}√|L|)² ≤ θ√p·2(J+1)·Σ4^{−j}|L|. Since f² > 4^{−j−1} on L_j,
  this is ≤ θ√p·2(J+1)·4 = 8(J+1)θ√p. ✓
* **Tail.** ‖h‖₁ ≤ √K and ‖g‖₁ ≤ K2^{−J−1}, so 2|⟨h, Ag⟩| ≤ K^{3/2}2^{−J} ≤ θ√p by the choice of J (also when J = 0).
  |Q(g)| ≤ K²4^{−J−1} ≤ (θ√p)²/(4K) ≤ θ√p/4 (using θ√p ≤ K). The total factor is 8(J+1) + 2. ✓ (Slightly slack: +1.25 would do.)
* **Theorem.** K ≤ p^{1/2+ε₀} when c ≤ 1, so H applies to every A, B ⊆ S. J + 1 ≤ log₂(p^{1/4+3ε₀/2}·ln p/c₀) + 2.
  Then θ·8(J+1) = c₀·8(1/4 + 3ε₀/2)/ln 2 + O(log log p/log p) = c₀(2+12ε₀)/ln 2 + o(1), and the 2θ term → 0.
  So limsup ρ_K ≤ c₀(2+12ε₀)/ln 2, which is < 1 iff c₀ < ln 2/(2+12ε₀). ✓ The trivial branch (θ√p > K ⇒ ‖A_S‖ ≤ K − 1 < θ√p) is ✓.
  The p^{−γ} variant gives ρ_K → 0. ✓ Real f suffices because A_S is real symmetric. ✓
* **Numerical sanity** (check_round2.log): for 160 random 10-point sets (p ≤ 4001), I computed the exact flat constant θ_S over all
  A, B ⊆ S (for fixed A the optimal B of each size is a top/bottom set, so this is exact). Then ‖A_S‖ ≤ 0.048·θ_S√p(8(J+1)+2):
  the lemma holds with large slack.
* **F2 (required, small):** H(ε₀, c₀) writes "log p", but the threshold ln 2/(2+12ε₀) and step 3 use the natural log.
  State "log = natural logarithm" in H. With log₂ the threshold changes.
* **F3 (required honesty addition):** H(ε₀, c₀) with A = B a Paley clique gives ω(G_p) ≤ 1 + c₀√p/ln p. That is an o(√p) clique bound,
  far beyond Hanson–Petridis (√(p/2) + 1). Say so in the status notes, so readers see how strong (and open) H is.
  Also say that H is the non-disjoint version, which is stronger than BFMW's (disjoint) flat restricted orthogonality. It follows from the
  disjoint version only with a constant loss, via a random split of A ∩ B. The "standard (BDFKK; BFMW Thm 13)" attribution is otherwise fair.

## R2.3 — computation CORRECT, scope OVERSTATED
* Step 1: Hölder on S, then extend the sum to F_p. ✓
* Step 2: the even tuples (where Π(x−y_i) is a square) contribute ≤ p·Σ_{even}|Πf| ≤ (2r−1)!!·p‖f‖₂^{2r} (each even tuple is covered by a
  perfect matching). The other tuples get Weil ≤ (2r−1)√p ≤ 2r√p. ✓ Numerically, LHS/RHS ≤ 0.56 for r = 2, 3 (p ≤ 1009).
* Steps 3–4: the second term is K^{2−1/r}(2r)^{1/r}p^{1/(2r)}, which is < p only for K < (2r)^{−1/(2r−1)}√p. That is no better than
  Gershgorin. ✓
* **F1 (required):** "any argument that completes the x-variable to all of F_p and uses only Weil moments cannot reach K = p^{1/2+ε}"
  is broader than what is shown. What is shown: **Hölder from S to F_p, followed by bounding each off-diagonal tuple in absolute value by
  Weil, gives nothing beyond K ≍ √p.** It does not cover arguments that use cancellation among the off-diagonal tuples, or exact values
  of the complete moments. (Those moments are bounded below by K^{1−r}‖A_S f‖^{2r}, so they are not small in general; but no proof is
  given that they are useless.) Reword to the narrow statement.
  Also, the two "energy dichotomy" bullets are introduced as "the rigorous content", but they are heuristic. The Sidon/exponent-4 claim
  is not proved in the file, and "known only for linear-phase weights (HBP)" is a literature claim; Chang has unweighted GAP/box
  character-sum bounds. Label them "heuristic / to my knowledge".

## R2.4 and numerics.md — reproducible
* I recomputed ρ for all 10 stored annealing sets (struct_anneal_c2.json, struct_anneal_c2.0001.json): all match the stored values
  to 4 digits. I re-certified the p = 1009 and p = 4001 long-run sets with certify.py: [0.84964, 0.84968] and [0.72714, 0.72717],
  certified. data/search3_certificates.json has the 12 claimed certificates (p ≤ 2521), all U_certified = true.
* **F4 (required, small):**
  (a) R2.4 says intervals at α = 0.8 stay "0.92–0.96", but numerics.md §4 shows 0.92–0.999 (0.987–0.993 at p = 1061…22621).
      Use "0.92–0.99".
  (b) R2.4 says "Rank-2 GAPs beat the round-1 search at p ≤ 1009". False at p = 157 (0.876 vs 0.928) and p = 313 (0.844 vs 0.900).
      In the table GAP2 beats round 1 at p = 1009, 2521 (0.784 vs 0.693, from struct_anneal_c2.json) and narrowly at 9001
      (0.579 vs 0.575). Fix the wording.
  (c) Minor: the int-union value at p = 1009 is 0.692 in the table but 0.679 in struct_anneal_c2.0001.json (different random runs).
      Note which run the table uses.
* numerics.md correctly frames every search value as a lower bound and makes no decay claim. Good.

## Round-1 fixes — all applied correctly
| Requested | Status |
|---|---|
| Thm 2 "new here" → standard (BFMW §5, Satake) | ✓ results.md §2 |
| Thm 3 scale wording (|A|,|B| ≥ √p); Gong hedged | ✓ |
| Thm 4 modest framing; p^{7/16+η}/r; gain range; tiny T at realistic p; Lemma 4.1 standard | ✓ |
| Remark (ii): x, x' ≠ 0, explicit ((2m−1)√p + 1)/m ≤ 2√p + 1 | ✓ (re-checked: Σ_{y≠0} = Σ_y − χ(xx'); correct) |
| numerics.md created; decay claim softened | ✓ (results.md l.3, notes l.52, numerics §6) |
| notes: PR #403, 5 PRs, forks not inspected, §1/§3 contradiction, Kümmerle–Mixon | ✓ |
| Lean README: 3(a′), clique only, full unformalized list, two warnings | ✓ |
| results.md §3 header | ✓ |

* **F5 (cosmetic):** results.md l.5 still explains a "**(new here)**" marker that no longer appears anywhere in the file.
  Drop the sentence or reword it as "statements not found in a bounded search are marked as such".

## Not checked
* Chang's GAP results and the exact literature behind the "energy dichotomy" bullets.
* Forks of OpenProblemsInNLA (still uninspected by anyone).
