# Independent referee report — FR-03 package in /workspace/fr03

Referee: independent subagent, 2026-12-16 (Asia/Shanghai, UTC+8). I edited none of the author's files.
Check scripts and logs: review/check_thm123.py(.log), review/check_thm4.py(.log), review/lake_build.log, review/fresh_elab.log,
review/axioms.log, review/search3_copy*.json (re-certification on a copy, so data/ is not overwritten).

## Overall verdict
**No mathematical error that invalidates a theorem.** Every proof in results.md that I checked line by line is correct.
The package is **safe to commit as a "partial result"** after the fixes below. The main problems are overclaimed novelty,
a missing file (numerics.md), and a few wrong or imprecise statements in the prose, notes and Lean README.
Theorem 4 is correct but modest. It does **not** improve the exponent ε (still < 1/16), and it should be presented that way.

| Item | Verdict |
|---|---|
| 1. Thm 1 (Gram, ΦΦ* = 2I, spectrum of A, A² = pI − J) | Correct; numerically confirmed |
| 2. Thm 2 (reduction to ρ_K) | Mathematically correct in both directions; **novelty claim must be softened** (minor fix) |
| 3. Thm 3 (calibration) | Correct; two wording fixes (minor) |
| 4. Thm 4 + Lemmas 4.1–4.3 | Correct; constant W is valid; no numerical break; framing/novelty fixes and one remark caveat (minor) |
| 5. Lean | Builds; no sorry/admit/axiom; standard axioms only; definitions faithful; README mislabels (minor) |
| 6. Numerics | Reproducible; certificates re-verified; one missing file (minor, must fix before commit) |
| 7. Novelty / prior-work map | One factual error in notes (PR search); missing 2026 reference (minor) |

## 1. Theorem 1 — CORRECT
* (a) Checked by hand: Σ_{r∈Q} e_p(rh) = (−1 + χ(h)g)/2 for h ≠ 0, so ⟨φ_x,φ_y⟩ = g χ(x−y)/p; norms are 1; ⟨φ_∞,φ_x⟩ = p^{-1/2}.
* (b) Row 0: p·(1/p) + 1 = 2. Rows r ∈ Q: 2δ. Row 0 vs row r: 0 (the ∞ entry of row r is 0). So ΦΦ* = 2I.
* (c), (d) correct (χ(−1) = 1).
* Numerics (check_thm123.log): explicit Φ_p vs the formula for p ∈ {5,…,197}: Gram error ≤ 3e-14, ‖ΦΦ* − 2I‖_max ≤ 5e-14,
  A² = pI − J exactly, spectrum {±√p ×(p−1)/2, 0} for all p tested.

## 2. Theorem 2 — CORRECT (both directions); NOVELTY OVERCLAIMED
Line-by-line:
* Part 1: χ(nx − ny) = −χ(x−y), and |nS| = |S|. So max λ_max = max(−λ_min) = max ‖A_S‖ over |S| ≤ K. Correct. This dilation step is what makes the
  λ_max-based definition of ρ_K legitimate, even though ill-conditioning comes from λ_min(G) = 1 + λ_min(A_S)/√p when g = +√p.
* Part 2: G_0 = I + (g/p)A_{S_0}, ‖(g/p)A_{S_0}‖ ≤ ρ_K. ∞ column: E = [[0,u*],[u,0]], ‖E‖ = ‖u‖ = √(|S_0|/p) ≤ √(K/p). Weyl applies. Correct.
* Part 3: S attaining ρ_K, S' = nS when g > 0. Then λ_min(G_{S'}) = 1 − ρ_K and λ_max ≥ 1 (trace argument). Correct.
  The "= ∞ if ρ_K = 1" clause is vacuous for K ≤ (p+1)/2 (full spark), but harmless.
* Part 4, quantifiers: FR-03 counts ∞ in |S|, so the finite part has ≤ K = ⌊cp^{1/2+ε}⌋ labels. "If": eventually ρ_K ≤ 1 − 2δ, and
  √(K/p) ≤ √c·p^{(ε−1/2)/2} → 0 because ε < 1/2. So κ² ≤ (2−δ)/δ. "Only if": the extremal S from part 3 is finite with |S| ≤ K, so it is
  inside FR-03's range; K ≤ (p+1)/2 holds for large p. Same (ε, c) on both sides. **The "iff" holds.**
* Numerics: on 1,200 random supports (p ∈ {29,53,101,197}), κ² from SVD of Φ_S matches (1+λ_max/√p)/(1+λ_min/√p) to 2.5e-14,
  A_{nS} = −A_S held every time, and the part-2 bound with ∞ held every time.
* **Fix (novelty).** results.md calls Thm 2 "new here in this form". BFMW 2013 §5 (lit/bfmw.txt, ~l.712–760) already writes
  Φ*Φ = I + μS with S the Seidel matrix and reads RIP constants off principal submatrices of S. Satake (2021, 2024) uses the same Gram
  formula for the Paley matrix (lit/satake2024.md Lemma 28). Thm 2 is a careful, correct write-up of a standard/folklore reduction.
  The only additions are the dilation symmetry and the κ/∞ bookkeeping. Suggested label: "standard (cf. BFMW 2013 §5, Satake 2024 §4);
  precise κ-form with ∞ column written out here". The same applies to the Fourier/uncertainty remark: it is a correct, easy reformulation
  (I verified the identity (E_0 + 2E_N)/E_all), but it should not be sold as a result.

## 3. Theorem 3 — CORRECT, two wording fixes
* (a) 1_A^T A_{A∪B} 1_B ≤ ‖A_{A∪B}‖√(|A||B|). Correct.
* (a') a ≥ C^{-2} from λ_max ≥ 1, v = 1_S, then the dilate nS gives the other sign. Correct; matches Satake 2024 Lemma 28 (RIP version), as the
  file says.
* (b) Correct (directly λ_max(J − I) = k − 1).
* (c) Checked by hand and numerically (exact identity for p ∈ {41,73,101,113}, several subgroups H ≤ Q and all characters ψ of H).
  J(χ,1) = −1 and J(χ,χ) = −χ(−1) = −1 are right. "At most two equal to −1" is right (both occur only when ψ = 1).
* **Fix 3a.** "in particular at the critical scale |A| = |B| ≍ √p": for |A| = |B| = a√p with a < 1, the trivial bound |A||B| already beats
  Lindsey by the factor a. So the requirement is non-trivial only for |A||B| > p. Say "at scales |A|,|B| ≥ √p".
* **Fix 3b.** The Gong 2014 / "Bourgain's problem" attribution is plausible (a web search confirms Gong proves |Σ_{x∈H}χ(x+a)| < √p),
  but I did not verify that Gong states Bourgain's problem in exactly this form. Keep it hedged or quote the sentence.
* The calibration conclusions (FR-03 does not imply a new clique bound unless ρ < 1/√2; it does not imply Satake's extractor consequences)
  are logically right.

## 4. Theorem 4 and Lemmas 4.1–4.3 — CORRECT; framing must be modest
* **Lemma 4.1.** χ(d²) = 1, so F(ℓ) = χ((ℓ−α)(ℓ−β)), α ≠ β. S(0) = −1 is right. For t ≠ 0 the Weil bound (number of distinct roots
  + deg of phase − 1)√p = 2√p is right. Completion: the t = 0 term is H/p ≤ 1, and Σ_{t=1}^{p−1} 1/sin(πt/p) ≤ p(1+log p) is right.
  So **W = 1 + 2√p(1+log p) is a valid bound.** Numerics: the exact maximum over all γ = β−α and all windows is ≈ 2.1–2.4√p for
  p ≤ 4001 (e.g. p = 4001: max ≈ 150 vs W ≈ 1177). The bound holds with large slack.
* **Lemma 4.2 (Schur/Gershgorin on MM*)** correct; the diagonal ≤ H uses χ(0) = 0.
* **Lemma 4.3.** The block-diagonal part has norm max(‖A_{S_0}‖,‖A_T‖). The off-diagonal Hermitian part has norm ‖A_{T,S_0}‖.
  ‖[M_1…M_r]‖² ≤ Σ‖M_j‖². All correct; Lemma 4.3 does not need a common step.
* **Theorem 4 assembly.** |T|·W ≤ 2cp + c√p/(1+log p), so ‖A_{T,S_0}‖² ≤ 2rcp + o(p). ‖A_T‖ ≤ |T| − 1 = o(√p). The ∞ column
  adds √(|S|/p) ≤ √r·p^{−7/32+o(1)} → 0. The constant √(2rc) and the condition c < 1/(2r) are right. The o(1) depends only on (r, η, c).
* **H0 (the repository's progression theorem).** It is applied with exactly the repository's hypotheses: r progressions, a common nonzero
  step, lengths ≤ p^{9/16−η}, η < 1/16, p large. I re-read HBP Thm 1.4 in lit/hbp.txt: the range H < q^{1/2+1/(4(r−1))}, the bound
  H^{1−1/r}q^{1/(4(r−1))+ε}, the uniformity in N, and f any real linear polynomial (so sup over θ is fine; the constant depends only on r, ε).
  With r = 3, (p^{9/16−η})^{2/3}·p^{1/8+η/3} = p^{1/2−η/3}. Consistent. §5's exponent table is also right (r = 3 gives 9/16;
  the Burgess-type alternative gives 5/8 at r = 2).
* **Adversarial numerics** (check_thm4.log): p ∈ {10009, 40009}, S_0 = one interval of length p^{9/16} or two intervals of length √p,
  T chosen greedily to maximize ‖A_{T,S_0}‖ (power-iteration alignment), |T| up to 60 (far beyond the theorem's limit).
  Every inequality in the chain held. ‖A_S‖/√p never exceeded 0.47; the cross block stayed ≤ 0.34√p. **No break found.**
* **Framing fixes (minor, but necessary):**
  1. At realistic p the admissible T is tiny: c√p/(1+log p) < 1/(2r)·√p/(1+log p), i.e. < 4.9 points at p = 10^4 (r = 1) and < 8.6 at
     p = 4·10^4. T alone is far below the trivial Gershgorin range (c√p). The only content is the cross-block estimate. Say explicitly:
     "a modest structural extension; the exponent is unchanged".
  2. "The trivial (Frobenius) bound … would only allow |T| ≤ p^{7/16}" should read |T| ≲ δ²p^{7/16+η}/r (since |S_0| ≤ rp^{9/16−η}).
     The real gain is the range p^{7/16+η} ≲ |T| ≲ √p/log p.
  3. Lemma 4.1 is a standard incomplete-correlation (Pólya–Vinogradov/Weil) bound. The Schur-test combination is natural.
     "New here" should be "not found in a bounded search" (the file already says that in the preamble; repeat it at Thm 4).
  4. **Remark (ii)** (multiplicative coset): the polynomial (x − ay^m)(x' − ay^m) is squarefree only when x, x' ≠ 0. For x = 0 it is
     −ay^m·(…), and the Weil bound in that form fails. Add "x, x' ∈ T∖{0}" (0 contributes one row, handled by the trivial bound).
     The "+O(1)" should also be made explicit. It is a remark, not a theorem, so the impact is low.

## 5. Lean — BUILDS, CLEAN, DEFINITIONS FAITHFUL; README fixes
* lake build: "Build completed successfully (7358 jobs)". Because that could be cached, I also re-elaborated each of the 6 source files from
  scratch with lake env lean (fresh_elab.log). All exit 0; the only warnings are 2 unused variables. Note: lean/README says one warning;
  there are two (Calibration.lean:215 hp, RealForm.lean:199 hθ0).
* grep for sorry|admit|axiom|native_decide|implemented_by|extern|unsafe: no hits.
* #print axioms on all 10 listed theorems: only [propext, Classical.choice, Quot.sound].
* **Definitions vs README.** QR = {r ≠ 0, IsSquare r}. Rows are Option QR (none = 0), columns Option (ZMod p) (none = ∞).
  Φ none none = 1, Φ none (some j) = (√p)^{-1}, Φ (some r) none = 0, Φ (some r) (some x) = √(2/p)·stdAddChar(−(r x)) = √(2/p)e(−rx/p).
  Real division in √(2/p) is correct. **Faithful.**
* **FR03 statement.** ∃ ε c C, 0 < ε < 1/2 (ε : ℝ, so 1/2 is real, not ℕ-division 0), c > 0, ∃ p₀, ∀ prime p ≥ p₀ with p % 4 = 1,
  ∀ S, 1 ≤ |S| ≤ ⌊c p^{1/2+ε}⌋ → CondLE (Φ_p)_S C. CondLE M C := ∃ a > 0, a‖v‖² ≤ ‖Mv‖² ≤ C²a‖v‖², which is equivalent to κ₂ ≤ C with
  κ = ∞ for dependent columns (a = σ_min²). C is not sign-restricted, but only C² enters, so this is harmless. **Faithful**, not vacuous.
* **Theorem statements.** colInner_some_some = Thm 1(a); g_sq / g_eq_pm are right. FR03_imp_flat / FR03_imp_clique are the bounded-κ
  versions (Thm 3(a'), and 3(b) only for cliques under FR03). progression_plus_condLE: H0 and HW are explicit hypotheses, not axioms.
  They are satisfiable and non-trivial: HW with W = 1 + 2√p(1+log p) is exactly Lemma 4.1 when P j is a progression; H0 is a quadratic-form
  bound. The conclusion is CondLE with the stated explicit constant, for finite columns only. Disjointness of S_0 and T is assumed.
  Covering of S_0 by P via σ is assumed. Nothing is trivially satisfiable or unsatisfiable.
* **README fixes:** (i) the table maps flat_bound/FR03_imp_flat to "Thm 3(a)"; it is **Thm 3(a')**. (ii) FR03_imp_clique covers cliques
  only (IsSquare(x−y)), not independent sets; say so. (iii) condLE_of_gram_dev / condLE_of_real_form are only the easy linear-algebra step
  of Thm 2.2 for finite S. Thm 2 parts 1 (as a standalone statement), 2 with ∞, 3 and 4 are not formalized; the README lists only
  "parts 3–4" as missing. (iv) Correct the warning count. (v) results.md §3 header "Lean: 3(a') and 3(b) formalized" should read
  "3(a') and the clique case of 3(b), in bounded-κ form".

## 6. Numerics — REPRODUCIBLE; one missing file
* Re-ran scripts/certify.py on a copy of data/search3.json (p ≤ 313). All 4 certificates reproduce exactly
  (e.g. p = 313, k = 31: ρ ∈ [0.9393, 0.9394], certified). The Bareiss/Sylvester PD check is sound (exact integer division).
* Recomputed ρ for all 29 stored supports in search3.json from scratch: no mismatch.
* Independent exhaustive (translation-reduced) for p = 13, k = 7 and p = 17, k = 8 reproduces exhaustive_*.json exactly (0.99708, 0.99745).
* subgroups.log confirms "16899 primes 203486 subgroups".
* **Must fix:** results.md line 3 and notes.md l.52 cite **numerics.md, which does not exist**. Create it or point to data/ + figures/.
* **Must soften:** "Best ρ decays with p" is a statement about the heuristic's output, whose power drops with p (the notes admit
  ρ_31 > ρ_35 at p = 313, which violates monotonicity of the true ρ_K). Write "best ρ found by the heuristic decreases with p;
  this is weak evidence (lower bounds only)". Also note that at moderate p the found values are high: 0.94 at p = 313, K ≈ 1.75√p.
  This is not a counterexample, but it is not reassuring either.

## 7. Novelty / prior work
* OpenProblemsInNLA: notes.md §1 says the PR search for "FR-03" returned 0 results. **That is wrong.** searchPullRequests
  ("repo:ajt60gaibb/OpenProblemsInNLA FR-03") returns 5 closed PRs. **#403** ("Prove substantive cases for fifteen open problems",
  merged 2026-11-29 15:53 UTC = 2026-11-29 23:53 UTC+8) is where the progression result came from. I read its FR-03 diff: only README
  status, problem.tex and progression-supports.md. **No Theorem-4-type or Theorem-2-type content.** The others (#356, #342, #361, #184)
  are about other problems. The issue search for "Paley" returned 0. Fix the notes.
* notes.md is self-contradictory: §1 reports the GitHub checks as done, but §3 says "issue, PR, fork and GitHub-code checks were not done".
  Reconcile. Forks: the repo has 32 forks (searchRepositories fork:only). **I did not inspect them either**; say so.
* formal-conjectures #10190: confirmed open (created 2026-12-11 12:19 UTC = 20:19 UTC+8), 0 comments, statement-only plan. Notes are accurate.
* Literature: web searches found nothing containing Thm 4 (progression + arbitrary sparse part). Thm 2 is standard (see §2 above).
  **Missing from the prior-work map:** Kümmerle–Mixon, "Explicit restricted isometries with k = m^{2/3−o(1)}", arXiv:2611.14475
  (Nov 2026). It is a different (strongly-regular-graph/Zahl) construction, not the Paley ETF, but it is the current explicit-RIP frontier
  and should be cited in context. clopen.solutions OP-00044 and the Randomstrasse blog are already covered.

## Claims that must be softened before committing
1. Thm 2: "new here in this form" → "standard reduction (BFMW 2013 §5; Satake), written out precisely with κ and the ∞ column".
2. Thm 4: keep "new to my knowledge (bounded search)". Add: modest; exponent unchanged; admissible |T| < √p/(2r(1+log p)) is small at
   realistic p; the gain over trivial is p^{7/16+η} ≲ |T| ≲ √p/log p.
3. Numerics: "no counterexample signal / ρ decays" → "the heuristic finds no counterexample; its best values decrease with p, but it is
   a lower-bound search of decreasing power".
4. Prior-work: correct the PR-search statement (#403) and the forks status.
5. Lean README: 3(a) → 3(a'); clique-only; full list of unformalized parts; warning count.

## Not checked / limits
* I did not independently verify Weil's bound constant from Iwaniec–Kowalski Thm 11.23 itself (it is the standard
  (m + deg ψ − 1)√p form, and the numerics are consistent), nor Gong's exact wording.
* §5's claim (i) "Schur + Burgess gives at best p^{13/24}" was not re-derived.
* Forks of OpenProblemsInNLA were not inspected.
