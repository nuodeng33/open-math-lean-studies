# Referee report, round 3 — results_round3.md + Round3.lean (/workspace/fr03)

Referee: independent subagent, 2026-12-16 ~01:15 (Asia/Shanghai, UTC+8). No author files were edited.
New check script and log: review/check_round3.py, review/check_round3.log.

## Overall verdict
**Nothing fatal.** Lemma 5.1, Lemma 5.2, Theorem 5, Proposition 7 and Corollary 8 are correct.
Proposition 6 is correct as an **upper bound only**: the claimed "⇔" / "equivalent" is wrong and must be removed.
Several framing claims must be fixed (F1–F8): the asymptotic point counts, the "rigorous" sharpness remark,
the "not coverable by O(1) progressions" claim, the energy-dichotomy wording, and the h₀ hypothesis.
Lean builds cleanly and is faithful.

| Item | Verdict |
|---|---|
| 1. Lemma 5.1 (log-free Fejér-majorant bound) | **Correct**; constants verified; optional 2× improvement (F0) |
| 2. Lemma 5.2 + Theorem 5 assembly | **Correct** |
| 3. Cor 5.3 numbers | Arithmetic **correct**; interpretation **fixable** (F1, F2) |
| 4. Sharpness remark | Logic **correct**; status claim **fixable** (F3) |
| 5. Prop 6 / TB2 / Alsetri–Shao | Prop 6 correct as ⇒ only; **"⇔" wrong** (F4); TB2 quantifiers fixable (F5); citation **verified** |
| 6. Prop 7, Cor 8 | **Correct**; one false side-claim in Prop 7 (F6) |
| 7. Novelty, §8, Lean | Lean **correct and faithful**; §8 overclaim (F7); novelty wording (F8) |

## 1. Lemma 5.1 — CORRECT
* **Support and values.** ω(n) has support −H ≤ n < 2H, which is 3H ≤ p points, so n ↦ a + dn is injective.
  For 0 ≤ n < H the admissible u are exactly n ≤ u ≤ n + H ≤ 2H − 1, so ω = (H+1)/H on P. Σω = 2H(H+1)/H = 2(H+1). (i), (ii), (iv) ✓.
* **Fourier transform.** ŵ(t) = e_p(−ta)·H⁻¹·U(td)·conj(V(td)) ✓. |ŵ| ≤ H⁻¹·min(2H(H+1), 1/(4‖s/p‖²)) ✓. A product of two mins is at most
  the min of the two products.
* **L¹ bound.** The sum over s ∈ F_p^× is symmetric, giving the factor 2 ✓. With T₀ = ⌈√(b/a)⌉: Σ_{s≤T₀} a ≤ √(ab) + a and
  Σ_{s>T₀} b/s² ≤ b/T₀ ≤ √(ab) ✓. Then (2/H)(2√(ab) + a) = 2p√(2(H+1)/H) + 4(H+1) ✓ (√(ab) = p√(H(H+1)/2)).
* **Completion.** The t = 0 term is |ŵ(0)|·|−1|/p = 2(H+1)/p ✓. For t ≠ 0, the inner sum is χ of a squarefree quadratic with a nontrivial
  linear phase, so Weil gives (2 + 1 − 1)√p = 2√p ✓. Total: W*(H) = 2(H+1)/p + 4√2·√p·√((H+1)/H) + 8(H+1)/√p ✓. There is no log factor.
  I did not re-open Iwaniec–Kowalski to confirm the theorem number "11.23"; the (m + deg − 1)√p form is the standard Weil bound.
* **Independent numerics** (check_round3.log):
  * Σ_{t≠0}|ŵ(t)| by FFT, for p ∈ {1009, 10009, 100049} and H ∈ {1, 2, 10, √p, p^{9/16}, p/3}: ratio to the claimed bound 0.16–0.50.
  * **Exact** maximum of |Σ_z w(z)χ(x−z)χ(x'−z)| over **all** pairs x ≠ x' (not a sample; WLOG a = 0, d = 1), via FFT over every gap γ:
    p = 1009: 34.5 (H = 48) and 35.2 (H = 336); p = 4001: 64.8 and 69.8; p = 10009 (H = 177): 101.8 vs W* = 581.8.
    So the true maximum is ≈ 1.0–1.1√p, and the lemma holds with a factor ≈ 6 to spare.
* **F0 (optional, strengthens the paper).** Cauchy–Schwarz plus Parseval gives Σ_t|ŵ(t)| ≤ H⁻¹√(Σ|U|²·Σ|V|²) = p√(2(H+1)/H) directly.
  That is half the claimed L¹ bound, and the +4(H+1) term (and hence 8(H+1)/√p in W*) disappears. FFT gives 1.26p at H = 177, p = 10009,
  under p√2 ≈ 1.41p. This yields W** = 2√2·√p·√((H+1)/H) + 2(H+1)/p. With W** in Cor 5.3, Δ = τ + 8^{1/4}√(rτ) + o(1),
  so τ₁ ≈ 0.2168 and τ₂ ≈ 0.1329 (instead of 0.1329 and 0.0755). Free improvement; recommended.

## 2. Lemma 5.2 and Theorem 5 — CORRECT
* Lemma 5.2: Cauchy–Schwarz; Σ_P u² ≤ Σ w·u² (w ≥ 1_P, w ≥ 0); expand. Diagonal ≤ D‖h‖². Off-diagonal ≤ W((Σ|h|)² − ‖h‖²) ≤ W(|T|−1)‖h‖² ✓.
* Theorem 5: ‖A_{S₀∪T}‖ ≤ max(‖A_{S₀}‖, ‖A_T‖) + ‖A_{T,S₀}‖ ✓, ‖A_T‖ ≤ |T| − 1 ✓, Lemma 4.3 ✓, Lemma 5.2 with D = 2(H_j+1), W = W*(H_j) ✓.
  Dividing by √p: (|T|−1)W*/p ≤ τ·W*/√p ✓. The ∞ column adds ≤ √(|S|/p) ✓. Steps may differ between P_j ✓ (only H₀ needs a common step).
* Re-ran data/check_thm5.log: W*(177) at p = 10009 recomputes to 581.8 ✓. check_thm5.py builds ω correctly (it counts u instead of v; equivalent).

## 3. Corollary 5.3 numbers — ARITHMETIC CORRECT, INTERPRETATION FIXABLE
* Δ = τ + √(4√2·rτ) = τ + 32^{1/4}√(rτ) ✓. Solving x² + 32^{1/4}√r·x − 1 = 0 with x = √τ gives the stated τ_r ✓.
  τ₁ = 0.13291 and τ₂ = 0.07554 ✓. τ₁√p = 13.3 at p = 10⁴ and 132.9 at 10⁶ ✓. Theorem 4's √p/(2(1+ln p)) = 4.9 and 33.8 ✓.
* **F1 (required).** These counts are the **suprema** of the admissible range. At τ → τ_r the guaranteed Δ → 1, so κ → ∞. They are also
  **asymptotic**: at p = 10⁴ the theorem is vacuous for 13 points. Concretely, at p = 10009, H = 177, |T| = 13:
  (2·178 + 12·581.8)/p = 0.733, whose square root is 0.856. The interval part has θ₀ = ‖A_{S₀}‖/√p ≈ 0.45 (round-1 check), so Δ ≈ 1.31 > 1
  (even with θ₀ = 0: 0.13 + 0.856 + √(|S|/p) ≈ 1.12).
  Reword to something like: "the admissible range is |T| < τ_r√p asymptotically (13.3 vs 4.9 'points' at p = 10⁴ as the size of the range);
  for a usable κ (e.g. κ ≤ 2, Δ ≤ 0.6) τ is smaller (≈ 0.053 for r = 1), and the bound only becomes non-vacuous for much larger p".
  The same caveat applies to the Theorem-4 numbers.
* **F2 (required, small).** "All H_j ≥ h₀(p) → ∞. (Short progressions can be moved into T.)" Moving them into T can push |T| past τ√p.
  The hypothesis is unnecessary anyway: the P_j only need to *cover* S₀, so pad every P_j to length max(H_j, h₀(p)) ≤ p^{9/16−η}.
  Replace the parenthetical with this padding remark, or drop the hypothesis.

## 4. "Arbitrary T of size ≥ C√p would contain FR-03 at that scale" — LOGIC CORRECT, STATUS FIXABLE
* The implication is right. Any theorem with S₀ allowed to be empty and arbitrary T, |T| = C√p, giving Δ ≤ 1 − δ, yields
  ‖A_T‖ ≤ (1−δ)√p for every |T| = C√p, which is FR-03 at the single scale K = C√p. For C < 1 this is trivial (Gershgorin). For C ≥ 1,
  Thm 3(a′) with A = B = T gives the nontrivial |1ᵀA_T1| ≤ (1−δ')√p|T| (Lindsey gives √p|T|). ✓
* **F3 (required).** The remark is labelled "(remark, rigorous)". Only the implication is rigorous; "open for C ≥ 1" is a literature
  status claim (consistent with BFMW 2013, the MIT 18.S096 Problem 6.4 and Satake, but not proved). Write "rigorous reduction; the target
  is open to my knowledge". Also "Theorem 5 is the limit of what any argument treating T as arbitrary can give, up to the value of τ_r":
  add "unless FR-03 at scale C√p, C ≥ 1, is proved". The gap between τ_r and 1 is the method's own loss (the cross term), not a barrier.

## 5. Proposition 6, TB2, Alsetri–Shao
* **Proof checked.** A_P(β,β') = χ((β−β')·m) ✓. Torus extension with N_i ≥ 2L_i − 1 is well defined ✓. For β, β' ∈ B the class of β − β'
  determines it ✓. Convolution on G plus Parseval gives |FᵀA_P F| ≤ max_ξ |σ_P(−ξ/N)|·‖F‖² ✓. Interlacing for S ⊆ P ✓. The sup over θ ∈ ℝ²
  is a valid (stronger-than-needed) upper bound; only the grid ξ/N is used.
* **F4 (required): the "⇔" is wrong.** The summary table says "GAP supports ⇔ a 2-D twisted character-sum bound", and the text says
  "exact reduction" and "equivalent up to the restriction to grid points". Only "⇒" is proved, and the converse is false in this form.
  Testing A_P against F = e(β·θ) on B gives the **Fejér-weighted** sum Σ_k φ(k)(L₁−|k₁|)(L₂−|k₂|)e(k·θ), not σ_P(θ). A bound on ‖A_P‖ only
  controls that weighted sum (≤ L₁L₂‖A_P‖), not the sharp-cutoff σ_P. Replace with "sufficient condition (reduction ⇒)".
  The repository's rank-1 argument has the same one-directional character.
* **Hypothesis is stronger than needed (remark).** Prop 6 does not need 2-properness, nor even properness of P. The box-indexed matrix
  M(β,β') = χ((β−β')·m) is defined for any m₁, m₂, and A_P is a principal submatrix of it after choosing one β per element. So
  ‖A_S‖ ≤ sup_θ|σ_P(θ)| for every S inside any rank-2 GAP. 2-properness is only relevant to the plausibility of TB2.
* **F5 (TB2 quantifiers; small).** The order ∃p₀ ∀p ≥ p₀ ∀m₁,m₂ ∀L₁,L₂ (2-proper, L₁L₂ ≤ p^{1/2+κ₀}) with sup over θ is a sensible
  **uniform** statement. Add the parameter ranges 0 < κ₀ < 1/2 and η₀ > 0.
  * Sanity check: with m₂ = (2L₁ − 1)m₁ the box is 2-proper and, with θ₂ = (2L₁−1)θ₁, σ_P is a linearly twisted sum over an interval of
    length ≈ 4L₁L₂. So TB2 contains the rank-1 HBP-type statement at length p^{1/2+κ₀}, which HBP Thm 1.4 proves only for κ₀ < 1/16.
    State this ("TB2 with κ₀ ≥ 1/16 is stronger than everything known even in rank 1").
  * Closest literature that must be cited and distinguished: Kerr, "Some mixed character sums" (arXiv:1410.3587: mixed sums over boxes
    in F_{q^n} and with products of linear forms); Pierce, "Burgess bounds for multi-dimensional short mixed character sums"
    (JNT 163, 2016, arXiv:1404.6994: one character per variable); Chang (GAPs of fixed rank, |A| ≥ p^{2/5+ε}, later p^{1/3});
    Shao, Bull. LMS 2013 (arXiv:1206.0521: Pólya–Vinogradov √p(log p)^r for proper rank-r GAPs). None of these is the F_p-valued linear form
    k₁m₁ + k₂m₂ with a linear phase in (k₁, k₂), so TB2 does appear open. Shao 2013 is also the natural tool for the "rank-2 Lemma 5.1"
    the text calls plausible.
* **Alsetri–Shao citation — VERIFIED** (fetched arXiv:2509.07765v2, dated 05 Jan 2026; published in Bull. LMS, doi 10.1112/blms.70293).
  * Thm 1.1: proper rank-2 GAP A, |A| ≥ p^{1/4+ε}, any nontrivial χ: |Σ_{n∈A}χ(n)| ≪_ε p^{−δ}|A|.
  * Thm 1.2: E_×(A) ≪ (|A|² + |A|⁴/p) log p for every rank-2 GAP.
  * The paper treats **untwisted** sums only. results_round3.md describes this accurately.
  * The claim that keeping t separate only reaches |D|^{1−1/2r}p^{1/4r} was not re-checked by me.

## 6. Proposition 7 and Corollary 8 — CORRECT
* **Prop 7.** The blocks are Toeplitz with shift c_{jk} ✓. The 1-D reduction is ✓. HBP Thm 1.4 with r = 3 needs 2H − 1 < p^{5/8}; that holds
  for H ≤ p^{9/16} ✓, and it is uniform in the start point and in the real linear phase (re-checked in round 1) ✓.
  An R×R block matrix with block norms ≤ M has norm ≤ RM ✓. The condition is R·H^{2/3} ≤ p^{3/8−2ε} ✓.
  The example H = p^{1/2}, R = p^{1/24−2ε}, |S| = p^{13/24−2ε} ✓. RH ≤ p^{9/16−2ε} ✓. C_ε is uniform in R ✓.
  (The hypothesis 0 < ε < 1/16 plays no role; harmless.)
* **F6 (required).** "These are not coverable by O(1) progressions" is false in general. If m₂ ≡ (L₁ + j)m₁ for small j ≥ 0, the GAP sits
  inside one progression of step m₁ and length ≈ L₁L₂ ≈ p^{13/24} < p^{9/16}, which the repository already covers. Say "for generic m₂".
* **Cor 8.** Freiman's 2.4-theorem as stated on Lev's page: sufficiently large p, |2A| < 2.4|A| − 3, |A| < p/35 ⇒ A lies in an AP of at
  most |2A| − |A| + 1 terms. This **matches** the paper's statement, including the size condition. 1.4|S| ≤ p^{9/16−η} gives |S| < p/35 for
  large p ✓, and the AP length < 1.4|S| ≤ p^{9/16−η} ✓. The T-extension uses Cor 5.3 with r = 1 ✓ (the h₀ issue, F2). The 2.4–3 regime is
  correctly not used.

## 7. Novelty, §8 and Lean
* **F8 (wording).** Removing the log from completion by a smoothed/Fejér majorant is a standard device (smoothed Pólya–Vinogradov).
  Theorem 5 as a statement (arbitrary T up to τ√p next to the progression part) was not found in my searches either, so
  "new to my knowledge (bounded search)" is acceptable, but add "the log-removal is the standard smoothing technique".
  Props 7 and Cor 8 are correctly labelled immediate.
* **F7 (required).** §8 "Energy dichotomy": "TB2 and its rank-d versions are **the precise missing inputs** for the high-energy half" is an
  overclaim. BSG/Freiman give a structured subset capturing part of the energy. Turning that into an operator-norm bound for all of S needs
  a decomposition and control of the remainder that is not provided, and the number of pieces may be unbounded. Say "a necessary-looking
  ingredient (heuristic)". Also §8 "Gong proves only < √p, and only for ψ = 1": keep it hedged, as in round 2.
* **Lean.**
  * lake build PaleyFrame.Round3: "Build completed successfully (7357 jobs)". A fresh lake env lean PaleyFrame/Round3.lean gives no output
    (no errors or warnings in this file).
  * AxiomCheckRound3: both theorems use only [propext, Classical.choice, Quot.sound]. grep for sorry/admit/axiom/native_decide/extern/unsafe
    in PaleyFrame/: none.
  * **Faithfulness.** cross_sq_le_weighted is exactly Lemma 5.2: w ≥ 0, w ≥ 1 on P, diagonal ≤ D, off-diagonal ≤ W, W ≥ 0, giving
    (D + (|T|−1)W)‖h‖²‖f‖². progression_plus_condLE_weighted is Theorem 5's finite-column part, with θ₀ absolute (θ₀√p in the paper) and
    |T| in place of |T| − 1 in two places. That is slightly weaker, so it is valid.
  * The hypotheses are not trivially strong: HD/HW are satisfiable (Lemma 5.1, and w = 1_P recovers round 1). Nothing is vacuous; Θ < √p
    is required explicitly. The ∞ column, Lemma 5.1 and Cor 5.3 are correctly listed as not formalized.
  * **Recommended again (from round 2, still not done):** import PaleyFrame.Equivalence and PaleyFrame.Round3 from the root PaleyFrame.lean
    before committing, so a plain lake build and CI check them.

## Required fixes (summary)
F1 point counts: say suprema/asymptotic, show the p = 10⁴ case is vacuous. F2 drop/pad h₀. F3 "rigorous" → rigorous reduction to an open
target. F4 remove "⇔"/"equivalent" for Prop 6. F5 TB2 parameter ranges + note on κ₀ ≥ 1/16 + cite Kerr/Pierce/Chang/Shao 2013.
F6 "not coverable" → generic m₂. F7 soften the energy-dichotomy claim. F8 note the standard smoothing.
Optional: F0 (Cauchy–Schwarz halves W*, τ₁ → 0.2168); root imports.
