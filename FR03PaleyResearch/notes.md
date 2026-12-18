# FR-03 working notes: prior-work map, attack log, open gaps

Problem: OpenProblemsInNLA, frames-and-matrix-designs/FR-03 (Randomstrasse 101 Conjecture 29, bounded-κ form).
Work dir: /workspace/fr03. Nothing has been pushed. Times are Asia/Shanghai (UTC+8); work done 2026-12-15/16.

## 1. Prior-work map (bounded search, 2026-12-16)

**Repository (OpenProblemsInNLA, frames-and-matrix-designs/FR-03; read through the GitHub connector on 2026-12-16).** Files: README.md, problem.tex/pdf,
progression-supports.md. Status "Partially resolved", last checked 2026-11-28. Proven there: supports inside ≤ r progressions with a common nonzero
step, each of length ≤ p^{9/16−η} (the ∞ column is allowed, and κ→1), via Heath-Brown–Pierce (2015) Thm 1.4 for linearly twisted short character sums.
"The case of arbitrary column subsets remains open." Before that, status checks on 2026-09-10 found no unconditional proof or counterexample.

**nuodeng33/open-math-lean-studies** (all 33 remote branches grepped for "paley", "FR-03", "FR03"): no FR-03 or Paley-frame work.
The only "Paley" hits are Paley–Zygmund in MAIS-O52 notes. Lean layout copied from MatrixFormal (toolchain v4.24.0, Mathlib f897ebc).

**GitHub checks (2026-12-16, cursor-github connector; corrected after the referee's report).**
* OpenProblemsInNLA: a PR search for "FR-03" returns 5 closed PRs. **PR #403** ("Prove substantive cases for fifteen open problems", merged 2026-11-29 23:53 UTC+8) introduced the progression result. Per the referee, its FR-03 diff touches only the README status, problem.tex and progression-supports.md; there is no Theorem-2- or Theorem-4-type content. The other PRs (#356, #342, #361, #184) concern other problems. An issue search for "Paley" returns 0. A code search finds Paley only in the FR-03 files, the catalogs and audit snapshots. (My first pass wrongly reported the PR search as 0.)
* The repo has 32 forks. **Neither I nor the referee inspected them.**
* google-deepmind/formal-conjectures **issue #10190** (opened 2026-12-11 20:19 UTC+8 by lyw-ops; open; 0 comments) plans to add Randomstrasse 101 Problem 29 as a Lean *statement*. Nothing is merged yet; a code search finds only PaleyMaximalCliques.lean, ConferenceGraph.lean and Conway99Graph.lean. Sibling issues #10118, #10120 and #10122 cover Problems 25–27.

**Literature.**
| Work | What it gives | Relation to FR-03 |
|---|---|---|
| BFMW 2013 (arXiv:1202.1234) | Paley ETF construction; Gram = χ(x−y)/√p; δ_K<1 for K≤M via full spark (Alexeev–Cahill–Mixon Thm 6, Chebotarev); ω(G_p)<√p via RIP; Conjecture 25 (RIP up to Cp/log^α p) | Origin. Gershgorin/coherence gives FR-03 only for \|S\| ≤ (1−δ)√p (the square-root bottleneck). |
| BDFKK 2011 (Duke) | Only explicit RIP beyond √M (ε≈4.4e-24 after Mixon's optimization), different matrix; flat-RIP ⇒ RIP lemma | The flat-RIP lemma (BFMW Thm 13) is the known sufficient criterion: bilinear Paley sums with 1/log savings ⇒ FR-03. |
| Bandeira–Mixon–Moreira 2017 (IMRN, arXiv:1410.6457) | Paley RIP beyond √p **conditional** on a Paley-graph (bilinear character sum) conjecture | Conditional only. |
| Satake 2021 (LAA, arXiv:2011.02907) | RIP of the Paley matrix conditional on a Paley-graph conjecture | Conditional only. |
| Satake 2024 (arXiv:2405.08608) | (p^{1/2+ε}, p^{-τ})-RIP ⇒ Paley extractor breaks the half barrier (Chor–Goldreich) and ω(G_p)=o(√p); Conj. 29 (log-RIP) ⇒ Chor–Goldreich conjecture | Needs RIP constant p^{-τ}, much stronger than bounded κ. **FR-03 as stated does not imply these.** |
| Hanson–Petridis 2021 (arXiv:1905.09134), Yip; Di Benedetto–Solymosi–White | ω(G_p) ≤ √(p/2)+1; \|A\|\|B\| ≲ p/2 if A+B ⊆ squares (Stepanov's method) | The only constant-factor improvements over the √p barrier I found. They handle exact (all +1) configurations only. |
| Gong 2014 (arXiv:1401.4618) | \|∑_{x∈H}χ(x+a)\| < √p for every subgroup H (Vinogradov bilinear); states Bourgain's problem (nontrivial bound at \|H\|≈√p) as open | FR-03 restricted to subgroup supports needs a constant-factor strengthening of this in the range √p ≤ \|H\| ≤ cp^{1/2+ε} (results.md Thm 3c). |
| Heath-Brown–Pierce 2015 (arXiv:1404.1677) | Burgess-type bounds for e(f(n))χ(n); linear f: H^{1−1/r}p^{1/(4(r−1))+ε} | Gives the repo's 9/16, and 9/16 is the optimum over r (results.md §5). |
| Kümmerle–Mixon 2026 (arXiv:2611.14475), *Explicit restricted isometries with k = m^{2/3−o(1)}* | Current explicit-RIP frontier, via a different (strongly-regular-graph/Zahl) construction | Not the Paley ETF, so it does not bear on FR-03 directly; cited for context. |
| Tropp 2008 (random subdictionaries) | Random supports of size ≲ p/log p are well conditioned whp | FR-03 asks for **all** supports, so this does not apply. |
| clopen.solutions OP-00044 | Restatement; conditional proof from a folklore Legendre-pseudorandomness conjecture | Conditional only. |

**Known reductions / calibration (made precise in results.md §2–3):**
* FR-03 ⇔ limsup ρ_{cp^{1/2+ε}}(p) < 1, where ρ_K = max_{|S|≤K} λ_max(χ(x−y))_{S}/√p (Theorem 2).
* FR-03 ⇔ a robust Fourier uncertainty principle for (sparse support, quadratic residues) (Theorem 2 remark).
* FR-03 ⇒ uniform constant-factor improvement of the Lindsey bound √(p|A||B|) at scales √p…p^{1/2+ε} (Thm 3a); no such general result is known to me.
* FR-03 ⇒ constant-factor strengthening of Gong's bound for subgroups in Bourgain's regime (Thm 3c).
* FR-03 does **not** imply a new clique bound (it gives ω ≤ ρ√p+1, versus Hanson–Petridis √(p/2)+1) and does **not** imply Satake's extractor consequences.
* Flat bilinear bounds with 1/log saving ⇒ FR-03 (BFMW Thm 13 / BDFKK).
**Bottom line on difficulty:** FR-03 is at least as hard as a uniform constant-factor break of the square-root (Lindsey) barrier for
Paley bilinear sums, together with a Bourgain-type subgroup estimate. Both are open. A full resolution was not realistic here, and I did not get one.

## 2. Attack log
1. Derived and numerically verified the exact Gram matrix (scripts/paley.py; Lean: Gram.lean).
2. Reduced FR-03 to ρ_K and to an uncertainty principle (results.md Thm 2).
3. Counterexample search (scripts/search*.py): alternating projections onto {Fourier support ⊆ Q} ∩ {k-sparse}, the natural
   attack suggested by the uncertainty form, then swap local search. Also intervals/APs, multiplicative subgroups and cosets (exact FFT
   spectra, 203,486 subgroups over 16,899 primes < 4·10^5), random sets, and tiny-p exhaustive enumeration to calibrate the heuristic.
   The heuristic finds no counterexample. Its best values decrease with p, but it is a lower-bound search whose power decreases with p (numerics.md).
4. Tried to push the AP exponent past 9/16: blocked (results.md §5).
5. Tried subgroup supports: reduced to averages of Jacobi sums (Thm 3c). This is Bourgain's open problem regime, so I proved nothing new there.
6. New provable family: progression part + arbitrary part of size c√p/log p, via Weil + Schur (Thm 4).
7. Lean 4 formalization (lean/): definitions, problem statement, Gram identity, g² = p, calibration theorems, and the full
   linear-algebra assembly of Thm 4 with its two analytic inputs as explicit hypotheses. No sorry, no axioms beyond Lean's standard three.

## 3. Open gaps and risks
* Thm 4 depends on two external results that are not formalized: the repository's progression theorem (from Heath-Brown–Pierce Thm 1.4,
  which I re-read: the conditions H < q^{1/2+1/(4(r−1))} and the exponent are as the repo uses them) and Weil's bound for mixed
  sums with squarefree quadratic and linear phase ((m+n−1)√p = 2√p; cite Iwaniec–Kowalski Thm 11.23). Both are standard. The constant
  in Lemma 4.1 should still be double-checked by a referee.
* Thm 4 does not improve the exponent ε (still < 1/16). It is a structural extension, not progress on the square-root barrier itself.
* "New here" means only that I did not find these statements in a bounded search. The GitHub issue, PR and code checks are in §1; the forks were not inspected. Thm 2 is a standard reduction (BFMW 2013 §5; Satake), only written out precisely.
* Numerics are heuristic lower bounds on ρ_K: the search can miss the true maximizers, and its power drops as p grows. At p=313 the search found a
  larger ρ at k=31 than at k=35, even though ρ_K is monotone in K, so it is clearly not exhaustive. Exhaustive enumeration at p ≤ 53 matched the heuristic.
* Small-index subgroups (index m ≤ 16, |H| ≈ p^{0.75}) have ρ ≈ 0.97–1.0. They lie outside every fixed range p^{1/2+ε} as p→∞, but they show
  that ε cannot be close to 1/2 at moderate p without care.
