# FR-03 (Paley-frame conditioning): research package

Problem: OpenProblemsInNLA frames-and-matrix-designs/FR-03 (Randomstrasse 101, Conjecture 29). **Status: still open.** This package contains partial results only.

| File | Content |
|---|---|
| notes.md | Prior-work map (literature, repo PR #403, formal-conjectures #10190), attack log, open gaps |
| results.md | Round 1: Thm 1 (Gram), Thm 2 (standard reduction, written out precisely), Thm 3 (calibration), Thm 4 (progressions + arbitrary sparse part; modest). §5 keeps the original 9/16 analysis, with a dated erratum withdrawing the claim that 9/16 was the limit of the method |
| results_round2.md | Round 2: R2.1 FR03 ⇔ real quadratic-form bound (Lean); R2.2 conditional theorem with explicit constants; R2.3 the moment barrier; R2.4 numerics summary |
| results_round3.md | Round 3: Thm 5 (log-free arbitrary part, asymptotic only), Prop 6 (one-way reduction to the open hypothesis TB2), Prop 7, Cor 8 (Freiman 2.4). A dated erratum withdraws the "exponent unchanged at 9/16" remarks. FR-03 remains open |
| results_round4.md | Round 4: Thm 9, common-step AP unions of length ≤ p^{3/4−δ} (ε<1/4). Asymptotic, non-explicit constants, η≈δ²/4. Distinct steps, rank-2 GAPs, subgroups, and sumsets stay open |
| round3_search/ | Counterexample search that led to Theorem 9; heuristic lower bounds only (REPORT.md) |
| numerics.md | All numerical tables with exact parameters and certificates (evidence only) |
| review/REVIEW.md | Independent referee report on round 1; its fixes have been applied |
| review/REVIEW_round2.md | Independent referee report on round 2; fixes F1–F5 and the root import of `Equivalence` have been applied |
| review/REVIEW_round3.md | Independent referee report on round 3; fixes F0–F8 have been applied |
| review/VERIFY_three_quarters.md | Independent verification of Theorem 9 |
| review/REVIEW_round3_search.md | Second independent check of the 3/4−δ argument, plus the search report |
| scripts/ | paley.py, search.py, search2.py, struct_anneal.py, exhaustive.py, subgroups.py, intervals.py, check_cross.py, certify.py, figures.py, check_thm5.py |
| data/ | JSON/log outputs (search3, struct_anneal_*, exhaustive_*, intervals, subgroups, *_certificates). `subgroups.json` is stored as `subgroups.json.gz` (~6.6 MB; ~19 MB uncompressed). `scripts/figures.py` reads either name. |
| figures/rho_vs_p.png | Best ρ found vs p; subgroup envelopes |
| lean/ | Lean 4 + Mathlib project PaleyFrame (see lean/README.md): `lake build` checks rounds 1–4. The root imports `Equivalence`, `Round3`, and `Round4`. Burgess and Gauss-sum completion stay an explicit hypothesis in Theorem 9. No sorry; standard axioms only |
| lit/ | Local copies: BFMW 2013, Heath-Brown–Pierce 2015, Satake 2024 notes |
| oml/ | Reference clone of open-math-lean-studies (do not commit) |
