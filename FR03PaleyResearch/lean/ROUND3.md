# Round 3 Lean additions

Round-3 fixes (2026-12-16): the root `PaleyFrame.lean` now also imports `PaleyFrame.Equivalence` and `PaleyFrame.Round3`, as the referee requested, so a plain `lake build` checks them.
* `PaleyFrame/Round3.lean`: `cross_sq_le_weighted` (Lemma 5.2) and `progression_plus_condLE_weighted` (the finite-column assembly of Theorem 5).
* `AxiomCheckRound3.lean`

Build: `lake build PaleyFrame.Round3` gives "Build completed successfully (7357 jobs)". The only warnings are the two pre-existing ones in the reviewed files (Calibration.lean:215 `hp`, RealForm.lean:199 `hθ0`); see build_round3.log.
Axioms (`lake env lean AxiomCheckRound3.lean`, axioms_round3.log): both theorems use only [propext, Classical.choice, Quot.sound]. No sorry, admit or axiom.

The analytic inputs are explicit hypotheses:
* H0: the diagonal bound on S₀ (repository / Heath-Brown–Pierce);
* HD, HW: the weighted diagonal and correlation bounds. These are Lemma 5.1 (Weil plus the Fourier decay of the Fejér majorant), proved on paper in results_round3.md.

Plain `lake build` after the fixes gives "Build completed successfully (7360 jobs)" with the same two warnings (build_round3_fixes.log). All three AxiomCheck files print only [propext, Classical.choice, Quot.sound] (axioms_round3_fixes.log). `grep -rnE "sorry|admit|^axiom" PaleyFrame PaleyFrame.lean` finds nothing.
F0 (sharper W**) needs no Lean change: HW takes a generic W. Only the comment in Round3.lean was updated.
