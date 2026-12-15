# Round 4 Lean additions (2026-12-16)

PaleyFrame/Round4.lean is imported by the root PaleyFrame.lean. Checks are in AxiomCheckRound4.lean.

Everything below is proved with no sorry:
* orth, parseval_eN: discrete Fourier orthogonality and Parseval for e(m/N) = exp(2πi m/N).
* toeplitz_bilin_le (results_round4.md Lemma 1, discrete version).
  If n1 + n2 ≤ N + 1 and |Σ_{-n2<k<n1} t(k) e(kξ/N)| ≤ M for all ξ < N, then |u* T v| ≤ M‖u‖‖v‖ for the rectangular Toeplitz block T = (t(i-j)).
* Qf_blocks_le: the R-block combination, |fᵀA_S f| ≤ R·B‖f‖².
* ap_block_le: a block of A_S between two common-step progressions is a Toeplitz block in the positions, with χ(x-y) = χ(d)χ(c+ℓ-ℓ').
* theorem9_condLE: the assembly of Theorem 9, down to CondLE((Φ_p)_S, √((1+RM/√p)/(1-RM/√p))).

One explicit analytic hypothesis remains:
* HB: |Σ_{-L<k<L} χ(c+k) e(kξ/N)| ≤ M for all c and all ξ < N.
* It is supplied on paper by completion + Burgess 1988 / Heath-Brown–Pierce Thm 1.4 (results_round4.md Lemma 2), with M = C p^{1/2-η} log³p.
* Neither Gauss-sum completion nor Burgess's bound is formalized.

Build: plain `lake build` gives "Build completed successfully (7361 jobs)" (build_round4.log). The only warnings are the two that were already there.
Axioms (axioms_round4.log): all 22 theorems in AxiomCheck, AxiomCheckRound2, AxiomCheckRound3 and AxiomCheckRound4 use only [propext, Classical.choice, Quot.sound].
`grep -rnE "sorry|admit|^axiom" PaleyFrame PaleyFrame.lean` finds nothing.
