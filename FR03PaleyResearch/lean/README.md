# PaleyFrame: Lean 4 formalization for FR-03

Toolchain: `leanprover/lean4:v4.24.0`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` (same pins as open-math-lean-studies/MatrixFormal).
Build: `lake exe cache get && lake build` ends with "Build completed successfully (7361 jobs)". The root also imports Equivalence, Round3 and Round4 (build_round4.log; see ROUND4.md). The root now also imports Equivalence and Round3 (build_round3_fixes.log; the round-1 log, at 7358 jobs, is in build.log).
Two unused-variable warnings remain (`hp`, Calibration.lean:215; `hθ0`, RealForm.lean:199).
`grep -rn "sorry\|admit\|^axiom" PaleyFrame` finds nothing. AxiomCheck.lean prints `#print axioms` for every main theorem: all depend only on
`[propext, Classical.choice, Quot.sound]` (axioms.log).

## Definitions (faithful to frames-and-matrix-designs/FR-03/README.md)
* `QR p` = nonzero squares of ZMod p; rows `Option (QR p)` (none = row 0); columns `Option (ZMod p)` (none = ∞).
* `Φ p`: Φ 0 j = p^{-1/2}, Φ r j = √(2/p)·ψ(−rj) with ψ = `ZMod.stdAddChar` = exp(2πi·/p), Φ 0 ∞ = 1, Φ r ∞ = 0.
* `CondLE M C` := ∃ a>0, ∀ v, a‖v‖² ≤ ‖Mv‖² ≤ C²a‖v‖². For C ≥ 1 this is equivalent to κ₂(M) ≤ C (take a = σ_min²; σ_min = 0 is excluded).
  The equivalence is standard but not formalized; the statement is phrased with CondLE.
* `FR03` (Problem.lean): ∃ ε c C, 0<ε<1/2, c>0, ∃ p₀, ∀ prime p ≥ p₀, p ≡ 1 (mod 4), ∀ S ⊆ columns, 1 ≤ |S| ≤ ⌊c p^{1/2+ε}⌋ → CondLE (Φ_p)_S C.

## Proven (no sorry)
| Lean name | Statement | results.md |
|---|---|---|
| `colInner_some_some` | ⟨φ_x,φ_y⟩ = if x=y then 1 else g·χ(x−y)/p, g = Gauss sum | Thm 1 |
| `colInner_none_none/none_some/some_none` | ∞-column inner products (1, p^{-1/2}) | Thm 1 |
| `g_sq`, `g_eq_pm` | g² = p, g = ±√p (for p ≡ 1 mod 4) | Thm 1 |
| `condLE_of_gram_dev` | ‖G_S − I‖ ≤ δ < 1 (as a quadratic-form bound) ⇒ CondLE with √((1+δ)/(1−δ)) | easy linear-algebra step of Thm 2.2 (finite S) |
| `flat_bound`, `FR03_imp_flat` | FR03 ⇒ |∑_{x,y∈S} χ(x−y)| ≤ (1−1/C²)√p|S| throughout the range | Thm 3(a′) |
| `FR03_imp_clique` | FR03 ⇒ every Paley clique S in the range has |S|−1 ≤ (1−1/C²)√p | Thm 3(b), clique case only (all differences squares); not independent sets |
| `cross_sq_le` | Schur test: correlation bound W ⇒ ‖A_{T,P}‖² ≤ |P|+(|T|−1)W | Lemma 4.2 |
| `abs_cross_pieces` | block assembly over r pieces | Lemma 4.3 |
| `condLE_of_real_form` | |fᵀA_S f| ≤ Θ‖f‖² (real f), Θ<√p ⇒ CondLE with √((1+Θ/√p)/(1−Θ/√p)) | Thm 2 |
| `progression_plus_condLE` | Theorem 4 with its analytic inputs as hypotheses (below) | Thm 4 |

## Hypotheses rather than formal proofs
`progression_plus_condLE` takes two analytic inputs as explicit hypotheses. They are hypotheses in the statement, not axioms:
* `H0`: |fᵀA_{S0}f| ≤ θ₀‖f‖² on the progression part. This is the repository's progression theorem (Heath-Brown–Pierce Thm 1.4), which is not in Mathlib.
* `HW`: |∑_{z∈P_j} χ(x−z)χ(x'−z)| ≤ W for x ≠ x' in T. This is Lemma 4.1 (Weil's bound for mixed sums plus completion, giving W = 1+2√p(1+log p)). The Weil
  bound for curves is not in Mathlib.
Also not formalized: the asymptotic instantiation of Theorem 4 (choice of c, o(1) terms), the ∞ column in Theorem 4, Thm 2 part 1 as a standalone statement, Thm 2 part 2 with the ∞ column, Thm 2 parts 3–4 (round 2 adds the finite-column equivalence, below),
Thm 3(c) (Jacobi-sum identity), the Fourier/uncertainty remark, and CondLE ⇔ κ₂ ≤ C.
No numerical claim is presented as a theorem. The exact certificates for the specific supports are in ../scripts/certify.py (rational arithmetic).

## Round 2 additions
The root imports `PaleyFrame.Equivalence`, `PaleyFrame.Round3`, and `PaleyFrame.Round4`. Axiom check: `lake env lean AxiomCheckRound2.lean` (axioms_round2.log: only the standard three). The earlier separate build of Equivalence is in build_round2.log. Round 4 is summarized in ROUND4.md.

| Lean name | Statement |
|---|---|
| `real_form_of_condLE` | κ₂ ≤ C on (Φ_p)_S and on (Φ_p)_{nS} ⇒ |fᵀA_S f| ≤ (1−1/C²)√p‖f‖² for every real f (generalises `flat_bound`) |
| `one_le_C_sq` | CondLE on a nonempty S forces C² ≥ 1 |
| `FR03_imp_FR03fin` | FR03 ⇒ FR03 restricted to finite column sets |
| `FR03_imp_realForm`, `FR03fin_imp_realForm` | ⇒ RealFormBound with θ = 1 − 1/max(C²,1) < 1 |
| `realForm_imp_FR03fin`, `FR03fin_iff_realForm` | RealFormBound ⇔ FR03fin, with C = √((1+θ)/(1−θ)) |

RealFormBound: ∃ ε∈(0,1/2), c>0, θ∈[0,1), p₀, ∀ prime p ≥ p₀ with p ≡ 1 (mod 4), ∀ S ⊆ F_p with |S| ≤ ⌊c p^{1/2+ε}⌋, ∀ real f: |Σ_{x,y∈S} f(x)f(y)χ(x−y)| ≤ θ√p Σ_{x∈S} f(x)².
This is the finite-column part of Theorem 2, now machine-checked. Still missing in Lean: FR03fin ⇒ FR03 (adding the ∞ column costs ≤ √(K/p) → 0 on paper; results.md Thm 2.2).
