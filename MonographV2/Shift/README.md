# Chapter 3 · Quadratic displacement

The two normalized residue systems in Section 3.7 lead to explicit obstructions. The bounded case forces the residue extension degree to be divisible by six. The pole case is impossible already over the field of the independent labels and any extension in which they remain independent.

The Lean statements start at the eleven [residue rows](Lean/ShiftLabel/Rows.lean). They leave the earlier valuation estimates and the passage from the physical pencil to these rows as separate obligations. No conclusion about the global ordered degree follows from this packet alone.

## Inputs and theorem map

The first ten slots are A, B, F, G, X, t, u, c, L, R. Slots 10 through 19 are y, w, n, m, p, q, j, i, k, l in the notation of the displacement calculation. Slots 20 through 40 represent the low labels, with slot 24 reserved for the original d. Slot 37 initially holds Y₁₇. Each rational term uses a monomial index in radix 64 with slot zero at the least significant digit.

| Source | Verified statement |
|---|---|
| [SexticRows](Lean/Ch3Shift/SexticRows.lean) | The sum E₃ + 5b E₁ cancels xs. The three final pole equalities contradict one another. In any commutative ring with 29 = 0, every root of the primitive polynomial satisfies the three stated Frobenius identities. |
| [Rows](Lean/ShiftLabel/Rows.lean) and [Reduced](Lean/ShiftLabel/Reduced.lean) | The equations include K + s E₂. Sixteen sparse ideal identities remove Y₁₇ and six pivot coordinates. The operations preserve vanishing over arbitrary commutative rational algebras. |
| [Cross](Lean/ShiftLabel/Cross.lean) and [Necessary](Lean/ShiftLabel/Necessary.lean) | Clearing a two-by-two determinant and eliminating u gives a necessary polynomial in t of degree at most six. The implication needs no cancellation of a determinant. |
| [Special](Lean/ShiftLabel/Special.lean) | All 38 grouped coefficients specialize to checked rational values. The resulting polynomial is 1344t⁶ − 168t⁵ + 916t⁴ + 2680t³ + 1606t² + 744t + 832. |
| [SexticMod](Lean/Ch3Shift/SexticMod.lean) and [SexticQ](Lean/Ch3Shift/SexticQ.lean) | The degree is six modulo 29. The three Rabin checks establish irreducibility. The rational lift takes account of the integer content 2. |
| [Generic](Lean/ShiftLabel/Generic.lean) and [Adjoin](Lean/ShiftLabel/Adjoin.lean) | Degree-preserving specialization gives irreducibility over the rational function field, including the case of nonunit content. The proof transfers to the generated intermediate field. |
| [Obstruction](Lean/ShiftLabel/Obstruction.lean) | The generic polynomial is irreducible of degree six. For any algebraically independent family containing the marked labels, the bounded system forces six to divide the degree over their generated field. |
| [PoleHead](Lean/ShiftLabel/PoleHead.lean) and [Pole](Lean/ShiftLabel/Pole.lean) | Weighted initial terms of the eleven rows imply F = −3, G = 16F + 8 and 2G = 8F. The determinant is nonzero by a checked specialization. |

The [marked indices](Lean/ShiftLabel/Coeff.lean) retain d and exclude the eliminated Y₁₇. An embedding of this set into an arbitrary index type allows additional independent labels in the base field.

## Reproduction

The [independent reconstruction](derive_rows.py) starts with the monic degree-32 target. It divides by the degree-twelve and degree-eight polynomials, applies the first-order projection, keeps both displacements free and collects the powers of 1/s. It checks all weight bounds and compares 816 rational coefficients to the Lean input. This reconstruction is a separate exact computation. The Lean proofs of the stated row implications have no external oracle.

The [manifest](Evidence/manifest.json) covers 28 Lean modules, 674 declarations and 17 named endpoints. The saved strict compiler output, separate kernel replay and axiom printouts use Lean 4.37.1 and the [pinned Lake packages](../../StructureCompetition/Lean/lake-manifest.json).

Run the first two commands from the repository root with Python 3.10 or later. They use only the standard library. The last command also needs the exact Lean binary and the locked dependency checkouts with their compiled libraries. Add `--packages PATH` to point to a separate packages directory.

```sh
python -B MonographV2/Shift/replay.py
python -B MonographV2/Shift/test_replay.py
python -B MonographV2/Shift/replay.py --build
```

The full rebuild uses a temporary directory, one Lean process at a time, trust level zero and warnings as errors. It disables both implicit-variable options, verifies all printed axioms against the three standard axioms and runs `leanchecker -v` over the complete project closure.
