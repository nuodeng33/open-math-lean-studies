# Chapter 3 · Finite equations and their callers

[The index](Evidence/Index.json) connects 265 entries in the original 335-system [ReviewB archive](../../Monograph/ABC/ReviewB/bases.json.xz) to the corresponding statements in 14 historical Lean batches. It also identifies 61 uses of those statements in 24 files for the ninth and tenth coefficient calculations.

## What was compared

For each index the verifier parses the original polynomial rows and independently decodes the integers in the Lean input. Each 64-bit word has a 14-bit coefficient and ten five-bit exponent positions. The check preserves the variable order, characteristic, row order, number of variables and decoding limit. It rejects repeated monomials, out-of-range coefficients and truncated inputs.

| Comparison | Result |
| --- | ---: |
| Polynomial rows | 2,775 |
| Nonzero terms | 24,891 |
| Systems with a unit-ideal target | 263 |
| Systems with five direction targets | 2 |
| References in the ninth coefficient calculation | 43 |
| References in the tenth coefficient calculation | 18 |

Systems 179 and 187 have five individual direction targets in the order a, f, s, n, m. Each reference is traced from the [caller](Inputs/Consumers) through the [coordinate map](Inputs/Maps) to its [batch](Inputs/Batches). The verifier compares the entire list of encoded input words, the module and theorem names, the local equation hypotheses, and the two decoding limits used at the call site.

The source snapshots are plain text. [Source hashes](Evidence/Sources.json) record the historical source and receipt digests. The historical object hashes are included for comparison with a separate rebuild. [The original table](Evidence/HistoricalSystems.json) describes the baseline alone. Its list of 70 systems outside that baseline predates the subsequent verification work.

## Reproduction

From this directory in the book tree, run the following commands with Python 3.10 or later. Only the standard library is needed.

```text
python -B replay.py
python -B test_replay.py
```

When the files are kept separately, supply `--repo PATH` pointing to the book tree or `--archive PATH` pointing directly to the pinned `bases.json.xz`. The second command checks 23 altered inputs in memory.

## Scope

This package verifies the correspondence between equations, target statements and references. It performs no proof replay and adds no systems to the historical count. Independent proof checking and the characteristic-zero arguments are separate requirements. The comparisons here give no parity conclusion for the ordered degree.
