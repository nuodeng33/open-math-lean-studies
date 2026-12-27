# The five coordinate ideals of system 185

This directory reconstructs the square-zero direction calculation from the
original [system archive](../../Monograph/ABC/ReviewB/bases.json.xz). The
26 polynomials contain 240 nonzero terms in eleven variables over the field
of order 10,007. The targets are membership of each of a, f, s, n and m in
the original ideal.

The numerical calculation produces coefficients. The source generator
checks the 25 components of the resulting identities and writes Lean files.
The proof runner uses Lean 4.37.1 with trust zero, checks declaration axioms
and sends every module through the stock checker. The
[workflow](../../.github/workflows/octic-185.yml) pins the arithmetic library
and supplies the Lean environment. An input check or numerical result alone
does not count as a completed replay.

From a full checkout, check the archived input using Python 3.11.

```sh
D=MonographV2/Octic185
python3 -B "$D/replay.py" --check
```

To repeat the entire calculation on Linux, use the commands in the workflow
with fresh absolute work and output paths. If the calculation was interrupted,
keep its five cofactor files and pass `--resume` for the matching output
directory. For independent transcript verification, provide the cofactor
directory, the completed receipt, and its SHA256 from the build log.

```sh
python3 -B "$D/replay.py" --cofactors "$COFACTORS" --verify "$RECEIPT" --sha "$SHA"
```
