# Short193

The proof of system 193 over the field of 31 elements passed strict compilation and independent kernel replay. See the [accepted transcript](../Short193Receipts/README.md). The source-only check restores 98 modules, including 16 dependencies from Chapter03, and matches the 21 generators to ReviewB. The first eleven equations have 834 terms. The other ten are quadratic products of direction variables. The four original targets concern `b,w,g,r`. Two more endpoints concern the ideal of the first eleven equations and vanishing in arbitrary commutative algebras.

The proof replaces the tail of an arithmetic derivation with two rounds of linear combinations and shifts. Shifted terms outside the original table must cancel before passing each result back into the table. The checker uses exact integer coefficient identities in Lean. Numerical generation alone gives no receipt.

## Check inputs

Place this directory at `MonographV2/Short193` in the repository. It uses `Monograph/ABC/ReviewB/bases.json.xz`, the existing toolchain and Lake lock in `StructureCompetition/Lean`, and the common sources in `MonographV2/Chapter03/Lean`. All required module names and normalized hashes appear in `Plan.json`.

```sh
python3 -B MonographV2/Short193/replay.py --case 193
```

## Build and verify on Linux

The binary directory must contain Lean 4.37.1 and its official leanchecker. Each package must be at the pinned revision, with the imported libraries already built. Use absolute paths. Start with a new output directory.

```sh
runner=MonographV2/Short193/replay.py
python3 -B "$runner" --case 193 --bin "$BIN" --packages "$PACKAGES" --output "$OUT"
```

Use the same command with `--resume` to retain unchanged successful checkpoints for the same runner, package versions and inputs. A complete run requires strict compilation of every source file, an audit of every declaration with only propext, Classical.choice and Quot.sound allowed, and official `leanchecker -v` coverage of every module. The input and output hashes include all three Lean object parts.

## Transfer and check a receipt

The complete receipt is `$OUT/Receipt.b64`. Its SHA256 is computed over the single unwrapped base64 string. It contains the compressed JSON record, strict logs, all audit outputs, all kernel transcripts and all six targets. The optional commands print the piece count and one 12,000-character piece. The final piece may be shorter.

```sh
python3 -B "$runner" --read "$OUT"
python3 -B "$runner" --read "$OUT" --part 1
python3 -B "$runner" --case 193 --verify "$OUT/Receipt.b64" --sha "$SHA256"
```

Retain the accepted SHA256 with the receipt. The transcript check is separate from native replay. A source-only run, a partial directory or a failed process cannot serve as a verified result.
