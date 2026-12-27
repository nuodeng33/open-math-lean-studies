# Five balanced unit ideals

This runner rechecks the earlier certificates of ReviewB systems 002, 003, 020, 028 and 041. Each terminal proves membership of 1 in the 64-bit representation `rawIdeal 31 n 512 rows`. The 57 ordered input polynomials have 1,910 terms. The maximum length is 165, within the 512-step decoder.

The common interface `TiedBig.Words` imports only `BReflection.TransferFamily`. It defines the five narrow lists and `MultiplicationBudget.BReflection.TiedBig.Units`. A separate bridge proves equality of the decoded lists. For the three 80-bit input formats it also proves agreement of the polynomial interpretations by induction. Each `TiedBig.CaseNNN` consumes the actual corresponding old endpoint. `TiedBig.All` imports all five terminals and supplies the unconditional theorem `MultiplicationBudget.BReflection.TiedBig.allUnits`.

| System | Input package | Receipt | Terminal |
|---|---|---|---|
| 002 | FiniteJobs | FiniteReceipts | TiedBig.Case002 |
| 003 | LargeJobs | LargeReceipts | TiedBig.Case003 |
| 020 | WideJobs | WideReceipts | TiedBig.Case020 |
| 028 | WideJobs with SplitJobs | SplitReceipts | TiedBig.Case028 |
| 041 | WideJobs | WideReceipts | TiedBig.Case041 |

For 028 only the checked collection of 141 modules is admissible. The runner verifies the split receipt, reproduces its boundaries for all 43 partitioned files and checks that concatenating their bodies recovers the 58-file input byte for byte.

## Input checks

Place this directory at `MonographV2/TiedBigJobs` in the book repository. Use Python 3.10 or later from the repository root. Keep the ReviewB archive, Chapter03, Finite, job packages, receipt packets and pinned Lake dependency files present.

```sh
D=MonographV2/TiedBigJobs
python3 -B "$D/runner.py" --case all
python3 -B "$D/tests.py"
```

These commands check the earlier evidence and the new source inventory. The joint inventory has 384 modules and 340,235,434 source bytes. The tests check all 32 subsets, including the common bridge, and reject 32 invalid inputs. Source checks give no credit for a newly compiled terminal.

## Build

Use Linux with Lean 4.37.1 and its official leanchecker. Supply absolute paths to the binary directory, the directory containing the already built pinned packages, and the output location. Each fresh output directory must be new.

```sh
python3 -B "$D/runner.py" --case all --bin "$BIN" --packages "$PACKAGES" --output "$OUT"
```

The runner uses trust level zero, strict warnings, both implicit-parameter options disabled and synchronous elaboration. It audits every declaration and invokes the official checker on batches of exact module names. Every original theorem, every per-case unit theorem and the combined theorem must appear with their expected axiom logs. The only permitted dependencies are propext, Classical.choice and Quot.sound.

For recovery repeat the command with `--resume`. Keep the entire output directory. The checker revalidates successful checkpoint requests, source bytes, direct dependencies, object parts, logs and compiler and driver identities. Failed attempts stay under `Attempts`. A failed check is never counted. `--batch` and `--kernel-batch` control audit and independent replay sizes. They default to 8 and 4 respectively. Smaller sizes can be used after a failure. The 028 partition is fixed.

## Optional grouped builds

A common bridge can be built once. Preserve the complete output tree on transfer. Each group uses its own output directory with the same release, checked-in sources and pinned package revisions.

```sh
run_group() {
  python3 -B "$D/runner.py" --bin "$BIN" --packages "$PACKAGES" "$@"
}
run_group --case bridge --output "$BASE/common"
run_group --case 002,003 --output "$BASE/cf" --join "$BASE/common"
run_group --case 020,041 --output "$BASE/wide" --join "$BASE/common"
run_group --case 028 --output "$BASE/partitioned" --join "$BASE/common"
run_group --case all --output "$OUT" --join "$BASE/cf" --join "$BASE/wide" --join "$BASE/partitioned"
```

Any comma-separated subset is supported. The final command checks all supplied receipts and objects, then builds the joint theorem and any missing selected prerequisites. Conflicting shared artifacts stop the join by default. To rebuild incompatible cases and affected descendants, repeat with `--resume --rebuild-conflicts`. All affected modules require fresh checks.

## Acceptance

`$OUT/Build` contains restored sources and artifacts. `$OUT/Logs` contains the strict, audit and kernel transcripts. `$OUT/Receipt.b64` contains the compressed canonical record. Preserve its external SHA256. Recheck the full directory on the build host and verify transferred evidence in a separate checkout.

```sh
python3 -B "$D/runner.py" --case all --verify-output "$OUT" --sha "$SHA"
python3 -B "$D/runner.py" --case all --verify "$OUT/Receipt.b64" --sha "$SHA"
python3 -B "$D/tests.py" --case all --verify "$OUT/Receipt.b64" --sha "$SHA"
```

`--read "$OUT"` reports the digest and number of 12,000-character pieces. Add `--part 1` to read the first piece. The last may be shorter. A subset receipt checks that subset only. The joint theorem requires a successful `all` build. The receipt checker validates recorded evidence. Rebuilding is the independent way to verify native execution itself.

Consumers can place `$OUT/Build` first on LEAN_PATH together with the pinned packages and import `TiedBig.All`. Retain the entire build directory in one search-path entry so Lean resolves the `TiedBig` and `BReflection` module trees consistently.
