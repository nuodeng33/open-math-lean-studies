# Chapter 3 · First eleven residue equations

These are job inputs. A successful parent certificate alone does not establish the two
`original_obstruction` theorems. Each new job needs the complete, original Linux
[SplitJobs](../SplitJobs/README.md) output tree for that case. The two cases can run
on different hosts. No other case's objects are used.

| Case | Source certificate | Old source modules | Field | Coordinates forced to zero |
| --- | --- | ---: | --- | --- |
| 177 | `NW177.Final` | 39 | `ZMod 10007` | `0, 1, 7, 9, 10` |
| 193 | `NW193.Final` | 322 | `ZMod 31` | `10, 9, 8, 7` |

The number of compiled modules is read from the accepted split receipt. Input checks
compare the packed generators in the local reduction with the actual `NW*.Prepare`
source and compare the certificate to its ReviewB row through the original driver.
Both end files are reproduced with their original imports and proof bodies.

The two namespaces each have an `orig`. The audit verifies the two lists are
definitionally equal, checks the conclusion on the system's first eleven equations,
and checks that its stored type mentions the case's list. It also inspects the proof
term for the reduction theorem and all five or four named ideal memberships. The
fully qualified endpoints are

* `MultiplicationBudget.BReflection.TransferWide.Reduction.Case177.original_obstruction`
* `MultiplicationBudget.BReflection.TransferWide.Reduction.Case193.original_obstruction`

## Inputs and offline checks

Use Python 3.11 or newer. Install this folder as `MonographV2/LinkedEnds` or pass
`--repo` pointing at the same repository tree used for SplitJobs. Keep `jobs.py` and
its `Lean` directory together. The repository supplies the pinned SplitJobs,
WideJobs and LargeJobs inputs and original base archive. Set `R` to the repository
root. Set `J` to the script in this directory. These commands do not start Lean.

~~~sh
J="$R/MonographV2/LinkedEnds/jobs.py"
python3 -B "$J" --repo "$R" --case 177
python3 -B "$J" --repo "$R" --case 193
python3 -B "$J" --repo "$R" --case 177 --check-parent
python3 -B "$R/MonographV2/LinkedEnds/test_jobs.py" --repo "$R"
~~~

The tests use the complete 177 entry from [SplitReceipts](../SplitReceipts/README.md).
If 193 has entered the archive, its receipt is checked too. The miniature filesystem
and transcript fixtures are only for testing. To save the generated checker for review,
add `--probe "$NEW_DIRECTORY"` to an input-only command.

## On the worker retaining the previous run

Use the identical pinned Lean 4.37.1 installation and package checkout. Set `OLD` to
the original SplitJobs output directory, `NEW` to a fresh sibling, and `BIN` and
`PACKAGES` to the absolute paths used by the original job. `PIN` is the SHA256 of
the original, unwrapped `Receipt.b64` text from that job. For 177 this is
`801afbc5332bf02f18efc4dcd24499bdaa465240479b328e85585cbbb76ee896`.
For 193 use the checksum of its own completed parent job. Cross-check it with
the receiver's accepted 193 entry. A receipt from a preliminary or partial run
cannot be used.

~~~sh
python3 -B "$R/MonographV2/SplitJobs/replay.py" --read "$OLD" --part 0
python3 -B -u "$J" --repo "$R" --case "$CASE" --prior "$OLD" --pin "$PIN" \
  --bin "$BIN" --packages "$PACKAGES" --output "$NEW"
~~~

An interrupted job can repeat the second command with `--resume`. Only checkpoints
matching the identity, direct imports, compiled files and transcript are reusable.
A failed process cannot emit a complete receipt. On a changed input use a fresh work directory.

The job reads the old receipt, validates it with the pinned SplitJobs verifier, and checks
the old run identity, cuts, every stored source and primary object, direct dependency hashes,
original inspection sources, strict transcripts, audit transcripts and independent kernel
transcripts. It compares all three `.olean` parts with each original successful checkpoint.
If present, `.ir` and `.ir.sig` are hashed as well. The old driver did not pin these IR
files. Their hashes can be compared across the new run only. The checks run before
and after the incremental work. The old tree is read-only throughout.

Only three modules are compiled per case, in sequence. They are `FirstResidueDirections`,
`FirstResidueNNN` and `FirstResidueNNNEnd`. The process uses `-j1 --trust=0
-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -R .
-DElab.async=false`. Each module has a separate `leanchecker -v` invocation. A seventh
Lean process imports all three modules, including private declarations, rejects new
axioms and compares `collectAxioms` with `#print axioms` for every declaration.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
The extra direct Mathlib imports are `Mathlib.Algebra.DualNumber` and `Mathlib.Tactic.Ring`.

## Return and verify

Record both checksums printed for the new receipt. Part 0 displays the compressed
packet and uncompressed content SHA256 values. Read parts 1 through the printed count.
Each part contains up to 12,000 base64 characters. Concatenate in numerical order, or
save as `000.part`, `001.part`, and so on in a dedicated folder. Line wrapping is allowed.
No host paths, credentials or compiled objects belong in the packet.

~~~sh
python3 -B "$J" --read "$NEW" --part 0
python3 -B "$J" --read "$NEW" --part 1
~~~

The receiver first authenticates the earlier job and its full entry in SplitReceipts.
If needed, pass `--receipts "$REGISTRY"` to select a separate copy of that archive.
Set `PACKET` to the received file or fragment directory, `SHA` to its packet SHA256,
and `CONTENT` to the uncompressed receipt SHA256.

~~~sh
python3 -B "$J" --repo "$R" --case "$CASE" --pin "$PIN" \
  --verify "$PACKET" --sha "$SHA" --receipt "$CONTENT" --save "$FRESH"
~~~

The saved materials contain the three strict logs, three original independent kernel
logs, complete declaration audit, generated audit source and receipt. The compact
packet includes the full parent receipt digest, source/object graph digest, prior log
digest, the two direct parent artifact sets and a before/after commitment to all
parent artifact sets. The previous public receipt only includes primary object digests.
To also transfer every companion digest, repeat the part commands with `--read-inventory`
in place of `--read` and pass `--inventory "$INVENTORY_PACKET"` to the receiver.
The receiver binds this table to the same commitment and all prior primary objects.
The binary files stay on their respective build hosts.
