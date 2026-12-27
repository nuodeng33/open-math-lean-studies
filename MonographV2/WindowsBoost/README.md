# Windows source restoration for ten Chapter 3 systems

Place this directory at `MonographV2/WindowsBoost/`. Python 3.11 needs only its
standard library. All source inputs are public files under `MonographV2/`.
No network, Git command, compiler, object file, or local script from another
directory is required. This verifies sources only. Lean compilation,
independent kernel replay and declaration audits remain separate.

## Commands from the repository root

```text
python -B MonographV2/WindowsBoost/extract.py --case all --json
python -B MonographV2/WindowsBoost/extract.py --case CF236,NW041 --check
python -B MonographV2/WindowsBoost/extract.py --case 003 --output D:/build/src --json
python -B MonographV2/WindowsBoost/extract.py --case tied --mode tied --check
python -B MonographV2/WindowsBoost/extract.py --case 028,238,252 --mode split --check
python -B MonographV2/WindowsBoost/tests.py
```

Pass `--repo PATH` explicitly when the script is installed elsewhere.
Use `--compare SRC` for a byte comparison against an existing source root.
Names may have the `.Final` suffix. A bare three-digit case is unambiguous.
The default read-only command returns a pinned plan. Only `--check`,
`--compare` and `--output` verify every source. Output must be a fresh,
empty source directory. Interrupted attempts can leave files there. Use a
fresh directory after a failure and consume data only on exit code zero.

## Python API

```python
import sys
sys.path.insert(0, "MonographV2/WindowsBoost")
import extract
q = extract.restore(".", ["CF003.Final", "NW020.Final"], "new-src")
for m in q["order"]:
    source = q["sources"][m]
    print(m, source["path"], source["sha256"], source["deps"])
```

`plan(repo,cases="all",mode="exact")` supplies the same order, roots, packages,
case records, required inputs and source hashes without unpacking proof bodies.
`check(repo,cases="all",mode="exact",src=None)` verifies them and reports sizes.
`restore(repo,cases,out,mode="exact")` additionally writes and re-reads each file.
All paths in the manifest are relative. Each source has the hashes of the
actual compiled bytes and the underlying archive entry. The compiled hash
accounts for a final CRLF where pinned by the original plan.

| Mode | Selection | Result |
|---|---|---|
| exact | all | 476 distinct modules, 558311190 bytes, original unsplit local closures |
| tied | tied | 384 modules, 340235434 bytes, five original roots and TiedBig.All |
| split | 028,238,252 | 406 modules, 222700204 bytes, three historical split receipts |

The five TiedBig.Case modules use CF002.Final, CF003.Final, NW020.Final,
NW028.Final and NW041.Final. Tied mode links the requested cases in this set
and uses the original verified split of NW028 (141 modules instead of 58).
Split mode partitions NW028, NW238 and NW252 using pinned receipt cuts. Each
split body is checked against the original concatenation and individual
receipt hashes. Keep object caches and attestations for different modes separate,
even if the final module names and bytes agree.

## Optional sparse checkout

`sparse-exact.txt`, `sparse-split.txt` (all ten) and `sparse-tied.txt` (five)
list **cone-mode** directories including this utility. Ancestor files such
as the three Plan.json files are included by cone semantics. For a subset,
`--case 003 --sparse` prints directories without requiring an existing checkout.
The corresponding `files-*.txt` lists give the exact data files without the
utility. `--files` generates a subset after the plans have been checked out.
For the full optional tests, take the union of the three directory lists.
Lean, Mathlib and compiler infrastructure are external to source restoration.
