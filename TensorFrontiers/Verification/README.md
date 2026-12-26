# Reproducing TR-10

Run the following from the top level of the source bundle or the repository checkout. Python 3.11 or newer is sufficient. The Python scripts use the standard library. Use the Lean toolchain selected by `TensorFrontiers/Lean/lean-toolchain` and keep the sibling `StructureCompetition/Lean` directory in place.

```sh
python3 -B TensorFrontiers/Verification/check_record.py
cd TensorFrontiers/Lean
lake exe cache get
python3 -B verify.py --fresh
```

The first command checks the consistency of the saved records and the sources. The final command rebuilds the local proof closure with Lean 4.37.1. It needs Internet access only for initial dependency setup. If the exact Git dependencies and their compiled caches are already available, skip the cache command and pass their parent directory to `verify.py` with `--packages`. For example, use `python3 -B verify.py --fresh --packages /absolute/path/to/.lake/packages`. The verifier rejects a different revision or tracked changes to a pinned dependency.

To keep the newly built objects, add `--out /path/to/new-folder` with a fresh directory. For low memory use, set `LEAN_NUM_THREADS=1` for the shell as well. The verifier already sets it for the kernel checks. In a Windows PowerShell session with Python in PATH, replace `python3` with `python`.

## What is checked

1. [Source hashes](sources.sha256) cover each local proof module, the entry-point audit, both dependency manifests, the compiler configuration and the accompanying verification code. Hashes are computed on UTF-8 files with LF line endings. The revision for these inputs is at the top of the [build record](build.txt).
2. The local modules compile in dependency order with `--trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`. The build record contains each successful compilation, time, return code and recursive source digest. The pinned external packages supplied prebuilt objects.
3. [Audit.lean](../Lean/Audit.lean) visits every declaration belonging to either local library in the imported closure. It fails for an axiom outside `propext`, `Classical.choice`, `Quot.sound`. It also checks the actual dependency paths of selected statements by following constants in their bodies. See the [full inventory](axioms.txt).
4. [Module replay](replay.txt) checks that the exact set of modules replayed by `leanchecker -v TensorFrontiers StructureCompetition` matches the local dependency graph. The [empty-environment replay](fresh.txt) uses `leanchecker -v --fresh TensorFrontiers` and includes the imported dependencies. Both checks use Lean's own kernel.
5. [Finite checks](finite.txt) independently evaluate rational identities and compare generated Lean tables with the sources. To check the optional data export against every coefficient and find a maximal flattening minor, run [the sparse checks](../TR10/Sparse/README.md). The Lean proof is independent of these scripts.

## Scope

The imported closure has 206 local modules including 13 from StructureCompetition. The audit covers 9,917 declarations, 8,652 theorem constants, 16 named statements and 48 required dependency paths. The [statement](scope.md) and [proof and certificate](proof.md) reviews cover the base cubic. The [extension review](stability.md) covers the five new source files. All are independent AI reviews.

The saved logs are evidence of these runs. A reader can reproduce the proof without trusting the logs or the Python checks. The trust base includes the Lean kernel, the three permitted standard axioms and the correspondence between the formal statement and the mathematical question. The supplied source reviews were performed by AI agents. They do not establish human peer review.
