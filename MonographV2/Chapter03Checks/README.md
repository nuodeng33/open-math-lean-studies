# Chapter 3 · Candidate compilation

These files are independent build inputs. They do not add claims to the
[accepted chapter](../Chapter03/README.md). A candidate can fail, and a
successful run here establishes strict compilation only. Integration also
requires a check of the original equations, a declaration audit, independent
kernel replay and a check of the consuming theorem.

The plans separate short computations, valuation arguments and peak
calculations. The source resolver takes each named file from this directory,
from a pinned original library or from the accepted chapter manifest. It
checks the file bytes and reconstructs the dependency graph. An invalid input
or cyclic graph stops the check.

From the repository root, inspect a plan using Python 3.11 or later.

```sh
D=MonographV2/Chapter03Checks
python3 -B "$D/check.py" --group places
python3 -B "$D/check.py" --group places --imports
```

The [workflow](../../.github/workflows/chapter3-checks.yml) shows the commands
for a Linux build with Lean 4.37.1. Choose `short`, `places` or `peaks`.
Use an empty, dedicated work directory for a clean run. To resume your own
build, retain that directory. A successful module is reusable only when its
source, transitive dependencies, toolchain, library revisions, flags, object
files and log still match. Never use an untrusted work directory.

A failure blocks the affected descendants. Other independent branches
continue. The diagnostic artifact includes the status of each module and the
output of failed checks. The build cache stays outside the repository.

The older `MatrixCertificates` modules use the implicit parameter convention
of their [pinned Lean project](../../Monograph/Legacy4371/lakefile.toml).
The resolver checks each of these source hashes against its original replay
audit before selecting that convention. All other modules, including every
candidate, disable both implicit parameter options. Trust is zero and warnings
are errors in both groups. A changed option invalidates the affected cache
entry and its descendants.
