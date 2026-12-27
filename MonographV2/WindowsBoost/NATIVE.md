# Checking the original boundary systems on Windows

Run `python -B MonographV2/WindowsBoost/tests.py` from a full checkout to
check the source reconstruction in all three modes. A targeted check such as
`python -B MonographV2/WindowsBoost/runner.py inspect upper` needs only the
exact source directories for the selected cases. Neither command runs Lean.

The dedicated workflow uses Windows, Lean 4.37.1 and the Lake manifest under
`StructureCompetition/Lean`. All four groups use the exact unsplit inputs.
They can run independently.

| Group | Final modules |
|---|---|
| corners | CF236, CF249, NW226, NW238 |
| upper | NW252, CF002 |
| cubic | CF003 |
| split | NW028, NW041, NW020 |

The name of the last group refers to the corresponding partition of the Linux
jobs. Its Windows inputs are the original modules, including NW028.

For each group, the workflow compiles the transitive closure with trust level
zero, records hashes of sources, parents, binaries, object files and transcripts,
then sends the compiled files to a short-lived artifact. It separately runs
`leanchecker -v` on each case module and checks the list of visited modules.
Its second artifact authenticates the build index and records those replays.
An uploaded compilation alone gives no evidence of independent replay.
The shared library, declaration audits and proofs that use these cases have to
be checked separately. The workflow never writes to Git or releases a paper.
