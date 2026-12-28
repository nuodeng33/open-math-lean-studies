# Joint proof of the second pole mass

The [second mass calculation](../SecondAssembly/Lean/SecondActualEven.lean) gives evenness on the original second pencil. It uses the certified directions and retains the hypotheses of the ordered degree formula. The [single-environment build](../SecondAssembly/assemble.py) includes the tied calculation and the original planes.

The [receipt](Accepted.json) accounts for 4,988 modules. Of these, 3,421 have exact object matches in the earlier tied and plane proofs. The stock checker replayed the 1,567 additional modules in 62 batches. Strict compilation built 29 modules, including consumers of changed imports. Nine modules provide 22 named axiom reports.

Use `python -B replay.py` and `python -B test_replay.py` to check the [archived evidence](Index.json) and the rejection tests. This proof handles the second mass. The deduction for the ordered degree also needs the first mass.
