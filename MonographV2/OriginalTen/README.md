# Original Chapter 10 calculations

The [five roots](Plan.json) join 646 modules of the original [Lean project](../../StructureCompetition/Lean/StructureCompetition). This build checks each original file in place. The scope covers generic selection, shared readouts with a norm, the moment comparison, sharp estimates for translated matrices and promotion of isolated gaps. The plan lists 25 named results in the five terminal files.

Run `python -B original.py` to check all source hashes and import paths. The [workflow](../../.github/workflows/original-ten.yml) builds the stated scope with Lean 4.37.1 and kernel trust level zero. Further calculations are in [ClosingSections](../ClosingSections/README.md).
