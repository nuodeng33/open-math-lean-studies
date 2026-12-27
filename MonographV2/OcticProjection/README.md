# Integer tables for the two octic projections

[The plan](Plan.json) records the exact source bytes for each of the 82 modules. The integer identities use a common denominator in each input table. Their intended use is to check the upper and lower terms separately on the two faces of the octic calculation.

[Two jobs](../../.github/workflows/octic-projection.yml) check the lower and upper coefficient ranges independently. The split isolates the larger products. Each job runs a single Lean compiler at a time. A previous result is reused only for the same source, compiler settings and dependency hashes.

Run `python3 -B MonographV2/OcticProjection/projections.py` to check the full input graph. A strict build of these coefficient identities is an intermediate result. It still requires kernel replay and application to the pole argument.
