# Reconstructing reviewed inputs

The [rebuild program](recover.py) materializes the sources and object
files of two previously reviewed proofs. The two jobs can run in parallel.
The first job checks the 785 modules through the tied reduction against the
[original fingerprint](../TiedConclusion/join.py). The second checks the
1,222 modules of the actual plane argument against the
[plane fingerprint](../PlaneKernel/plane_replay.py).

Each job starts from the repository sources. An optional cache can save
compilation time when the imports, products and compiler settings match.
The short-lived outputs speed up subsequent Lean applications. Their
recursive hashes must match the reviewed fingerprints before use.
The original source proofs and checker records remain in the repository.

~~~sh
python3 -B MonographV2/ReviewedObjects/recover.py --part places
python3 -B MonographV2/ReviewedObjects/recover.py --part plane
~~~
