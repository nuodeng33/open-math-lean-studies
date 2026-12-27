# Chapter 2 · Fixed coefficient norms

The [joint closure theorem](../Chapter04/Lean/MeanPair/Main.lean) uses the maximum of the Euclidean norms of the two coefficient arrays. Section 2.4 permits any fixed coefficient norm. The extension [mean_pair_fixed_norms](MeanPairNorms.lean) puts each array into an arbitrary real normed space using linear coordinates. The product distance is the maximum of the two errors. The coordinates identify finite-dimensional spaces, so these linear equivalences are continuous in both directions.

The theorem preserves the exact zero criterion and the two-sided comparison on an entire compact set, with constants that can depend on both chosen norms and on that compact set. It retains the original set of simultaneous five-product readouts and its two degree caps. The scalar formula in Section 2.6 still uses the specified Euclidean norm.

The [record](Index.json) stores the three successful Lean 4.37.1 Windows commands and their raw logs as base64. It binds the strict proof and the [declaration audit](MeanPairNormsAudit.lean) to the same compiled object. The [checker](MeanPairNormsReplay.lean) verifies which object Lean resolved, then runs the official import-based replay for that module. The project import matches the [Chapter 4 source and object hashes](../Chapter04/Evidence/manifest.json).

From the repository root, run the following offline checks with Python 3.11 or later.

~~~sh
python3 -B MonographV2/PairNorms/replay.py --repo .
python3 -B MonographV2/PairNorms/test_replay.py --repo .
~~~

For a fresh Lean run use a clean directory holding the three Lean files. Put that directory on the project search path before the built Chapter 4 dependencies and the pinned packages. Run the commands in Index.json in order, with the proof before the replay and audit.
