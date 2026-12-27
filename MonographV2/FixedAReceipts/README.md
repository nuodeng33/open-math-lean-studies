# Chapter 2 · A fixed general triple

The [fixed-triple theorem](../FixedA/FixedA.lean#L53) treats $(K,a,b)$ as the first three labels. First select a triple in a [principal open set restricted to positive K](../FixedA/FixedAPrinciple.lean#L42), dense relative to that half-space. For **every triple in this set**, the remaining 31 labels have a nonempty open dense principal set on which all the [conclusions](../FixedA/FixedA.lean#L20) hold together. The theorem makes no assertion about exceptional triples.

The four high equations have 22 distinct complex solutions, with 22 corresponding affine stationary points. All real stationary points are nondegenerate. For positive discriminant the real index sum is −4 and there are at least four saddles. For negative discriminant the sum on each of the two components is −1 and each contains at least one saddle. These results cover the four high equations. The remaining three rows of the full chart are outside this conclusion.

The quantifiers follow the [original source](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/README.md#L5). The [general argument](../FixedA/FixedAPrinciple.lean#L73) specializes one nonzero polynomial without requiring independence of every prescribed triple.

## Evidence

The [Linux job](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/52158557786/job/161285837141) compiled all 200 modules in this dependency graph at trust zero with Lean 4.37.1. The [record](Receipt.b64) covers 3,082 declarations including 2,430 theorems, eight declaration audits and eight verbose kernel batches. The [index](Index.json) identifies the exact revision and artifact.

The new graph shares 198 modules with the [230-module Chapter 2 graph](../EditionReplayReceipts/Chapter02/Accepted.json). For those 198 modules the two runs agree on source bytes by digest, 510 compiler product digests including every main object, recursive dependency records, commands, output text, exit codes and declaration audits. Timings can differ. The union contains 232 distinct modules, including the two additions `FixedAPrinciple` and `FixedA`.

## Offline verification

From the repository root, use Python 3.11 or newer.

~~~sh
python3 -B MonographV2/FixedAReceipts/replay.py
python3 -B MonographV2/FixedAReceipts/test_replay.py
~~~

The verifier reconstructs both graphs and compares their original records. The tests exercise 33 corruptions of the inputs, runs and shared evidence. Instructions for a new build are in the [source package](../FixedA/README.md).
