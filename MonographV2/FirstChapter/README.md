# Chapter 1 · Secants and polynomial covers

The [two endpoint proofs](FirstChapterResults.lean) address the closed-cube inverse in Section 1.2 and the real-coefficient case of the finite-cover lemma in Section 1.7.

* `MultiplicationBudget.Secants.uniform_secant_inverse` takes an arbitrary map between finite real coordinate spaces. Each pair of points in the closed source cube may have its own secant matrix. The maximum row sum bound on the defect is strictly below one. The displacement budget and both cube boundaries allow equality. The proof uses no differentiability assumption. The [row norm](FirstChapterResults.lean#L16) is Mathlib's infinity operator norm.
* `MultiplicationBudget.Dimension.finite_real_cover_eliminates` produces one nonzero real polynomial vanishing on the Euclidean closure of the entire set covered by finitely many polynomial images. The dimensions may vary with the chart. It extracts the common-polynomial argument from [the original dimension proof](../../Monograph/Legacy4371/MatrixCertificates/MultiplicationChartDimension.lean#L39). The [rational theorem](../EditionOne/Chapter01/src/FiniteRationalElimination.lean) remains available separately.

The [index](Index.json) binds the strict build, [declaration audit](FirstChapterInspect.lean) and verbose kernel replay for the new module to their source and log digests. The single project import is the Chapter 1 dimension module. Its source digest matches the first-edition inventory and its existing Windows object also occurs in the Chapter 3 dependency inventory.

For offline verification from the repository root, run the following with Python 3.11 or newer.

~~~sh
python3 -B MonographV2/FirstChapter/replay.py
python3 -B MonographV2/FirstChapter/test_replay.py
~~~

The command arrays for a fresh run are in the three JSON records. Use Lean 4.37.1 with the locked Mathlib packages, the earlier dimension module on the search path, and the directory containing these two Lean files as a source and object root.
