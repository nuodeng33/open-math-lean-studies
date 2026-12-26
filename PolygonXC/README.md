# Planar linear extension complexity

This is a proof of the planar case of the conjecture following Theorem 1.3 in Kwan, Sauermann and Zhao, [*Extension complexity of low-dimensional polytopes*](https://doi.org/10.1090/tran/8614). The [Lean statement](Lean/PolygonXC/Solution.lean) counts inequalities in a nonempty bounded polyhedron whose exact linear image is the prescribed convex hull.

The first proof gives at most \(8,388,928\sqrt n+6\) inequalities for any nonempty list of \(n\) planar points. It uses a common scaling of nonnegative slack rows, then represents all valid affine inequalities by a fixed collection of columns. The projection argument constructs a bounded extension even when the original list has repeated points or no prescribed ordering.

From `PolygonXC/Lean`, with the pinned packages ready, run `lake build PolygonXC` and `python3 -B verify.py --fresh`. An existing set of dependencies can be selected with `--packages /path/to/.lake/packages`. The checker builds from source with Lean 4.37.1 and `--trust=0`, audits dependencies and replays imports starting with an empty kernel.

The polygon predicates, formulation definitions and question come from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/685248b9d6c7d694d8f07fa39723ebd7d4c32768) under the [Apache License 2.0](LICENSE-FormalConjectures). The local files import Mathlib directly, omit database annotations and supply the proof.

Minrui Xu. OpenAI models assisted with the mathematical development, Lean implementation and source review. No external peer review is claimed.
