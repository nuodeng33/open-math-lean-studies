# Reading the Lean proofs

The public library starts at [MatrixFormal.lean](MatrixFormal.lean). For a single result, open its theorem file directly.

| Question | Theorem entry |
| --- | --- |
| What does MF-25 mean, and why are only 30 and 32 possible? | Find `SixDenseAt`, `dSix_eq_thirty_or_thirty_two`, and `dSix_eq_thirty_two_iff` in [MultiplicationDichotomy](MatrixCertificates/MultiplicationDichotomy.lean). These use real Euclidean closure within each fixed degree. |
| Why do three families suffice at degree 32? | `dSix_eq_32_iff_three_charts` in [MultiplicationClassifyResult](MatrixCertificates/MultiplicationClassifyResult.lean). The [odd-fibre criterion](MatrixCertificates/MultiplicationOddFiber.lean) gives a sufficient condition for 32. |
| Which multiplication costs are exact? | The theorems for [degree 30](MatrixCertificates/Degree30Result.lean) and [degree 31](MatrixCertificates/Degree31Result.lean) quantify over every real polynomial of the specified degree. The exponential Taylor polynomial of degree 32 has its [own theorem and release](https://github.com/nuodeng33/open-math-lean-studies/releases/tag/taylor32-real-six-v1). |
| Which result concerns closure of *all* output degrees? | [Degree31AmbientClosure](MatrixCertificates/Degree31AmbientClosure.lean) contains the ambient Euclidean and real Zariski closure bounds. |
| Where is the collocation theorem? | `geometric_four_stage_ascending` in [Result](MatrixCertificates/Result.lean) states the verified interval and the nilpotence identity. |
| Where are the ReLU and remaining targets? | Use the [separate ReLU project](../ReluResearch/README.md) and the [research register](../FRONTIERS.md). |

For the centered B inverse, start with its [mathematical description](../MultiplicationBudget/degree32/guarded_B/README.md). The [long Lean implementation](MatrixCertificates/Degree32BLinear.lean) uses `peel` for coefficient elimination and `guarded_product20_iff` for the guarded representation theorem. The arithmetic modules under [MultiplicationThirtyRows](MatrixCertificates/MultiplicationThirtyRows) and the `Data0Row*` and `Data1Row*` files are checked dependencies. The theorem statements above can be read independently of those data files.

## Build

From a checkout with elan installed, run the following commands for the matrix and polynomial library. Replace the last line by `lake build MatrixCertificates.MultiplicationDichotomy` to check only the dichotomy and its dependencies.

~~~sh
cd MatrixFormal
lake exe cache get
lake build
~~~

For the ReLU library run `lake build` from `ReluResearch`. The [verification workflow](../.github/workflows/verify.yml) records the pinned dependencies, exact Python checks, and memory-conscious build order.
