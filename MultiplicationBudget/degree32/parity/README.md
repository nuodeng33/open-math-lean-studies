# B-family parity checkpoint

**The full B degree parity and the MF-25 value remain open.** This checkpoint concerns the centered effective B family, whose last two products have degrees 20 and 32. The 28 target valuations and eleven source coordinates used in the computation are specified in [checkpoint.json](checkpoint.json). Group IDs refer to this particular valuation and indexing.

| Contribution | Status at the checkpoint |
| --- | --- |
| 129 individual stable positions | Individual parities known. Their subtotal is 1 modulo 2. |
| Stable positions 4 and 5 | Their complete contributions have even sum. Neither individual value was assigned. |
| Stable position 1 | Its complete contribution is open. |
| Nonstable positions | Of 1,055 disjoint regions in the recorded screen, 666 have been excluded and at most 389 remain. The latter include 367 with compatible leading conditions, 21 solver timeouts and one enumeration limit. These are region counts. |

Thus the known terms contribute 1 modulo 2. For the complete degree one must add the contributions from stable position 1 and from nonstable positions. On the dense regular locus, an odd generic complex fibre degree would give a real point by conjugation. An even degree allows positive real fibre counts and does not establish a real hole. [Formal sufficient condition](../../../MatrixFormal/MatrixCertificates/MultiplicationOddFiber.lean) · [Research summary in Chinese](../../../RESULTS.zh-CN.md)

## Reproduce the accounting

From the repository root, run the following with Python 3. It checks the list of distinct valuations, disjoint accounting of individual and joint entries, the subtotal and the nonstable partition totals. The mathematical evidence for the individual entries is in the release.

~~~sh
python3 MultiplicationBudget/degree32/parity/check_checkpoint.py
~~~

## Release evidence

Download the archives from the [November 30 checkpoint release](https://github.com/nuodeng33/open-math-lean-studies/releases/tag/mf25-parity-checkpoint-20261130). Each archive contains its own replay instructions. The checks have different scopes.

| Archive | What it contains |
| --- | --- |
| `stable-records.zip` | The base classification, subsequent receipts and their connection to the 132 stable positions. |
| `group21.zip` | The degree-608 rational univariate representation, the four irreducible factors, exact source checks, and the proof and receipts for completeness. The stand-alone checks use Python and python-flint. Regenerating all boundary eliminations requires additional software and upstream inputs listed in the archive. |
| `pair-and-regions.zip` | The joint 4+5 argument and certificates, plus the four rounds of nonstable screening. Its standard-library verifier checks the eleven residue-equation identities and recomputes the final count from the archived regional records. The guide identifies the additional dependencies for rebuilding the original CAS calculations. |

These parity results have computer-algebra proofs. The linked Lean modules establish the same-degree dichotomy, the three-family reduction and the conditional odd-fibre criterion. To verify downloads, put the three archives and [SHA256SUMS](SHA256SUMS) in one directory and run `sha256sum -c SHA256SUMS`.
