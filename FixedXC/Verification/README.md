# Proof and target checklist

The objects are real. The result has no assumption of rational coordinates, full dimension, simplicity, central symmetry or random sampling. A fixed saving in the exponent is proved separately for each fixed rank. The bound is not a guarantee about efficient execution or about fixed-precision arithmetic.

## Exact formulations

1. [Question in §13 of Kwan, Sauermann and Zhao](https://arxiv.org/pdf/2006.08836#page=30). The number of points in the input list may be exactly the number of vertices. The proof also accepts repetitions. The source asks separately for square-root order and for sublinearity.
2. [Shitov, Conjecture 6.3](https://www.mathnet.ru/php/getFT.phtml?jrnid=im&option_lang=eng&paperid=8698&what=fullteng#page=10). Here $n$ counts the relative facets of the input. [GeometricFacets](../Lean/FixedXC/GeometricFacets.lean) handles that count without assuming supplied inequalities.
3. [Questions](../Lean/FixedXC/Questions.lean) spells out the quantifier order. Given $d$ and $\varepsilon>0$, there is one threshold in $n$ for all inputs. The projected polytope equals the input. The extension has fewer than $\varepsilon n$ facets. This is also checked through a direct one-level proof independent of the recursive power estimate.
4. [Power](../Lean/FixedXC/Power.lean) supplies the stronger exponent. [Growth](../Lean/FixedXC/Growth.lean) and [Facets](../Lean/FixedXC/Facets.lean) establish attainment for the extremal quantities. The direct projection theorems do not require an interpretation of an empty infimum.

## Independent checks

The standard build and separate checker use Lean 4.37.1. The latter ignores the project build directory, compiles the transitive import closure in a clean location, traces mandated constants in proof bodies and replays the project. It then requests a fresh replay of the entire import closure. See [verify.py](../Lean/verify.py) and [Audit.lean](../Lean/Audit.lean).

- [Power and facets](power-audit.md) records a source-level reconstruction of those arguments. The pinned hashes for the two reviewed import closures are checked by [check_report.py](check_report.py).
- [Menus and geometry](menu-geometry-review.md) addresses the coefficient caps, linear span, convexification, quantifiers and interpretation of the special cases.
- [Grid and target checks](grid-review.md) distinguishes a lower bound on a particular class of charts from a lower bound on extension complexity.
- [Illustrative checks](examples.txt) can be reproduced with the two standard-library Python scripts here. The negative examples refute particular shortcuts. They are independent of the formal proof.

These are AI-assisted checks. The article's historical discussion, interpretation of the motivating literature and external references are outside the kernel check. The mathematical claims have named entry points and the recorded proof dependencies can be inspected in [verify.log](verify.log).
