# The real degree-32 question and the square16 chart

In the normalized A chart the last two products have degrees 16 and 32. After forgetting the order of the last two factors, let $K$ denote the square of the leading coefficient of their half-difference. On the regular real chart with that coefficient nonzero, positive $K$ permits a real ordering and negative $K$ gives conjugate factors. The tests below examine different projections of this chart. The complete inverse also imposes the remaining target coefficients, including the degree-three row.

| Certificate | Base and scope | What the replay checks |
| --- | --- | --- |
| [Rational fiber](rational_fiber) | One fixed rational system through the degree-six row | Integer polynomial identities represent 132 distinct complex points. Exactly six have positive real $K$, 18 have negative real $K$, and 108 are nonreal. |
| [Degree-five graph](r5_line) | A one-parameter horizontal family over the finite field with 65,521 elements, at fixed quartic head $a=2$ | The norm of $K$ on the reconstructed degree-1,228 graph is the square of a degree-27 polynomial. The factors of that polynomial have degrees 2, 12 and 13. |
| [Boundary branches](boundary_chart) | One specified chart as the other quartic head $b$ goes to infinity, over the generic characteristic-zero parameter field | Exactly 27 regular geometric branches in this chart. On each, $K$ has order two and the degree-five residual has a finite limit. Those limits are generically distinct. |

The finite field has no real sign. A square norm on that family does not determine the sign of the norm on the full real target space. The 27-branch argument deals with one way for parameters to escape to infinity. The global problem concerns the closure of the union of all three real charts. [Formal equivalence](../../../MatrixFormal/MatrixCertificates/MultiplicationClassifyResult.lean)
