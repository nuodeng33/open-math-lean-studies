# Bounded Continuous Skolem and positive-curvature zero tests

Research note, 29 November 2026. Given a $d$-dimensional real algebraic
matrix $A$, real algebraic vectors $u,v$ and a bounded closed rational
interval $I\subseteq[0,\infty)$, does $f(t)=u^\top e^{tA}v$ vanish in
$I$? The general unconditional decision problem remains open in the sources
checked. This note gives a reduction and a certificate search. Its historical
novelty has not been independently established. [Chonev, Ouaknine and
Worrell, ICALP 2016, Theorem 7](https://doi.org/10.4230/LIPIcs.ICALP.2016.100)
· [2026 follow-up, including distinctions between coefficient fields](https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.65/LIPIcs.MFCS.2026.65.html).

## A finite algebraic reduction

Assume $d>0$. The first $d$ algebraic moments $u^\top A^jv$ determine
whether $f$ is identically zero. Cayley–Hamilton reduces every power of
$A$ to the first $d$ powers, and the exponential series then gives the
claim. At any time $t$, if all the first $d$ derivatives vanish, the same
argument applied to $e^{tA}v$ gives $f(s)=0$ for all $s$. These steps
are proved in Lean over real matrices. The identity check on algebraic
input needs only field arithmetic and exact zero comparison.

For a nonzero observation form the following $d-1$ queries:

$$
G_r(t)=\sum_{j=0}^{r-1} (f^{(j)}(t))^2,\qquad 1\le r<d .
$$

At a zero of multiplicity $r$, $G_r(t)=G_r'(t)=0$ and
$G_r''(t)=2(f^{(r)}(t))^2>0$. Conversely, every zero of any $G_r$
is a zero of $f$. Every $G_r$ is itself a globally nonnegative matrix
observation. All queries share the same $d^2$-dimensional generator
$B=A\otimes I+I\otimes A$ and initial vector $v\otimes v$. Writing
$u_j=(A^\top)^ju$, the output vector is
$\sum_{j<r}u_j\otimes u_j$. The exponential identity
$e^{tB}=e^{tA}\otimes e^{tA}$ proves exact preservation. The proof
allows nondiagonalizable matrices and zeros at either endpoint.

This is a finite disjunction of queries asking whether a nondegenerate
zero minimum exists. A query on the *whole original interval* may also
have degenerate zeros. The promise below is established locally.

## Reduction to a strict curvature promise

For each $r$ enumerate rational closed subintervals $J\subseteq I$ and
certify $G_r''>0$ throughout $J$ before requesting a zero test there.
Continuity supplies such a rational neighborhood of every nondegenerate
zero, intersected with the original interval to allow endpoints. On a
certified interval, the globally nonnegative observation can have at most
one zero, and any zero has positive second derivative.

Simultaneously search for a certificate that $|f|$ stays positive on the
original interval. If $f$ has no zero, compactness gives a positive gap,
and the following effective search eventually certifies this fact. If $f$
has a zero, the finite-jet argument produces some $r$ and window whose
promised zero test succeeds. Thus **a decision procedure for globally
nonnegative matrix observations with positive curvature throughout their
queried rational interval would decide the general bounded problem.**
The converse is immediate by restricting an unrestricted decision procedure.
This Turing reduction uses an unbounded window enumeration; the earlier
$d-1$ bound applies to the nonlocalized, mixed-zero disjunction.
No exact procedure for the promised zero test is supplied. Locating the
minimum numerically cannot settle whether its value is exactly zero.

The executable covers rational inputs with exact fractions. For
$\alpha=\|A\|_\infty$ and rational $t\ge0$, the scalar Taylor tail after
order $k$ is bounded by

$$
\|u\|_1\|v\|_\infty
\frac{(\alpha t)^{k+1}}{(k+1)!}\,
\frac{1}{1-\alpha t/(k+2)}
\quad\text{when }\alpha t<k+2.
$$

A derivative bound on $[0,T]$ is
$\|u^\top A\|_1\|v\|_\infty 3^{\lceil \alpha T\rceil}$.
Mesh width and tolerance decrease together. On a cell, a certified
midpoint lower bound exceeding the derivative bound times the half-width
certifies positive curvature for $G_r''$ (use its observation row
$U_r^\top B^2$). With small enough cells any strictly positive curvature
at the target becomes certifiable. The exclusion mesh for $f$ uses
left endpoints and the full cell width. All of these estimates extend to
exactly represented real algebraic inputs by refining rational outward
enclosures and taking rational upper bounds for the norms. An algebraic
number parser and arithmetic library are outside this implementation.

## Reproduction

From the MatrixFormal project run:

~~~sh
lake exe cache get Mathlib.Analysis.Normed.Algebra.MatrixExponential Mathlib.LinearAlgebra.Matrix.Kronecker Mathlib.Analysis.SpecialFunctions.Exponential Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly Mathlib.Algebra.Polynomial.RingDivision Mathlib.Topology.Instances.Rat
lake build MatrixFormal.Frontier.SkolemConvex
~~~

The Mathlib/Lean 4.24.0 project checks the matrix exponential identities,
the finite jet cut-off and zero-identity criterion, the finite disjunction,
the logical equivalence with rational positive-curvature windows, and the
midpoint-certificate lemma. The headline theorems are
SkolemMultiplicity.bounded_skolem_nondegenerate_queries and
SkolemConvex.rational_convex_queries. The analytic series-tail implementation
and its enumeration loop in Python are not separately kernel-verified.

From this directory run:

~~~sh
python skolem.py --demo
python skolem.py example.json
python skolem.py example.json --mesh 6
python skolem.py example.json --convex-windows 2
~~~

Results marked *requires-oracle* give transformed data or admissible
windows, not a verdict about a zero. The mesh can certify *yes* from a
sign change or an exact zero enclosure, *no* from finite interval
exclusion, and *unresolved* otherwise. The mixed-multiplicity example
represents $(t-1)^2(t-2)$. Its first energy still has a degenerate zero
at $1$; its second energy has a nondegenerate zero there. The demo checks
five exact times in each of the three queried outputs and independently
checks a positive-curvature fixture.

This research and its formalization used OpenAI Codex assistance. Neither
the reduction nor these notes have undergone independent peer review.
