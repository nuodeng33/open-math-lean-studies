# The joint real gap on the cubic and quartic plane

The budgets here are 6, 7 and 8 at their algebraic boundary degrees
$n=32,44,56$. Use the [minimum-cost sets](TYPICAL-COST.md). Center
and make the target monic. Fix its entries $u_i$ at $5\le i\le n-2$.
Use coordinates $(A,B)$ at $X^4,X^3$. The entries at $1,X,X^2$
are immaterial since the first productive gate always supplies the
quadratic. Let $K(u)$ be the section of the **full same-degree
Euclidean closure** at this high block, and $G(u)=\mathbb R^2
\setminus K(u)$. The closure is taken **before** the section, allowing
nearby high blocks and unbounded program coefficients. Equivalently
one can take the closure on the centered monic slice before sectioning.
Normalization and undoing it are continuous free changes of variables.

**Results.**

* For every $u$, every component of $G(u)$ is an open convex set.
  At degree 56 every such component is bounded, in a box depending
  only on $u$. Every sufficiently distant point of the plane has
  two regular programs with opposite quartic slopes.
* At 32 and 44, for general $u$, a nonempty $G(u)$ contains a
  half-strip unbounded in $A$. The large-$|A|$ conclusion at 56
  is specific to having a variable-slope family.
* One can test an entire low plane by the components of a compact
  real set of oriented lines. At 56 these have dimension at most
  one at general high data. In particular three lines with the
  orientation specified in §3 can suffice to cover **all** of
  the plane, using continuous families between the lines. For
  32 and 44, the corresponding test reduces at general high data
  to connection of two horizontal ends.

These concern joint real images, with no requirement to agree on
a prefix, an inverse branch, or even a history. They do not rule
out a bounded convex gap or prove a budget implication.

## 1. Why the entire closed image consists of lines

Discard redundant products from any actual program. After the
first effective gate the space is $\Pi_2$. The second effective
gate supplies either $X^3$ or $X^4+tX^3$ for a real $t$, by
leading normalization and reduction modulo $\Pi_2$. At least
these two gates are needed. Changing the final readout therefore
gives a **whole line** through the output, vertical in the first
case or of the form $B=tA+b$ in the second case. This uses no
assumptions about later degrees or cancellations.

Write $l=(p,q,r)$ for a unit vector representing the line
$pA+qB+r=0$. Use **both** orientations. Take the closure of all
such pairs $(u,l)$ from actual programs in the product of the
high-block space with $S^2$. Include both poles $\pm e_3$ over
every $u$ for the line at projective infinity. Call the fiber
$\mathcal L(u)$. It is compact, semialgebraic and antipodally
symmetric. Semialgebraicity follows by the same real parameter
projection as in TYPICAL-COST, with the two extra coordinates
for the second gate's direction and the line normalization.

We have the exact representation
$$
 K(u)=\{(A,B):l\cdot(A,B,1)=0\text{ for some }l\in\mathcal L(u)\}.   \tag{1}
$$
Indeed, given a converging output sequence, take a subsequence of
its unit line vectors. The limit line contains the limit point so
cannot be at infinity. Conversely any point on a finite limiting
line is approached by points on the approximating lines, for
example by perpendicular projection. Those points are all
attainable with their respective original programs and changed
readouts. Thus (1) includes vertical limits and targets with no
bounded inverse. It cannot be inferred by using only the closures
of the lines constructed at one fixed $u$.

Two points in the same gap component have the same strict side
for every oriented line in (1). The whole segment keeps these
strict sides. This proves convexity. The number of components is
finite by semialgebraicity. At 56 the [two-quartic theorem](QUARTIC-56.md)
bounds the whole gap by
$$
                |A|\le (64S)^{52},\qquad |B|\le(64S)^{53}.           \tag{2}
$$
For $S=0$ the gap is empty by the additional monomial evaluation.

## 2. Dimension and the distinction at six and seven gates

The actual second spaces at a general output form a finite set.
This follows from [zero slack](SATURATED-HISTORIES.md) for
[the three six-product and one seven-product histories](SYNTHESIS.md)
and [the 32 eight-product histories](EIGHT-FLAGS.md). The assertion
for centered monic data follows by applying an invertible input
translation and a nonzero output scaling. If an open set of
centered data admitted infinitely many second spaces, the full
space would contain such an open set too. The same argument
applies when restoring the three low readouts.

Consequently the actual line incidence has dimension at most
$\dim(u)+1$. Otherwise it contains an open set in high data,
slope and intercept, since the vertical locus has smaller
dimension. Varying the slope slightly while keeping a point on
the line would give infinitely many second spaces at every
target in a nonempty open set. Closure does not raise semialgebraic
dimension. Thus at general $u$, $\dim\mathcal L(u)\le1$.

At 32 and 44 each dominant history has horizontal readout lines
in the centered slice. Indeed if the quartic is $X^4+tX^3$, the
octic and twelve have next coefficients $2t,3t$. In A the
sixteen has next coefficient $4t$, in B the twenty has $5t$,
and in C the twenty-four has $6t$. Hence the next coefficient
of the target is $8t$. At seven it is $11t$ by the difference
of the two twenty-fours, as in [the pencil test](PENCIL-44.md).
Centering therefore forces $t=0$.

At general $u$, the remaining histories contribute only finitely
many lines, including any finite lines from their limits. Indeed
their output closures have empty interior and are semialgebraic.
Their sections in this plane have dimension at most one for general
$u$. A one-dimensional semialgebraic set in the plane contains
only finitely many distinct whole lines, since it is contained
in the zero set of a nonzero polynomial, divisible by the linear
equation of each such line.

If $G(u)$ is nonempty at such $u$, take a point in it and a small
bounded open interval around its $B$ value disjoint from all
horizontal lines of (1). This is possible by closedness and
the open ball around the point. All finitely many nonhorizontal
lines miss that interval for every sufficiently large $|A|$,
including the vertical ones. This proves the half-strip assertion.
In particular an affine comparison that sends the entire lower
quartic direction injectively into a fixed upper low plane at
56 cannot carry such a strip into the upper gap.

At 56, line directions already vary in history 55. For every
fixed $u$ and every sufficiently large $|t|$ there are two lines
with that **same** slope and opposite intercepts by
[the real scaling construction](QUARTIC-56.md#3-whole-lines-for-fixed-high-coefficients).
The planes at general $u$ thus really use a one-dimensional
incidence. Fixed-slope arguments at the lower budgets do not
exhaust these possibilities.

## 3. A finite obstruction using connected sets of true lines

Let $\mathcal C_+$ be the connected component of $\mathcal L(u)$
containing $e_3=(0,0,1)$. It contains the oriented ends of all
four arcs in QUARTIC-56 whose intercept coordinate has been
oriented positive, since their limits are $e_3$. It contains
the analogous limits along the [horizontal cubic tails](CUBIC-LINE.md)
at every budget. A missing affine point $(A,B)$ must give
**strictly positive** evaluation against every member of
$\mathcal C_+$, by continuity.

In particular, if
$$
                          0\in\operatorname{conv}\mathcal C_+ ,    \tag{3}
$$
the entire low plane is covered in closure. Three members suffice
to witness (3). For completeness, in $\mathbb R^3$ an affine
dependence reduces any finite convex representation to at most
four vectors by changing coefficients until one vanishes. If
four are needed they form a tetrahedron containing zero strictly
inside. Move one vertex along a path in the component to a second
vertex. Such paths exist by semialgebraic connectedness. Up to
first loss of strict inclusion, zero stays in the moving convex
hull by compactness. At that first loss either the tetrahedron
has dimension at most two or zero lies on a proper face. Three
vectors suffice in both cases. The criterion needs the connecting
families. A union of three isolated lines cannot cover the plane.

Here is the complete component rule even when (3) fails. An
antipodally invariant component immediately gives coverage.
Otherwise choose one component from each antipodal pair, choosing
$\mathcal C_+$ in the pair containing the poles. For each such
choice let $D$ be the union of the chosen components. Then
$$
                 G(u)\ne\varnothing
       \quad\Longleftrightarrow\quad
           0\notin\operatorname{conv}D\text{ for some choice}.      \tag{4}
$$
Each successful choice gives exactly one gap component. In fact
$D$ is compact and its convex hull is compact by the four-point
argument. If zero is outside, the nearest point of the hull to
zero has strictly positive dot product with every element of $D$.
Its third coordinate is positive since $e_3\in D$. Scale to
$(A,B,1)$, which avoids every line by (1) and antipodal symmetry.
Conversely the positive evaluations at a gap point determine
the choice and separate the hull strictly from zero. All points
with that choice are joined by segments, proving the count.
If an orientation fails, a conflict among at most four of its
members suffices. This does not give a small list of components
in advance.

At 32 and 44 for general $u$, the finitely many nonhorizontal
directions are isolated in the compact line set. Its horizontal
part is the two oriented copies of the allowed intercepts
together with the poles. A missing interval of intercepts
disconnects the poles there because on the great circle of horizontal
lines it deletes an open arc and its antipode. Conversely if
no intercept is missing, the whole great circle is present.
Thus coverage is exactly connection of the poles in this case.
At 56 the sufficient condition (3) does not require a path between
the poles.

A nonempty full open gap projects onto an open set of high blocks,
so the general-block tests suffice for density. Nothing in (1)–(4)
requires that an extra typical cost actually occurs. In particular
none of the three nonemptiness implications in
[the local convexity question](TYPICAL-COST.md#3-the-exact-logical-content-of-local-convexity)
follows just from (2).
