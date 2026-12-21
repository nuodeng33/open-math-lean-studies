# Signs at a fixed final space and the need for other spaces

For every budget from **six through twelve** there is a nonempty
Euclidean open subset of real degree-$d_{\rm alg}(m)$ targets with
the following property. Each target lies in a real final space of
dimension $m+2$ produced by m complex products, yet **no order of
real products can produce that space**. These are full-dimensional
examples at the algebraic boundary, with no restriction on attempted
real rewiring within the space.

For six and seven products we also give an exact sign test on every
generic candidate space from the classified histories. In particular
every real space of the generic B history that occurs over the complex
numbers already descends over the reals. The real-output problem
there is existence of a real space, not selection of two real factors
after choosing that space.

## 1. A sign attached to the space

Use positive polynomials, with 1 always available separately.
Let U be a completed layer before the proposed product. Write
$U=S+\langle T\rangle$ with T monic of degree h and S the entire
lower-degree subspace. Suppose
$$
 U\cap X^2 K[X]\subseteq S^2,\qquad
 \ker\mu_U\subseteq\operatorname{Sym}^2 S .                         \tag{1}
$$
Here the superscript 2 on a space means the span of products.
Then any tensor representing a specified class modulo U has
**unique entries involving T**. Indeed if two representatives
differ by a vector in U under multiplication, this vector belongs
to $S^2$ by (1). Subtract a lift there and use the kernel condition.

For a monic class represented by a degree-$2h$ complex product,
write it as
$$
                     (T+u)^2-D^2\bmod U,\qquad u,D\in S_{\mathbb C}.
                                                                     \tag{2}
$$
The cross entries determine u, necessarily real for a real class
in a real space. If $k=\max\deg S$ satisfies $2k>h$, the coefficient
$$
             \eta=[X^{2k}]\big((T+u)^2-Y\big)=D_k^2                 \tag{3}
$$
is determined by the class of Y. Replacing the monic T by another
such member does not change the mean $T+u$. A negative value
precludes every real realization of this class from U. A positive
value suffices whenever the difference D is unique up to sign,
since its nonzero real leading coefficient then forces complex
conjugation to fix D after that sign is chosen.

For a product using T in just one factor the same observation is
stronger. Write the product as $(T+u)L$ with $L\in S$ after
normalization. The cross entries determine L. For a real class
they are real, and the remaining equation in u is linear over the
reals. A complex solution therefore gives a real one. No extraction
of a square root is needed.

These arguments apply also when several registers form the latest
completed layer. It suffices for the kernel to be unchanged since
the preceding *whole* layer and for the non-X registers to be spanned
by products from that preceding layer. This implies (1) upon removing
only the highest pivot.

## 2. An explicit uniqueness test for the remaining square

Suppose $S=B+\langle P\rangle$ with monic top P of degree k,
$\mu_S$ injective, $S\cap X^2K[X]\subseteq B^2$, and
$$
                  T=(P+a)L\bmod S,\qquad a,L\in B.
$$
Here L is monic and $h=k+\deg L<2k$. Assume D has degree k. If
$D'^2\equiv D^2\bmod U$ with $D'\in S_{\mathbb C}$, choose the
sign making $D-D'$ lower than k. Unless it is zero, the product
$(D+D')(D-D')$ has degree greater than k and belongs to U,
so must have degree h. Modulo S its normalization agrees with T.
The cross-entry argument applied to S now makes the normalized
lower factor equal to L. The normalized higher factor belongs to
$P+a+\{f\in B:fL\in S\}$. It follows that any ambiguity requires
$$
          D\in\langle P+a,L\rangle+\{f\in B:fL\in S\}.              \tag{4}
$$
Whenever this is a proper linear subspace a general D is unique
up to sign. The proof is over the complex numbers, so there is no
implicit assumption of a real solution to the square equation.

## 3. Six and seven products

In this section use a general point of each
[classified history](SYNTHESIS.md#3-results-and-exactly-where-classification-stops).
The [layer theorem](CANONICAL-LAYERS.md) recovers its spaces from
the final space and rules out all orders bypassing the layers.
Throughout these histories the positive multiplication kernel is zero.
Consequently (1) holds at every singleton stage and before each
parallel pair under consideration.

Translate to center the monic quartic. The span through degree four
including constants is $E=\langle1,X,X^2,X^4\rangle$.
It always descends. Every real octic with no degree-seven term is
attainable modulo E in one further gate. For coefficients $A,B,\chi$
in degrees $6,5,3$, take
$$
 \left(X^4+(A X^2+B X)/2\right)^2-(sX^2+tX)^2,\qquad
                       2st=AB/2-\chi .
$$
This is a product of two real quartics. The degree-12 step has just
one input using the octic, hence descends by §1. Every further step
in B has that same one-high-factor property. This proves the B claim.

For C the only remaining equal-degree step is $12+12$, with
$(k,h)=(8,12)$ in §2. For A it is the final $16+16$, with
$(k,h)=(12,16)$. In both cases L in §2 is a monic quartic.
Write H for an old monic octic and $E_+=E\cap X K[X]$.
For a general such L the residue $[X^{-1}]H/L$ is nonzero.
If $f\in E_+$ and $fL\in E+\langle H\rangle$, divide by L.
The residue of any member of E divided by L is zero, so the
coefficient on H must vanish and f is then constant, hence zero.
This guard is nontrivial, for instance by varying the cubic term
of H. In C, $B=E_+$ in (4), so the displayed exceptional subspace
has dimension at most two in a four-dimensional S. In A, B has
one extra octic direction. The kernel on $E_+$ remains zero by
degree, so the exceptional dimension is at most three in a
five-dimensional S. Thus in each case the generic test is the
single sign $\eta>0$ from (3). In C the last $24+8$ product itself
has just one high factor.

At seven products the two $12+12$ directions in the new plane
are the only complex projective product directions. Indeed (4)
of [the layer theorem](CANONICAL-LAYERS.md) applies with old
positive dimension 5, $q=11$ and $b=2$. A real space must first
have both directions real, as distinct points, and then each must
have $\eta>0$ by the C argument. Conversely these tests suffice:
the $24+20$ gate uses the top direction in just one factor and
satisfies (1). This is an intrinsic form of the
[quadratic pencil test](PENCIL-44.md), which gives explicit scalar
coordinates and also handles the incidence with Y.

### Generic targets versus generic raw weights

These conclusions at six and seven can be imposed simultaneously
on all candidate spaces of a general target. Here is the dimension
justification. The upper prices of the histories sum with readout
to exactly $r+1$ by [the recurrence](BELLMAN.md) (loss five and
six respectively). Each history is parametrized by the ordinary
and repeated free factors, with nonzero pivot guards. It is an
irreducible family over the complex numbers and the space image
has dimension at most $r+1-(m+2)$. The matching output minor
forces equality, and the incidence of spaces with their readouts
has generically finite fibers over the target.

A property of spaces or of their intrinsic product directions proved
on a dense open of this parametrization holds off a proper closed
subset of the space image closure, provided one good representation
suffices. Indeed the image of that open is constructible and dense,
hence contains a relative open. For the uniqueness and order tests
one good representation proves the assertion for the entire space.
Adding readout to the remaining lower-dimensional subset still
has dimension less than $r+1$. This includes zero or undefined square tests
and failed guards above. Discarded histories lie over a proper
algebraic subset by the classification. Thus at a general real target
one can test the finitely many actual complex candidate spaces, retain
those invariant under conjugation and apply precisely the indicated
tests. A conjugation-invariant subspace has a real basis, for instance
by row reduction. This argument does not require any ordering of the
complex solutions of the incidence problem.

## 4. An obstruction surviving every gate order at a fixed space

Use the indicated equal-head product in each chart of
[the layer table](CANONICAL-LAYERS.md#4-recovering-the-layers-at-the-algebraic-boundary).
For a parallel block mark just its first product.

| Chart | Marked product | $k$ in (3) | Number of parallel directions |
| --- | --- | ---: | ---: |
| 6 A | $16+16$ | 12 | 1 |
| 6 C | $12+12$ | 8 | 1 |
| 7 | $12+12$ | 8 | 2 |
| 8 | $28+28$ | 26 | 1 |
| 9 | $36+36$ | 35 | 1 |
| 10 | $44+44$ | 42 | 1 |
| 11 I | $36+36$ | 35 | 2 |
| 11 II | $36+36$ | 34 | 2 |
| 12 | $64+64$ | 60 | 1 |

All entries satisfy $2k>h$ and (1) by the kernel table. In the
three rows with two directions, the secant criterion applies, so a
real basis must use the marked direction. Replace the marked pair
of monic factors by
$$
                        T+u+iD,\qquad T+u-iD
$$
with u and D free real lower vectors. Take all other parameters
real. The product, all registers and the target are real. On the
open set where D has degree k the intrinsic sign is $-D_k^2<0$.
This prevents the marked direction from being supplied by any
real pair of factors in the required layer. Thus the layer theorem
excludes every real program with this final space.

It remains to show that the examples include an open set of
**targets**. After complexification the change from the two lists
of lower coefficients to u and D is invertible linear. The modified
chart is polynomial with real coefficients because the marked
product is $(T+u)^2+D^2$. Its full output rank over the complex
numbers therefore follows from the original rank witness. The
nonvanishings for the recovered layers, the secant uniqueness
opens and the degree of D intersect the full rank open over the
reals. Indeed a finite product of nonzero polynomials cannot vanish
on all real parameter space. Apply the real submersion theorem at
such a point, staying in the open. This proves the claimed open
obstruction. The original split charts themselves have open real
images by the same rank witnesses.

**Consequence for density.** For any of these budgets, equality of
the real and algebraic maxima requires a different real terminal
space over a dense subset of every open bad-space image above.
In fact the target set of programs is semialgebraic, so if dense
it contains the complement of a proper algebraic set on the exact
degree slice. A conjugation-fixed space alone does not certify a
real program, even when no layering was prescribed in advance.
Conversely no bad-space example here supplies a target-level gap
without control of all the other spaces.
