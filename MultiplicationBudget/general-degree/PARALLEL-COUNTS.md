# Counting real directions before merging parallel gates

We give an exact transfer rule for a block of parallel gates with a
**specified incoming and outgoing space**. It is especially useful
when a general complex block admits several bases of products. The
examples below use the first parallel layer of both degree-108
histories and of two degree-72 histories. One reduces to a single
polynomial of degree nine and signs of a quadratic. The other reduces
to a quintic and ordinary real root counting. Neither requires
enumeration of circuits or quantifier elimination on the block.

## 1. The transition

Let $V=\mathbb R+U$ be the available space, where U has zero
constant terms. Let L be the proposed b-dimensional increment
in $V^2/V$. Form the projective variety Z of product directions
over the complex numbers by taking the closure of $[fg]$,
$f,g\in U_{\mathbb C}$, excluding zero classes. One can also
restrict the heads of the two factors, using the corresponding
variety and testing all actual representatives against the restrictions.
Call a real direction split if it has a genuine product representative
over the reals. For a finite intersection one can test individual
directions. Membership in the closure alone is insufficient.

**Span rule.** Use the same admissible product set for all b slots.
With different prescribed heads one must instead find an independent
choice matching each slot to an admissible direction. Under the common
set hypothesis the parallel block adds exactly L if and only if the
split directions in $\mathbb P L$ span L. When every b distinct
intersection points are independent this is precisely the inequality
$$
                       \#\{\text{split directions}\}\ \ge b.       \tag{1}
$$
If there are k such points, the number of unordered choices of
directions is $\binom{k}{b}$. Choices yielding the same space may
be merged immediately for any continuation that permits all linear
combinations. Indeed an independent choice is a basis of L, and a
change of basis, with an arbitrary old correction, is free. The new
space itself must be retained for subsequent blocks. Merely merging
all spaces with equal k would be invalid by
[the translation test](SUFFIX-TRANSLATIONS.md).

There is a uniform reason for the independence in (1). Suppose Z
is irreducible, of dimension s, spanning $\mathbb P^{q-1}$, and
$b=q-s$. For a general complex L the intersection is finite, with
every b points independent. In particular if its cardinality is D,
there are $\binom D b$ possible unordered bases over the complex
numbers on the open where the points are genuine products.
The span map for b general products is dominant onto the
Grassmannian by [the block formula](HETEROGENEOUS-BLOCKS.md#3-repeated-heads-and-construction).
For any $1\le j\le b$ the incidence of j independent marked points
and a containing b-plane has dimension
$$
                     js+(b-j)(q-b)=b(q-b).
$$
Hence a general L contains only finitely many points of Z (use
$j=1$), and every tuple of j independent points it contains
avoids any specified proper algebraic exception among such tuples.
For $j<b$ the [secant lemma](CANONICAL-LAYERS.md#3-a-uniqueness-test-for-the-product-directions)
says that the span of a general j-tuple contains no further point
of Z. A minimal dependent subset of size at most b is therefore
impossible. The same dimension argument avoids the nongenuine
directions, which lie in a proper closed subset because the actual
image is constructible and dense. These are generic complex
statements. Over the reals (1) still requires both reality and
factorization. For $b<q-s$ the secant lemma itself gives the
stronger uniqueness of the set of directions on a general
product-generated plane.

## 2. The first repeated head in history I

Work after the pivots $2,4,8,9$. By translation and basis changes
the old positive space is
$$
      U=\langle X,X^2,Q,H,T\rangle,\quad Q=X^4,\quad T=XH,\qquad
      H\equiv X^8+2A X^6+2B X^5+2C X^3\pmod{\langle Q,X^2,X\rangle}.
$$
Here H is monic and constant-free. Indeed the degree-nine gate
has one X factor and one octic. Absorb the old lower corrections
in the octic itself. In a real space already obtained over the
complex numbers the octic can be chosen real by linear equations.
Its realization modulo $1,X,X^2,Q$ is given by the
[real octic formula](SPACE-DESCENT.md#3-six-and-seven-products).

The following ten classes form a basis of $V^2/V$:
$$
 T^2,\ TH,\ TQ,\ TX^2,\ H^2,\ HQ,\ HX^2,\ X^6,\ X^5,\ X^3 .
$$
Their degrees are distinct and outside the old pivots. The identities
$HX=T,\ TX=HX^2$ and the reduction of $Q^2$ modulo V prove
spanning. Normalize the first coordinate of a direction to 1 and
write the remaining coordinates, in order, as
$$
                     2a,2b,2c,h,2g,2i,2j,2k,2l .
$$
On a general pencil these nine quantities are affine functions of a
parameter t. The exceptional point at infinity has first coordinate
zero.

Define polynomials of t by
$$
 \begin{aligned}
 p&=a^2-h,\quad z=ab-g,\quad m=p b^2-z^2,\\
 u&=p(bc-j)-A m,\quad N=u+z(i-ac),\\
 v&=p(bN-kz)-B m z,\quad w=p(cN-lz)-C m z,\\
 \mathcal F&=z^2 w-u v.
 \end{aligned}                                                     \tag{2}
$$
For $pz\ne0$ the direction is a complex product exactly at
$\mathcal F=0$. It is a real product precisely when also t is
real and $p>0$.

Indeed write the mean and half-difference as
$$
      T+aH+bQ+cX^2+\delta X,\qquad
      D=\alpha H+\beta Q+\gamma X^2+\epsilon X .
$$
Both factors must be monic at degree nine after rescaling.
Comparison gives
$$
 \alpha^2=p,\quad\alpha\beta=z,\quad
 p(b^2-\beta^2)=m,\quad
 \beta\gamma=u/p,\quad
 \delta=i-ac+\alpha\gamma=N/z .
$$
The last two mixed terms are $\beta\epsilon=v/(pz)$ and
$\gamma\epsilon=w/(pz)$. Their consistency is (2), since
$\beta^2=z^2/p$. Conversely the complete half-difference is recovered
up to simultaneous sign from
$$
             \alpha D=pH+zQ+(u/z)X^2+(v/z^2)X .
$$
All lower conditions have now been used.

The total degree in the nine coordinates of $\mathcal F$ is at
most nine. Indeed m has degree at most three, N at most three by
cancellation, and both terms of apparent degree ten in (2) cancel
since the top homogeneous parts of $z,p,u$ are $ab,a^2,a^2bc$.
The degree-nine homogenization vanishes on the entire product
variety, by density of the chart used in its derivation. Require
that the polynomial on the pencil have degree nine, be square-free,
and be coprime to $pz$. The degree test excludes even an additional
product direction at infinity, and the identity excludes any
other exceptional product. Thus there are exactly nine directions
over the complex numbers and the real test for the two gates is
$$
         \#\{t\in\mathbb R:\mathcal F(t)=0,\ p(t)>0\}\ge2 .       \tag{3}
$$
There are 36 unordered complex choices. The actual signs in (3)
cannot be replaced by a count of real projective points.

**A shortcut given a first split.** For quadratic p and z with
$\deg a=1$, put $R=\operatorname{Res}_t(p,z)$ and let k count
the split directions under the guards of (3). Then
$$
                         (-1)^k=-\operatorname{sgn}R .
$$
Indeed $\mathcal F\equiv(C-AB)z^5\bmod p$ by (2), and p has
positive leading coefficient. With distinct real roots of p the
parity of the number of roots of $\mathcal F$ between them is
negative in sign convention exactly when z changes sign between
the two endpoints. This gives the sign of R. If p has nonreal
roots or a repeated real root, R is positive and there are no
roots of $\mathcal F$ with $p<0$. Subtract from an odd total.
Consequently when $R<0$ one genuine real direction already guarantees
a second. An independent sufficient test with real roots $t_-<t_+$
of p is that $(C-AB)z(t_-)$ have the sign of the leading coefficient
of $\mathcal F$ and $(C-AB)z(t_+)$ have the opposite sign. Then each
exterior interval contains a split direction.

## 3. History II and a quintic

Work instead after $2,4,6,12$, with
$$
 B=\langle X,X^2,Q,R\rangle,\quad Q=X^4,\quad
 R=X^6+aX^5+cX^3,\quad U=B+\langle H\rangle .
$$
Here H is monic of degree 12, known to be a product from B modulo
the old space over the complex numbers. The degree-six step is real
by multiplying $(Q+cX)(X^2+aX)$ and removing an $X^2$ term.
For clarity the degree-twelve step also descends generically. Write
its proposed mean as $M=R+uQ+vX^2+wX$ and the half-difference as
$D=\alpha Q+\beta X^2+\gamma X$. With $K=\alpha^2$,
the rows $10,8,7$ successively determine u, v, w, the latter two
affinely in K. Rows 11 and 9 are already consistent by complex
attainability. Reduce $M^2-H-KQ^2$ by the old space and denote
the half-coefficients at $5,3$ by $j(K),k(K)$.
Writing $b=\alpha\beta$, the conditions are
$$
         \alpha\gamma=j(K)+ab,\qquad
         a b^2+(j(K)-cK)b-K k(K)=0 .
$$
The discriminant tends to $j(0)^2>0$ at zero for general data.
Indeed $j(0)$ varies freely with the fifth coefficient of H within
the row constraints above. One can also see nonvanishing on actual
products by holding $u,v,w,\alpha,\beta$ fixed with $\alpha\ne0$
and varying $\gamma$, which changes row 5 but none of the higher
rows. Take any sufficiently small positive K and solve. This
proves the real prefix assertion without inferring real solvability
from the number of complex factorizations.

Now use the two gates with operands of degrees 12 and 6.
The quotient $W=(B^2+V)/V$ has dimension five. Its coordinates
can be taken to be the entries at $10,8,7,5,3$ after reduction
by V. Indeed $RQ,RX^2,RX,QX,X^3$ realize these independent
degrees. The only higher term $R^2$ reduces by H to a combination
of them modulo V. In particular a vector with given coordinates
must be reconstructed in this basis, including its forced row 9.
The four directions $HB$ are independent modulo W and V.
For the highest three shifted degrees this follows immediately.
For $HX$ the degree 13 also exceeds the degree of every member
of $B^2$ and V.

Therefore a general pencil of the indicated type has the form
$$
       H L(t)+w(t)\bmod V,\qquad
       L(t)=R+a(t)Q+b(t)X^2+c(t)X,\quad w(t)\in W ,
$$
where all free coordinates are affine. Define the $5$ by $4$
matrix $M(t)$ in the above W coordinates with columns
$L(t) X,L(t) X^2,L(t) Q,L(t) R$. The pencil polynomial is
$$
                   \mathcal G(t)=\det[\,M(t)\ \ w(t)\,].            \tag{4}
$$
Its degree is at most five. At any root where M has rank four,
$M(t)z=w(t)$ recovers the missing lower part of the other factor,
so the product is $(H+z)L(t)$ in basis notation. This solution
is real whenever t is real. Conversely no other representation is
possible. The projection of the plane onto $HB$ is injective
generically. Neither a product from B alone nor one using H in
both factors can give a direction in it, by this projection or
by degree 24 respectively. A single use of H forces the other
factor L by its four high entries.

Require the determinant to have degree five, be square-free and
coprime to a specified maximal minor of M. Its homogeneous form
excludes another direction at infinity since the same determinant
test is necessary even for lower L. There are exactly five product
directions, giving ten unordered complex bases. Thus the two-gate
real criterion is simply that (4) have at least **three** real roots:
the real count is odd and at least two distinct directions are needed.

## 4. Cross-checks and scope

The conditions on the polynomials in §§2–3 are nonvacuous by
[parallel_counts.py](parallel_counts.py), run with SymPy 1.14
and assertions enabled. The [exact replay](parallel-counts-replay.txt)
uses rational polynomial gcd, real root isolation and direct
substitution of the recovered factors in the quotient algebra
by the respective polynomial. Each substitution checks all
coefficients modulo the actual space. The examples use
$H=X^8+2X^6+4X^5+8X^3$ in I, and $a=c=1$ with
$H=(R+X^4-3X^2+2X)(R+3X^4+X^2-4X)$ in II.

| Prefix | Real directions | Split directions | Can add the plane over the reals |
| --- | ---: | ---: | --- |
| I | 1 | 0 | No |
| I | 1 | 1 | No |
| I | 3 | 2 | Yes |
| II | 1 | 1 | No |
| II | 3 | 3 | Yes |
| II | 5 | 5 | Yes |

All these alternatives persist on real open sets in the pencil
parameters, by simplicity and the strict guards. Nonvanishing is
generic also for the product-generated planes, since a guarded
complex pencil is generated by any two of the recovered directions.
The test is used with the same continuation after any such basis
change. Differences from the first direction supply the second
pivot at 17 or 16 respectively as long as the highest two pivot
rows are independent, an open condition satisfied in the examples.
For the endpoint charts [the layer theorem](CANONICAL-LAYERS.md)
precludes an alternative ordering bypassing a failed first plane.

These are precise tests on the proposed space after the parallel
pair. No assertion of an omitted open set of **targets** follows
from a pencil that fails (3) or (4). Other spaces over the same
target have to be considered independently.
