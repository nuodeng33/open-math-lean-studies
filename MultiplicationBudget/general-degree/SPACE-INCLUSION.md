# Which eight-product spaces at degree 56 contain a lower boundary space?

Let $W_m$ be the span of $1,X$ and the $m$ products of an actual
program. Work in one variable with the same input coordinate. A
**contained realization** of degree $r$ with $j$ products means
a separate program with $W_j\subseteq W_8$ and an output of degree
$r$ in $W_j$. This permits different generators, ordering, readout
and every intermediate basis change. We impose no specific projection
from the higher target to the lower one.

**Theorem.** For a general real target of degree 56, consider any
realization in eight products. Require for the lower program one of
the generically dominant histories at its own boundary. The complete
list allowing containment is

| Lower budget and degree | Lower history | History at 56 |
| --- | --- | --- |
| 7 at 44 | unique | 39 |
| 6 at 32 | A | 18 |
| 6 at 32 | B | none |
| 6 at 32 | C | none |

Indices refer to [the full table](eight-flags-replay.txt).
In row 39 the lower space is unique. In row 18 there are
**exactly two** possible A spaces. They come from the two orders
of its parallel products. Conversely, each program in the two
positive cases extends by genuine
real gates of the indicated higher history. This does not specify
the extended target. The classification holds over the complexes
as well. A joint invertible affine change of the input is harmless.

A general higher target means one outside a proper algebraic
subset. The theorem is about containment in a **single**
realization. It does not exclude two different realizations of
the same higher target. It places no restriction on limits in
which a pivot drops or an inverse becomes unbounded. It rules out
a literal simultaneous nesting of the lower spaces as a general
explanation for real contact along the affine segment.

## 1. First filter by the degree sets

The degree set of a subspace is contained in that of the ambient
space. The [classification](EIGHT-FLAGS.md) and
[SYNTHESIS §3](SYNTHESIS.md#3-results-and-exactly-where-classification-stops)
give

| Lower history | Positive pivots after $1,2,4$ | Possible higher indices |
| --- | --- | --- |
| Seven | $8,12,20,24,44$ | 39 |
| A | $8,12,16,32$ | 17, 18 |
| B | $8,12,20,32$ | 41, 42 |
| C | $8,12,24,32$ | 17, 18, 36, 41, 42 |

In every candidate the entire space through degree 12 is forced,
since both spaces have all the same pivots through that degree.
Translate so the quartic is centered. Use
$$
 E=\langle1,X,X^2,Q\rangle,\quad Q=X^4,\quad
 V=\langle E,H,T\rangle,\quad T=HL,\quad L=Q+dX^2+eX
$$
with $H$ a centered monic octic. These are the actual four-product
spaces by [CUBIC-LINE](CUBIC-LINE.md). Set
$$
 w=\mathrm{res}(H/L)=H_3-H_6e-H_5d+2de.
$$
It is generically nonzero. All coefficients and divisions in the
proof can be read on ordinary open sets of the flag spaces.

Here is why it suffices to exclude a **generic flag** in each row.
The charts of EIGHT-FLAGS cover the indicated histories by rational
parameter spaces on nonempty open domains. The closure of each
image in flags with output is irreducible. Each is dominant and
generically finite over degree-56 targets by zero slack, hence
has dimension 57. An exceptional proper algebraic subset of this
incidence cannot dominate the target. The conditions below are on
the spaces, independent of the chosen generating parameters. A
generic failure, including failure for every member of a finite
list, therefore discards all such flags above a general target.
Equivalently one can apply the tests over the algebraic closure
of the function field at a generic flag and use constructibility.

## 2. The A and C tests at 17 and 18

Write $P_j$ for a monic representative at pivot $j$, with the
index denoting degree. In the two histories of this section the
space below 16 is exactly $V$.

For A the 16 must be a product of degrees 12 and 4 modulo $V$.
In particular $\mathrm{res}(P_{16}/T)=0$: the correction below
the 12 in its first factor has degree at most eight, and degree
12 in its product with the quartic has a missing next term.
Elements of $V$ divided by $T$ also give no residue. At 17 this
fails generically. Indeed take the two degree-24 products
$(T-H)(T+H)$ and $T(T+L)$. Their difference gives
$P_{16}=(TL+H^2)/2$ and the test equals $w/2$.

For C a degree-24 representative in the lower space must come
from a pair of degree-12 factors. The output of degree 32 uses
that product and a degree-eight input. If $[R]_2$ denotes the
second drop of a monic centered polynomial, necessarily
$$
           [P_{32}]_2=2[T]_2+H_6=3H_6+2d.                        \tag{1}
$$
All lower terms in the final degree-32 readout have degree at most
24. In both 17 and 18, $[P_{32}]_2=2[P_{16}]_2$. In 17 replace
$L$ by $L+tX^2$ in the second product of the preceding example.
This varies $[P_{16}]_2$ without changing $V$. In 18 vary the
quadratic coefficient in the quartic factor of the degree-16 gate.
Thus (1) is a proper constraint in both histories.

At 18 the first six gates themselves have history A. Exchanging
gates six and seven gives a second choice. Section 5 proves these
are all the possibilities.

## 3. Excluding C at 36

Here $P_{24}$ is made by $12+12$ and two copies of $24+24$ give
48 and 32. The only possible space through the fifth gate of C
is $V_5=V+\langle P_{24}\rangle$. Its ending would require
$$
         P_{32}=(P_{24}+v)(H+e_0)\pmod {V_5},
         \qquad v\in V,\quad e_0\in\langle Q,X^2,X\rangle .
$$
The constant term of $e_0$ may be absorbed in the readout.
The rows 28, 26, 25 determine $e_0$ uniquely in that order. What
remains must be in $V_5+(H+e_0)V$, of dimension at most twelve since the
factor $H+e_0$ is in $V$.

Take $S=X^2$, $H=X^8+X^3$, $L=Q$, $P_{24}=T^2$ and use
$$
             (P_{24}-L)(P_{24}+L),\qquad
             P_{24}(P_{24}+H+S).
$$
The difference is $P_{32}=P_{24}(H+S)+L^2$. Thus $e_0=S$
and the residual is $L^2$. The five extra directions of
$(H+S)V$ over $V_5$ have degrees $6,9,10,16,20$ after reducing
$(H+S)L$ by $T$. The dimension is exactly twelve. But $L^2-H=-X^3$
is missing. The augmented rank is thirteen, so the membership
condition fails generically. The choice $e_0=S$ is important:
a test only at $e_0=0$ would have smaller rank.

## 4. The parallel pair at 41 and 42

Use the common space $V$ and the two products in
[CUBIC-LINE (2)](CUBIC-LINE.md#1-the-real-programs). Let
$A_0$ denote their normalized mean and $G=MR-NK$ their normalized
difference of degree 20. Then $W_6=V+\langle A_0,G\rangle$.
The next gate is $24+8$ in 41 and $20+12$ in 42. In both
cases the last gate is $32+24$.

For B the only direction at 20 is $G$ modulo $V$, and it would
have to be a product of degrees 12 and 8 modulo $V$. This product
has only $4+3=7$ monic parameters after removing constants.
But $G$ varies in dimension nine modulo $V$ for fixed general $V$.
Indeed set $S=X^2$ and take $M=T,R=H,N=Q,K=S$. The first
variations give the independent classes
$$
          H^2, HS, HX,\ TQ, TS, TX,\ QS, QX, X^3.
$$
Independence follows from the basis in [PENCIL-44 §3](PENCIL-44.md#3-a-real-quadratic-test-on-the-pencil)
using $w\ne0$. The space of monic classes of degree 20 in $V^2/V$
has dimension nine by §1 of that reference. This excludes B.

For C there are just two candidate directions for a fifth product
$P_{24}$ modulo $V$. They are the actual two positions of the
pencil by PENCIL-44. Its generic guards concern the parallel pair
itself and hence apply here. Equivalently take a general pair
from the seven-product chart and vary the later operations freely.
For either choice we must have
$$
                     \mathrm{res}(P_{32}/P_{24})=0.                 \tag{2}
$$
Indeed the C product is $(P_{24}+v)(H+e_0)$ modulo the space
through $P_{24}$ with $\deg v\le12$. Changing the representative
$P_{24}$ by $V$ or $P_{32}$ by the whole $W_6$ does not affect
the test. For the latter assertion the only direction of degree
24 is $P_{24}$ modulo degrees at most 20.

In 41 we can vary $P_{32}$ by $G(H+e_0)$ with fixed lower
correction $e_0\in E$. In 42 we can vary it by $GH$ using a
degree-20 factor $G$ modulo $V$. The additional terms of degree
at most 20 in 42 do not affect (2). The slope in (2) is
$$
                        \mathrm{res}(GH/P_{24})=w .
$$
In fact $Ge_0$ has degree at most 24 and no degree-23 row,
and the logarithmic drops $2,3,5$ of $G,P_{24}$ are those
of $TH,T^2$ respectively. Thus the quotient of degree four has
the same residue as $H/L$. The two possibilities of $P_{24}$
are fixed before this free variation. This excludes both on
a general flag.

## 5. The exact two choices at 18

Write $F=P_{16}=(T+U)(Q+\alpha S+\beta X)$, with $S=X^2$
and $U\in\langle H,Q,S,X\rangle$. Put $V_5=V+\langle F\rangle$
and $V_+=\langle T,H,Q,S,X\rangle$. The two parallel products are
$$
            B_i=(F+M_i)^2-D_i^2,\quad M_i,D_i\in V_+,\quad i=0,1 .
$$
Their difference has degree 24. Hence
$\Delta=M_1-M_0\in\langle H,Q,S,X\rangle$ and
$2\Delta_8+(D_0)_{12}^2-(D_1)_{12}^2\ne0$.
Conversely these are the only restrictions, with the first mean
free. The stronger condition $\Delta_8\ne0$ holds generically,
but is unnecessary. Every A realization has the same $V_5$ since its pivots
through 16 fill all those slots. Its new pivot must be a product
in the pencil $B_\lambda=(1-\lambda)B_0+\lambda B_1$ modulo $V_5$.

Here are two generic linear facts. The ten classes
$$
   T^2,TH,TS,TX,\quad H^2,HS,HX,QS,QX,X^3                         \tag{3}
$$
are a basis of $V^2/V_5$, and the five products $F V_+$ are
independent modulo $V^2$. The first follows directly by using
the relation $F=0$ to remove $TQ$ from the basis of PENCIL-44.
Both ranks are checked below.

Expansion now forces the mean of any product at $\lambda$ to
be $(1-\lambda)M_0+\lambda M_1$, by the second linear fact.
Its squared half-difference must be
$$
       W(\lambda)=(1-\lambda)D_0^2+\lambda D_1^2
                           -\lambda(1-\lambda)\Delta^2
                    \pmod{V_5}.                                   \tag{4}
$$
Let $p,q,r,s$ be the first four coordinates of (4) in (3).
They are affine in $\lambda$ since $\Delta$ has no $T$ component.
For $D=aT+bH+cQ+d'S+e'X$ with $D^2=W(\lambda)$ the first
two give $p=a^2,q=2ab$. They have no common zero generically,
so $a\ne0$. The relation eliminating $TQ$ gives
$$
       2aD=2pT+qH+tQ+(r+\alpha t)S+(s+\beta t)X,\qquad t=2ac .
$$
Square the right side and subtract $4pW(\lambda)$. The last six
entries of this vector on (3) give a matrix on $1,t,t^2$ with
column degrees at most $3,1,0$ in $\lambda$. All its order-three
minors have degree at most four and vanish at the two positions
0 and 1.

[The integer test](pencil_56a.py) uses the parameter generator in
[inverse_jet.py](inverse_jet.py) with seed one. It takes the first
eight entries for the prefix, four for $U$, two for the quartic,
two lists of five for $D_0,D_1$, and four for $\Delta$. It checks
basis ranks 17 and 22 modulo 1009. The determinant of the pairs
$(p,q)$ at 0 and 1 is 913. With the six rows indexed from zero,
the minors on $(0,1,3)$ and $(2,4,5)$ have ascending coefficients
$$
       (0,763,63,875,317),\qquad(0,254,490,685,589).
$$
Their monic gcd is $\lambda(\lambda-1)$. Full degrees and the
nonzero resultant after division by the two known factors give
the same gcd generically in characteristic zero.
[Replay](pencil-56a-replay.txt). This proves the two-position
assertion even over the complexes. The two distinct spaces are
real at real realizations, because both products are genuine.
The same test gives rank two at each of 0 and 1. Hence $t$ is
unique there by the kernel line and $a$ is unique up to sign.
This gives the input pair at each position up to exchange and
the original normalization freedoms.

## 6. Attainment of the inclusions

At 39, the only possible 44 space is the part through degree 44
and the first seven gates already realize it. From any realization
of that seven-gate history, multiplying a degree-44 vector by a
degree-12 vector gives an extension of history 39.

At 18, take the final raw product of any A program in the form
$(F+U_1)(F+U_2)$ after normalizing and removing constants.
A second product $(F+U_1+H)(F+U_2)$ has difference of degree 24.
The last product of a degree-32 and a degree-24 vector gives
history 18. This retains the entire six-product space. Both
inclusions therefore work over the reals on the programs
themselves, with no assumption about density.

The families at 18 and 39 have regular points simultaneously
with their corresponding lower programs. For each, the lower
parameter projection is dominant by the free extensions just
given. Pull back the nonzero lower Jacobian minor, and intersect
with the open set on which the upper Jacobian has full rank.
Equivalently use the product of these minors on the rational
chart with an independent lower readout. At 18 exchange the
two parallel products to impose regularity for the second
choice as well. This gives local joint transitions. It does
not make a particular lower program extend to a prescribed
higher target.

For a general target, any realization of history 39 yields the
indicated seven-product space and none of the indicated six-product
spaces. The reverse holds for 18. All 30 other histories yield
neither. Thus a proof using a single nested flag throughout
the three budgets must change its mechanism, for example by
allowing genuinely different spaces or an actual loss of pivots
in a limit. This result leaves both inequalities of local
convexity open.
