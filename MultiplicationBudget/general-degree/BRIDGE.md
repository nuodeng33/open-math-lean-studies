# One degree-12 recurrence for seven through twelve products

In the real model of [SEVEN-42](SEVEN-42.md), let $P_a$ denote the
polynomials of degree at most $a$. A regular monomial means a real
parameter point giving $X^r$, in a smooth family confined to $P_r$,
with coefficient differential onto $P_r$. Such a family computes
*every* real polynomial of degree exactly $r$. Indeed for leading
coefficient $v\ne0$, the polynomials $p(sX)/(vs^r)$ approach $X^r$
as $s\to+\infty$. Use the inverse function theorem on an invertible
minor and undo both scalings for sufficiently large finite $s$.

**Theorem.** For $0\le k\le5$ a single recurrence with $7+k$ products has
a regular monomial at degree $r=42+12k$. All intermediate products
stay in $P_r$. The $8+k$ registers preceding the final product, including
$1,X$, project to a basis modulo $X^{8+k}$ at the certified point.
In particular we have the following exact lower bounds.

| Products | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|
| Degree | 42 | 54 | 66 | 78 | 90 | 102 |
| Number of old residue vectors | 8 | 9 | 10 | 11 | 12 | 13 |

With further products the degree can always be increased by 6 per
product. An [additional constrained preimage at twelve products](BRIDGE-ALL.md)
continues the same degree-12 recurrence for **all** $m\ge7$, achieving
$12m-42$ with no preparation product. The following weaker alternative
uses only the unconstrained seeds on this page.
After one preparation product at the eleven- or twelve-product point,
it can instead be increased by 12 per product. In particular for all
$m\ge12$ we can achieve the larger of $102+6(m-12)$ and $102+12(m-13)$.
These are bounds for exact evaluation at the displayed degrees.
They do not assert exactness at all smaller degrees or optimality.

## 1. One recurrence

Take the 45 parameters and seven products of [SEVEN-42 §1](SEVEN-42.md).
Retain its notation $C,T,D,P,Q,F,G,Y$ and put
$$
 H=(1,X,X^2,C,T),\qquad V=(1,X,X^2,C,T,D,P,Q),\qquad Y_0=Y.
$$
For each $i=0,\ldots,k-1$, with fresh linear combinations, use
$$
 Y_{i+1}=(D+[H]_i)Y_i+
         (-1)^i\left([V]_i+[(Y_0,\ldots,Y_{i-1})]_i\right).           \tag{1}
$$
An empty list gives zero. The signs just specify parameter conventions.
Each $Y_i$ remains available as a linear readout of the registers already
computed. The multiplier is monic of degree 12. The correction always
has degree at most $42+12i-12$ for $i\ge1$, and at most 24 when $i=0$.
Thus each step costs one product and no terms above $42+12(i+1)$ occur.

No new circuit is chosen when the budget increases. The **parameters**
are allowed to change. In particular the certified $Y_0$ inside a larger
program need not be a monomial. At step i the quotient of the desired
output by $D+[H]_i$ determines $Y_i$ once the correction is specified.
The remainder must lie in the projection of the old readouts modulo
that same multiplier. This is useful for locating parameters. The proof
checks the full products directly.

## 2. Certification for every length in the table

Run [bridge_checks.py](bridge_checks.py) with [bridge_centers.json](bridge_centers.json)
alongside it, using Python 3 with assertions enabled. No external
packages are required. The data for k are a list of fixed indices
and a list of integer centers divided by $2^{120}$. After the first
45 parameters use, for each i in order, five entries for $[H]_i$ and
eight for $[V]_i$. Finally concatenate the lists of i coefficients
for the final summand of (1), in increasing i. Among
$45+13k+\binom{k}{2}$ parameters we vary $r+1$, fixing the rest.

On the closed sup-norm cube of radius $2^{-70}$ in these coordinates
let $f$ be the $r+1$ coefficients of $Y_k-X^r$ in increasing order.
Let $L$ be the matrix of coefficients in degrees $0,\ldots,7+k$
of the columns $V,Y_0,\ldots,Y_{k-1}$. The code verifies for fixed
dyadic matrices $B,C'$ and center $p_0$ that
$$
 q=\sup\|I-BDf\|_\infty<2^{-10},\quad
 e=\|Bf(p_0)\|_\infty<2^{-80},\quad
 \rho=\sup\|I-C'L\|_\infty<2^{-10}.
$$
The matrix norms are maximum absolute row sums. The suprema are over
the cube. The following stronger bounds were obtained, each entry an
exponent $b$ meaning a strict upper bound $2^b$.

| k | q | e | $\rho$ |
|---:|---:|---:|---:|
| 0 | −40 | −121 | −48 |
| 1 | −31 | −121 | −45 |
| 2 | −35 | −121 | −42 |
| 3 | −31 | −121 | −35 |
| 4 | −32 | −121 | −33 |
| 5 | −30 | −121 | −39 |

The graph builds the original seven products, including each difference
of squares as one product of a sum and a difference. It uses full
coefficient convolution in (1). The six excess coefficients left by
representing $Q-P$ through degree 24 vanish identically by cancellation
of $D^2$. Keeping those rows and testing that their enclosures contain
zero is a consistency check. The degree assertion follows algebraically.

Integer pairs $(a,b)$ represent $[a-b,a+b]/S$ for $S=2^{192}$.
Multiplication rounds the center of the product and enlarges the
radius by the rounding error and the three absolute bounds for the
nonconstant terms in the product of the two balls. Reverse differentiation
of each output coefficient on this scalar graph uses the product rule
with the same interval operations. For each preconditioner $M/S$
and enclosed matrix $(A\pm E)/S$, the bound on the defect uses row sums
of
$$
                 (|S^2 I-MA|+|M|E)/S^2
$$
with entrywise absolute values. The center residual is bounded similarly.
Floating point is used only to propose $M$, whose entries are then
integers. Every test is an integer inequality.

Since $q+2^{70}e<1$, the map $p\mapsto p-Bf(p)$ sends the cube into
itself and is a contraction. The first bound forces $B$ and $Df$ to
be invertible. Its fixed point therefore gives the required regular
monomial. The third bound gives the whole residue basis there.

[Reverse run log](bridge-replay.txt). A second program
[bridge_forward.py](bridge_forward.py) reads only the integer centers
and fixed indices. It uses forward derivatives with integer endpoints
on the $2^{-224}$ grid, expanded differences of squares, full
coefficient products and integer-only preconditioner proposals. It
checks all six structurally zero high coefficients and their first
variations, and repeats the inverse and residue tests on the same
boxes. The [forward run](bridge-forward-replay.txt) gives the following
strict exponents in the same convention.

| k | q | e | $\rho$ |
|---|---:|---:|---:|
| 0 | −49 | −121 | −60 |
| 1 | −41 | −121 | −53 |
| 2 | −44 | −121 | −50 |
| 3 | −40 | −121 | −45 |
| 4 | −40 | −121 | −40 |
| 5 | −36 | −121 | −44 |

This also checks the augmented Jacobian for a single step of 6 from
each seed, and the matrices of orders 103 and 115 for an increase of 12 from $k=4,5$
after preparing the multiplier. The infinite statement below uses an
identity valid at the true root.

## 3. Reusing the old registers for arbitrarily many products

The multiplier $D+[H]_i$ in (1) is not assumed to equal $X^{12}$
at a certified point. Instead we first prove a forced identity for
the earlier register T. In the notation of [RESIDUE-EXTENSION §2](RESIDUE-EXTENSION.md)
put $\eta=p_{20}-p_{12}$, $\zeta=p_{19}-p_{11}$,
$l=2p_{26}\eta$, and $a=p_0,b=p_1,c=p_2$ for the quartic and sextic
parameters. For a monomial preimage $l=1$. Near it, with $n=7+2k$,
$$
 Y_k/l=T^n+\beta C T^{n-1}\pmod{P_{r-4}},\qquad
 \beta=(6+2k)p_5+\zeta/\eta .                                      \tag{2}
$$
Here congruence means the difference has degree at most $r-4$.
At $k=0$ this is the four highest coefficients of the original seven
products. At every new step $D+[H]_i=T^2+2p_5 CT$ up to degree 8,
and the additive correction in (1) cannot affect the four highest
coefficients. This proves (2) by induction.

Using $C=X^4+aX^3$ and $T=X^6+bX^5+cX^3$, the next three coefficients
are $nb,\ \binom n2 b^2+\beta,\ \binom n3 b^3+nc+((n-1)b+a)\beta$.
Hence $b=\beta=c=0$ and $T=X^6$ exactly at the certified preimage.
For any differential right inverse J of $dY_k$ there,
$$
         dT\,Jv=\big(v_{r-1}X^5+(v_{r-3}-a v_{r-2})X^3\big)/n.       \tag{3}
$$

Append products of the form $Z\mapsto A Z+[W]$, starting from $Y_k$,
with new readout coefficients zero at the center. For $A=T$ use
the old list spanning residues modulo $X^6$. For $k=4,5$ one can instead
prepare $A=T^2$ with **one additional product**, then use twelve independent columns in the old
residue list. Indeed the basis modulo $X^{8+k}$ projects
onto every shorter quotient. For u steps using T and v steps using
$T^2$ the derivative from the old parameters along J equals
$$
 X^{6u+12v}\big(I+(u+2v)X^{r-6}dT\,J\big),
$$
of full rank by (3), since the parenthesized operator has determinant
$(1+(u+2v)/n)^2$. The new coefficients fill successive low blocks,
starting with the last step, as in [RESIDUE-EXTENSION §1](RESIDUE-EXTENSION.md).
This proves the infinite-budget assertion without any further
root calculations.
