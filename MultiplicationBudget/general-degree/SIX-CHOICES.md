# A six-scalar real transition at seven products

**Theorem.** For a general monic centered target of degree 44, the
entire real seven-product problem has a test with just six real
choices. They are five coefficients of the normalized incoming
space and one scalar of the monic degree-20 factor. Given these,
a fixed sparse **linear system** recovers both final factors and
the last readout on the generic incidence. There is no choice
among roots at this step. The only residual gate test is the
two-position real pencil test of [PENCIL-44](PENCIL-44.md).

More precisely, at any genuine general solution this recovery is
unique even if the two parallel-product requirements on a rival
pair are dropped. The construction needs no eliminant for a
primitive coordinate and no derivatives of inverse functions.
It is a rational recovery theorem on a general incidence, followed
by real sign tests. It does **not** prove that successful choices
exist at every general real target.

## 1. Data and the decision rule

Use $P_i$ for polynomials of degree at most $i$, $[\,]_+$ for
polynomial part at infinity and $\mathrm{res}$ for the coefficient
of $X^{-1}$. Put
$$
\begin{gathered}
 E=\langle1,X,X^2,X^4\rangle,\quad L=X^4+dX^2+eX,\quad
 H=X^8+uX^6+vX^5+b_4X^4+wX^3+b_2 X^2+b_1X,\\
 T=HL,\qquad V=E+\langle H,T\rangle,\qquad
 V^2=P_6\oplus H P_6\oplus H^2\langle1,L,L^2\rangle .
\end{gathered}
$$
The last identity holds for $\mathrm{res}(H/L)\ne0$, which we
require. The real program, the only dominant history, and
normalization are as in [PENCIL-44 §§1–2](PENCIL-44.md). Its
$s,q,H$ correspond here to $H,L,T$. For a given target $Y$ choose
$$
                          u,v,b_4,b_2,b_1,c .
$$
The top drops give
$$
 d=(Y_{42}-4u)/3,\quad e=(Y_{41}-4v)/3,\qquad
 w=uv+(Y_{39}-Y_{42}Y_{41}+3de)/4 .
$$
Use
$$
 \begin{aligned}
 G_0&=H^2(L+c)+H(A_6 X^6+A_5 X^5+A_3 X^3),\\
 G&=G_0+D,\qquad
 D=H(xX^4+yX^2+zX+h)+\sum_{i=0}^6 t_i X^i,\\
 F&=[Y/G]_+,\qquad R=Y-FG .
 \end{aligned}                                                    \tag{1}
$$
As in PENCIL-44, impose the three missing rows $18,17,15$ of $F$
modulo $V^2$ in descending order. These determine $A_6,A_5,A_3$
uniquely, independently of the eleven variables in $D$. In detail,
start the three coefficients at zero, divide and reduce by
$T^2,TH,H^2,HX^6,\ldots,H$. At each row add its residual to
the corresponding $A_i$ and repeat. The new coefficient changes
that row by its negative. The $x$ term first enters at row 16
and is centered there, so it does not change row 15.

Form the fifteen polynomials
$$
    f_{17}=\mathrm{res}(F/H),\qquad
    f_{44-i}=[R\bmod V]_i,\quad
    i=19,18,17,16,15,14,13,11,10,9,7,6,5,3 .                     \tag{2}
$$
Reduction here means subtracting monic basis multiples in descending
pivot order. The first residual is the only remaining row 7
of $F$ after reduction by $V^2$. Thus (2) vanishes precisely when
$F,G\in V^2$ and $R\in V$ with the prescribed heads and $c$.

Construct the matrix of §3 and require that the part with the
constant column removed have full column rank. Set the constant
coordinate to one and solve the homogeneous system with that
normalization. Reject inconsistency. Read the eleven linear
coordinates and check (1)–(2) directly. Finally require the guards
and the gcd and sign tests of [PENCIL-44 §3](PENCIL-44.md#3-a-real-quadratic-test-on-the-pencil).
A successful check requires **both** real positions on the pencil
and real factors at **both** positions. It gives an exact program
even at an exceptional target. Necessity for general targets follows
in §4. No tolerance on the 15 equations is implicit in this rule.

## 2. The supports that make the linear system work

In the indicated order the eleven variables have weights
$$
\begin{array}{c|rrrrrrrrrrr}
 &x&y&z&h&t_6&t_5&t_4&t_3&t_2&t_1&t_0\\ \hline
 &8&10&11&12&14&15&16&17&18&19&20.
\end{array}
$$
In $f_i$ only monomials of weight at most $i$ can occur, and
weight $i-1$ is absent. Indeed assign each coefficient of a
monic polynomial its drop as weight. Products, division by a
monic polynomial and reduction by monic basis vectors preserve
this grading in the coefficients used to form them. The input
data have no weight-one parameter since they are centered.
One can translate the eleven variables by any constants:
nontrivial translations reduce the variable weight by at least
eight and cannot create weight $i-1$.

The following additional zeros are used. They hold at **every**
choice of affine origin $G_0$ in (1), including a shift by any
of the eleven directions.

| Polynomial | Absent monomials |
| --- | --- |
| $f_{17}$ | $h$ |
| $f_{25}$ | $t_0,hx,hy,hz$ |
| $f_{26}, f_{27}, f_{29}$ | $h^2$ |
| $f_{38}, f_{39}, f_{41}$ | $h^3$ |

To prove them write $J=Y/G_0^2$. The drops $2,3,5$ of $J$
agree with $L$ by the top constraints, so
$$
                 J=L+\gamma+O(X^{-2})
$$
for a scalar $\gamma$. In particular $\mathrm{res}\,J=0$.
The first equation of (2) is $\mathrm{res}(Y/(GH))$ and the
second is $\mathrm{res}(Y/G)$. Their coefficients of $h,t_0$
respectively are both $-\mathrm{res}\,J$. The mixed terms at
the second equation use
$$
              2\mathrm{res}(X^kYH^2/G_0^3),\qquad k=4,2,1 .
$$
The degree-zero series $YH^2/G_0^3$ has zero drops $2,3,5$
by comparison with $H^4L^3$ and $H^2L$ for $Y,G_0$. These
terms therefore vanish too.

For a pure shift $D=hH$ the quotient is exactly
$$
        F=[Y/G_0]_+-h[JH]_++h^2 ,
$$
by the degrees and monicity. The quadratic coefficient of $R$
is $H[JH]_+-G_0$ of degree at most 16, with zero row 15.
Indeed $[JH]_+=T+\gamma H+O(X^6)$ and
$G_0=H^2(L+c)+O(X^{14})$. The cubic coefficient is $-H\in V$.
These prove the last two rows of the table.

## 3. The recovery matrix

For each $i$ let $S_i$ be the support **bound** in §2: all the
monomials of weight $\le i$ with the stated deletions. In the
monomials of weight at most 95 delete the 505 monomials in
[six-choices-omit.json](six-choices-omit.json). The code of
$x^{a_0}y^{a_1}\cdots t_0^{a_{10}}$ is $\sum a_i16^i$. No carry is
possible since the least weight is eight. The script verifies that
the discarded set is closed under taking multiples within the cutoff.
There are 19,421 remaining monomials, including 1 and every variable.

Take as rows the coefficient vectors of all products
$$
              m f_i,\qquad \mathrm{wt}(m)\le 95-i,
                  \qquad m S_i\ \text{contained in the kept list}.
$$
The number of rows is 31,131. Nothing requires expanded determinants.
Call this matrix $(a\mid A)$ with $a$ the constant column. At a
solution the vector of **nonconstant** kept monomials $q$ satisfies
$$
                               A q=-a .                             \tag{3}
$$

For each $i$ the permitted multipliers form a divisor-closed set:
if a smaller multiplier times any member of $S_i$ hit a discarded
monomial, its multiple would hit a discarded monomial as well.
Consequently the ranks of both the entire matrix and $A$ are
unchanged by any translation of the eleven unknowns. Indeed, ordered
by weight, both the multiplier spaces and the kept monomial space
transform by unit triangular matrices. For $A$ take the latter
space modulo constants. The constant column itself of course
changes. This argument explains why the certificate may move its
origin to the actual $G$ while the decision rule uses (1), which
does not require prior knowledge of that polynomial.

## 4. Proof of full column rank and generic necessity

At the integer point of [CUBIC-LINE](CUBIC-LINE.md), formula (3),
take the first 43 draws of `newpoint(43,seed=3)` from
[inverse_jet.py](inverse_jet.py). Starting with 3, update the state
by multiplication by 48271 modulo 2147483647, taking its residue
modulo 1009 as each parameter. The script expands the actual
centered $Y,F,G$, checks the nonzero prefix guard, and builds
(2) using that $G$ as the affine origin. The constant column is
zero at this origin. The remaining matrix has **rank 19,420**
modulo 1009. Section 5 proves the rank test. Hence a maximal
minor is nonzero in characteristic zero.

The rank condition is therefore nonempty Zariski open on the
irreducible seven-product parameter space. Intersect it with the
open conditions of PENCIL-44, including the two distinct product
directions. This is a square dominant parameterization by
[SEVEN-FLAG](SEVEN-FLAG.md) and CUBIC-LINE. The exceptional
source has dimension at most 42, and the same holds for its
image and the closure of that image. The other histories have
already been excluded for a general target, allowing arbitrary
higher intermediate degrees. Thus at **every** realization of a
general target the rank is full and (3) determines the eleven
entries uniquely from the six choices and the target. Over the
real numbers one may use the rational formula
$$
                    q=-(A^\top A)^{-1} A^\top a
$$
when consistent, or use any invertible submatrix. The same
uniqueness holds over the complexes by an invertible minor,
without using real positivity of the normal matrix. It concerns
the entire weak factorization at these same six data, since any
other such factorization would supply another solution of (3).

## 5. A sparse integer rank certificate

Run `python -B six_choices.py` with assertions, NumPy, SciPy and
python-flint. [Script](six_choices.py) and [replay](six-choices-replay.txt).
The sparse matrix has 1,518,787 nonzero entries at the witness.
The rank test uses only integer arithmetic. Put $n=19420$ and,
over the field with 1009 elements, form the operator
$$
      B=A^\top D_1 A D_2,\qquad
      s_i=l^\top B^{i+1}v,\quad 0\le i<2n .
$$
The two diagonal matrices and the vectors are given by the
fixed integer generator in the code. No success probability
is used. The maximum dot length in either sparse multiplication
is 340. Entries are reduced between operations so
$340\cdot1008^2<2^{31}$ suffices. The length-$n$ dot products
use signed 64-bit accumulators.

Let $S(t)=\sum_{i=0}^{2n-1}s_it^i$. The code proposes a polynomial
$Q$ and checks exactly
$$
        Q(0)=1,\quad \deg Q=n,\quad P=QS\bmod t^{2n},\quad
        \deg P<n,\qquad \gcd(P,Q)=1.
$$
If the rank of $B$ were $k<n$, the sequence would live on
$\operatorname{im} B$ starting at $Bv$. The series would be
$l^\top(I-t B)^{-1}Bv$, with the inverse restricted to that
$k$-space. It would be zero or have a denominator $Q'$ of
degree at most $k$ with $Q'(0)=1$ and numerator $P'$ of
degree below $k$ by the adjugate identity. The congruence
$PQ'=P'Q\bmod t^{2n}$ is an identity by degree. This contradicts
coprimality and $\deg Q'<n$. Hence $B$ is invertible and $A$ has
full column rank. This is independent of how $Q$ was proposed.

The proof is classical with a finite certificate. Like PENCIL-44,
the six-choice test is sufficient pointwise and necessary outside
one proper algebraic subset. Thus for same-degree Euclidean
density it suffices and is necessary to find a successful choice on
every general real target, with a common proper algebraic exception
allowed. The rank test is made once for the theorem. It is not an
enumeration of the possible six real parameters.
