# The continuous-selection boundary on the first seven ordinary coefficients

Fix $(m,n,k)=(6,32,8)$ or $(7,44,11)$ separately. Start at
$1,X$, with at most $m$ real nonscalar products and free linear
combinations. Write $E=\langle1,X,X^2,X^4\rangle$. At an exact
degree-$n$ output a local selection means that **all** coefficients
near the output are allowed to vary, with raw program weights
depending continuously on the target. We also consider a smooth
selection. Linear readouts can be included in the weights. A
selection on the centered monic slice extends near such a center
by leading normalization and input translation. These operations
vary smoothly in the nearby target.

**Theorem.** Let $Y=X^n+P$, $\deg P\le6$. The following conditions
are equivalent.

1. $(P_3,P_5,P_6)\ne(0,0,0)$ in ordinary coefficients.
2. $Y$ admits a smooth local selection.
3. $Y$ admits a continuous local selection.

Every such $Y$ is exactly attainable. At zero triple the center
is attained by computing $X^2,X^4$, then following the chain
of exponents $2,4,8$ or $2,4,8,10,11$ on $X^4$ and restoring
$P\in E$. For nonzero triple the smooth section is precisely
[the three-coefficient theorem](ORDINARY-356.md).
We prove necessity including arbitrary $P\in E$.

## 1. The second product in a local section

Suppose a continuous section is defined near a centered monic
target. We use the open dense subset of nearby **uncentered**
targets where every representation has one of the following
lists of ordered input degrees, allowing exchanges within each
pair. Every list begins
$$
               (1,1),\quad (2,2),\quad (4,4),\quad(8,4).
$$
At six the remaining pairs are
$$
        (12,4),(16,16)\qquad
        (12,8),(20,12)\qquad
        (12,12),(24,8).
$$
At seven the remaining pairs are
$$
                   (12,12),(12,12),(24,20).
$$
These are the generic classifications in
[CONTINUOUS-SELECTION §2](CONTINUOUS-SELECTION.md) and
[SEVEN-FLAG §§1–2](SEVEN-FLAG.md). No genericity is assumed at
the center of the section.

The first two raw products must have degrees 2 and 4 throughout
the neighborhood. For a direct check take any converging sequence
from the dense subset and pass to one ordered list. The weights
on excluded higher registers in each factor are zero and stay
zero at the limit. In particular the input of degree four at
gate four ignores gate three, and at seven both inputs at gate
six ignore gate five. If the second product has degree at most
three at the limit, the third has degree at most six and the
fourth at most nine. At six this bounds the fifth by $12,15,18$
respectively. The final product has degree at most
$12+12,15+9,18+6$ respectively. At seven both the fifth and sixth
have degree at most 18, giving at most 36. All the asserted
exclusions here follow from strict degree gaps on the chosen
list. In each case even the maximum degree of the readout is
too small, a contradiction. The quartic second product also
forces degree two at the first.

Let $\tau$ be the ratio of the cubic and quartic coefficients
of the second product, which is now a continuous function of
the target. We claim
$$
                          Y_{n-1}=k\tau Y_n .                     \tag{1}
$$
On the dense subset the ratio of the next coefficient to the
leading coefficient adds under multiplication and is unchanged
by adding a polynomial at least two degrees lower. The ratios
at gates three and four are $2\tau,3\tau$. For six the ratios
at gate five are $4\tau,5\tau,6\tau$ on the three lists, giving
$8\tau$ at gate six.

At seven let $H$ be the monic degree-twelve product and let
$V$ be the span through degree eight. The next two monic products
are $(H+U_i)(H+V_i)$, where $U_i,V_i$ belong to $V$.
Their difference is
$$
    H(U_2+V_2-U_1-V_1)+U_2V_2-U_1V_1 .
$$
It has degree twenty by the generic pivot list. The last two
terms have degree at most sixteen, so the parenthesis multiplying
$H$ has degree eight and ratio $2\tau$. Every degree-twenty
combination has ratio $5\tau$ and every degree-twenty-four
combination ratio $6\tau$. This gives $11\tau$ at the last
product. Equation (1) now follows by continuity on the entire
neighborhood in both cases.

## 2. Subtracting the free quartic continuously

On the centered slice, (1) makes the second product a quartic
with zero cubic coefficient. Together with $1,X$ and the first
product it spans exactly $E$. The coordinates of a fixed
$e\in E$ in that basis are continuous by triangular back
substitution with nonzero leading coefficients.

A local continuous section at $X^n+e$ would therefore give one
at $X^n$. For centered monic $Y$ near $X^n$, take the program
selected at $Y+e$ and subtract these coordinates of $e$ from
its final readout. Leading normalization and translation extend
the resulting section to the full neighborhood. This contradicts
[the continuous-selection obstruction](CONTINUOUS-SELECTION.md)
at the monomial. This argument concerns local sections only.
Discontinuous target-dependent choices are allowed in the
original density problem.

By a fixed affine input change and a nonzero output scaling,
the same characterization holds at $a(X-h)^n+P(X)$ for
$a\ne0$, using the triple of $P(X+h)$. In particular for
$\deg P\le4$ it suffices to test $P_3+4hP_4\ne0$. The readout
convention in this last assertion concerns the coordinates
after the translation.
