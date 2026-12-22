# Two upper octic coefficients and finite lists at degree 32

Use the centered monic slice of the [real same-degree problem](TYPICAL-COST.md).
A statement for general targets permits deleting one proper algebraic
subset of the 31-dimensional target space. All the labels tested below
may be chosen after seeing the target.

**Theorem.** For a general target $Y$ and **every** complex pair $(u,v)$,
each of the three weak systems in §1 with its stated guards has a
finite solution set. Upper bounds for the numbers of distinct complex
solutions are as follows.

| Ending | A | B | C |
| --- | ---: | ---: | ---: |
| Bound for each pair | 696275 | 9907 | 724 |

At any genuine inverse over such a target the two entries $u,v$
are local coordinates on the corresponding weak surface.
For real evaluation it suffices to find one real pair, one real
point of its list, and a real split as specified below. No choice
of labels needs to work for two different endings.

This reduces the number of continuous choices in the
[five-parameter tests](CONDITIONED-TAIL.md). The size bounds are
coarse. Finiteness gives neither a real point nor a bound on how far
a competing point can escape. The [one-parameter test](SCALAR-67.md)
retains more of the fifth product.

## 1. The systems and the final product check

Write $\Pi_i$ for polynomials of degree at most $i$ and use the superscript
$+$ for zero constant term. Set
$$
\begin{aligned}
 E&=\langle1,X,X^2,X^4\rangle,\qquad
 U=X^8+uX^6+vX^5+zX^3,\qquad H=U+k,\quad k\in E^+,\\
 L&=X^4+dX^2+eX,\qquad T=HL,\qquad V_8=E+\langle H\rangle,\quad
 V=V_8+\langle T\rangle,\\
 h&=z-ue-vd+2de,\qquad W=RT+SH+W_0,\quad W_0\in E .
\end{aligned}
$$
Use $h\ne0$ throughout. By [the product basis](PENCIL-44.md#1-a-basis-and-its-product-space),
the linear span of products is
$$
 V^2=\Pi_6\oplus H\Pi_6\oplus H^2\langle1,L,L^2\rangle .
$$
In the following table take $P,Q\in\Pi_6$, $n\in E$. In A use
$n(0)=0$ and $a\ne0$. In B and C use $Q(0)=0$.

| Ending | $M$ | $N$ | $Y$ |
| --- | --- | --- | --- |
| A | $H^2+HP+Q$ | $aT+bH+n$ | $M^2-N^2+W$ |
| B | $H^2(L+c)+HP+Q$ | $T+aH+n$ | $MN+W$ |
| C | $H^2(L^2+cL+b)+HP+Q$ | $H+n$ | $MN+W$ |

Each row has eight prefix entries, six readout entries and nineteen
other parameters. We have relaxed the fifth product to a member of its
linear span. To recover a genuine program require $M$ modulo $V$ to be
a **single product** of two real elements, respectively from
$$
\begin{array}{c|cc}
 &\text{first operand}&\text{second operand}\\ \hline
 A&T+V_8^+ & X^4+\langle X^2,X\rangle\\
 B&T+V_8^+ & H+E^+\\
 C&T+V_8^+ & T+V_8^+ .
\end{array}
$$
This is directly sufficient. Necessity over general targets follows
from [the classification](SYNTHESIS.md) and the
[ordered charts](POLAR-LIFT.md#1-ordered-charts). In A take the mean
and half-difference of the final operands and translate their constants
oppositely so the half-difference has zero constant, absorbing the
change in $W$. In B and C a constant shift of $M$ costs only a
multiple of $N$ in $W$. The guard $h=0$ is excluded on the genuine
square charts by dimension. Section 3 excludes $a=0$ in A even in
the weak system.

For a finite way to check the product condition, use the coordinates
$T^2,T(H,L,X^2,X),\mathcal B$ modulo $V$ with
$\mathcal B=(H^2,HX^2,HX,LX^2,LX,X^3)$.
In A the $T$ part fixes the quartic, after which the other entries
give a linear system. In B the $T$ part fixes the octic factor
$D=H+sL+tX^2+jX$. The other equations are linear in the free part
of the twelve. In C write $M=T^2+TP_0+M_0\bmod V$.
Use the six coordinates of $P_0^2-4M_0$ in $\mathcal B$. They must
equal
$$
 (a_0^2,2a_0c_0,2a_0d_0,2b_0c_0-(u-2d)b_0^2,
 2b_0d_0-(v-2e)b_0^2,2c_0d_0-hb_0^2).
$$
At genuine points over general targets $a_0\ne0$, so use a real
square root in the first slot, the next two linear equations, and the
last three quadratic tests on $b_0$. This is the
[square formula](MARKED-CURVE.md#1-the-surface-and-two-charts-of-the-curve)
applied to one product. Every accepted solution must satisfy the
full polynomial identity.

## 2. Why a divisor test gives uniform finiteness

Extend each polynomial formula to all 33 coordinates. Consider the
square map to $(u,v,Y_0,\ldots,Y_{30})$. At fixed $u,v$ let $A_0$
be the 31 by 31 derivative on the other entries $x$, with one row per
output. Put
$$
 J=\det A_0,\qquad Z=\nabla_x J\cdot\operatorname{adj}(A_0)e_3,
$$
where $e_3$ selects degree three, indexing from zero.

If a divisor in the guarded source maps to dimension at most 31,
the restriction of the derivative to its tangent space has rank at
most 31 at general smooth points. Thus $J$ vanishes there. If the full
derivative has rank at most 31, the adjugate vanishes. Otherwise its
kernel is a line tangent to the divisor, and the adjugate direction
with $u,v$ components zero lies in that line. In either case $Z$
vanishes on the divisor.

Sections 3 and 4 prove that $J\ne0$ as a polynomial and that all common
divisors of $J,Z$ are excluded by the guards. Thus the map is dominant
and cannot contract a divisor on the indicated open. The constructible
locus of values with positive-dimensional fiber has dimension at most
30. Indeed a stratum of dimension at least 31 with such fibers would
lift to dimension at least 32. A dense preimage is impossible by
generic finiteness and a 32-dimensional component would be a contracted
divisor. Project this exceptional locus to the 31 target coordinates
and delete the Zariski closure of the projection. This proves the
uniform quantifier, including nongeneric trial labels.

At any isolated point the number of choices is bounded by weighted
affine Bézout. More explicitly translate the 31 unknowns by constants
avoiding zero at all the finitely many points and substitute a power
of order $w_i$ in translated coordinate $i$. Each solution acquires
$\prod_i w_i$ distinct lifts, and the ordinary equation degrees are
bounded by the row weights. Isolated solutions count even if there are
other components on the excluded boundary. Taking integer parts of
$\prod_{i=2}^{32}i/\prod_i w_i$ gives the stated bounds.

## 3. Exact exceptional factors

In A at $a=0$ we have
$$
                 Y\in M^2-b^2U^2+UE+E^2.
$$
At fixed $u,v$ the centered monic sixteen $M$ has at most 15
parameters and $b,z$ add two. Since $E^2=\Pi_6+\langle X^8\rangle$
contains $U$, the space $UE+E^2$ has dimension at most eleven.
This gives rank at most 28 on the divisor and at most 29 upon restoring
the transverse column. In particular the image in $Y$ alone has
dimension at most 30 even with $u,v$ free. Each adjugate entry is
divisible by $a$, and $a^2$ divides $J$ by expanding the determinant
at $a=0$ through order one. It follows that $a^2$ divides $Z$ too.

In C write $\operatorname{res}$ for the $X^{-1}$ coefficient at
infinity. There is a useful formula for the coefficient $c$,
$$
          \operatorname{res}\left(\frac{Y}{U^2L^2}-U\right)=ch.      \tag{1}
$$
Indeed the terms of $Y/(U^2 L^2)$ through row $-1$ are
$$
 U+3k+n+cU/L+(3k^2+2kn)/U+c(3k+n)/L+bU/L^2 .
$$
The last three expressions have no row $-1$ because the numerator
has no next-to-leading row at the indicated degree and every denominator
is centered. The omitted terms have degree at most $-2$ at infinity.
At fixed $u,v$ the rows $30,29,27$ of $Y$ determine $d,e,z$
triangularly with multipliers $2,2,3$, using the same rows of $U^3L^2$.
Hence $h$ is itself a polynomial of these outputs and the labels.
The left side of (1) has coefficient one on $Y_{23}$. Replace that
output by this residue and subtract $c$ times the differential of
$h$ from its differential row. The resulting row is $h\,dc$, so
$h\mid J$. The adjugate direction changes none of rows $30,29,27$.
Consequently $D_{\operatorname{adj}(A_0)e_3} h=0$ identically and
$h\mid Z$.

This distinction matters on the extended chart. In C the hypersurface
$h=0$ maps to two independent equations in $(u,v,Y)$, by (1). Its
image has dimension exactly 31 since the projection to $Y$ is dominant
by the independent rank check below. Thus its general fiber has
dimension one. Keeping this boundary in the extended equations would
spoil uniform finiteness. At $h=0$ the span $V^2$ also changes, so
the extended equations are not the product basis there.

## 4. Exact arithmetic and reproduction

Give every input coefficient the weight of its degree deficit in its
defining expression. Thus $R,S$ have weights 20 and 24. In A the
coefficient $a$ of $T$ in $N$ has weight four relative to 16.
All weights are positive. If $w$ is the sum of output weights minus
the sum of the 31 unfixed weights, $J$ has weight $w$ and $Z$ has
weight $2w-29$ by the cofactor formula.

| Ending | $w$ | $2w-29$ | Common weighted factor | Specialized gcd degree |
| --- | ---: | ---: | --- | ---: |
| A | 156 | 283 | $a^2$ | 8 |
| B | 124 | 219 | $1$ | 0 |
| C | 84 | 139 | $h$ | 5 |

[First computation](weak_six.py) uses polynomial differentiation
over the field of order 65537. Specialize all coordinates to
$a_i+b_i t^{w_i}$. Draw the two lists consecutively by repeating
$s\gets48271s\bmod2147483647$ and reducing each state modulo the
prime. Start at 42 for A and B and 2 for C. The script stores the
transpose of $A_0$ and uses its adjugate row for degree three. At
points where the determinant is nonzero it computes $Z$ by pairing
the adjugate with the directional derivative of $A_0$ under the
trace. The six shifts $-3,-2,-1,1,2,3$ with weights
$(-1,9,-45,45,-9,1)/60$ suffice since the entries of $A_0$ have
ordinary degree at most five. Extra interpolation points check the
values. The script also checks four exact integer slices in C.

Both specialized degrees attain the full bounds. Divide by the
displayed factors in characteristic zero. The factors are primitive
integral polynomials and their specializations have full degree.
The specialized quotients remain coprime modulo the prime, hence
over the complex numbers by the univariate resultant. A nonconstant
common factor before specialization would retain its positive
weighted degree on that curve, by additivity of degrees in a product.
This excludes every additional common divisor over the complexes.

[Independent computation](weak_six_check.py) uses printed partial
derivative formulas, prime 1000003, seed 879 and forward steps
zero through five. It also substitutes $z=ue+vd-2de$ and checks
a nonzero 31-row minor to $Y$ in each extended chart on $h=0$.
The minor values in A, B, C are $668202,476890,570423$.
See the [replay](weak-six-replay.txt).

Finally [the true-chart check](scalar_67.py) puts a genuine point
into each weak system by two divisions by $H$. The three determinants
$J$ there modulo 65537 are $16063,43183,22924$. Their nonvanishing
is a generic condition on each genuine square source, so all
genuine inverses at a general target have this property. By the
implicit function theorem the two copied coordinates then give
local parameters for the weak surface. This last argument uses
the weak derivative at the genuine point. It does not equate
the admissible variations in the two problems.
