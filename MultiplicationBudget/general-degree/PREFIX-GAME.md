# A strict order of play for a binary decision inside a degree history

Use the ordinary Euclidean coefficient norm and exact-degree
programs of [the worst-error game](WORST-ERROR.md). The following
comparison is inside **each** of four actual histories. It uses
only their real program spaces through the fourth product for the
decision. The same target in a nonempty open set admits both
decisions by regular real programs.

| $n$ | History | $(a,b)$ | $J=28a+6b$ | $\binom n2-J$ |
|---:|---|---|---:|---:|
| 32 | B or C, separately | $(3,2)$ | 96 | 400 |
| 44 | unique dominant history | $(4,3)$ | 130 | 816 |
| 56 | history 39 | $(5,4)$ | 164 | 1376 |

Let $S$ consist of the real degree-$n$ outputs in the selected
history with arbitrary leading coefficient and arbitrary input
translation. The two classes of programs below give output sets
$S_-,S_+$ with union $S$. Write $e_A(p)=\operatorname{dist}(p,A)$
and $E_A=\max_{\|p\|=1}e_A(p)$. Then
$$
 \boxed{\displaystyle
     \max_{\|p\|=1}\min_{\sigma=\pm} e_{S_\sigma}(p)
       = E_S < \frac1{\sqrt2}
       =\min_{\sigma=\pm}\max_{\|p\|=1}e_{S_\sigma}(p).}             \tag{1}
$$
This gives a strict advantage over committing to one class before
seeing the target. All programs inside that class remain available
afterwards. The rule is an explicit additional choice of strategy.
It is not a difference of pivot histories or a partition into
connected components of an inverse variety.

## 1. A rule intrinsic to the first four spaces

Take a monic octic $H$ in the third space and a monic twelve $T$
in the fourth. Use the monic quartic $L=[T/H]_+$, the polynomial
quotient at infinity. The first three descending coefficients
of $H,L$ are independent of the representatives. Indeed the
octics differ by terms of degree at most four and the twelves
by terms of degree at most eight. The same assertion holds after
a common translation.

The octic came from two quartics with equal cubic coefficient.
The twelve came from an octic and a quartic. Thus $H_7=8t$,
$L_3=4t$ with the same $t$. Write $u,v,w$ for the coefficients
at $6,5,3$ of $H(X-t)$ and $d,e$ for the coefficients at $2,1$
of $L(X-t)$. We will use $w$ only when the chart has fixed the
lower entries or when it follows from the centered third space,
whose quartic has zero cubic entry.

Use the segment between the original and centered origins.
On the interval between 0 and $t$ choose $\tau$ minimizing
$$
        (v+6u\tau+56\tau^3)^2+(e+2d\tau+4\tau^3)^2 .             \tag{2}
$$
Resolve a tie by choosing the minimizer nearest zero. The two
entries are exactly the third descending coefficients of the
octic and quartic when the residual shift is $\tau$. At this
chosen origin set
$$
               f=a(u+28\tau^2)+b(d+6\tau^2),\qquad D=au+bd .
$$
This is the sum of their second descending coefficients with
the multiplicities in the table. Assign a program to the minus
class for $f\le0$ and to the plus class otherwise. This real
semialgebraic rule uses no later products. It is invariant under
basis changes in the spaces. It is allowed to depend on the
original input origin, as does the error metric.

## 2. Two excluded directions and sharpness

The [logarithmic heads](CUBIC-INVARIANTS.md#2-the-three-heads-and-the-extra-linear-restriction)
at drops 2, 3 and 5 in centered coordinates agree with those of
$H^a L^b$. The penultimate coefficient in the original coordinates
also agrees after monic normalization. Indeed the three leading
products are $HT^2, HT^3, HT^4$, respectively, up to relative
changes starting at drop four and missing drop five after
centering. These identities concern coefficients of the original
program and require no generic inverse or choice of guards.
Consequently for an output $q$,
$$
 \frac{q_{n-1}}{q_n}=nt,\qquad
 \frac{q_{n-2}}{q_n}=D+\binom n2 t^2,\qquad
 D\le f\le D+Jt^2.
$$
Every rule selecting any origin on the indicated segment satisfies
these bounds. In particular
$$
 \begin{aligned}
 q\in S_+ &\Longrightarrow q_n q_{n-2}\ge0,\\
 q\in S_- &\Longrightarrow 2q_n q_{n-2}\le ((n-1)/n) q_{n-1}^2.
 \end{aligned}                                                    \tag{3}
$$
Both inequalities persist in closure. Against the plus class test
$(X^n-X^{n-2})/\sqrt2$ and against the minus class test
$(X^n+X^{n-2})/\sqrt2$. In each case the squared scalar product
is at most $\|q\|^2/2$, so the distance to the corresponding
cone is at least $1/\sqrt2$. Each test is itself attained by
the opposite class by the [axis theorem](ALL-LINES.md).

For the matching upper bound on $E_{S_-}$ fix an arbitrary
polynomial of exact degree $n-1$ and add $\epsilon X^n$.
For either sign of sufficiently small nonzero $\epsilon$ the
[degree-drop theorem](BOUNDARY-AXES.md) gives a program in the
chosen history and
$$
       q_n q_{n-2}-
             \frac{\binom n2-J}{n^2}q_{n-1}^2<0 .
$$
Every lift therefore has $f<0$. By closure $\Pi_{n-1}\subset
\overline{S_-}$. The monomial axis belongs to that closure too,
by using $X^n-\epsilon X^{n-2}$ for $\epsilon>0$, at which
$t=0$ and $f=-\epsilon$, followed by output scaling. The better
of the two orthogonal projections gives $E_{S_-}\le1/\sqrt2$.
The strict inequality for the union follows from
[the full coefficient bound](WORST-ERROR.md#4-unconditional-quantitative-bounds).
This proves (1), including for any other origin rule on the
segment. The particular choice (2) serves to establish that
the choice can genuinely depend on the inverse.

## 3. The two classes overlap on open sets with distinct real prefixes

Start at $X^n+X^8$ with one regular real program in each history,
from [J15](../degree32/function-field-abc/J15/README.md) or
[the active axes](ALL-LINES.md). It has
$$
  d=-(a/b)u,\quad e=-(a/b)v,\quad w=(1+a/b)uv,\quad
    h=w-ue-vd+2de=(1+a/b)(1+2a/b)uv .
$$
These follow by setting the three logarithmic drops to zero.
Here $h\ne0$. It is a guard in J15. In the two higher charts
a regular original inverse avoids the contracted prefix because
the reduced twelve loses rank at $h=0$ and the remaining
calculation factors through this change, as in
[the prefix reduction at 44](SEVEN-GENERIC-FIBER.md#3-the-contracted-factor-and-the-polynomial-prefix-change)
and [its use at 56](CRITICAL-39.md). Thus $uv\ne0$.

Reflect by $X\mapsto-X$. This preserves the target and regularity.
It fixes $u,d$ and reverses $v,e$. The derivative of (2) at
zero in $\tau$ is
$$
                 2(6uv+2de)=2(6+2a^2/b^2)uv\ne0 .
$$
Hence the two branches give opposite derivative signs. For a
sufficiently small positive $t$, use the common target
$$
             (X+t)^n+(X+t)^8-\tfrac12 J t^2(X+t)^{n-2}.           \tag{4}
$$
Both centered inverse branches persist by regularity. By
continuity the derivative retains its strict sign throughout
$[0,t]$ on each branch. Their minimizing origins are the
opposite endpoints. Thus $f=-Jt^2/2$ on one program and
$f=Jt^2/2$ on the other. Their spaces in the given coordinates
are different, already by the distinct centered fifth entries
of the octic. The strict conditions persist on a single full
open neighborhood of (4). One can take a common small $t$
for the finite table, using the corresponding degree in (4).
The same output can therefore admit either decision.
We have not established a separation up to arbitrary further
affine input changes.

The comparison uses no assumption on the value of any
[extra typical cost](TYPICAL-COST.md). Its strictness survives
even if the history by itself turns out to be dense. Settling the
comparison with only A, B and C as strategies, or with all 32
dominant eight-product histories as strategies, requires additional
information about their real gaps.
