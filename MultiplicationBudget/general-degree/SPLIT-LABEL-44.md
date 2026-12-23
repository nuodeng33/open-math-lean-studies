# A one-variable test for the seven-product split labels

Keep the chart and boundedness hypotheses of
[SPLIT-CONTACT-44](SPLIT-CONTACT-44.md), with arbitrary real
splits including double factors. Write $U^4=\epsilon\mu_* Z+
AU^2+BU+C$. For fixed $z\ne0$ let $e_j$ denote the three limits
of the coefficients on $ZU^j$ divided by $\epsilon$.

**Test.** First retain the three planes
$e_3\in\{-z,-(1+\sqrt3)z,-(1-\sqrt3)z\}$. Away from those
planes a necessary condition is that **one row** of the table
passes the two polynomial tests below. Write
$\ell=\sqrt3-1$ and $K=C+A^2/4$.

| active coordinate | $\alpha$ | $\beta$ | $Z_0$ | $E_1$ | $E_2$ | $E_3$ | $m$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $U$ | $A$ | $B$ | $z$ | $e_1$ | $e_2$ | $e_3$ | 0 |
| $U^2$, only if $B\ne0$ | $2K$ | $B^2$ | $z/B$ | $e_2-(K e_3+\mu_* z)/B$ | $(e_1+A e_3/2)/B$ | $e_3/B$ | $\mu_*$ |

There must be a common **positive** root $t$ of
$$
 \begin{aligned}
    (\ell\alpha+m)t^2-2 E_2 t +6 Z_0(E_3-\ell Z_0)&=0,\\
    \ell\beta t^3-2 E_1 t^2+(6E_3-8\ell Z_0) Z_0^2&=0 .           \tag{1}
 \end{aligned}
$$
This is equivalent to the label surface for the selected row.
Sufficiency for a program is open.

To verify the test, use $W=U$ in the first row. In the second
take $W=U^2-A/2$ so that in the limiting algebra
$$
 U=(W^2-K)/B,\qquad
 W^4=2K W^2+B^2 W+AB^2/2-K^2.
$$
In both rows the new table has $W^4=\alpha W^2+\beta W+$ a
constant. The shift replaces the free scalar in (2) of
SPLIT-CONTACT-44 by another free scalar $a$. The mixed part
of the formula becomes
$$
 E_1 W+(E_2-mt/2)W^2+E_3 W^3
       \equiv \tfrac12(Z_0/c^3+cW)^3 (a+\ell c W)\pmod1,
       \qquad t=c^4 .
$$
The cubic coefficient determines $a=(2E_3-3\ell Z_0)/c^3$.
Substitution into the other two entries gives (1). Conversely
any $t>0$ gives either fourth root $c$ and then the required
scalar.

## Pure cubic perturbations

Take $e_1=e_2=e_3=0$, as for a perturbation exactly on the
$X^3$ line modulo the free readout. No plane remains. The
first row of (1) requires
$$
            A>0,\qquad 27B^2=8A^3,\qquad Bz>0 .                 \tag{2}
$$
Indeed $A t^2=6z^2$ and $B t^3=8z^3$.
In the normalization $U=X$ the quartic is
$Q=X^4-AX^2-BX-C$. Its derivative has discriminant
$16(8A^3-27B^2)$. Thus the first row requires a repeated real
critical point.

For the second row put $H=\ell\alpha+\mu_*$ and $Z_0=z/B$.
The first equation in (1) requires $H>0$ and
$t=\sqrt{6\ell/H}|Z_0|$. Using $E_1=-\mu_* Z_0$ in the second
gives
$$
       \beta(6\ell)^{3/2}\operatorname{sgn}(Z_0)
                 =4(2\ell\alpha-\mu_*)\sqrt H .                 \tag{3}
$$
For fixed $A,B,C$ there are at most three possible $\mu_*$,
since squaring gives
$$
 \ell^3 R-3\ell\alpha\mu_*^2+\mu_*^3=0,\qquad
 R=4\alpha^3-\tfrac{27}{2}\beta^2 .                              \tag{4}
$$

**Rational consequence.** Suppose $Q$ has rational coefficients,
the fixed coefficient $D$ of $Q^8$ in $Q^{11}+D Q^8$ is rational
and nonzero, and use $U=X$, $\mu_*=\sqrt[3]D$. The second row
has an additional arithmetic restriction. Indeed $\mathbb Q(\mu_*)$ has degree one or
three, so it cannot contain $\ell$. Since $\ell^3=6\ell-4$,
equation (4) gives both $6R=3\alpha\mu_*^2$ and $4R=\mu_*^3$.
Consequently $\mu_*=2\alpha$. Substitution in the definition of $R$
and the signs in (3) now give
$$
 \mu_*=2\alpha>0,\qquad 27 B^4=4\alpha^3,\qquad z/B<0,\qquad
                         \alpha=2C+A^2/2 .                        \tag{5}
$$
Conversely these conditions give (3). The two possible
exceptions (2) and (5) cannot hold for the same rational
quartic. Indeed (2) gives $A=6r^2$, $B=8r^3$ with
$r=3B/(4A)$, whereas (5) gives $\alpha=12s^4$, $B=4s^3$
with $s=\alpha/(3B)$. Both $r,s$ would be nonzero rationals
satisfying $(s/r)^3=2$.

Hence for **every** rational $Q,D$ at least one sign of the
pure cubic perturbation is excluded in the bounded chart.
Unless (2) or (5) holds both signs are excluded.

This calculation rules out a lift in the specified bounded
coordinates, with both real split degenerations allowed. It is
independent of the regularity of the limiting equations. It
does not furnish a degree-44 counterexample.

[The symbolic check](split_label44.py) verifies the coordinate
changes, the elimination and the identities used in the
arithmetic test. Run `python -B split_label44.py` with SymPy
and assertions enabled. See the [replay](split-label44-replay.txt).
