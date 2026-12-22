# Two switches at horizontal lines of tilted histories

Use [QUARTIC-COMPETITION](QUARTIC-COMPETITION.md). Write
$h=(N_5,\ldots,N_{54})$, $A=N_4$, $B=N_3$. A tilted history
generates a horizontal line when its reduced quartic $Q=X^4+tX^3$
has $t=0$.

**Theorem.** For general real $h$ every horizontal line $B=B_0$
generated at finite parameters by 54 or 48 is in the interior
of the tilted union. In fact for some $\epsilon>0$ the band
$$
                          |B-B_0|<\epsilon(1+|A|)                  \tag{1}
$$
is attained by two histories together.

| History at zero | Additional history | Pivot change in taking the additional limit |
|---|---|---|
|54|48|$8,10$ tend to $6,10$|
|48|47|$8,12$ tend to $8,10$|

The estimate persists with a smaller constant for nearby
high blocks, even with $B_0$ fixed. For $B\ne B_0$ at the
specified block the programs can be taken regular. Even
at $B_0$ the horizontal program is regular except possibly
at one $A$ on the line.

Consequently neither kind of finite horizontal line can supply
a projected gap endpoint in [the endpoint test](PROJECTED-LOW-ENDS-56.md).
The result leaves lines supplied only by limits, the other
histories and two-support endpoints open.

## 1. A transverse pair in the plane of lines

We construct analytic arcs at fixed high data with
$$
             B=tA+c_i(t),\qquad c_1(0)=c_2(0)=B_0,
                              \qquad c_1'(0)\ne c_2'(0).            \tag{2}
$$
Only the second arc may require a limit at zero. Choose the
index giving the larger $|A+c_i'(0)|$. The maximum is at
least $c(1+|A|)$ since the zeros differ and both leading
coefficients are one. On a common small interval that
derivative keeps its sign and at least half the lower
bound. This gives (1) by integration. Analytic variation
with the high block gives stability and regularity.
At equality use the first actual line.

Use [JOINT-PLANE-56 (1)](JOINT-PLANE-56.md) from $M$ onwards,
with $C$ in place of $L$ and bases $U=(C,Q,X^2,X),\ V=(H,U)$.
Add a free readout on $C$ to $Z$ besides those on $J,T,H$.
Then the intercept is $Z_3-tZ_4$. After prescribing $t$
there are eleven prefix parameters and 39 more, including
$z_{30}>0$ and the new readout. In 47 the column $H$ has
degree 12 and leading coefficient $q\ne0$, changing the second
middle pivot from 24 to 26. The monic $P$ stays centered since
$T$ is centered and all earlier degrees are at most 12.

These suffix coordinates cover the two initial histories.
Indeed in each of the two degree-28 products start with
monic operands and remove constants modulo the old space.
The difference has degree 24 exactly when the means of
the pairs differ at degree 10. Order them for positive
half-spacing and use the two products in JOINT-PLANE-56.
The final monic operands are $P$ plus old elements and
multiples of $J$. Remove the constant of the second operand,
then absorb any readout on $P$ into the constant of the
first, adjusting the other readouts. The same formula gives
actual 47 programs with spacing rescaled by $q$.

At $t=0$ each initial chart thus has 50 controls for the
50 high entries. We check a nonzero high Jacobian in §4.
A proper algebraic exception in either chart maps to a
set of dimension at most 49, so for general $h$ every
finite point in these charts satisfies all the indicated
generic conditions.

## 2. Switching from 54 to 48

Use
$$
 C=X^6-2tX^5+bX^3,\qquad
 H=X^{10}-tX^9+aX^8+dX^7+vX^5+uX^3,
$$
and $T=(H+[5]_U)(Q+[9]_{(X^2,X)})$. The forms of $C,H$
are forced by the next coefficient of $T$ and reduction.
In particular $-2t$ on $C$ is forced because the fourth
product has degrees $6+4$. The reconstruction in
JOINT-PLANE-56 §2 works when $2b+2ta+t^3-d\ne0$.

For the other approach apply the octic construction of
that same section with $\lambda=a+6t^2-1/q$. The harmless
$uX^3$ in $H$ can be set by varying the coefficient of $X$
in the first operand there. The new third representative is
$$
 C'=q(X^8+2tX^7)+X^6+(5t+qR)X^5+bX^3,\qquad
 R=d-2t(a+6t^2).
$$
The equation for the cubic row of this scaled octic is
$$
          q b=7t+q(d-9ta-24t^3)+q^2(v-aR).                        \tag{3}
$$
This follows by substitution in the formula for $e$ of the
octic. For $b\ne d$ it solves analytically for $q$ through
zero, with $q'(0)=7/(b-d)$. All $t\ne0$ sufficiently small
give true 48 products by using the monic octic $C'/q$.
At zero we have $C'=C$, and the **difference** of their
$t$ derivatives is
$$
                     \frac7{b-d}(X^8+bX^5).
$$
All the other columns use the same formulas in this varying
third representative. In particular $H$ is kept identical.

## 3. Switching from 48 to 47

Take $t=q\tau$, with $\tau\ne0$, $w=X^2-3tX$ and
$$
 \begin{aligned}
  C&=X^8+2tX^7+cX^6+dX^5+bX^3,\qquad h_1=-7\tau,\\
  H&=Cw+a(X^6-2tX^5)+uX^3,\\
  T&=(H+jC+\ell Q+mX^2+nX)(Q+gX^2+h_1X)\\
   &\hspace{6mm}-p_H H-p_C C-(uh_1+mg)Q-nh_1 X^2,\\
  p_H&=a+jg,\qquad p_C=ag+\ell-ac .
 \end{aligned}                                                     \tag{4}
$$
These are ordinary 48 prefixes. The octic is unrestricted as in
JOINT-PLANE-56 and $H$ comes from the product by $w$.
Indeed $Qw=X^6-2tX^5-3t^2X^4$, and lower shifts can set
the reduced cubic by $Xw$. Conversely the multiplier $w$
is forced by centering, these are all the possible fourth
shifts, and the four subtractions in $T$ are old readouts.
The eleven controls at zero are $c,d,b,a,u,j,\ell,m,n,g,\tau$.

For a lift to 47 define
$$
 \begin{aligned}
  \mu&=j+g,\quad k=-jh_1,\\
  f&=\ell g+m-p_H a-p_C c,\quad
  r=ug+\ell h_1+n-ab-p_C d,\quad v=mh_1+ng-p_H u-p_C b,\\
  S_0&=u-da-2\tau a,\quad
  S_1=\mu S_0-2\tau(c-\mu)a-r,\quad S=S_0+qS_1,\\
  H'&=Cw+qCQ+q^2 kCX+aX^6+qS X^5+uX^3,\\
  T'&=C\big(Qw+\mu Q+(qk+h_1)X^3+(9q\tau^2-3q^2\tau k)X^2
                              +(q\mu k-k)X\big)\\
     &\quad +(S-5\tau a)X^7+fX^6+
               (r+\mu q S_1-2q\tau f-6q^2\tau^2 S)X^5+vX^3 .
 \end{aligned}                                                     \tag{5}
$$
Both $H'=H$ and $T'=T$ at $q=0$ by expansion. For $q\ne0$
the monic twelve $H'/q$ comes from a product
$$
       (C+\alpha Q+\beta X^2+\gamma X)(Q+i X^2+j'X),
              \qquad i=1/q,\quad j'=qk-3\tau .
$$
In fact the rows $6,5,3$ of the corrections after stripping
$C,Q,\Pi_2$ have the three vectors
$$
          (t^2-c+i,-d+ti+j',-b-t^2j'),\quad
          (1,t,j'-ti),\quad (0,1,i-t^2).
$$
Multiplying their determinant by $q$ gives
$d+7\tau+O(q)$, nonzero generically. Thus all the required
lower terms of $H'/q$ can be set.

For $T'$ put $\chi=a+(c-\mu)aq+q^2f+3q^3\tau S$.
The exact identity modulo $\Pi_4$ is
$$
 q^2 T'\equiv
   \big(qH'+(1-\mu q)C+\chi Q\big)w
               +(q\mu-1)H'-qaC .                                 \tag{6}
$$
To verify it, expand the first term in $C$. In the remaining
terms strip the eighth row by $qa C$. The seventh row then
has factor $S-5\tau a$, the sixth is set by $\chi$, and
the fifth by $S_1$, as in (5). The remaining difference in
$\Pi_4$ can be corrected without a product. In detail, vary
the $X$ shift in the first operand by a multiple of $X$.
This adds a multiple of $Xw$, which with $Q,\Pi_2$ spans
$\Pi_4$. Thus (6) requires one gate of degrees $12+2$.
All higher terms are kept, including the two very large
corrections before reduction. This proves the two-sided
approach with all eight gates.

## 4. The derivative at fixed high data

In either pair of charts use the 50 common controls at zero.
Take the matrix of their derivatives with columns indexed by
$3,5,\ldots,54$, including the whole suffix. Append the
difference of the derivatives of the two output maps in the
transverse parameter. The determinant is nonzero generically.
This is precisely the required distinction in (2). Indeed
eliminating the 50 high columns in the last row adds the
corrections for holding $h$ fixed. The last residual is the
difference in the cubic derivatives. Since the initial fourth
entries agree, the contributions from $-tZ_4$ cancel at zero.
In §3 divide the difference in the $q$ derivatives by the
common $\tau$ to compare equal changes of slope.

[horizontal_switches.py](horizontal_switches.py) checks the
identities (3)–(6) and exhibits the nonzero high and augmented
determinants over the integers. For (3) it uses the direction
$X^8+bX^5$ without the nonzero scalar. In §3 the difference
is calculated with $q$ rather than $t$. The indexed slots
$11$ through $48$ are as in JOINT-PLANE-56. In §2 slots
$1,\ldots,4$ give $a,d,v,u$, and in §3 slots $1,\ldots,10$
give $c,d,a,u,j,\ell,m,n,g,\tau$. Slot 49 is $b$ and
slot 50 is the readout on $C$. Packing the derivative in the
block at offset 64 is exact since no polynomial degree
exceeds 56 before packing, including the transverse changes.
See [the replay](horizontal-switches-replay.txt).

The exclusion is insensitive to other limits at the same
point. Even if all the other histories miss, (1) already
gives a neighborhood in the true image. In particular this
test is different from the absence of a horizontal generator
on [three walls of 39](QUARTIC-WALLS39.md). Here the generator
exists and changing history prevents it from bounding a gap.
