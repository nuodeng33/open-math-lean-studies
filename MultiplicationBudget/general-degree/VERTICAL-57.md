# Two real passages through infinite quartic slope in history 57

Use [TILT-WINDING-56](TILT-WINDING-56.md), with $h=N_{6,\ldots,54}$ and
$(D,A,B)=(N_5,N_4,N_3)$. We construct two real families
of complete readout planes which pass through $t=\infty$
with the **same fixed high block**. Both occur over full
dimensional open sets of high blocks. They give strips of
quartic coordinates with **every** cubic coefficient, by
the two sides of the same continuation. The tests concern
all eight gates. No assumption that every high block occurs
in one of these open sets is made.

## 1. The limiting charts and their conclusions

Use $Q=X^3,\ L=X^5-rX^4$, with $r$ free. Start with
$\langle 1,X,X^2,Q,L\rangle$ and choose one of the following
two pairs $H,T$. All the indicated controls are independent.

* In chart 8 put
  $H=X^8+aX^7+bX^6+cX^4$. The fourteen $T$ is any centered
  monic fourteen modulo the preceding space and $H$.
  Use ordinary lower rows $12,11,10,9,7,6,4$ for its
  seven coefficients.
* In chart 9 put
  $H=X^9+rX^8+aX^7+bX^6+cX^4$. Put
  $T=(H+v)(L+z)$ with
  $v\in\langle L,Q,X^2,X\rangle$ and
  $z\in\langle Q,X^2,X\rangle$.

Use the common suffix of TILT-WINDING-56 (1) to form
$N^\circ=FG+r_T T+s_H H$. Thus the base coordinates
number $4+7+20+16+2=49$. These are limiting spaces,
with no assertion that the nine in chart 9, or the
fourteen in chart 8, can be formed directly from the
displayed limiting spaces. All genuine prelimit programs
will use history 57.

**Conclusions.**

1. Each displayed datum gives the whole limiting plane
   $$
              A=N^\circ_4+r(N^\circ_5-D),\qquad B\text{ arbitrary}
   $$
   in the real closure of history 57. Both signs of
   arbitrarily large quartic slope approach it.
2. Each 49-coordinate map to $h$ has full generic rank.
   Over any regular real solution the passage through
   infinite slope can be made with $h$ fixed. Locally the
   planes are
   $$
                    A=eB+f(e)-r(e)D,\qquad e=1/t .                 \tag{1}
   $$
   These data are real analytic through $e=0$, with
   $r(0)=r$ and $f(0)=N^\circ_4+rN^\circ_5$.
   All sufficiently small $e\ne0$ give actual programs.
3. Over a general $h$ with a real solution of either chart,
   for **every** $D$ there is an interval of $A$ values
   of length at least $c_h(1+|D|)$ for which all $B$ are
   in the closure of history 57. The interval includes
   $f(0)-r(0)D$. Except possibly at that single $A$ the
   programs for all $B$ are actual. The estimate is uniform
   on a neighborhood of any base with the two nonzero
   determinants of §5. There is even a nonempty open interval
   of $D$ on which the quartic interval contains the selected
   limiting value in its interior.

The third conclusion uses an interval of a genuine **connected**
real family on both sides of an escape. The estimate includes
unbounded $B$. The size of a small inverse-function box in all
56 coefficients would not give this conclusion.

## 2. General prefix conventions and chart 9

For nonzero $e$ set
$$
        t=1/e,\qquad u=r/e,\qquad
        Q_e=X^3+e X^4,\qquad L=X^5-rX^4 .
$$
These give the same third space over $\Pi_2$ as the ordinary
$Q_t=X^4+tX^3,\ L_u=X^5+uX^3$. Indeed $Q_e=eQ_t$ and
$L=L_u-rQ_t$. If the fourth space has a monic nine
$H'=X^9+jX^8+kX^7+\cdots$, any prescribed lower entries
can be produced modulo that third space as long as
$$
                     k-2u-2jt+t^2\ne0 .                           \tag{2}
$$
This is the fourth-product computation of TILT-WINDING-56 §1.
Adding back the old terms recovers $H'$ itself. The fifth
product can use
$$
                  W=X^5-jX^4+(u-jt)X^3+pX^2+qX+l ,
$$
since $W=L_u-jQ_t+pX^2+qX+l$. The next coefficient of
$H'W$ is zero. Lower readouts can be changed afterwards.

For chart 9 retain its displayed formulas with $Q_e$ replacing
$Q$ and the eighth coefficient of $H$ replaced by
$j=r-e z_Q$, where $z_Q$ is the coefficient of $Q_e$ in $z$.
Now $L+z$ has precisely the prescribed form of $W$ and (2)
holds for small nonzero $e$ since $j,k$ are bounded.
This gives genuine prefixes varying analytically in the
indicated bases.

## 3. Chart 8 admits two real lifts of its fifth product

Here the change of pivot from 9 to 8 matters. In the moving
basis seek
$$
            H_d=dX^9+X^8+aX^7+bX^6+cX^4,\qquad j=1/d .
$$
The desired fourteen $T$ is kept as a polynomial with its
seven free rows. Take $H'=[T/W]_{>0}$ by monic division,
discarding the constant. The four equations are
$$
 \begin{split}
   H'_7&=ja,\qquad H'_6=jb,\qquad
              H'_4-eH'_3+r H'_5=jc,\\
   R_3&=tR_4+u R_5,\qquad R=T-H'W .
 \end{split}                                                       \tag{3}
$$
Indeed $H'_8=j$ already. The first three equations assert
$H'/j\equiv H_d$ modulo the moving third space. The fourth,
since $\deg R\le5$, gives $R$ in that third space.
These are sufficient to generate the full prefix.

In $y=X/t$ write
$$
 \begin{gathered}
       \psi=j/t,\quad p_*=p/t^3,\quad q_*=q/t^4,\quad l_*=l/t^5,\\
       \widehat W=y^5-\psi y^4+(re-\psi)y^3+
                                p_*y^2+q_*y+l_*,\\
       \widehat T=e^{14}T(y/e),\quad
       Z=[\widehat T/\widehat W]_{>0},\qquad S=\widehat T-Z\widehat W .
 \end{gathered}
$$
The apparent high shift $H'$ now has coefficients
$Z_i=e^{9-i}H'_i$. Equations (3) become
$$
  Z_7=a\psi e,\quad Z_6=b\psi e^2,\quad
  Z_4-Z_3+re Z_5=c\psi e^4,\quad S_3-S_4-re S_5=0.                \tag{4}
$$
There are regular real solutions at zero. The first equation
there is $\psi^2+\psi=0$, take the simple root $-1$.
The second gives $1-p_*=0$. At these values the next
equation is $-1+3q_*-3l_*=0$. To verify the last one,
write $x=q_*$ and $l_*=x-1/3$. The coefficients of $Z$
from 9 to 1 are
$$
       1,-1,0,0,1-x,\ x-2/3,\ x-2/3,\ 1/3-x,\ (x-1)^2 .
$$
Consequently $S_3-S_4=(6x^2-6x+1)/3$. Both roots
$x=(1\pm1/\sqrt3)/2$ are real simple. This is a triangular
implicit-function proof valid also with all the other
trial parameters varying nearby.

Along both lifts (2) holds since its left side divided by
$t^2$ tends to three. The effective parameter $d=e/\psi$
has derivative $-1$ and can itself be used as a local
coordinate. In fact the first equation of (4) gives
$$
                     e=\frac{d(1-rd)}{ad-1-T_{12}d^2}.            \tag{5}
$$
Thus the two choices of real root give the same effective
space, although they differ in operand data. The actual
input rescalings need not stay bounded. The effective
bases $L,Q_e,H_d,T$ are analytic across zero in $d$.

## 4. The full scalar passages

In either moving basis use the identical independent
coefficients of the suffix (1) in TILT-WINDING-56. For
small nonzero $e$ these are actual programs. The fourth
pivot has degree nine and one may use it with any nonzero
scaling. Any position or factor degeneracies at particular
suffix choices can also be taken by limits. The final
readouts of $L,Q_e$ change the triple by
$$
                   (\Delta D,\Delta A,\Delta B)=(x,-rx+ey,y).
$$
This proves the limiting plane assertion, with no need
to bound the two old readout coefficients away from zero.

Let $z$ denote the 49 base coordinates and $d$ the
transverse coordinate, taking $d=e$ in chart 9. At a
regular base the implicit function theorem solves for
$z(d)$ keeping $h$ fixed. Equation (5) has nonzero
derivative at zero even with these other coordinates
varying. The resulting formula (1) has
$$
                f=N^\circ_4+r N^\circ_5-e N^\circ_3 .              \tag{6}
$$
In particular the continuation goes from negative to
positive reciprocal slope, through a vertical plane of
bounded outputs. The parameter lift itself is meromorphic
in these local coordinates, by the rational prefix formulas
and by (4).

## 5. Full-rank and nonplanarity tests

The exact modular calculation [vertical_57.py](vertical_57.py) uses coordinates
$z$ in the order
$$
 (r,a,b,c),\quad\text{the seven fourteen controls},\quad
 (a_1,b_1,a_2,b_2),\quad \alpha,\beta,\quad f_1,g_1,\quad r_T,s_H
$$
of the suffix, in bases $(H,L,Q_e,X^2,X)$ for the four
input shifts and $(T,H,L,Q_e,X^2,X,1)$ for the terminal
shifts $f_1,g_1$. In chart 9 the seven controls use the
listed bases for $v,z$ in §1. Starting with 1 take 49
successive values of multiplication by 48271 modulo
2147483647, each reduced modulo 1009 for evaluation.
For chart 8 and chart 9 respectively the 49 by 49
determinants on rows 6 through 54 are 843 and 501 modulo
1009.

Along the lift at fixed $h$, the determinants with columns
$e,r,f$ and rows the Taylor coefficients of orders 1,2,3
in $d$ are 428 and 430 modulo 1009. The calculation packs
$d=X^{64}$ in a separate block of the polynomial, legitimate
since the output degree is 56. At successive orders through
three solve against the same 49 by 49 Jacobian to annul
the corresponding high entries. For (5) only its geometric
expansion through degree three is used. The script checks
that every assigned block vanishes. These are nonvanishing
tests over the rationals by ordinary reduction. No real sign
of a root is inferred from reduction.

They show that both limiting charts are dominant. For either
one, over a general $h$ every real preimage is regular
and has the stated second determinant nonzero, since the
exceptional source images have dimension below 49. The
modular witnesses lift to actual real choices of the base
parameters, giving nonempty open sets of such high blocks.
By the change of transverse coordinate the second determinant
implies
$$
                 r''(0)f'''(0)-r'''(0)f''(0)\ne0,                 \tag{7}
$$
with derivatives now in $e$. In both examples $r''(0)$
is nonzero too. In chart 9 this is the second row entry
284 up to a factor two. In chart 8 the first two rows of
$(e,r)$ are $(-1,427),(847,167)$ with nonzero determinant.
Thus this further guard may also be required over general
high blocks.

## 6. Whole cubic fibers from secants

Write $p_D(e)=f(e)-r(e)D$ on the passage with high block
fixed. For any two small $x<0<y$ the intercepted height
$$
                a_{x,y}(D)=\frac{y p_D(x)-x p_D(y)}{y-x}          \tag{8}
$$
is independent of $B$. For **every** $B$, $a_{x,y}(D)$
lies between the two values $xB+p_D(x),\,yB+p_D(y)$.
Every $A$ between $a_{x,y}(D)$ and $p_D(0)$ is therefore
covered by continuity of (1). If $A\ne p_D(0)$ a solution
uses nonzero $e$ and is genuine for all low coefficients.

Take the two pairs $(-s,s)$ and $(-s,2s)$ for small $s>0$.
For a function $p=p_D$ their differences from $p(0)$ are
$$
  \frac{s^2}{2}p''(0)+O(s^4),\qquad
             s^2p''(0)+\frac{s^3}{3}p'''(0)+O(s^4).
$$
The last two coefficient vectors as affine functions of $D$
are independent for small fixed $s$ by (7). Hence the larger
absolute difference is at least $c_h(1+|D|)$, by the inverse
norm of this fixed two-by-two matrix. Taking the interval
spanned by both and zero proves §1 for every $D$. The
estimates are uniform locally since the two determinants
stay nonzero and the chart varies analytically.
Finally take $D_0=f''(0)/r''(0)$. At this value the cubic
term is nonzero. The pairs $(-s,2s),(-2s,s)$ give strictly
opposite differences, and continue to do so on an open
interval of $D$. This proves the last assertion of §1.

In particular, every putative open gap for the eleven tilted
histories at such $h,D$ must avoid these intervals for
**every** regular real lift of either limiting chart.
The secant bound uses only vertical passages through the
two stated chart types. It does not assume that these
exhaust all singular passages or that their strips cover
the remaining quartic coordinates.

## 7. Exhaustion when only the prefix escapes

The two limiting charts also have a necessity property. Take
a real sequence of history 57 with finite limiting output,
$|t|\to\infty$ and $u/t\to r$. Suppose the suffix parameters
of (1) of TILT-WINDING-56 are bounded **when written in
convergent effective bases** after the fifth space. Here the
terminal operands are monic, the two exceptional high readouts
are absorbed as in that note, and the remaining readout uses
the convergent basis modulo $\Pi_5$. We do not assume bounded
coefficients of the first five actual products. At general
limiting $h$ either every low triple is already covered by
history 57 or the limiting vertical plane occurs in chart
8 or 9. Thus in the latter alternative the whole passage
and strip assertions apply to that very plane.

Indeed $V_3$ tends to $\Pi_3+\langle L\rangle$. Passing to
subsequences, let $V_4,V_5$ have limiting spaces as well.
If one contains $\Pi_5$, perturbing the final readout along
approximating vectors gives every low triple at the fixed
limiting $h$. Otherwise $X^4$ does not belong to the limiting
fourth space. As in [VERTICAL-56](VERTICAL-56.md) §1, with $R=[N^{1/4}]_+$,
$$
         V_5\subseteq V_4+\langle R,X^4\rangle.
$$
Indeed the correction $[H'/W]_+$ there has degree four
and the third space contains $\Pi_2$ and $Q_e$.
The right side converges without loss of dimension.
Consequently the fourteen persists as a monic centered
pivot in the limit, since the only other option would
give $X^4$ in the limiting fifth space.

If the limiting fourth pivot is at most seven, the same
dimension estimate as VERTICAL-56 §3 applies. At most
three parameters describe $V_4^\infty$, at most seven more
describe $V_5^\infty$, and the suffix contributes at most
38. This cannot supply the general 49-coordinate high block.
If the fourth pivot is eight the limiting bases belong to
chart 8. If it is nine write the fourth pivot after reduction
in the moving basis as
$$
                 H=X^9+jX^8+aX^7+bX^6+cX^4.
$$
All four coefficients stay bounded. In the second input
of the fifth product use $L+\alpha Q_e+\beta X^2+\gamma X$,
where $L=X^5-(u/t)X^4$ uses the current ratio.
Centering forces $j=u/t-e\alpha$. The first input can
be $H+mL+nQ_e+iX^2+lX$, since constants change the
product only modulo the fourth space. Write $S$ for the
reduced fourteen. Then $S_{12}=a-j^2+\alpha$, so $\alpha$
is bounded and $j\to r$. The limiting fourth space is of
chart 9 type. We still need the fifth product to persist.

Row 11 determines $\beta$. Row 10 gives $m$ affine in
$\gamma$ with coefficient $-1$. After removing the ninth
row by $H$, the eighth row determines $n$ with pivot
$1-2je$. Rows 7 and 6 determine $i,l$ with unit pivots.
These give $n,i$ affine and $l$ at most quadratic in
$\gamma$. Row 4 after the indicated reductions is at most
quadratic as well. The term $l\gamma$ has degree two in
the polynomial variable and is discarded. At $e=0$ the
coefficient of $\gamma^2$ in product minus $S$ at this
last test is
$$
                         2S_{12}-3a+6r^2 .                         \tag{8}
$$
For example at zero the coefficients of $\gamma$ in $n$
and of $\gamma^2$ in $l$ are $S_{12}-2a+5r^2$ and 1.
In the fourth row after adding $r$ times the fifth row,
the quadratic coefficient is the sum of that first
coefficient and $\alpha=S_{12}-a+r^2$.
If (8) vanishes in the limit, the at most $4+7$ parameters
of the two limiting spaces satisfy one additional proper
equation. The same suffix dimension bound excludes this
case over general $h$. Otherwise the roots $\gamma$ remain
bounded by the ordinary polynomial root bound. All the
other fifth-product parameters then stay bounded as well.
This gives chart 9, and boundedness of the normalized
suffix proves the assertion for the line data themselves.

## 8. A criterion from whole reciprocal-slope components

For any fixed $h,D$ take one connected component $\mathcal P$
of the closed generating line data with horizontal lines
removed. This may use all eleven tilted histories and all
their limiting lines. Write its coordinates as $(e,v)$
where the line is $A=eB+v$, including $e=0$ at vertical
lines. If $\mathcal P$ meets both signs of $e$, then
$$
 \bigcap_{B\in\mathbb R}\overline{\{eB+v:(e,v)\in\mathcal P\}}
    =\{a:(0,a)\in\overline{\operatorname{conv}}\mathcal P\} .       \tag{9}
$$
For the inclusion from left to right, separate a point
outside the closed convex hull. A separating linear
functional must have nonzero second coefficient since
both signs of the first coordinate occur. Divide by that
coefficient and use the corresponding value of $B$.
For the reverse inclusion, the map $(e,v)\mapsto eB+v$
has connected image, whose closure is a closed interval
containing the image of the closed convex hull. All the
finite endpoint values are available in the full closed
output image. The closure in each evaluated interval
allows a sequence in the component tending to a
horizontal end.

A useful unbounded consequence arises when $\mathcal P$
has ends $e\to-\infty,\ e\to+\infty$ tending respectively
to horizontal lines of finite heights $b_-,b_+$. Taking
the two arguments of a secant at $e=-s,+s$ gives intercept
$s(b_--b_+)/2+o(s)$. Such arguments exist for every
sufficiently large $s$ by continuity along the ends.
If the heights differ, the right side of (9) contains
an unbounded half-line, with the sign of $b_--b_+$.
It contains the intercept of **every** vertical line
of $\mathcal P$ as well. Components giving opposite
half-lines with overlapping endpoints suffice for the
whole low plane at this high block. This uses neither
a branch of the horizontal inverse problem nor a
single program valid throughout the strip.
