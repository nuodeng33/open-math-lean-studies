# Regular competitors on the two real walls at degree 44

Use the centered monic map $\Phi$ from CUBIC-LINE and either of
the two real boundary charts from COLLISION and SIGNATURE. Denote
the transverse parameter at index 23 by $\rho$, equal to $\kappa$
at the collision and to $\tau$ at the $X$ escape. Use the real
forms where the adjacent side $\rho>0$ consists of genuine real
programs. Thus at the collision both differences are real and at
the escape the other marked difference is real. The positions are
still distinct at the escape. We use real analytic charts across
the walls, while claiming realizability from those charts only
where $\rho>0$.

Write $H=X^8+uX^6+vX^5+b_4X^4+wX^3+b_2X^2+b_1X$ and
$T=HL$ with $L=X^4+dX^2+eX$. Leave the final readout
$sH+tT$ free. The wall base consists of every other parameter
except $\rho$, fixed with $\rho=0$. Generality removes only a
proper algebraic subset of this base, independently for each wall.
A regular competitor means an actual seven-product inverse with
invertible coefficient differential and with an inequivalent
third space even after a separate affine change of input.

**Theorem.** For every general real wall base the following hold.

* For each real $\beta$, all but finitely many lines in the
  readout plane parallel to $T+\beta H$ contain an open interval
  of wall outputs with regular competitors. Along each of these
  lines the five-degree determinant has a positive odd number of
  distinct real roots. A one-sided interval at each of those
  roots supplies such competitors.
* There is a **fixed bounded interval** $I$ of positive length
  and constants $C,\epsilon>0$ such that every wall output
  $Y(s,t)$ with $|s|>C,\ t\in I$ has a regular competitor.
  This same real branch at the two ends persists for every
  target $Y(s,t)+b X^3$ with $|b|<\epsilon$. On one side of
  $b=0$ two regular genuine real inverses with inequivalent
  third spaces coexist. The conclusion holds in open sets of
  the full target, with uniform thickness in the coordinates
  specified in §3. The low readouts on $1,X,X^2,X^4$ are
  completely unrestricted.

In particular the general real wall fibers themselves cannot
be entire exposed boundaries of a gap for the union of all
programs. The result does not guarantee compensation at every
point of either wall or on an arbitrary fixed cubic line.

## 1. A fold on a boundary

Let $z$ denote the parameters of either chart, $J=D\Phi$ and
$\Delta=\det J$. Write $e_i$ for the basis vector at zero-based
index $i$. Put
$$
 n=\operatorname{adj}(J)e_3,\qquad
 k=e_{23}^{\mathsf T}\operatorname{adj}(J),\qquad
 B=k D^2\Phi[n,n]/2 .
$$
Suppose $\Delta=0$, $n_{23}=k_3\ne0$ and $B\ne0$ at a wall point.
Keep a scalar parameter $t$ varying along a readout line on which
the determinant has a simple root there. Locally one can prescribe
$\rho$ and all outputs except row 3 as analytic coordinates,
since the corresponding minor is $n_{23}$. For the noncubic
outputs of the wall line, let $f(\rho,t)$ be the row-3 residual
relative to the wall output. Then $f(0,t)=0$. At the chosen point
$f_\rho=0,\ f_{\rho\rho}\ne0$ by the kernel formulas. Indeed at
fixed noncubic outputs the parameter derivative in $\rho$ is
$n/n_{23}$ at that point. Also $f_{\rho t}\ne0$, because
$f_\rho(0,t)$ equals the full determinant divided by the nonzero
minor, up to the fixed sign of the row order.

Divide $f$ by $\rho$ analytically. The implicit function theorem
gives a second root $\rho'(t)$ through zero with nonzero derivative.
On one side it is strictly positive and its coefficient map is
regular. On a sufficiently small closed subinterval of that side
the root persists under both signs of small cubic changes. The first
root is also regular as an inverse in the extended chart on this
subinterval. Perturbing the cubic toward its $\rho>0$ side gives
two actual regular inverses.

The function $\mathcal J=v^2/u^3$ is an invariant of the third
space up to affine changes by PREFIX-ORBIT §1. If
$$
                 uv(2u n_3-3v n_2)\ne0,                            \tag{1}
$$
then the two roots give different $\mathcal J$ near the fold,
since their first-order separation is along the kernel. In
particular they cannot be two orderings or basis choices of the
same inverse.

## 2. Every general finite readout line

On the $(s,t)$ plane the determinant has the form
$$
        a(t)s^2+b(t)s+c(t),\qquad \deg(a,b,c)\le(1,3,5) .
$$
Here is the degree count for both charts. Eliminate the top
rows $42,41,39$ using the prefix entries $d,e,w$. This change is
invertible by the top formulas in COLLISION, valid for both charts.
Only five remaining columns involve $s,t$, namely those on
$u,v,b_4,b_2,b_1$. Modulo the final readout space, only the first
two contain $s$. Both of their $s$ directions and all three
$t$ directions on $b_4,b_2,b_1$ lie in the three-dimensional
span of $X^3,X^5,X^6$, since one may subtract $H$ from $LX^4$.
At most three of those directions can enter a determinant term,
giving the bounds.

In both charts $c(t)$ has degree five at a general base. Along
$s=0$ it is squarefree and coprime to $k_3,B,2u n_3-3v n_2$
by §4. Consequently the bad points on the critical curve are
finite for each general base. For details, a component of
$\Delta=0$ cannot be supported on an exceptional fixed $s$, as
the coefficient of $t^5$ is constant and nonzero. A common
component with any tested polynomial would give a positive-degree
common factor in $t$, which can be taken monic since $\Delta$ is
monic up to a constant. It would survive at $s=0$, contrary to
the tests. The same reasoning with $\partial_t\Delta$ gives
squarefreeness.

On $s=s_0+\beta t$ the leading $t^5$ coefficient is unchanged.
For any fixed $\beta$ only finitely many lines in that parallel
family meet a bad point. Nor can a component be a line in the
family. In the coordinates $(s_0,t)$ the determinant remains
squarefree with constant nonzero $t^5$ coefficient, so its
discriminant in $t$ is nonzero as a polynomial in $s_0$.
Off the finite exclusions there is a positive odd number of
real roots and all satisfy §1. This proves the first assertion.

## 3. A competitor uniformly at both ends of the octic readout

Use $H_*=X^8+uX^6+vX^5+wX^3$ in the readout, with the other
three low coefficients absorbed into free readouts. The four
free output entries $0,1,2,4$ can be prescribed independently
throughout. Let $g$ be the full output with $s=0$ and the
specified $t$, for now including parameters off the wall. The
top coefficients $y_{42},y_{41},y_{39}$ fix the head relation
$$
 W(u,v)=\tfrac73uv-\tfrac13(y_{41}u+y_{42}v)
              +y_{39}/4-y_{42}y_{41}/6,\qquad w=W(u,v).
$$
On $Y_8\ne0$ change target coordinates by
$$
 \eta=1/Y_8,\quad a=Y_6/Y_8,\quad b=Y_5/Y_8,\quad
                  c=Y_3-Y_8 W(a,b) .                               \tag{2}
$$
These replace rows $8,6,5,3$ respectively, with other rows
unchanged. Use $\eta$ in place of the source variable $s$,
so $s=1/\eta-g_8$. The chart extends analytically to $\eta=0$:
$$
 \begin{aligned}
   P&=g_6-u g_8,\qquad Q=g_5-v g_8,\\
   a&=u+\eta P,\qquad b=v+\eta Q,\\
   c&=g_3-wg_8-(v-e)P-(u-d)Q-\tfrac73\eta PQ.
 \end{aligned}                                                     \tag{3}
$$
In fact $W_u=v-e,\ W_v=u-d$ at the actual prefix by the top
relations. Changing only the ordinary cubic coefficient changes
only $c$, with the same slope one.

At $\eta=0$ the two upper octic entries are themselves output
coordinates. The determinant of (3) together with the unchanged
rows is affine in $t$. Indeed eliminate $u,v,d,e,w$ with the two
new rows and the original three head rows. Variations of $T$
from $b_4,b_2,b_1$ reduce modulo the four lowest free readouts
to a single direction after (2). The variations of $LX^4,LX^2,LX$
are supported in $8,6,5,3$ modulo those readouts. Only the
$c$ coordinate can vary there. No other column involves $t$.
The slot $\eta$ contributes an identity pivot and may be held
at zero when testing both rank and fold.

By §4 this affine determinant has nonzero slope at a general
wall base. Its unique root $t_*$ is real, and the conditions of
§1 at this root hold with row 3 denoting $c$. The fold therefore
gives a competing root on an interval of $t$ at $\eta=0$.
On a compact interval of positive length strictly inside the
chosen side, both extended inverses are regular and the second
has $\rho'>0$ bounded away from zero. The inverse functions
persist for all sufficiently small $|\eta|$ and all sufficiently
small changes in the coordinates (2) and the remaining target
rows. This follows by local inversion and compactness, shrinking
the interval if needed to use a single inverse neighborhood.
For the original readout line, $\eta=(s+g_8)^{-1}$ tends uniformly
to zero on that interval as $|s|$ grows. For nonzero $\eta$ the
coordinate substitutions are invertible and the competing branch
is thus an actual regular program. Uniform thickness refers to
the new coordinates. In the original coordinates the cubic
allowance is still uniform, but a fixed independent width in
all three high head entries is not claimed.

It remains to distinguish the third spaces. At $\eta=0$ the
two roots have the same $u,v$. The difference of their $\mathcal J$
values is divisible by $\eta$ analytically, since they solve
the same rows $a,b$. For nonzero $\eta$ the formula
$$
       (u,v)=(a-\eta P,b-\eta Q)
$$
shows that their difference in $\mathcal J$, divided by $\eta$,
extends at zero to the difference of
$(v/u^4)(-2uQ+3vP)$ on the two roots. In comparing the two
solutions near the fold at $\eta=0$ the leading separation is
the derivative of this last function along the fold kernel.
Normalize the kernel vector $n$ to $n_{23}=1$. Since
$n_2=n_3=0$ in this chart the required nonvanishing is
$$
                 -2u\,d g_5[n]+3v\,d g_6[n]-uv\,d g_8[n]\ne0.      \tag{4}
$$
Section 4 verifies it. Shrink the interval on the positive
side to make the divided difference bounded away from zero.
This proves inequivalence for both signs of $\eta$ and under
the stated small perturbations, completing the theorem.

## 4. Generic arithmetic checks

Use [wall_planes.py](wall_planes.py) and
[wall_infinity.py](wall_infinity.py) with assertions enabled.
They require only the standard library and the modules of
COLLISION and INVERSE-JET. The chosen points are
$\mathrm{newpoint}(43)$ modulo 1009 with slot 23 set to zero
in the respective charts.

For §2 the coordinate $t$ in the checks is an increment in
slot 37 from that point. Translating both readout coordinates
by these fixed starting values does not affect the argument.
The determinant coefficient lists in ascending order are
$$
   (435,398,151,270,155,256),\qquad
   (869,208,516,745,158,21).
$$
Each is coprime to its derivative, the adjugate guard, the fold
coefficient and the separation guard. At fixed $t$ the Jacobian
and directional second coefficient are computed by interpolation
of degree at most eleven along the parameter direction. At the
escape first interpolate the numerator, then divide the Taylor
series by the linear denominator $2z_{22}$. Along $t$ just eight
prefix columns change. Thus the adjugate entries have degree at
most eight, and the scalar fold coefficient has degree at most
$8+2\cdot8+1=25$. [Replay](wall-planes-replay.txt).

For §3 set the octic readout to zero, let $t$ equal slot 37,
and use the restricted chart at $\eta=0$ with a dummy identity
coordinate for $\eta$. Its numerator has degree at most thirteen
by (3). At the two test points the constant, slope and root of
the determinant are $(237,610,782)$ and $(383,692,937)$ respectively.
The code replaces row 3 of the Jacobian at the root by the row
selecting coordinate 23 and inverts. Solving for right and left
kernels with $n_{23}=k_3=1$ gives $k D^2\Phi[n,n]/2$ equal to
825 and 71, and (4) equal to 876 and 166.
[Replay](wall-infinity-replay.txt).
All these nonzero minors, coprimality assertions, and evaluations
at the rationally determined root are open conditions and lift
to characteristic zero. Both real parameter spaces used here
are Zariski dense in their complexifications.
