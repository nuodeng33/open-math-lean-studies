# End signs on the actual ordered curves of histories 56 and 57

Use the high block $h=(N_6,\ldots,N_{54})$ and low variables
$(D,A,B)=(N_5,N_4,N_3)$ of a monic centered degree-56 output,
ignoring $\Pi_2$. We give a sufficient test for covering **all**
$(A,B)$ simultaneously, and stronger winding tests uniform in $D$.
These use real curves of parameters of true programs, including
their real ends. No claim about passing the tests follows from
geometric monodromy alone.

## 1. Two ordered parameter maps

Both use
$$
 Q=X^4+tX^3,\quad L=X^5+uX^3,\qquad
                   V_3=\langle1,X,X^2,Q,L\rangle .
$$
These are true pivots for all real $t,u$ by [LOW-PLANE-56](LOW-PLANE-56.md).

For history 56 use the first twelve coordinates of LOW-PLANE-56
through its monic ten $H$ and centered fourteen $T$. In
particular the input coefficient $a$ for product four is a
real parameter and automatically supplies the correct sign
of its discriminant.

For history 57 use six initial coordinates $t,u,j,k,l,m$
and set
$$
 H=X^9+jX^8+kX^7+lX^6+mX^3,\qquad
 T=(H+v_L L+v_Q Q+v_2 X^2+v_1 X)(L-jQ+p_2X^2+p_1X).
$$
This uses twelve coordinates as well. Indeed $H$ comes from
$(L+aQ+bX^2+cX)(Q+dX^2+eX)$ modulo $V_3$. Set
$a=j-t,\ d=k-u-2at$ and solve
$b+e=l-ad-(u+at)t$. The remaining cubic after reduction has
coefficient $d-u-t^2$ on $c$, using
$XQ=L+tQ-(u+t^2)X^3$. Thus any $m$ is allowed on this
nonzero guard. Even without the guard all these data are
limits of genuine prefixes by varying $k$.
The coefficient of $X^{13}$ in $T$ is zero.

Use the following common suffix.
$$
 \begin{gathered}
  U=\langle H,L,Q,X^2,X\rangle,\qquad V=U+\langle1,T\rangle,\\
  P_i=(T+a_i)(T+b_i),\quad a_i,b_i\in U,\qquad P=P_2-P_1,\\
  F=P_1+\alpha P+f,\quad G=P_1+\beta P+g,\qquad f,g\in V,\\
                    N^\circ=FG+rT+sH .                             \tag{1}
 \end{gathered}
$$
Here $P$ has cap $p=24$ or $23$, respectively. There are
$12+20+2+14+2=50$ parameters, with no square-root tests.
The last three nontrivial low slots in a full output satisfy
$$
      B=t A+uD+c,\qquad
       c=N^\circ_3-t N^\circ_4-uN^\circ_5 .                        \tag{2}
$$
All of each such plane is attained, with the limiting convention
above. At distinct terminal positions the coefficients of the
two possible high final readouts can be absorbed uniquely into
the constants of $F,G$, with the other old coordinates changed
triangularly. These charts cover the ordinary ordered histories
by the same normalization as [SCALAR-55](SCALAR-55.md) §1. More explicitly,
the two equal 14+14 gates use only the first five pivots.
Their ordinary reduced products are $P_i$ modulo $V$, since
removing constants in the operands changes a product by $V$.
Their difference has the displayed cap. The two final operands
are monic 28s and therefore have the displayed shifts.
Before the absorption of constants one can use zero constants
in both and a free last readout on $P_1,P$ as well.
Thus equality of the two terminal positions costs a parameter.
The fourth and fifth prefixes of 56 are covered by
LOW-PLANE-56 §1, those of 57 by the displayed formulas above.
Consequently (1) with the two final readouts added is dominant
by [EIGHT-FLAGS](EIGHT-FLAGS.md). The further exclusions do not change the
closures of the ordinary outputs.

On a general high block even at a **finite singular**
solution of (1), one has
$$
                            \alpha\ne\beta.                        \tag{3}
$$
Indeed equality would give $J=(F-G)/2\in V$,
with degree at most 14 and zero row 13. Writing $M=(F+G)/2$
gives $N^\circ=M^2-J^2+rT+sH$ and hence
$\operatorname{res}\sqrt{N^\circ}=0$, since $M$ is centered.
This test uses only the prescribed high data from row 27
upwards and fails generically. Consequently the two terminal
orders cannot switch at any finite point of the parameter
curve. No claim is made that $P_p$ stays nonzero there.

## 2. The real circles and their signs

Freeze general $h$. In each chart the fiber of the 49 high
coefficients in the 50 variables is a smooth algebraic curve,
possibly disconnected. Use the smooth projective models of the
geometric components, retaining the real circles. Equivalently
one may work component by component on the normalization of the
projective closure. Smoothness of the affine fiber is by generic
smoothness or the rank test and removal of critical values.
Its components contributing to a general $h$ do not lie in any
of the ordinary exclusions. This follows by the dimension bound
on a proper source subset, fiber dimension and dominance.
In particular $t$ is not constant on a component, by
[QUARTIC-MONODROMY](QUARTIC-MONODROMY.md) (1). Every real point of the resulting circles
is approachable by real points of the affine ordinary charts
**with this same $h$**, since only finitely many points on a
circle have been removed. This last property is why the test
uses actual ordered parameters.

Extend the rational map
$$
              \ell=[T_0:U_0:C_0:W_0]=[t:u:c:1]
$$
over the smooth complete curves. The subscript-zero letters
are homogeneous coordinates and $T_0$ is unrelated to the
fourteen in §1. Each finite target satisfying
$$
                    T_0 A+U_0 D+C_0-W_0 B=0                       \tag{4}
$$
at any point of a real circle belongs to the appropriate
closure. Indeed except at $[0:0:1:0]$, which has no finite
solutions, (4) is a nondegenerate plane with real approximants
given by perpendicular projection to the nearby program planes.
This includes vertical planes from unbounded tilts. Conversely
on this general high block all limiting planes arise this way
if needed. Generic semialgebraic triviality of the joint
plane-data closure and its ordinary part gives the same
fiberwise closure over general high blocks. One can omit
this converse when using the sufficient tests below.

Fix a real circle and an orientation. Let $p_i$ be the zeros
of $T_0$ in cyclic order and $m_i$ their positive vanishing
orders, measured in any local regular homogeneous lift with
at least one nonvanishing coordinate. Define
$$
       L_i(D,B)=B W_0(p_i)-D U_0(p_i)-C_0(p_i),\qquad
                    A_{D,B}=\frac{B W_0-D U_0-C_0}{T_0}.
$$
If any $L_i=0$, all $A$ work. Otherwise write
$s_i(D,B)$ for the outgoing sign of $A_{D,B}$ at $p_i$.
It is the sign of the affine form $L_i$ divided by the
leading coefficient of $T_0$ in an oriented local coordinate.
This ratio is independent of the chosen lift.

A necessary condition for **any** missing $A$ at $(D,B)$ is
$$
                 s_i(D,B)=(-1)^{m_{i+1}}s_{i+1}(D,B)
                             \quad\hbox{for every }i.              \tag{5}
$$
For the open arc between consecutive points $A_{D,B}$ is
continuous, with both endpoint limits infinite. Their signs
are precisely the two sides of (5). If opposite, every finite
$A$ occurs by the intermediate value theorem and (4).
The argument permits crossing $W_0=0$ at arbitrary intermediate
points. Such an escape where $T_0\ne0$ poses **no obstruction**
to connecting the two ends. If the sum of the $m_i$ on one
circle is odd, there is no possible choice of signs. This
last test is the mod-two degree of the map to the projective
line $[T_0:B W_0-D U_0-C_0]$, when defined throughout.

More generally (5) prescribes all signs up to a single global
choice on each circle with zeros. If even one zero maps to
$[0:0:1:0]$, its sign is fixed independently of $(D,B)$.
Then the possible misses in the entire $(D,B)$ plane are
confined to an intersection of strict affine half-planes.
A circle without such a point gives at most two possibilities.
A circle without zeros gives no restriction by this test.
At fixed $D$ each pinned circle restricts the projected
misses to a **single** open interval, possibly empty or
unbounded. All its finite endpoints arise at the actual or
limiting horizontal positions $t=0$ by
$B=u(p_i)D+c(p_i)$. If $W_0=0$ as well as $T_0=0$ but
$U_0\ne0$, the corresponding test restricts $D$ alone.
Thus omitted $B$ values must pass these simultaneous affine
tests even before testing the other nine tilted histories or
any horizontal one. They can be intersected with the sharper
cell-specific cuts in [PROJECTED-LOW-ENDS-56](PROJECTED-LOW-ENDS-56.md).

## 3. Known pinned circles for every general high block

For history 56 the two regular centers of LOW-PLANE-56 give
actual ends on these circles. For each center let $t_*,u_*$
be its two slope parameters, with $t_*$ positive at one
center and negative at the other. For large signed $r$ use
the centered target with entries $h_j/r^{56-j}$ for $j\ge6$
and low entries $(0,0,1)$ in the order $(D,A,B)$.
Lift by the regular inverse germ at that center, choose its
two actual products in a fixed order and make the change to
(1). The distinct terminal positions needed in that change
are guaranteed by $z_{32}-z_{40}>1$ and $z_{31}>1/2$ there.
Apply the signed dilation $X\mapsto X/r$ with the respective
powers of $r$ at each pivot. The resulting affine parameters
in (1) are meromorphic in $1/r$ with fixed high block $h$.
Indeed in ordered product coordinates the dilation simply
multiplies each input shift by its integer power of $r$.
The low readouts in (1) have no effect on the plane data.
We obtain
$$
 t=r(t_*+O(r^{-2})),\quad u=r^2(u_*+O(r^{-2})),\qquad c=r^{53}.
$$
On the normalized projective curve this is one real point
with its two real sides. For example the meromorphic germ
lifts to the normalization by the rational inverse away from
finitely many points, then extends at the center by cancelling
a common order in homogeneous coordinates. The parameter $1/r$
has local multiplicity one since $t$ has a simple pole.
In the lift $C_0=1$ the zero $T_0=t/c$ has exact order 52.
In particular the pinned sign in (5) is
$$
             s_*=-\operatorname{sgn}t_*,
                  \qquad A_{D,B}\sim-r^{52}/t_* .                  \tag{6}
$$
The two pinned points are distinct because their signs differ.

Consequently if these two ends are on the same real circle
and on **either** intervening arc the number of odd-order
zeros of $T_0$ is even, all triples $(D,A,B)$ at this
high block belong to the closure of history 56. This follows
by multiplying (5) along that arc. The same conclusion holds
on finding any incompatible signs at pinned points, including
ones from previously unknown escapes. A possible omission
requires different circles or **oddly many** such reversals
on both arcs. Even when the two ends are on separate circles,
their resulting half-plane tests must hold together by §2.

## 4. What the affine components would have to do

A related restriction uses only the real ends of the **affine**
ordered parameter curves, without thresholds in $D,B$. If a
single connected affine component carries an end with
$c\to+\infty$ and an end with $c\to-\infty$, both satisfying
$|t|+|u|=o(|c|)$, all triples are covered. Indeed on that
component $c+tA+uD-B$ has opposite signs for every fixed
target. These ends can be from either known center on
one side or any other dominated pole. The signs in (3) must
agree for ends connected in this way.

Thus in any putative gap the affine components issuing from
the two sides of a pinned point in (6) are different. Each
of these affine branches has a second end since it is an open
interval in a smooth compact circle. A second end dominated
by $c$ must have the **same** sign of $c$ as the first end.
A second end with $|t|+|u|$ unbounded and dominating or comparable to
$|c|$ supplies an actual vertical limiting plane (4), and
ordinary continuation of $A_{D,B}$ through that end is
available unless $T_0=0$. A bounded plane limit also gives
(4), even for unbounded earlier parameters. The remaining
issue is to force an incompatible sign chain or rule out
all the surviving intervals over general high blocks.

## 5. Parity at infinite slope and signed secants

In the presence of a gap, on each normalized real circle
the sum of the pole orders of the affine triple $(t,u,c)$,
using the largest order at each pole, must be even. Indeed
these are exactly the vanishing orders of $W_0$. Their sum
has the same parity as that of the $m_i$ by the sign changes
of the meromorphic ratio $W_0/T_0$ on the circle. Thus every
circle through a known pole of order 53 in §3 would have
another odd pole. The regular vertical passages in [VERTICAL-57](VERTICAL-57.md)
have simple poles since $1/t$ is a local parameter and both
other entries of the triple have at most simple poles there.

If a circle has a fixed sign at a pole as in §2, apply (5).
On an arc between consecutive zeros of $T_0$ put $e=W_0/T_0$
and $v=-(C_0+D U_0)/T_0$. At a missing point the sign of
$eB+v-A$ on the whole arc must be $s_i$. Consequently for
any two points $p,q$ of the arc with $e_p<0<e_q$ one has
$$
      s_i\left(\frac{e_qv_p-e_pv_q}{e_q-e_p}-A\right)>0 .
$$
This follows by the positive convex combination cancelling
$B$. Thus there are strict affine cuts in $(D,A)$ in addition
to the cuts in $(D,B)$, with no separate orientation choices.
These hold even when $W_0$ vanishes between $p,q$. For the
regular passages of VERTICAL-57 two secants already improve
the cut at the vertical point by an amount at least
$c_h(1+|D|)$ on one of the two sides. [VERTICAL-FIRST](VERTICAL-FIRST.md)
gives an improvement on both sides using different histories.
