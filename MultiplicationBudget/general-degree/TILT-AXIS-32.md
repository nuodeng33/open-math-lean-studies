# Stable real six-product solutions along the limiting square family

Use the notation and rows (4)–(9) of [NEGATIVE-A-32](NEGATIVE-A-32.md)
and the constant-shift identity of [SQUARE-SIGNED-32-AUDIT §1](SQUARE-SIGNED-32-AUDIT.md).
The unknown rescaling is included among the gate coordinates.

**Theorem.** In the nilpotent table $U^4=0$, take the normalized target
$S^2+R$ with
$$
 S=l^4+d t^4+U^3(3l^2/2+t^2),\qquad R=\zeta t^6U^3,\qquad
 0\le d\le 1/3,\quad -2d\le\zeta\le0 .
$$
Each point of this closed parameter region has a real A solution with
$t>0$, nonzero guards and nonzero local degree. All sufficiently small
normalized perturbations are covered by actual A programs when the
physical multiplication table is sufficiently close to the limit.
A finite subcover gives uniformity on this compact region.

This is the case $A=B=b=w=x=y=0,\ c>0$ of
[SQUARE-ZERO-32 §1](SQUARE-ZERO-32.md), after setting
$d=D/c^2,\ \zeta=z/c^3$ and replacing the old t with $t/\sqrt c$.
The uniformity concerns the normalized coordinates. No genericity
exclusions are made, including at $\zeta=d=0$.

## 1. Two scalar residuals

Write $u=t^2>0$ and reserve d for the normalized center, using
$d_g$ for the second-layer variable of NEGATIVE-A-32. Denote the
gate parameter called A there by $V_g$. Keep
$$
 H=2g-2j^2-1,\quad r=\frac{j(4j^2+3)}H,\quad
 \nu=\frac{6j^2+3/2-r^2}H,\quad C=f^3,\quad G=fd_g.
$$
For each $j\ge1$ equation (7) there has one simple branch
$-1<g_-(j)<0$ and one simple branch $g_+(j)>j^2+1/2$.
In fact the quartic F has positive leading coefficient. Its signs at
$-1,0,j^2+1/2$ are respectively $+,-,-$, and the discriminant in g
has all coefficients negative after the substitution $j=1+v$.
Hence exactly two real roots occur and $H,r$ are nonzero.

Set $W=rf,\ V_g=rd_g+\nu f^2$ as in that reduction.
The determinant K of rows 1 and 3 of (9) in columns $C,G$ is negative
on both branches. Solve those rows first. On the result let
$$
 \begin{aligned}
  W V_g &= r^2 G+r\nu C=:P_W,\qquad T=3/2+12G,\\
  L_0&=-jT-2C,\qquad n=L_0-4(2rG+\nu C),\\
  P^0&=g^2-(2j^2+1)g-j^2/2+1/8,\qquad P_*=P^0-du^2,\\
  \mu&=\frac{-8g^3+6g^2-(8j^4+18j^2+1)g+4j^4+j^2}{j(4j^2+3)} .
 \end{aligned}
$$
The remaining two residuals in the order **four, two** are
$$
 \begin{aligned}
 B&=b_0+b_2u+r\zeta u^3,\\
 L&=a_0+a_2u+du^2(n_0+n_2u)=2\mu P_W-nP_* .
 \end{aligned}                                                       \tag{1}
$$
Here $n=n_0+n_2u$. The entries $C,G,P_W$ are affine in u as well.
The letters $b_i,a_i,n_i$ denote branch-dependent coefficients, obtained
from the constant and c columns after row elimination. For the second
identity use $B_*=\mu W,\ A_*=\mu V_g$ on the quartic and
the shift $P^0\mapsto P^0-du^2$.
The two guards (6) in NEGATIVE-A-32, multiplied by $2P_W$, equal
$$
             D_1=2P_W T+nL_0,\qquad D_2=2P_W T+2nL_0+n^2 .             \tag{2}
$$

## 2. Negative last label

Take $\zeta<0$ and work on $g_+$. For all $j\ge1$ the verified signs are
$$
 b_0>0,\quad b_2>128r/3,\quad r>0,\quad\mu<0 .
$$
The constant and linear coefficients in u of each of $C,P_W,n$
are positive. Each coefficient of $D_1,D_2$ as quadratics in $u-8$
is positive. The verification is described in §4.

There is a unique positive root $u(j)$ of B. Its derivative pivot is
$B_u=-2b_2-3b_0/u<0$. At this root
$$
       u^2=\frac{b_2+b_0/u}{r|\zeta|}
        >\frac{128}{3|\zeta|}\ge64.
$$
In particular both guards are nonzero. At $j=1$ we have
$$
             b_2>112r,\qquad a_i+56n_i>0\quad(i=0,2).
$$
As $|\zeta|\le2d$, it follows that $du^2>56$ and $L(1,u(1))>0$.

At infinity, $g_+/j^2$ tends to the positive root $\gamma\in(3,4)$ of
$3\gamma^3-9\gamma^2-\gamma-1=0$. Indeed the leading form of
$F(j^2,j^2\gamma)/j^{10}$ is 64 times $\gamma$ times this cubic.
The positive root is simple and comes from the unique large branch.
The following entries denote the power of j and the sign of its
nonzero leading coefficient.

| Coefficient | $b_0$ | $b_2$ | $r$ | $a_0$ | $a_2$ | $n_0$ | $n_2$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Power | 5 | 3 | 1 | 5 | 3 | 1 | −1 |
| Sign | + | + | + | − | − | + | + |

With $u=j^{4/3}v$, $B/j^5$ tends to a positive constant minus
a positive multiple of $v^3$. Thus $u(j)/j^{4/3}$ tends to a
positive constant for each fixed $\zeta<0$. In L the term $a_0$
dominates as all other terms are $o(j^5)$. Consequently L is negative
at some finite right endpoint. There is a sign-changing intersection
on this compact arc. At every intersection $P_*=2\mu P_W/n<0$.

## 3. Zero last label

Use $g_-$ on $1\le j\le2$. Then $b_0<0<b_2$, $\mu>0$, so
$B=0$ has the unique positive solution $u=-b_0/b_2$, with nonzero
pivot. At this solution throughout the interval one has
$$
 C>0,\quad n<0,\quad P^0-u^2/3>0,\quad D_1<0,\quad D_2<0 .
$$
In particular $P_*>0$ for the entire d range. At each of
$d=0,1/3$ the sign of L is positive at $j=1$ and negative at $j=2$.
The same holds for intermediate d by affinity. At every intersection,
$P_W=nP_*/(2\mu)<0$, so both true guards are nonzero by (2).

## 4. Exact certificates and persistence

Run `python -B tilt_axis32.py` with SymPy and python-flint beside
[square_signed32_check.py](square_signed32_check.py) and its dependency
[negative_a32_check.py](negative_a32_check.py).
The [script](tilt_axis32.py) and [replay](tilt-axis32-replay.txt)
use exact rational arithmetic throughout.

In the code the cleared determinant is $\mathcal K=H^8K$.
The coefficients of $B,\ L|_{d=0},\ n$ have denominators
$\mathcal K H^5,\mathcal K H^4,\mathcal K H^3$ respectively.
For $C,G$ the denominator is $\mathcal K$ and for $P_W$ it is
$\mathcal K H^4$. Formula (2) is cleared with the positive factors
$\mathcal K^2H^4,\mathcal K^2H^6$. Substituting $u=-b_0/b_2$ into
each quadratic also multiplies by a nonzero square. These clearings
are used only after excluding determinant and H zeros.

For each listed numerator remove factors H and take its resultant
in g with F. Substitute $j=1+v$. In all 22 tests every coefficient
of the transformed resultant has the same strict sign. Thus no tested
quantity vanishes for $j\ge1$. The replay gives the signed degrees
in the following groups, where the sign belongs to the resultant.

| Tests | Signed degrees |
|---|---|
| $\mathcal K$, numerator of $\mu$ | $-66,-28$ |
| $b_0,b_2,3b_2-128r$ | $-96,90,90$ |
| Constant and linear coefficients of $C,P_W,n$ | $38,-34,-70,64,-66,60$ |
| $C,n,3P^0-u^2$ at $u=-b_0/b_2$ | $130,156,198$ |
| Coefficients in $u-8$ of $D_1,D_2$ | $-136,-130,114,-136,-130,-124$ |
| $D_1,D_2$ at $u=-b_0/b_2$ | $316,-316$ |

The signs on each branch therefore follow from $j=1$.
At both finite endpoints the script isolates the two real roots of F,
reduces the tested polynomial modulo the specialized F, and checks
the remainder has no root in the isolating interval before reading
its sign. For the table at infinity it gives g weight two and j weight
one. The highest terms in each numerator and denominator, evaluated
at $j=1$ and reduced modulo the cubic for $\gamma$, have nonzero
coefficients of one sign. This gives the indicated powers without
a numerical root approximation.

Finally along either arc solve six rows locally, leaving j as a
parameter. The pivots are the pair H for $W,V_g$, the simple branch
of F with multiplier $f^3/(2H^3)$, the two-row determinant K, and
$B_u$ with the change $u=t^2$ at $t>0$. The coordinate change
$(f,d_g)\mapsto(C,G)$ has determinant $3C\ne0$.
These are invertible changes between the six equations and the
direct rows $\pi_9,\pi_{10},WA_*-V_gB_*,(R_0)_{11},\pi_7,WU_*-nB_*$
near the intersections. In particular dividing by f is harmless.
The remaining scalar L on this arc is real analytic, has opposite
endpoint signs and has an isolated sign-changing zero. Its local
degree is nonzero. No simplicity of that last zero is needed.

Restrict to a short closed subarc surrounding that zero with the
remaining residual nonzero of opposite signs at its ends. All guard
values and $WV_g n$ stay nonzero there after shrinking the arc.
By the implicit function theorem the six rows remain solvable along
this short arc under sufficiently small perturbations of the normalized
target and physical table. Continuity preserves the endpoint signs
and guards. The intermediate value theorem and the program recovery
in NEGATIVE-A-32 §2 give actual real programs, including on a neighborhood
of every such physical target.

The right endpoint in §2 may increase as $\zeta\uparrow0$.
The separate proof in §3 supplies neighborhoods at $\zeta=0$.
Compactness of the closed parameter triangle then gives the asserted
finite subcover, with positive scales in a compact subset of $(0,\infty)$.
This is a local statement for that family and gives no density theorem
at arbitrary centers.
