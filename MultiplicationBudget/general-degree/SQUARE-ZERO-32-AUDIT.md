# The exceptional six-product shape on the zero pivot

Use the notation, membership test and guards of
[SQUARE-ZERO-32](SQUARE-ZERO-32.md). In particular
$$
 \alpha=At^2,\quad\eta=Bt^3,\quad\rho=Dt^4,\quad
 H=2(g-\alpha)-2j^2-1,\quad P(l)=l^4+Al^2+Bl+D.
$$
This note classifies the $H=0$ branch for general cubic directions,
with zero second layer, $f n\ne0$ and $t>0$. It also gives an
independent calculation of the zero-first-layer norm.

**Claim.** The only fixed triples $(A,B,D)$ for which this branch
can have a set of cubic labels with nonempty interior are
$$
             (A,B,D)=(-56s^2,42s^3,819s^4/2),\qquad s\ne0 .
$$
Conversely for each such triple the branch works for all labels
outside a proper algebraic subset and gives actual regular inverses
on radial neighborhoods. The uniqueness is limited to the specified
branch. Shapes outside the list can be attained by other branches.

## 1. Necessity

Write $r=W/f$, allowed since $f\ne0$. At $H=0$ the two upper
equations $\pi_9=\pi_{10}=0$ become
$$
   4j^3+(2\alpha+3)j+\eta=0,\qquad r^2=\alpha+6j^2+3/2 .
$$
Consequently $(t,j,r)$ has at most one free parameter. In the
original slot equations put
$$
 \alpha=r^2-6j^2-3/2,\quad \eta=-j(2r^2-8j^2),\quad
                  g=r^2-5j^2-1,\quad W=rf .
$$
The [slot calculation](square_zero32_audit.py) gives
$$
 \begin{aligned}
 \beta&=(1-2r^2)/4,\qquad \omega=4jr^2+3j+2r^3,\\
 A_*&=\beta d-\omega f^2,\qquad B_*=\beta f,\\
 4P_*&=-12j^4+4j^2r^2+6j^2-r^2-4\rho+1 .
 \end{aligned}
$$
The relation $W U_*=nB_*$ excludes $r=0$ since then
$B_*=f/4\ne0$. Together with $V U_*=n A_*$ and $n\ne0$ it
implies $W A_*=V B_*$.

If $\beta\ne0$, set $C=f^3,\ G=fd$. The equation just obtained fixes
$fV=rG-r\omega C/\beta$. The last equation
$2r(\beta G-\omega C)=nP_*$ fixes $w$ when $P_*\ne0$, because the
slope of n is $-t^3/2$. If $P_*=0$ it fixes $G$ instead.
Hence in addition to $(t,j,r)$ we need at most four variables
from $C,G,b,c,w$. The remaining labels $x,y,z$ are obtained from
$(R_0)_{11}$, $\pi_7$ and $U_*=nB_*/W$ by triangular pivots
$t^4,t^5,t^6$. These images have dimension at most five in the
six labels and are semialgebraic. Thus only exceptional labels
can occur in this case.

For $\beta=0$ we have $r^2=1/2$. The proportionality relation
forces $\omega=5j+r=0$, and the last equation forces $P_*=0$.
The three pure entries are now exactly
$$
          (\alpha,\eta,\rho)=(-28/25,21r/125,819/5000).
$$
Substituting $s=r/(5t)$ gives the claimed family.
The converse uses [the three affine pivots and the two determinant
examples](SQUARE-ZERO-32.md), §7. The independent code checks
the full determinants again using the original univariate slot
reduction and division-free determinant computation. It includes
both signs of r.

## 2. Check on the other branch

The same script returns to $f=W=0$, keeps the second layer
arbitrary and computes the first two pairs of rows in (4) of
the cited paper by formal slot division. Their two horizontal
linearizations coincide, with derivative of their common determinant
in the last label equal to $-t^9L_a$. We verify the three equations
in (5) as identities after the change $q=t^{-2}$.

For the univariate test we construct the seven by seven Sylvester
matrix of $F$ and $Z^2-T^2L$ in a. Its determinant is evaluated by
the permutation expansion over the polynomial ring including q
and all center and direction parameters. After division by $q^2$
the degree is 13 with 1236 monomials and the stated leading and
constant terms. Exact Sturm counts at ten specializations give
respectively $4,3,0,1,2$ and $2,1,0,1,2$ positive roots. This
does not count all possible programs.

Run `python -B square_zero32_audit.py` with python-flint and SymPy.
The [replay](square-zero32-audit-replay.txt) uses the optional
square input to [negative_a32.py](negative_a32.py).
