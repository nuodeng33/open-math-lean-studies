# A scalar correction at six products and at seven products

This gives **two independent criteria** in the real same-degree
model. Neither assumes any inequality relating different budgets.

* For six products test three curves attached to a degree-32 target.
* For seven products test a curve attached to a degree-44 target.
  Two choices of the curve work separately.

The parameter on ordinary arcs is $u$, the sixth coefficient of the
monic octic after centering. The scalar tested is the coefficient
$\tau$ of one additional product $HX$ inside the circuit.
The test uses all coefficients of the given target.

**Finite slices and zeros.** For a general centered monic $Y$, in
each model below and at **every** real or complex $u$, the corrected
system has only finitely many solutions. At any genuine program in
these charts the correction is a simple zero as a function of $u$.
Section 3 counts such programs by strict sign changes on real arcs.
For the six-product maximum to be 32 it is necessary and sufficient
that every general real $Y$ of degree 32 have such a change in at
least one of A, B and C. For the seven-product maximum to be 44 use
every general real $Y$ of degree 44 and just D, or just E.

**Guaranteed real ends.** For each of the five models, every real
target of the corresponding degree and every sufficiently large
$|u|$ of **either** sign, there are regular solutions with all four
combinations of signs of $h$ and $\tau$. Equivalently on these ends
one may prescribe either sign of $u$ and of $h$ for every sufficiently
large $|\tau|$ of either sign. In particular fixing the sign of the
prefix determinant does not impose a sign on the correction.

The guaranteed ends alone do not prove the requisite sign change.
Two opposite signs on different connected components need not give a
zero. A nonzero correction uses an additional product in this
construction. It does not establish the original cost.

## 1. Exact charts and the correction

Use $H,L,T,E,V_8,V,h$ from [the six-product systems](WEAK-SIX.md).
They are available with four products, since the octic can be made
as in [CUBIC-LINE §1](CUBIC-LINE.md#1-the-real-programs).
Superscript $+$ means zero constant term. Each occurrence of a space
in the formulas below denotes an independent free element of it.
Write $W\in V$ and $J\in T+V_8^+$.

| Test | $M$ | $N$ | $Y$ |
| --- | --- | --- | --- |
| A | $J\phi+V+\tau HX$ | $V^+$ | $M^2-N^2+W$ |
| B | $J(H+E^+)+V^++\tau HX$ | $T+V_8$ | $MN+W$ |
| C | $J(T+V_8^+)+V^++\tau HX$ | $H+E$ | $MN+W$ |

In A take $\phi\in X^4+\langle X^2,X\rangle$ and require the
coefficient of $T$ in $N$ to be nonzero. In all five models keep
$h\ne0$ on the ordinary locus.

For D and E put $R\in H+E^+$, $P,Q\in V_8^+$, $\kappa>0$, and
$$
 A_0=J^2-P^2+\kappa(R^2-Q^2),\qquad B_0=JR-PQ .
$$
Use one of the two choices
$$
 \begin{array}{c|cc}
 & A_1 & B_1\\ \hline
 D & A_0+\tau HX & B_0\\
 E & A_0 & B_0+\tau HX
 \end{array}
 \qquad
 M=A_1+\beta B_1+V,\quad N=B_1+V,\quad Y=MN+W .
$$
Here $\beta$ is free. In particular in E the correction in $B_1$
appears **also** in $M$. Put $t=\sqrt\kappa$. The two original
products are
$$
                (J+P\pm t(R+Q))(J-P\pm t(R-Q)).
$$
Their half sum and their difference divided by $4t$ give $A_0,B_0$.
This is the real ordered parametrization of
[POLAR-LIFT §1](POLAR-LIFT.md#1-ordered-charts). At $\tau=0$ those
formulas and [the six-product classification](SYNTHESIS.md)
give all relevant programs for a general target. For nonzero $\tau$
one more product suffices in each formula.

## 2. Finiteness uniformly in the proposed coordinate

Let $r=32$ or $44$ as appropriate. The $r$ inputs, including
$\tau$, give $r-1$ rows $Y_0,\ldots,Y_{r-2}$ since the other two
coefficients are fixed to one and zero. Use the order of
[scalar_67.py](scalar_67.py), with $u$ in position 0 and $\tau$ in
position 14. Write $J_q$ for the determinant of the derivative
with the column of $q$ deleted, retaining the remaining input order.
In the field of order 65537 use the recurrence of
[WEAK-SIX §4](WEAK-SIX.md#4-exact-arithmetic-and-reproduction)
with seed 615 and then set $\tau=0$.

| Chart | $J_\tau$ | $J_u$ |
| --- | ---: | ---: |
| A | 53056 | 57326 |
| B | 21836 | 24001 |
| C | 47142 | 63889 |
| D | 13544 | 408 |
| E | 13544 | 28883 |

The script compares coefficient differentiation with independent
forward differences at integer steps 0 through 9. Degree nine
suffices even for total degree, since $J$ has degree at most two,
$A_0$ at most five, $B_0$ at most four and $M,N$ at most five
and four. [A second calculation](weak_six_check.py) includes the
three six-product tests over a different prime.

The polynomial map to $(u,Y)$ between irreducible affine spaces
of dimension $r$ is dominant by $J_u\ne0$. The constructible
locus of values where a fiber has positive dimension has dimension
at most $r-2$. Otherwise a nondense stratum would have preimage
of dimension $r$, impossible by irreducibility and dominance.
Its projection to $Y$ has proper algebraic closure. The same proof
works for the map to $(\tau,Y)$. Thus for each general $Y$ both
single-coordinate projections on the corrected curve have finite
fibers at **all** finite values. This argument does not require
properness.

On the genuine square source $\tau=0$ the two determinants in
each row are nonzero polynomials. All genuine inverses of a
general target avoid both zero sets by dimension. Consequently
every such inverse lies on a real analytic arc parametrized by $u$,
with
$$
                   \frac{d\tau}{du}=\frac{J_\tau}{J_u}\ne0 .
$$
Both deleted indices are even, giving the displayed cofactor sign.

## 3. Exact real test

At a general real $Y$ keep $J_u\ne0$ and the chart guards from §1.
Every connected component of this semialgebraic locus is the graph
of a real analytic function over an open interval in $u$. Indeed it
is a smooth real one-manifold, $u$ is a local coordinate, and a
circle is excluded because the coordinate would attain a maximum.
On an oriented open interval a nowhere-zero derivative has constant
sign. There are finitely many components. Cut each at the zeros
of $J_\tau$. They are finite by semialgebraicity and since a constant
$\tau$ on an arc is excluded by §2.

For each resulting interval $I$ let $\tau_I^-,\tau_I^+$ be the
one-sided limits within the interval, allowing infinite values. Then
the number of normalized real zero-correction solutions in that chart
with input order retained is
$$
          \sum_I \mathbf 1\{\tau_I^-<0<\tau_I^+
                             \ \text{or}\ \tau_I^+<0<\tau_I^-\}.
$$
Every genuine zero is interior to one interval by §2. On such an
interval $\tau$ is strictly monotone, proving the formula. A zero
limit at an omitted endpoint does not contribute. D and E count
the same genuine solutions and must be used separately.

To pass from this criterion to the boundary value recall that the
actual real image is semialgebraic. A dense semialgebraic image
contains all points outside a proper algebraic exceptional set,
since its complement then has lower dimension. Conversely those
points suffice for density. The [remaining degree alternatives](REAL-SPECTRA-67.md)
are independent at the two budgets.

## 4. Real tails with the signs prescribed independently

The [integer starts](scalar-seeds.txt) give four centers in each
chart. The first three fields are chart, $l=\pm1$ and $\rho=\pm1$.
Divide the remaining entries by $10^{39}$ in A and $10^{15}$
elsewhere. Use the ordinary prefix order
$u,v,z,h_4,h_2,h_1,d,e$ then the six readout coefficients
in $(T,H,X^4,X^2,X,1)$ order, then $\tau$ and the remaining
parameters in the order of the script.

[scalar_balls.py](scalar_balls.py) fixes $u=l$ and uses seven
Newton proposals at 420-bit precision for the target $X^r$.
These steps only choose the center $x_*$. For the remaining
coordinates let $\Psi$ denote the output vector below degree $r-1$.
On the closed maximum-norm box of radius $2^{-110}$ about $x_*$
the real ball calculation proves, for a fixed matrix $B$,
$$
 \|B\|_\infty<2^{52},\qquad
 \|B\Psi(x_*)\|_\infty<2^{-220},\qquad
 \|I-BD\Psi\|_\infty<1/4.
$$
Thus for **every** centered monic target in the box of radius
$2^{-166}$ about $X^r$, the map $x\mapsto x-B(\Psi(x)-y)$ is
a contraction into the parameter box. Indeed
$2^{-220}+2^{52-166}+2^{-110}/4<2^{-110}$. The certificate checks
$|\tau|>2^{-20}$ with positive sign, $l\rho h>2^{-6}$, the
remaining guards, and nonzero derivative in the fixed-$\tau$
description throughout each box. See the [replay](scalar-67-replay.txt).

For a fixed arbitrary $Y$ and any $|u|$ sufficiently large put
$s=|u|^{-1/2}$ and solve at $l=\operatorname{sgn}u$ for
$s^rY(X/s)$. Undo the scaling by sending each degree-$j$
ingredient to $s^{-j}P(sX)$. In the polar formulas assign degree
12 to $P$, 8 to $Q$ and weight 8 to $\kappa$. The weights of
$h$ and $\tau$ are five and $w$, respectively, with
$$
                   w_A=7,\quad w_B=w_E=11,\quad w_C=w_D=15 .
$$
The solution then has the prescribed $u$, $\operatorname{sgn}h=l\rho$
and positive $\tau$. To get negative $\tau$ use the construction
on $Y(-X)$ and reflect back, choosing the opposite $\rho$ because
both $h$ and $\tau$ change sign. Equivalently use the signed scale
$s$ of either sign. These branches are analytic in scale near zero
in the normalized coordinates, uniformly for bounded targets.
In particular on each end
$$
       \tau=C|u|^{w/2}\big(1+O(|u|^{-1})\big),\qquad C\ne0,
$$
since the centered output perturbation starts at order $s^2$.
The same branches give all large $|\tau|$ of the indicated sign
by monotonicity or continuity. No statement about passage between
two ends at finite $u$ follows from this scaling.
