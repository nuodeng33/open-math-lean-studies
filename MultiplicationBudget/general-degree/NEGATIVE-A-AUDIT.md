# Independent checks on the negative A branch

The [density theorem](NEGATIVE-A-32.md) uses the slots of [A-THIRD](../degree32/function-field-abc/DIRECT-MF-19/A-THIRD.md)
with all six second-layer coefficients zero. In this note $W$ denotes the
gate shift at slot 5, and the three nilpotent directions are $U,U^2,U^3$.
The six target labels are $p,m,w,u,v,z$. Write $K_0$ for the positive
gate parameter. The rows after normalization are
$$
 \pi_9,\quad \pi_{10},\quad W A_*-A B_*,\quad
 (R_0)_{11},\quad 2W A_*-m_0P_*,\quad \pi_7,\quad W U_*-m_0B_* .
$$
The check uses only real targets. The resulting local inverse applies at generic points of the stated
nilpotent family, then to real physical targets sufficiently close
in the **rescaled slot coordinates and multiplication table**. A fixed physical target
outside this regime need not have such an inverse.

## 1. Direct algebra in the nilpotent ring

Write $e=l-fU-dU^2$ and $a=fU+dU^2$. Then
$S=l^4+U^3(3l^2/2+bl+c)$ with $b=pt/2$, $c=mt^2/2$ after normalizing
$K_0=1$. The first two quotients before discarding free slots are
$$
 \begin{aligned}
 [S/e]_+&=l^3+al^2+(a^2+3U^3/2)l+(f^3+b)U^3,\\
 [S/e^2]_+&=l^2+2al+3a^2+3U^3/2 .
 \end{aligned}
$$
They give $T=3/2+12fd$ and $B=b+4f^3$ for the two high residues.
[The symbolic verifier](negative_a32_check.py) multiplies these expressions
back in $\mathbb Q[l,U]/(U^4)$, uses $l+3a$ for the third quotient,
and obtains the quotient by $S$ from the three leading coefficients
with one feedback term. This avoids a general triangular division
routine.

For every nonzero real $t$ take $s=\sqrt[3]t$ and scale $l,U$ by
$s^3,s^2$ in the sense of substituting $l/s^3,U/s^2$ and multiplying
the target by $s^{24}$. The weights of
$(j,g,f,W,d,A,b,c,\tau,R_{11},R_7,R_3,K_0)$ are
$(9,18,1,10,-1,8,3,6,9,12,15,18,6)$.
Here $-j$ is the gate variable $\ell$ and $\tau=R_{15}$.
The seven rows above have weights $(34,32,51,30,51,33,52)$.
The verifier checks every monomial before specializing $K_0$.
Thus the inverse transformation on each sign interval is smooth with
$K_0=t^{-2}>0$. Equivalently one may replace
$$
 (j,g,f,W,d,A,t)\longmapsto(-j,g,-f,W,-d,A,-t)
$$
whenever $t<0$. This preserves the normalized zero conditions and
transfers the solution to positive scale. In particular the restriction
$j>0$ is only a search convention at the elimination step. One must
change $j$ too in the positive-scale version. The physical lift uses
positive physical scales throughout.

## 2. Guards, exceptional sets and simplicity

Write $s=j^2$ in this section, $X=-g$, $M=2g-2s-1$,
$r=j(4s+3)/M$, $\nu=(6s+3/2-r^2)/M$.
The two leading equations have pivots $M,M$, giving
$W=rf$, $A=rd+\nu f^2$. On the branch $j>0$, $X>0$,
$M\ne0$ and $r\ne0$. The next row equals $f^3 F(s,g)/(2M^3)$.
For fixed $s>0$, write $F(s,-X)=\sum a_i X^i$. Here $a_4,a_3>0$
and $a_0<0$. For $0<s\le3$ the quadratic coefficient is positive,
so the single positive root counted by signs is simple. For $s\ge3$
the verifier checks $3a_3a_1>a_2^2$ by shifting $s$ by 3. The derivative
is then positive on $X>0$. Also $F(s,-1)>0$ and
$F(s,-1/4)=-(4s+3)^3(6s-1)/8$.
Consequently
$$
 P=P_*=g^2-(2s+1)g-s/2+1/8>0 .
$$
For $s\ge1/6$ use $X\ge1/4$, and otherwise use $1/8-s/2>0$.

Set $C=f^3,\ G=fd$. Where $C\ne0$,
$$
 \lambda=\frac{B_*}W
 =\frac{8X^3+6X^2+(8s^2+18s+1)X+4s^2+s}{j(4s+3)}>0.
$$
The rank equation gives $A_*=\lambda A$, so
$$
 \begin{aligned}
 AW&=r^2G+r\nu C,\qquad fA+dW=2rG+\nu C,\\
 m_0&=2\lambda AW/P,\qquad L=m_0+4(fA+dW).
 \end{aligned}
$$
These formulas extend to $C=0$ in the reduced affine equations
by polynomial identity. In particular the row $2W A_*-m_0P_*=0$
solves for $\tau$ with pivot $P/2$. The other three rows in order
$(R_0)_{11},\pi_7,(WU_*-m_0B_*)/f$ solve for $R_{11},R_7,R_3$
with pivots $1,1,r$.

This parametrizes the reduced incidence over $j>0,\ t\ne0$ by
$(j,t,C,G,b,c)$. Projection to the labels divides the four solved
coordinates by $t^3,t^4,t^5,t^6$ and gives $p=2b/t,\ m=2c/t^2$.
It is smooth and semialgebraic even at $C=0$. The sets $C=0$ and
$AW=0$ are proper linear conditions on each $(C,G)$-plane.
At $C\,AW\ne0$ the two guard factors in
[H-ZERO](../degree32/function-field-abc/DIRECT-MF-19/H-ZERO.md)
reduce to
$$
  T+\lambda L/P,\qquad
  T+8(\lambda/P)(fA+dW)+6(\lambda/P)^2 AW .
$$
They are affine in $(C,G)$ with constant term $3/2$, so these bad
sets also have dimension at most five in the six-dimensional source.
The critical values of the projection are null by Sard's theorem.
All these exceptional images are semialgebraic, hence their union
has closure of dimension at most five. Outside that closure every
finite solution of the reduced equations on this branch at $t\ne0$
is admissible and simple. Indeed the two pivots $M$, the nonzero
curve derivative, the change $(f,d)\mapsto(C,G)$ of determinant
$3f^3$ and the four label pivots identify the incidence locally
with the above smooth graph. Nonsingularity of projection is
equivalent to invertibility of the seven-variable Jacobian at fixed labels.

## 3. Rank checks and endpoint signs

Multiplying the four affine rows by $M^4,M^4,M^4,M^5$ clears
denominators. Use the first two columns for $C,G$, the third for
the term independent of the labels. In the first three rows the
two-column minors have resultants against $F$ with gcd proportional to
$$
 j^{16}(4j^2+3)^{16}(32j^4+30j^2+1)^3.
$$
In all four rows the three-column minors give
$j^{26}(4j^2+3)^{26}(32j^4+30j^2+1)^7$. Neither vanishes on $j>0$.
The first fact allows a continuous left inverse of the two-column
matrix on the first three rows. The second excludes a solution at $t=0$.

Let $D$ denote the determinant of the first two rows on the $C,G$
columns before clearing. Near either endpoint solve these two rows
and call the residuals $A_5,B_6$ in degrees at most five and six in
$t$. For an intermediate $j$, use the determinant of the augmented
first three rows and apply the fourth row to the continuous least-squares
solution of the first three. If $D\ne0$ the first polynomial is $D A_5$
and the second is $B_6$ plus a scalar times $A_5$. The resultant changes
by $D^6$. The sixth coefficient of the second polynomial is $rz$, nonzero
when $z\ne0$, so a drop in the degree of the first polynomial cannot
create a spurious common root at infinity.

For the endpoint expansions [the script](negative_a32_check.py) solves the
negative branch to order 11 at zero and in $j^{-1}$ at infinity.
All leading terms used occur within the verified range. It forms
the Sylvester determinant with six shifted rows of $A_5$ and five
of $B_6$, in ascending order. The sign is unchanged since $5\cdot6$
is even. Each state records the already used columns, and the next
row is fixed by the size of that set. Appending a column contributes
one inversion per earlier column strictly to its right. Store only
the least attainable exponent and the **sum** of signed products at
that exponent. The two final sums are nonzero polynomials in the
labels, so all later coefficients are irrelevant. At zero 289 terms
of minimum weight give
$$
 \frac3{16} j^5
 \operatorname{Res}_v\!\left(3p/32-wv/16+v_{\rm lab}v^2,\
 3/16-mv/8-uv^2/2-3zv^3\right)^2
$$
where $v_{\rm lab}$ denotes the fifth label. At infinity 16 terms
give $-j^{19}p^2(pz-mv_{\rm lab})^4/2$.

When $z$ and these two leading coefficients are nonzero the signs
differ. To see why a real solution follows, assume there is no
common real root. Count with multiplicity the real roots of the
second polynomial where the first is negative. The parity is locally
constant. Indeed in a small conjugation-invariant disk around each
real root the total multiplicity is stable, all nearby real roots
there have the same tested sign, and nonreal roots occur in pairs.
Disks around nonreal roots can avoid the real line. Thus this parity
is constant even through common nonreal roots. At both endpoints
the resultant sign equals this parity sign times the fixed sign of
$(rz)^5$ by the root-product formula. This contradicts the two signs.
The resulting real common root has $t\ne0$ by the rank check.

## 4. Actual products

The equations with $W\ne0$ force the two vectors in
[A-LIFT §2](../degree32/function-field-abc/DIRECT-MF-19/A-LIFT.md)
to be proportional. The product condition also holds after swapping
the first two coordinates, since $WA_*=AB_*$. At a regular admissible
solution undo the signed scaling and keep the resulting real branch
near that gate point. The seven equations are continuous in the
actual multiplication table and differentiable in the gate variables,
with derivatives converging locally. Invertibility gives a nearby
real solution for every sufficiently small physical perturbation.
The two guards remain nonzero after dividing physical guards by the
product of the two nonzero transverse basis factors. That product
may itself approach zero. The argument uses the normalized inequalities and the exact readout.

[The separate substitution check](negative_a32_physical.py) constructs 120
rational targets for each physical ordering by prescribing low
coefficients so that the rank and product conditions hold. It then
executes the six products in $\mathbb Q[X]$ and compares both guard
formulas and the final readout. These manufactured targets test the
identities. The argument above supplies the general existence step.

Run both scripts with Python 3.10+, python-flint, SymPy and assertions
enabled. The [replay](negative-a32-replay.txt) records the exact tests.
