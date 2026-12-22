# Three histories bypass the fifth-product discriminant at a common seven

Use $h=(N_5,\ldots,N_{54})$, $A=N_4$, $B=N_3$ in the centered
monic output of degree 56. This time the shared line need
be neither horizontal nor vertical.

Choose
$$
 \begin{aligned}
   Q&=X^4+tX^3,\qquad C=X^6-2tX^5+\beta X^3,\\
   H&=X^7+cX^5+dX^3,\qquad
   T=X^{14}+\sum_{j\in\{12,11,10,9,8,5,3\}}T_j X^j .
 \end{aligned}                                                     \tag{1}
$$
The symbol $\beta$ here denotes the cubic entry of $C$.
The first four spaces are the usual ones of
[history 55](QUARTIC-56.md), restricted by $C_5=-2t$.
We give the fourteen **all seven entries freely**.
Use the last three products of [JOINT-PLANE-56 (1)](JOINT-PLANE-56.md)
on $V=(H,C,Q,X^2,X)$ and $T$, with $C$ in place of $L$
throughout. Take $z_{30}>0$. This gives a monic 28 and 21
before the final product. Write
$$
          Z=FG+[46]_{(J,T,H,C)},\qquad N=Z+aQ+\Pi_2 .
$$
There are 50 parameters before the $Q,\Pi_2$ readouts.

**Theorem.**

1. Every output just described, with arbitrary $T$, belongs to
   the three same-degree real closures **47, 48, 54 separately**.
   This includes the open condition $T_{12}>2c$, when no real
   fifth product of 55 on this very fourth space can give the
   prescribed fifth space.
2. At general $h$, every real choice in (1) and the indicated
   suffix above it yields a whole band of true outputs about
   its line $B=tA+b_*$, $b_*=Z_3-t Z_4$. On shrinking a
   positive constant $\epsilon$, every point of
   $$
                      0<|B-tA-b_*|<\epsilon(1+|A|)                 \tag{2}
   $$
   has regular exact programs in **at least two** of the
   three different histories. The band including its center
   belongs to the interior of their joint closure. These high
   blocks include a nonempty open set even with the strict
   fifth-product failure in part 1.
3. In particular at general $h$ no such oblique line can be
   a supporting line at a corner or along any other part of
   a tilted gap. Any actual 55 program with $C_5=-2t$ is
   included, by reducing its seven and fourteen and using
   the common suffix. The conclusion does not assert that
   arbitrary $h$ has a real solution of (1) and the suffix.

The obstruction for 55 in part 1 is immediate from
[FIFTH-55 §1](FIFTH-55.md). The two monic sevens have
opposite degree-six corrections by centering, so the
twelfth entry is $2c-w^2$. The new approaches keep all
the remaining product choices independent of this sign.

## 1. The three approaching bases

We prove part 1 at $t\ne0$, which suffices by continuity of
the displayed output and closedness. Keep $Q,T$ fixed.
At small real $\epsilon\ne0$ on **both sides of zero** construct
true first-five spaces with effective bases
$$
               1,X,X^2,Q,C_\epsilon,H_\epsilon,T
$$
depending analytically on $\epsilon$ and the data, with
$(C_0,H_0)=(C,H)$. The derivatives at zero are
$$
 \begin{array}{c|cc}
       & \dot C & \dot H\\\hline
    54 & 0 & V\\
    48 & U & V\\
    47 & U & V-7t(X^9+4tX^8)
 \end{array}                                                       \tag{3}
$$
where
$$
 \begin{aligned}
    U&=7t(X^8+2tX^7+(\beta+7tc+12t^3)X^5),\\
    V&=-X^{10}+tX^9-\tfrac12(T_{12}+c+3t^2)X^8 .
 \end{aligned}
$$
Here $U,V$ are two polynomials, separate from the lists in
the common suffix. In 54 and 48 the fourth space has a
ten before taking the limit, in 47 a twelve. The coefficient
at this pivot in $H_\epsilon$ will be nonzero. The suffix
on the effective bases therefore uses true 28 products with
a cancellation to 24 or 26 respectively. Taking $\epsilon$
to zero proves the closure assertion even at bad signs in 55.

## 2. From 54 and 48 by division by a quartic

Let $b=1/\epsilon$ and write
$$
 \begin{aligned}
 W&=Q+\alpha X^2+bX+\lambda,\qquad \lambda=b w,\\
 P&=[(T-\nu C_\epsilon)/W]_{>0},\qquad
 R=T-\nu C_\epsilon-PW.
 \end{aligned}
$$
Only the strictly positive powers are kept. The remainder
has degree at most four. In 54 take $C_\epsilon=C$. In 48 set
$$
 C_\epsilon=X^6+u X^5+\beta X^3+\epsilon k(X^8+2tX^7),
                       \qquad u=-2t+\epsilon y .                   \tag{4}
$$
In 54 use $u=-2t$ and $k=0$. In both cases $P_{10}=1$,
$P_9=-t$. Reduce by $C_\epsilon$ to get the two coefficients
$$
          P_8'=P_8-\epsilon k P_6,\qquad
          P_7'=P_7-2t\epsilon k P_6.
$$
The required equations are
$$
     P_5-uP_6=cP_7',\quad P_3-tP_4-\beta P_6=dP_7',
                        \qquad R_3-tR_4=0 .                        \tag{5}
$$
Indeed then
$$
             H_\epsilon=H+\frac{X^{10}-tX^9+P_8'X^8}{P_7'}
$$
and $P$ give the same increment to the third space, and one
product by $W$ gives $T$ modulo that space. The first two
equations are independent of $\nu$. In case 48 the quotient
of $C_\epsilon$ by $W$ has fourth and third entries in
ratio $1:t$, and in 54 it has degree two. The coefficient
of $\nu$ in the last equation is $b+O(1)$.

Put $f=T_{12}$. With $\nu=0$, division gives
$$
  P_8=f-\alpha+t^2,\qquad P_7=-b+O(1),\qquad
  P_6=(2t-w)b+O(1).
$$
Divide the first two equations, left minus right, by $b,b^2$
respectively. They are analytic at $\epsilon=0$, with values
$$
               2\alpha+c-f+t^2,\qquad 2w-4t .
$$
Hence $\alpha(0)=(f-c-t^2)/2,\ w(0)=2t$. In particular
$P_6=O(1)$ along a solution and
$P_8'\to(f+c+3t^2)/2$, giving $\dot H=V$.

For 54 these equations suffice. The determinant to realize
the ten is $2\beta+2tP_8'+t^3-P_7'$ from
JOINT-PLANE-56 §2. Its leading term is $b$.

For 48 take the monic octic $C_\epsilon/(\epsilon k)$ and
put $\rho=P_8'+6t^2-1/(\epsilon k)$. The two additional
requirements for the ten are
$$
 \begin{aligned}
        u&=5t+\epsilon k(P_7'-2tP_8'-12t^3),\\
        \beta&=\epsilon k cP_7'+6t^2u-(2t+u)\rho .
 \end{aligned}                                                     \tag{6}
$$
These follow directly from the formula for the octic
in JOINT-PLANE-56, taking the desired tenth-degree polynomial
$P_7'H_\epsilon$ with sixth entry zero. Its prescribed cubic is
adjustable by the free $X$ shift in the first operand. In (6)
the apparent pole is cancelled by $2t+u=\epsilon y$. At zero
these equations in order give
$$
                   k=7t,\qquad y=k(\beta+kc+12t^3).
$$
All pivots in this limiting system are nonzero. Thus the
real analytic implicit solves are valid, and the last
equation for $\nu$ may finally be solved at nonzero
$\epsilon$. Equation (4) gives $\dot C=U$ as asserted.

## 3. From 47 by division by a quadratic

Set $\lambda^{-1}=7t\epsilon$. Use
$$
 \begin{aligned}
   C^*&=X^8+2tX^7+r\lambda(X^6+aX^5+\beta X^3),\\
   C_\epsilon&=C^*/(r\lambda),\qquad W=X^2-3tX+\lambda,\\
   P&=[(T-u\lambda^3 C^*)/W]_{>0}.
 \end{aligned}
$$
The new unknowns are $a,r,u$. The discarded remainder has
degree at most two. The monic twelve $P$ has $P_{11}=3t$.
The multiplier in forming it from the octic must have the
form $Q+i X^2+jX$ where
$$
                 i=P_{10}-r\lambda-2t^2,\qquad
                 j=P_9-r\lambda(a+t)-2ti.
$$
As in [HORIZONTAL-SWITCHES §3](HORIZONTAL-SWITCHES.md)
one further upper equation is necessary after reducing by
the octic. Put $p=P_7-2t P_6/(r\lambda)$. Take the three equations
$$
 \begin{aligned}
 P_7-r\lambda(\beta+j+ai)-2t(P_8-r\lambda(ta+i)-2tj)&=0,\\
                       P_5-aP_6-cp&=0,\\
                 P_3-tP_4-\beta P_6-dp&=0 .
 \end{aligned}                                                     \tag{7}
$$
The first gives the required upper rows of the twelve.
The others ensure that its reduced representative is
$$
 H_\epsilon=H+
 \frac{X^{12}+3tX^{11}+P_{10}X^{10}+P_9X^9+
                    (P_8-P_6/(r\lambda))X^8}{p}.
$$

Divide (7) by $\lambda^2,\lambda^3,\lambda^4$ respectively.
The limiting left sides are
$$
 \begin{aligned}
   2ar^2+ar-3r^2t+2rt+7t,\qquad
   au+a-5tu-12t,\qquad
   -aru-2rtu+7tu+14t .
 \end{aligned}
$$
At $(a,r,u)=(-2t,1,-2)$ these vanish, with Jacobian determinant
$98t^2$. The real analytic solution in $1/\lambda$ has
$$
 \begin{aligned}
  a&=-2t+(\beta+7ct+12t^3)/\lambda+O(\lambda^{-2}),\\
  p&=7t\lambda^2+O(\lambda),\quad
  P_{10}=-\lambda+O(1),\quad P_9=-6t\lambda+O(1),\\
  P_8-P_6/(r\lambda)&=-\tfrac12(c+T_{12}+59t^2)\lambda+O(1).
 \end{aligned}
$$
This gives the last row of (3). The three-by-three
matrix in HORIZONTAL-SWITCHES for the remaining rows of
the twelve has determinant $7t\lambda^2+O(\lambda)$.
Hence $P$ is attained and multiplying by $W$ completes
the fifth product.

## 4. The band at fixed high data

Let the 50 controls be $t,\beta,c,d$, the seven $T$ entries
in descending order, and the suffix coefficients $z_{11}$
through $z_{49}$ in [JOINT-PLANE-56](JOINT-PLANE-56.md)
with $z_{49}$ on $C$. For general data the derivative to
$h$ is invertible. Solve for these controls along each
approach (3) holding $h$ fixed. The resulting velocities of
$(b_*,t)$ are pairwise linearly independent.

Here are the exact checks. Use [oblique_join.py](oblique_join.py)
with SymPy and python-flint. Sections 2 and 3 are checked by
polynomial division, including the leading and next coefficients
of (7) and the corresponding implicit derivatives. For the
suffix take the first 50 draws in $[-3,3]$ using Python
`Random(2).randint`, with $t=z_{30}=1$ substituted afterwards.
The script computes the high determinant and the determinants
with columns $Z_3-tZ_4,t,h$ after appending the three pairs
of derivatives of (3). In the differential of the first
column one may omit $-Z_4\,dt$ because the second column is
$dt$. All three derivatives are doubled to clear denominators.
Eliminating the 50 high entries gives exactly the two-by-two
velocity tests, multiplied by a common nonzero high determinant.
All full determinants are nonzero over the integers. Here
$2c-T_{12}=-3$. Thus the image even from the strictly
obstructed fifth spaces contains an open set. See
[the execution record](oblique-join-replay.txt).
Proper algebraic exceptions on this 50-dimensional center
have high image dimension at most 49. This gives the conclusion
for every center of the indicated type at general $h$.

For any pair of the three histories, one of its two derivatives
of $b_*+tA$ therefore has absolute value at least $c_0(1+|A|)$
with $c_0>0$ independent of $A$. The derivatives persist
with half the bound on a common small interval, also with
the base high entries in a neighborhood. Integration and the
implicit solves give (2) by at least one history from **each
pair**, hence at least two distinct histories. On the central
line the closures apply, and the moving bands give interior
in all the coordinates. This proves the theorem.

This removes a fifth-product sign obstruction **on the indicated
locus only**. General history-55 prefixes allow $C_5$ to vary
independently of $t$. Their signs and the existence of any
compatible real pairs at a prescribed high block are separate
questions.
