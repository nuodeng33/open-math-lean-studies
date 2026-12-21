# Recovering a complete 56 flag from its quartic slope or terminal scale

Use a general centered monic $N$ of degree 56 and history 55 from
[the complete list](EIGHT-FLAGS.md), with pivots
$2,4,6,7,14,28,21,56$. Call the spaces after products four,
five and seven $V_4,V,W$, respectively. Write $F,G$ for the monic
last operands and put
$$
 Q=X^4+tX^3,\qquad K=\tfrac14([X^{21}]\,(F-G))^2 .
$$
Here $Q$ is the reduced quartic in $V_4$. The two scalars are the
ones used in [the escaping single-position family](ONE-MARK-55.md).

**Theorem.** On complete flags of this history
$$
            \mathbb Q(N,t)=\mathbb Q(N,K)=\mathbb Q(N,W).           \tag{1}
$$
In fact any nonconstant rational function of $K,t,a,b,c,d$
from §1 generates the same field. Each slope over a general target belongs to only one complex
seventh space. The same is true for each value of $K$. A real value
of either scalar selects a real space, with the following further
criteria for an actual real program.

1. One needs $K>0$ for the last pair and the two fifth-product signs
   of [FIFTH-55 §1](FIFTH-55.md), including its discriminant.
2. There are exactly two complex product positions in the pencil.
   They are the two roots of a quadratic obtained by a gcd inside
   an algebra of dimension **five**. Both roots must be real.
3. For each root $\lambda$ one needs $B(\lambda)>0$, where $B$
   is the **same real quadratic** in §4. This test ensures real
   inputs at both positions. All these conditions together suffice.

The ordered chart in §1 has degree **64 over the space field**,
not necessarily 64 over the target field. The result gives a
recovery from a separable algebraic branch and a constant-size test
of its real labels. We have not computed the minimal polynomial
of $t$ or $K$ over the target, and we do not infer coverage by the
real branches. A real root of either minimal polynomial alone
does not certify a program.

## 1. A normalized chart

Use zero-based half-open indices and let $[i]_D$ mean a linear
combination on the ordered list $D$ starting at $z_i$. Put
$$
\begin{gathered}
 C=X^6+aX^5+bX^3,\quad T=X^7+cX^5+dX^3,\quad D=(T,C,Q,X^2,X),\\
 z_{0:12}=(t,a,b,c,d,w,l,y,z',r,u,v),\\
 H_0=(T+rQ+uX^2+vX)^2-(w C+lQ+yX^2+z'X)^2,\qquad
 E=(H_0,T,C,Q,X^2,X,1),\\
 P_i=(H_0+[i]_D)(H_0+[i+5]_D)\quad(i=12,22),\quad D_1=P_{22}-P_{12},\\
 F=P_{12}+z_{32}D_1+[33]_E,\quad G=P_{12}+z_{40}D_1+[41]_E,\qquad
 N=FG+[48]_E .
\end{gathered}                                                       \tag{2}
$$
Thus $V_4=\langle D,1\rangle$, $V=\langle E\rangle$,
$W=V+\langle F,G\rangle$. Assume $K\ne0$, so $D_1$ has degree
21. All coefficients of $N$ in slots $0,\ldots,54$ vary.
The 55 variables give a dominant chart by the rank check in §6.

These normalizations cover the history on general targets. The
first four spaces have the [free coordinates](QUARTIC-56.md)
displayed in (2). The two degree-28 products have the same top
through row 22. Centering forces the fifth product to have zero
thirteenth coefficient. Each operand can be made monic at its
own pivot and its constant removed, moving changes to available
lower terms. At the last pair the two coefficients of $D_1$
are distinct. Hence one can absorb both remaining readouts on
$P_{12},D_1$ into the constants of $F,G$ uniquely, correcting
the readout in $V$. Coincident final coefficients would already
cost a dimension in the full chart with constants dropped and
all nine readouts, as in [ONE-MARK-55 §5](ONE-MARK-55.md).
In particular the chart is irreducible and generically finite.
Every proper algebraic exclusion on it discards at most a
nondominant image. All subsequent generic statements therefore
apply to every normalized solution over a common general target.

Both scalars are intrinsic to $N,W$. For $t$ take the reduced
quartic. For $K$ let $A_0,D_0$ be any monic representatives of
degree 28 and 21 in $W$. Choose $\alpha$ so that
$M_0=A_0+\alpha D_0$ has the row 21 of the mean $(F+G)/2$.
It is determined by
$2\alpha=[X^{49}]\,(N-A_0^2)$. The difference of the two means
belongs to $V$, so it has no thirteenth row. Also $M_{0,27}=0$.
Now
$$
                K=\frac{[X^{41}]\,(M_0^2-N)}{2(D_0)_{20}} .         \tag{3}
$$
Indeed mean shifts in $V$ contribute nothing there, and the
monic half-difference is $D_0$ modulo $V$. The denominator
is generically nonzero. Finally $H=[N^{1/4}]_+$ belongs to $V$.
Expanding (2) gives $N=H_0^4+H_0^3 U+O(X^{42})$ with $U\in V_4$
and $\deg U\le7$. Taking the root changes $H_0$ by $U/4$ and
at most a constant. Thus $V=V_4+\mathbb R H$ in real coordinates
and the same equality holds over the complex field.

## 2. Recovering the first spaces from either scalar

As in [the mixed scalar calculation](MIXED-SCALAR.md), all
derivatives of a local inverse-branch scalar $q$ belong to
$\mathbb Q(N,q)$ by implicit differentiation of its separable
minimal polynomial. Readout changes in $W$ leave the prefix
and $K$ unchanged. In fact one may move the whole $V$ readout
and add any constants to the last operands, with the constant
correction in $V$. This realizes every small translation in $W$
by the same prefix and preserves $K$. Every line used below
therefore lies on the specified local branch by local uniqueness.

For $q=K,a,b,c,d$ the gradient kills $Q$, hence
$$
                  t=-q_4/q_3 ,
$$
where subscripts on inverse functions mean derivatives with
respect to target entries. The two gradients of $q,t$ on $\Pi_7$
are independent by §6. Their common kernel has dimension six
and equals $V_4$. Thus $V_4$ is recovered rationally, using only
derivatives up to order two.

For $q=t$ instead work on $\langle X^3,X^5,X^6,X^7\rangle$ and
take the kernel of $dt$, a three-space by §6. The quadratic Taylor
coefficient of $t$ on straight lines in this space vanishes on
the two-plane $\langle C,T\rangle$. In coordinates $(x,y_0,z_0)$
for the list
$$
                U=X^5-(t_5/t_3)X^3,\quad C,\quad T
$$
it is $x(\alpha x+\beta y_0+\gamma z_0)$ with $\alpha\beta\ne0$
by §6. There are two candidate planes. Adjoin $\Pi_2,Q$ to
each and use the following test to select the right one. The
displayed basis is used only to prove the shape and the
nonvanishings. In the recovery one uses a rational basis of
the kernel and factors the rank-two quadratic over a
splitting field if needed.

## 3. The product-space test from second derivatives

Given a candidate plane, use the reduced monic six and seven
$C,T$ of this plane, and put $V=\langle1,X,X^2,Q,C,T,H\rangle$
with $H=[N^{1/4}]_+$, **the same** for both candidates.
For either choice of scalar form
$$
 \mathcal L=\{P\in V^2:D^2q(R,vP)=0\text{ for all }v\in V,\
                                      R=Q,C,T\} .                  \tag{4}
$$
The superscript denotes the span of products. Since all sums
of two pivots of $V_4$ fill $0,\ldots,14$, its square is
$\Pi_{14}$. Adjoining $H$ adds five directions $H$ times
the nonconstant pivots of $V_4$, and $H^2$. Thus $\dim V^2=21$.
The arguments $vP$ have degree at most 42.

For the true plane, differentiating $dq(R)=0$ gives the three
linear functionals $-D^2q(R,\cdot)$ in the form
$$
              q_3\,dt,\qquad q_5\,da+q_3\,db,\qquad
                            q_5\,dc+q_3\,dd .
$$
Consequently the kernel contains $1,F,G$, since varying one last
operand by any element of $V$ fixes the prefix. The rank on $V^2$
is at least 18 by §6, so this is the entire kernel. For the other
plane in the $t$ calculation the rank is at least 20 by the same
verification. Thus the true plane is selected uniquely, and is
rational over the scalar field by uniqueness under every field
automorphism. We have $W=V+\mathcal L$, proving (1). This
argument uses at most second derivatives even for $t$.
One may recover the last factors up to constants and exchange
from $\mathcal L$ by the mean calculation at row 49 and the
square root of $K$. The constants are then forced by the residual
modulo $V$ since $F,G$ are independent modulo $V$.

In particular on the [cubic and quartic plane](PLANE-GAPS.md)
two different complete seventh spaces in this history cannot
give the same line through a general target. Each true space
continues along its whole readout line, even beyond the region
where the scalar derivatives stay regular.

### Every nonconstant rational function of the six entries

In fact, for **every** nonconstant rational function $f$ of
$\xi=(K,t,a,b,c,d)$ with fixed scalar coefficients,
$$
            f_3\ne0,\qquad \mathbb Q(N,f)=\mathbb Q(N,W) .          \tag{4a}
$$
Enlarge the ground field by the fixed coefficients if necessary.
Here $f_3$ denotes a nonzero element of the function field.
A particular finite list of functions can be used simultaneously
on a common algebraic open set. The exceptional set need not
be independent of the functions.

Indeed all six entries are algebraically independent on (2).
The five prefix coordinates are free and at fixed prefix the
last two pencil coefficients vary $K$. Use the original chart
point and the five others obtained by adding one to a single
entry $z_{33},\ldots,z_{37}$. Each translation is an invertible
change on the parameter field fixing $\xi$. If $f_3$ vanished
identically, the gradient of $f$ with respect to $\xi$ would
be orthogonal to all six values of $\partial_3\xi$.
The matrix has full rank by §6, contradicting characteristic
zero and nonconstancy. As $df(Q)=0$, the quotient $-f_4/f_3$
recovers $t$, proving (4a).

**Consequence for gap propagation.** No such fixed $f$ is even
algebraic over the output coordinates omitting $N_3$.
Any algebraic datum over those coordinates is killed by
$\partial_3$ by separability. In particular take a fixed monic
divisor of degree 12 or 24 and form the lower quotient by division
at infinity. Even an arbitrary algebraic choice depending on the
quotient and all the remaining rows except $N_3$ cannot agree
with $f$ on an open family of targets. The same holds for a finite
list of such tests with a choice of branch at every target.
For each test, clear denominators of the proposed nontrivial
relation on (2). Its zero set is proper by the differential
argument, hence has nondominant image. This reasoning concerns
**equalities**, not inequalities or choices of lower targets
depending on the missing entry. Nor does it exclude compensation
in other histories.

## 4. A quintic for every candidate middle position

Use real coordinates for a real flag, and otherwise work over
the complex field. Choose $A_0,D_0$ as in §1 and set
$P=A_0+\lambda D_0$. One can equally use any affine coordinate
of nonzero scale on this pencil. Use the centered monic $H$
of §1 or replace it with another such representative in $V$.
We need
$$
         (H+(v+Z)/2)(H+(v-Z)/2)\equiv P\pmod V,\qquad
                 v,Z\in\langle T,C,Q,X^2,X\rangle.
$$
Necessarily $v=[(P-H^2)/H]_{>0}$, since products below $H$
have degree at most 14. This $v$ belongs to the required space
throughout the pencil by the two known complex directions.
Put
$$
 S=v^2-4(P-H^2-Hv),\qquad y=S-S_{14}H,\qquad
 A=y_{13}/2,\quad B=y_{12}-2a A,\qquad k=H_{12}-2c .
$$
The condition is $Z^2\equiv y\bmod V$. Here $k=-w^2$ by the
fifth gate. All entries of $y$ are polynomials in $\lambda$
of degree at most two. Write $\alpha,\beta$ for rows seven and
six of $Z$, $\rho=\alpha^2,\ \theta=\beta/\alpha$.
Rows 13 and 12 are exactly
$$
        \alpha\beta=A,\qquad \beta^2=B+k\rho,\qquad
                 A\theta^2-B\theta-k A=0 .                          \tag{5}
$$
Here (5) uses $\alpha\ne0$. If $\alpha=0$ the original rows
13, 12 and 11 give $A=0$, $B=\beta^2$ and $j=0$ with $j$ as
below. This forces $L=f=0$ in (6), contradicting coprimality
of $A,f$ in §6. The subtraction of $2aA$ in $B$ is needed since
$Z_5=c\alpha+a\beta$.

Define
$$
\begin{aligned}
 j&=(y_{11}-2cA-2aB)/2,\qquad m=(H_{11}-2ak)/2,\\
 \nu&=2d+2tm+c^2+a^2 k-H_{10},\\
 L&=2j+\nu A/k,\qquad
 D=y_{10}+(\nu/k-a^2)B-2(b+ca+m)A-2tj .
\end{aligned}
$$
Row 11 gives $\alpha Z_4=j+m\rho$. At row 10 use
$Z_3=d\alpha+b\beta+tZ_4$. The equation is
$$
             y_{10}=\nu\rho+2(b+ca+m)A+a^2B+2tj+2j\theta .
$$
Substituting $\rho=(A\theta-B)/k$ therefore gives $L\theta=D$.
The necessary position polynomial is
$$
                    f=A D^2-B D L-k A L^2 .                       \tag{6}
$$
Its degree is at most five. Indeed the would-be sixth coefficient
uses just the quadratic part of $y$, obtained by reducing
$v_1^2$ by $H$ where $v_1$ is the linear coefficient in $v$.
This comes from a square with nonzero seventh entry of $v_1$
by the degree of $D_0$, so (5) and $L\theta=D$ hold at the
leading terms. This accounts for the automatic cancellation
at infinity. An actual 21 product on the same pencil, together
with one of the two finite positions, would contradict
[the history list](EIGHT-FLAGS.md) at a general target.

Generically $f$ is square-free of degree five, $k\ne0$, and
$A,L$ are units modulo $f$. Use the five-dimensional algebra
of this quotient to set
$$
 \theta=D/L,\qquad \rho=(A\theta-B)/k,\qquad
 Z^*=\alpha Z .
$$
Then $\rho\theta=A$ so $\rho$ too is a unit. The four specified
entries of $Z^*$ are $Z^*_7=\rho,\ Z^*_6=A,\ Z^*_4=j+m\rho$
and $Z^*_0=0$. Get rows five and three by the basis constraints
above. Rows nine and eight of $(Z^*)^2/\rho-y-\rho H$ determine
$Z^*_2,Z^*_1$ successively with pivot two. Call the remaining
polynomial $U=(Z^*)^2/\rho-y-\rho H$. It has degree at most
seven. The gcd
$$
          g=\gcd(f,\ U_5-c U_7-a U_6,\ U_3-d U_7-b U_6-t U_4)
                                                                    \tag{7}
$$
has degree two. Indeed it contains the two prescribed positions.
The opposite bound follows by the specialization in §6, for
example by taking the rank of multiplication by the last two
polynomials jointly into the quotient by $f$. This proves that
there are no other positions. Given one of the two roots,
$Z=Z^*/\sqrt\rho$ is unique up to exchange.

For a real candidate from (1) with $k<0$, a real root of $g$
has real inputs precisely if $B>0$, because
$B=\rho(\theta^2-k)$. Thus if $g$ has two distinct real roots,
both tests can equivalently be made by requiring positive trace
and positive norm of $B$ in the quadratic algebra. For clarity
the two first-square tests in the two fifth-input coordinates
are
$$
                 B\pm 2w A=(\beta\pm w\alpha)^2 .
$$
Their product cannot by itself distinguish simultaneous negative
values from simultaneous positive ones.

## 5. Odd and even counts and the real labels

There is also an oddness test before imposing the two low equations.
Fix a real flag with $k<0$ and use the real coordinate $w=\sqrt{-k}$.
Set $p_\pm=B\pm2wA$. These are quadratics with positive leading
coefficients generically, as seen from the square at infinity.
Suppose their product is square-free and coprime to $f$ as in §6.
The number of real roots of $f$ passing the real high-row test
is **even precisely when the real roots of $p_+,p_-$ interlace**
(two roots of each, alternating in the ordered list). Otherwise
it is odd. Indeed
$$
          4w f=p_+(D-w L)^2-p_-(D+w L)^2 .
$$
Every real root has the two $p$ values of the same sign by (5).
The rejected roots are exactly in the intersection of the two
negative intervals. That intersection is empty or one interval.
At an endpoint where $p_+=0$ the quintic is positive, and where
$p_-=0$ it is negative, whenever the other quadratic is negative.
There are oddly many rejected roots precisely when the intersection
has boundaries from different quadratics. The real quintic has
an odd total number. This proves the test. The extra low rows
in (7) are essential to pass from this parity to real marks.

For a real seventh space, obtain the ordered fifth inputs as follows.
The necessary $-k>0$ gives two choices of $w$. In
[FIFTH-55 (2)](FIFTH-55.md) take the divisor $h=1$. The two possible
remaining solutions of the linear and quadratic equations
are distinct and finite generically. They are real exactly when
(4) of that note is positive, independently of the sign of $w$.
Thus the fifth inputs give four complex choices, or four real
choices when both signs pass. To check the generic qualifications
one may use §6 with $H_0$. Replacing $H_0$ by $H$ changes only
an old readout, which is annihilated in the two reduced equations.

Next (7) gives two choices for the order of the marks and two
orders of inputs at each. All eight choices are real exactly
under the tests in §§4–5. Finally the two orders of the terminal
factors are real precisely for $K>0$. These choices are independent
as label choices: changing the fifth product within its class
only changes the representatives and lower corrections for the
two marks. In each resulting basis the monic inputs, after dropping
their constants, and the readout coordinates are forced in (2).
Every combination gives a point of the normalized chart, and
distinct combinations are distinct chart points. The total
degree over $\mathbb Q(N,W)$ is therefore $4\cdot8\cdot2=64$,
and the three groups of tests are necessary and sufficient for
real realizability.

## 6. Exact nonvanishing checks

Run [scalar_55.py](scalar_55.py) with NumPy and python-flint,
using assertions. See [the replay](scalar-55-replay.txt).
For $r_0=1,\ r_{i+1}=48271r_i\bmod 2147483647$ use the specialization
$z_i=r_{i+1}\bmod1009$ in (2). The chart and the scalar $K$ have
total degree at most 16. This follows by degrees at most two on
the inputs to $H_0$, four on $H_0$, eight on the middle products
and nine on the last operands if counted separately. More precisely,
the degree-nine terms involving $D_1$ drop out because the two
$H_0^2$ terms cancel. The last operands have degree at most eight.
Interpolation in 17 points along a line thus suffices for their
output derivatives. For an inverse direction $q$ solve for its
first coefficient by the inverse derivative. The quadratic
coefficient of the inverse is obtained by applying
the negative inverse derivative to the quadratic error of that
first step.

The output derivative determinant modulo 1009 is 612. We have
$K_3=25,\ t_3=529$, and the minor on columns 3,5 of $(dK,dt)$
is 742. The same minor with each of $a,b,c,d$ in place of $K$
is nonzero. In §2 the three coefficients of the quadratic are
$(904,202,268)$ in the displayed order. To compute the Hessian
row for $U$ use polarization of the quadratic coefficient against
each output column of the derivative. The alternative plane has
representatives $C-(202/904)U,T-(268/904)U$. Subtract the corresponding
multiples of the Hessian row for $U$ from the rows for the true
plane and use the new candidate space in (4), always adjoining
the canonical $H$. This gives ranks 18 and 20, respectively,
for the true and alternative plane. For each other scalar
in §2 the true rank is again 18. The determinant of the six
rows $\partial_3\xi$ in (4a) is 794. The twentieth coefficient
of $F-G$ is 653.

For the pencil $F+\lambda(G-F)$ and $H_0$, (6) specializes to
$$
    14\lambda^5+359\lambda^4+791\lambda^3+682\lambda^2+45\lambda+526 .
$$
The code checks the unit, degree and square-free conditions, the
two positions $g=\lambda^2+106\lambda+756$ and
$\rho\bmod g=136\lambda+428$, and compares both values with the
input differences. It also verifies the two fifth-product pivots
and the derivative determinant of its remaining pair of equations
at one solution. This proves full degree and simplicity of the
fifth quadratic. All rank lower bounds and guard tests use
nonvanishing of rational expressions with good reduction.
They give characteristic-zero assertions, not inferences about
real signs from a finite field.
