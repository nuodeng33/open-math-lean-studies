# A reverse criterion by moving scalar spectra at 44

The same weak fifth product can be tested from either side.
Use the notation of [MOVING-LABEL-32](MOVING-LABEL-32.md). All seven-product spectra
below include the entire ordinary dominant history and require
a real ordered lift. All 44-inverse facts cited here are
single-target facts. No automorphisms of a compositum occur.

We prove three results.

* Every monic centered real degree-32 target has a weak C
  presentation with $h\ne0$, using the full linear $V^2$.
* For an arbitrary weak fifth product, true realizability is
  equivalent to an isolated point in a union of genuine
  scalar label spectra at 44. One polynomial curve of degree
  at most 88 encodes seven affine directions and a simultaneous
  shift of two inputs. Only its center must be ordinary.
  Neither a label nor a scalar inverse is prescribed.
* There is a quantitative reverse inequality of the form
  $\mathcal E_{32}\le\Gamma'+C\mathcal E_{44}^\alpha$.
  All weak presentations compete in $\Gamma'$. The term
  $\Gamma'$ involves lengths of connected components of
  unions of genuine spectra, evaluated on the sending side.
  We do not show it is zero.

## 1. The weak C presentation is universal

Let $Z$ be a monic centered degree-32 target. We seek
$$
 Z=PD+w,\qquad P\in V^2\text{ monic of degree }24,\quad
 D\in H+E,\quad w\in V,\quad V=E+\langle H,HL\rangle,
                                                                    \tag{1}
$$
with no constant in $H$ and $h=\operatorname{res}(H/L)\ne0$.
Take the logarithmic triple $[Z]=(a,b,c)$.
For a local construction near $X^{32}$ fix $u=-1,v=1/2$
and set
$$
 \begin{gathered}
   d=(a-3u)/2,\quad e=(b-3v)/2,\quad l=uv+(c+2de)/3,\\
   L=X^4+dX^2+eX,\qquad
   D=X^8+uX^6+vX^5+pX^4+lX^3+qX^2+rX+c_0 .
 \end{gathered}
$$
Here $p,q,r,c_0$ and a further $t$ are the five unknowns.
Write $h=l-ue-vd+2de$, nonzero at $X^{32}$ where $h=-5$.

Compute $P^\circ=\pi_D Z,\ R=\rho_D Z$ by ordinary monic
division. Put $T_D=DL$ and
$$
 j=[X^{20}]\,(P^\circ-T_D^2),\quad
 B=P^\circ-T_D^2-jD T_D,\quad
 x_6=-B_{18}/2,\quad x_5=-B_{17}/2,\quad
 x_3=-B_{15}/2-(T_D)_{10}x_5-(T_D)_9x_6 .
$$
Now set
$$
 \begin{aligned}
   g&=(e x_6+d x_5-x_3)/h,\quad
   m=x_6+(u-d)g,\qquad n=x_5+(v-e)g,\\
   W&=gX^4+mX^2+nX+c_0,\qquad H=D-W,\qquad J=LW-gD .
 \end{aligned}
$$
By construction $J$ has degree at most six and entries
$x_6,x_5,x_3$ in those respective rows. The required five
equations are
$$
            R_7=0,\quad R_i=t x_i\ (i=6,5,3),\quad
                        \operatorname{res}(P^\circ/H)=0 .           \tag{2}
$$

Indeed $[P^\circ]=2[D]+2[L]$, so $B$ has degree at most 18.
Using $WL=gD+J$ gives
$$
 H^2(L^2+(j+2g)L)
           =T_D^2+jDT_D-2T_D J+O(X^{16}),
$$
where the displayed error has zero row 15. All its possible
degree-16 terms are products of centered entries, with the
quartic $W$ allowed to lose its leading term. The three
choices of $x_i$ therefore make
$P^\circ-H^2(L^2+(j+2g)L)$ have degree at most sixteen
with zero row 15. Subtract the correct scalar multiple of
$H^2$ to reach degree at most fourteen. The final equation
of (2) then gives a remainder of degree at most six after
division by $H$, and the quotient has degree at most six.
This is precisely $P^\circ\in V^2$ by [PENCIL-44](PENCIL-44.md) §1.
The other four equations of (2) give $R=tJ+E_0$ with
$E_0\in E$. Since $J=D(L-g)-HL$, formula (1) holds with
$$
             P=P^\circ+t(L-g),\qquad w=E_0-tHL.
$$
In particular $w$ is in $V'=E+\langle HL\rangle$.

At $Z=X^{32}$ the script [weak_c_base.py](weak_c_base.py) constructs (2) exactly
as polynomials $F$ in $(p,q,r,c_0,t)$. It takes as center
$$
10^{-30}\left(
\begin{array}{r}
 619432055353505038496532936563\\
-584826906752786667457005466866\\
 896193469618201381207631189021\\
-101910189593063396296294895938\\
 360090635198867925978935554903
\end{array}\right).
$$
For the exact inverse $M$ of the Jacobian there it verifies
$\|MF\|_\infty<10^{-29}$ and $\|M\|_\infty<7$. On the box
of coordinate moduli at most two the infinity-operator
norm of the Hessian is below 200000. The check uses the
termwise bound $|a|d(d-1)2^{d-2}$ for a monomial of
coefficient $a$ and degree $d\ge2$. Hence on the closed
radius-$10^{-15}$ box about the center the map
$x\mapsto x-MF(x)$ has derivative norm below $1/2$ and
maps the box into itself. Its fixed point solves (2)
with invertible Jacobian.

The implicit function theorem supplies (1) for all $Z$ in
a neighborhood of the monomial. Apply it to $s^{32}Z(X/s)$
for small positive $s$ and undo the scaling of each polynomial
at its own assigned degree to get (1) for every monic centered
$Z$. The same argument works uniformly on a bounded target
family. This proof has no real factor assumption on $P$.

## 2. Seven affine directions and one change of the known mark

Fix $V,P$ from (1) or choose them independently of $Z$.
Set $U=\langle H,X^4,X^2,X\rangle$. Use the following
base data, which include an arbitrary genuine mark $A$.
$$
 \begin{aligned}
    a_1,a_2&\in U,\quad b\in\mathbb R,\quad I,J,w_7\in V,\\
    A&=(T+a_1)(T+a_2),\qquad \tau=(A-P)_{20}\ne0,\qquad
                   G_0=(A-P)/\tau,\\
    F&=P+bG_0+I,\quad G=G_0+J,\qquad
                   Y=FG+w_7 .                                     \tag{3}
 \end{aligned}
$$
Here $T=HL$ and $G_0$ is monic centered of degree 20.
Require $Y$ ordinary for the seven-product chart with the
open conditions of [SECOND-JET](SECOND-JET.md) and PENCIL-44. The label
$u_i$ is the octic sixth coefficient on a genuine inverse
sheet at $Y$. Its value is **not** prescribed by the trial.

Write $k=du_i$ and $\mathcal H=\nabla^2 u_i$ at $Y$. Use
the lists $C=(H,X^4,X^2,X,1)$ and $W=(H,T)$, and set
$$
     D_A=X(2T+a_1+a_2),\qquad E_A=D_A/\tau .
$$
Then $P$ is a genuine product of two monic twelves modulo
$V$ if and only if some genuine sheet at $Y$ satisfies
$$
 \begin{gathered}
    k(W)=k(GC)=0,\qquad
    \mathcal H(W,W)=\mathcal H(W,GC)=0,\\
                       k((F+bG)E_A)=0 .                            \tag{4}
 \end{gathered}
$$
Here tests on lists run over all respective entries. There
are 20 tests from the seven affine directions, counting
the symmetric block once, and one first derivative from
moving both inputs of $A$ by the same multiple of $X$.

The upper map is dominant already on the genuine locus.
Order the actual marks, choose $A$ as one and use the
other for $P$ modulo $V$. The divided difference differs
from the normalized twenty by an element of $V$, and the
twenty-four is $P$ modulo the span of $V$ and that twenty.
This gives (3). Consequently the ordinary restriction
removes only a proper algebraic subset of the full
parameter chart. This does not assert that each exceptional
*fixed* $V,P$ admits an ordinary test center.

## 3. Identifying the terminal factors

The first line of (4) is exactly the seven-direction test of
SECOND-JET. The first two derivatives on the trial readouts
$W$ leave eight possible prefixes. For each candidate, the
three covectors $k,\mathcal H(H,-),\mathcal H(T,-)$ tested
on multiplication by $C$ give fifteen rows on the
sixteen-dimensional space $V^2\cap\Pi_{20}$. Their kernel
contains $1,G$. The seven false candidates have rank 15.
At the true prefix the kernel is the span of $1,G_i$, with
$G_i$ the true normalized twenty. Thus $G=G_i+\nu$.
The polynomial quotient of $Y$ by $G$ gives
$F=F_i-\nu [F_i/G_i]_+$. The residual in $V$ forces
$\nu=0$ at row 18, by the nonzero pivot in SECOND-JET.
In particular $V$ and the two terminal operands are those
of the genuine inverse. This test has used no position
assumption on $P$.

## 4. The last first derivative

Both $P$ and $A$ now lie on the true pencil modulo $V$.
By PENCIL-44 §3 the latter has exactly two product positions.
Indeed substitution of any product gives both quintic
identities, even at an excluded square-coordinate guard.
Their common divisor has degree two, and both actual
positions have nonzero guards and unique input pairs up
to exchange and removal of constants. Thus $A$ is one of
the two genuine marks. Call the other $B$ and write
$$
       A\equiv F+\lambda_A G,\qquad B\equiv F+\lambda_B G
                                                \pmod V .
$$
In particular $\lambda_A=\tau-b$ and the trial position
of $P$ is $-b$.

Vary the two inputs of $A$ by $sX$, keeping $B$ fixed.
The new product is $A+sD_A+s^2 X^2$, with the last term
in $V$ and with the twentieth position unchanged.
Consequently the genuine operands can be varied to
$$
      G_s=G+sD_A/(\lambda_A-\lambda_B),\qquad
      F_s=F-\lambda_B(G_s-G).
$$
The label remains constant since the same prefix is used.
Thus $k((F-\lambda_B G)D_A)=0$. Subtracting this equation
from the last test of (4) multiplied by $\tau$ yields
$$
                    (b+\lambda_B) k(GD_A)=0 .
$$
The second factor is nonzero for **either** actual mark
by SECOND-JET. In the polar chart its two values divided
by two are $k(GXM)\pm t k(GXR)$, and at seed 32 their
product is $81^2-789\cdot 53^2\equiv979\bmod 1009$.
It follows that $-b=\lambda_B$, hence $P\equiv B\bmod V$.

Conversely if $P$ is genuine, the changes
$F\mapsto F+i,\ w_7\mapsto w_7+w'$ for
$i\in\langle C\rangle,\ w'\in\langle W\rangle$ preserve
the prefix. Simultaneously we may use
$G\mapsto G+sE_A,\ F\mapsto F+bsE_A+i$, since the moving
mark is still $A+s D_A$ modulo $V$ and $P$ is unchanged.
These variations give all of (4).

## 5. One scalar probe of degree at most 88

Encode (4) by the following polynomial curve, with the
same orders for every trial.
$$
 \begin{aligned}
    i(t)&=t^{30}H+t^{32}X^4+t^{34}X^2+t^{36}X+t^{38},\\
    Y(t)&=(F+b t^{44} E_A+i(t))(G+t^{44}E_A)
                    +w_7+t^{20}H+t^{21}T .                         \tag{5}
 \end{aligned}
$$
For any true branch at the ordinary center, the Taylor
coefficients of $u_i(Y(t))$ at the following powers give
exactly the tests in (4), up to factors of two.
$$
 \begin{array}{c|c}
    20,21 & k(W)\\
    30,32,34,36,38 & k(GC)\\
    40,41,42 & \mathcal H(W,W)\\
    44 & k((F+bG)E_A)\\
    50,\ldots,59 & \mathcal H(W,GC)
 \end{array}
$$
The ten sums of a first-row and a second-row exponent are
all distinct. Two second-row exponents, any cubic Taylor
term, and any mixed term involving the 44th power all
start at order at least 60. The explicit nonlinear
corrections inside the product start even later.

As a result, $P$ is genuine if and only if one genuine
label is constant on this curve as a germ at zero.
Equivalently take any small positive $\rho$ with the
curve ordinary for $|t|\le\rho$. The **union** of genuine
heights $q(u)=u/\sqrt{1+u^2}$ over
$\rho/2\le t\le\rho$ must have an isolated point.
Indeed an isolated point of the union belongs to the
image of a continuous branch on the interval. This
image must be a singleton and analyticity propagates
the constant to the center. Conversely the true product
gives the constant label $H_6$ everywhere, separated from
the other responses by compactness and single-target
separation. An empty union has no isolated point.

One may instead ask for intersections of the two true
lists at $Y(0)$ and $Y(t)$ separately for infinitely many
distinct times in that interval. Some value recurs
infinitely often, and one analytic branch is constant by
finiteness, analyticity and ordinary continuation. Taking
more than $88\deg_Y J_*\deg_u J_*$ distinct times suffices,
where $J_*(Y,u)$ is a polynomial obtained by clearing
denominators in the unlabelled label equation. Require
its leading coefficient nonzero and its roots simple on
the ordinary open. Then the recurring root makes
$J_*(Y(t),u)$ identically zero by polynomial root counting.
Its true status propagates by ordinary continuation.
This uses neither a fixed choice of responding programs
at the different times nor a prescribed input label.

## 6. All three receiving charts at 32

Use $Z_C=PD+w$ with $D\in H+E,\ w\in V'=E+\langle T\rangle$
as in §1. This restriction on $w$ is no loss, since a multiple
of $H$ can be absorbed by a constant shift of $P$ plus a final
old readout. It leaves nine real coefficients of $(D-H,w)$
in the bases $(X^4,X^2,X,1)$ and $(T,X^4,X^2,X,1)$.

For the other two projections shrink to a proper-guard open
of the weak chart as follows. Carry out the ordinary cross
and square extraction on $P$ from PENCIL-44 §3. The cross
list is $2m$ with $m\in U$. For the square data use the
six components of $(2m)^2-4(P-T^2-2Tm)$ modulo $V$ in
that basis. Extract $K,n$ rationally from the first three
components and the combination of the fourth and fifth
giving $N/\Delta$ there. Concretely, with the notation
$p,a,b,c_1,d_1,e_1,N,\Delta$ of that section use
$$
       K=p/4,\qquad
       n=(N/\Delta)L+\frac{a}{2p}X^2+\frac{b}{2p}X .
$$
Require $p\Delta\ne0$. Take $v_0$ to be the $V$ component
of $P-(T+m)^2+K(H+n)^2$ in the direct-sum product basis.
This is defined even for a weak $P$. If $P$ is genuine the
guards give $K>0$ and the identity
$$
                P=(T+m)^2-K(H+n)^2+v_0 .
$$
Now use the formulas for $Z_A,Z_{B,\pm}$ in [COMMON-LABEL](COMMON-LABEL.md)
§3 with this $m,n,K,v_0$ and with the nine independent
coefficients above substituted in order for $y_1,\ldots,y_9$.
Omit the optional weight rescalings of the $y_i$ and require
$H_6\ne0$. At a genuine $P$ these are true lower outputs
regardless of the auxiliary upper coordinates. Conversely on
the genuine locus the lower parameters cover all ordinary
A, B and C programs densely by exactly the invertible
assignments of that section.

The upper map (3) is dominant on the genuine locus, independently
of the choice of receiving projection. Its proper exclusions may
therefore be approached by genuine data for all three projections.
Taking closures after nonzero output scaling and translation
gives the full dominant lower cone. In the weak problem, the C
projection is dense by §1 and the ability to approach the
ordinary upper restriction in the weak source. No square
extraction guards on $P$ are needed for the C projection.

## 7. A quantitative reverse comparison

Select any receiving output of §6, restore nonzero output
scaling and input translation and denote the result by $R$.
Let $\theta$ be all the parameters, including the external
controls. Write $O$ for the raw ordinary sending open at
44, with the cited guards and no nondominant histories, and
put
$$
  \mu(Y)=\operatorname{dist}(Y,\Pi_{44}\setminus O)/\|Y\|,
       \qquad R_\theta=2+\|\theta\|+\mu(Y)^{-1}
                                    +\sum_g|g(\theta)|^{-1}.
$$
Include the trial guards $h,\tau$, all denominators and
the nonzero output scaling in the sum. Use polynomial weak
coordinates as in PENCIL-44 §1. Choose $\rho$ as half the
distance from $(\theta,0)$ to the bad locus of $(\theta,t)$
where either a parameter guard fails or $Y(t)\notin O$,
with distance capped first at one. Taking distance in
the full joint space avoids any discontinuity of a
fiberwise radius. Write $s'(\theta)$ for the length of
the shortest connected component of the union of true
heights in §5, giving length zero to a singleton or to the
empty union.

For fixed constants $C,b_*>0$, if the union is nonempty,
$$
          \operatorname{dist}(R,K_{6,\rm dom})
                      \le C R_\theta^{b_*}s'(\theta).              \tag{6}
$$
The proof is in §§8–9. Define
$$
 \Gamma'=\sup_{\|f\|=1}\inf_\theta
      \left\{\|f-R\|+ C R_\theta^{b_*}s'(\theta)\right\}.
$$
All weak presentations and both B signs compete. Then for
some constants $C_1,C_2,\alpha>0$,
$$
       \mathcal E_{32}\le\Gamma'+C_1\mathcal E_{44}^\alpha,
                       \qquad \Gamma'\le C_2\mathcal E_{32}.        \tag{7}
$$
The second inequality follows from §6 and the full-cone
comparison of [SEVEN-COMPETITION](SEVEN-COMPETITION.md) §1. For the first impose
$\mu(Y)>t$ before taking the infimum. For
$t>\mathcal E_{44}$ every eligible trial has a nonempty
true union by ordinary continuation from a genuine point
near the center, so (6) applies. The cost of this restriction
as $t$ decreases to zero is bounded by a power of $t$ as
in MOVING-LABEL-32 §5. Indeed the restricted functions are
semialgebraic, 1-Lipschitz in $f$ and converge monotonically
on the compact sphere. The lengths used here are semialgebraic
since components of compact subsets of the real line are
maximal closed intervals, singletons included.

## 8. From a short interval to the second jet

Call bounds by a fixed power of $R_\theta$ times a constant
polynomial. Throughout the chosen curve the ordinary inverse
coordinates, inverse derivatives of fixed order, reciprocal
nonzero guards, reciprocal separations of geometric labels
and $1/\rho$ are polynomially bounded. This follows from
semialgebraic growth as in MOVING-LABEL-32 §4, using
compactness at bounded $R_\theta$. We may suppose
$\epsilon=s'(\theta)$ smaller than the reciprocal of any
fixed polynomial used below, since otherwise the norm bound
on $R$ suffices. Write $\simeq$ for equality up to polynomial
times $\epsilon$.

Take a genuine branch whose height interval lies in a shortest
component. Its label differs from a constant $u_0$ by at most
polynomial times $\epsilon$ throughout $[\rho/2,\rho]$.
Consequently $J_*(Y(t),u_0)\simeq0$ there. This is a
polynomial of bounded degree in $t$. Rescaling the interval
and applying equivalence of polynomial norms yields the same
bound on $[-\rho,\rho]$ and on every Taylor coefficient at
zero. Factoring $J_*$ in the label variable, throughout this
larger interval some root must be within one third of the
minimum root separation of $u_0$, since otherwise the
polynomial would have size at least a reciprocal polynomial.
This root is unique and is the chosen true branch by
continuation. The product of the remaining factors and
the leading coefficient has reciprocal with polynomially
bounded Taylor coefficients to any fixed order. Dividing
shows the Taylor coefficients of $u_i(Y(t))-u_0$ through
order 59 are $\simeq0$. Thus (4) holds to that accuracy.

## 9. From the second jet to a nearby true mark

The linear estimate of SECOND-JET applied to the first
line of (4) gives the genuine prefix and factors
$H_i,L_i,F_i,G_i$ equal to the trial ones up to $\simeq$.
Transport trial expressions to this prefix by their fixed
coefficients, which costs the same precision. Use the
actual pencil positions $\lambda_1,\lambda_2$.

At the trial position $\ell=\tau-b$ the two true quintics
of PENCIL-44 §3 are $\simeq0$. Indeed
$F+(\tau-b)G\equiv A\bmod V$ and the polynomial identities
on a product hold exactly. A Bézout identity with right side
$(\ell-\lambda_1)(\ell-\lambda_2)$ has polynomially bounded
coefficients by the ordinary guards. The position separation
therefore gives $\tau-b\simeq\lambda_1$ after ordering.
The corresponding actual mark agrees with $A$ modulo the
old space to this accuracy. Its two inputs without constants
also agree up to exchange, by the cross and square extraction
of PENCIL-44, since $p,\Delta$ at the true position have
polynomially bounded reciprocals and the true square root is
positive. In particular the true simultaneous shift derivative
$D_{A_i}$ satisfies $D_{A_i}\simeq D_A$.

Now subtract the exact identity
$k((F_i-\lambda_2G_i)D_{A_i})=0$ from the last test of (4)
multiplied by $\tau$, to get
$$
                 (b+\lambda_2)\,k(G_iD_{A_i})\simeq0 .
$$
The nonvanishing of SECOND-JET has polynomial reciprocal
bound, so $-b\simeq\lambda_2$. Hence the trial $P$ is within
polynomial times $\epsilon$ of the true second product modulo
the old readouts. Transport the mark and the old correction
back to the trial prefix. All required shifts and basis
inverses are polynomially bounded. This gives a genuine
replacement for $P$ **at the same $V$** to the claimed
precision. Substitution in §6 has polynomial cost by the
additional ordinary guards. This proves (6).

## 10. Direct comparison of the two scalar tests at the same weak product

Fix the same $V,P$ in both notes, and use arbitrary eligible
six-product and seven-product probes at that $V,P$. Take the
specific joint radius of §7 on the seven side and the radius
of MOVING-LABEL-32 §6 on the six side. Let $d_6,d_7$ be
the two shortest component lengths, capped by one, but
**assign one for an empty spectrum** in this section.
No matching of the actual responses across the two
degrees is imposed. There is a direct comparison
$$
              C^{-1}R^{-b} d_6\ \le\ d_7\ \le\ C R^b d_6           \tag{8}
$$
where $R$ is two plus the two trial norms and the reciprocal
nonzero guards and ordinary margins on both sides. On the
six side no choice of a receiving $A,G$ or $\tau$ is
needed for the test of (1) of MOVING-LABEL-32. All
quantities in (8) can therefore be defined using the common
weak data and the two scalar spectra separately.

For the proof both quantities are comparable with polynomial
loss to
$$
    d_*=\min\left\{1,\inf_{a,b\in U,\,v\in V}
                      \|P-(T+a)(T+b)-v\|\right\}.
$$
First $d_*\le CR^b d_j$. On the seven side use §9 through
the recovery of the true second mark. Its bounded ordered
input shifts and the bounded old correction can be transported
back to the **trial** prefix because all eight prefix
coordinates agree to polynomial times $d_7$. This gives the
desired estimate at fixed $V$. On the six side use the row
estimate of MOVING-LABEL-32 §4 through the reconstruction
of the true product. Transport its inputs and old correction
back in precisely the same fashion. The corrections at $x$
on the six-ball are in $V$ and can be subtracted at that fixed
prefix. Thus a positive $d_*$ gives the same two-sided
gradient bound and interval length estimate as in §6 of
that note. Empty lists or the caps need no argument.

For the converse suppose $d_*$ smaller than a sufficiently
small reciprocal polynomial. Approximate $P$ at the very
same $V$ by a true mark $P'$ modulo $V$, retaining a
representative close in all coefficients. The perturbation
of each entire scalar family is at most polynomial times
$\|P-P'\|$. On the six side this is linear in $P$. On the
seven side (5) is rational with $\tau$ bounded away from
zero by a reciprocal polynomial, uniformly on the chosen
ball. No size bound on the factors used to make $P'$ is
needed. All connecting segments stay ordinary, with all
quantitative guards polynomially bounded and the minimum
label separation at least a reciprocal polynomial. This
follows from the ball margins and semialgebraic growth
as in §9.

On each perturbed family there is the true constant label
$H_6$. Continue it along the short segments back to the
original family. The resulting genuine branch has height
within polynomial times $\|P-P'\|$ of the same constant
everywhere, by the derivative bound on the ordinary
compacta. Every other branch has height separated from
that interval by a positive distance, by the uniform
separation and the assumed smallness. Thus the chosen
branch supplies an entire component of the original union
of length at most polynomial times $\|P-P'\|$. Let
$\|P-P'\|$ tend to $d_*$. The larger values of $d_*$
were covered by the cap, which completes (8).

This is a comparison across budgets of **only the unlabelled
unions of real scalar heights** under the two independent
families of motions, including complete re-selection of inverse
programs. Its role is different from an implication between
the pointwise nonemptiness of these unions. An empty union
at one budget forces a quantitative spread over the other
sphere or curve when that other union is nonempty.

The [exact checks](moving-label-replay.txt) use python-flint and SymPy.
See [the finite sampling theorem](FINITE-HEIGHT-TEST.md) for a version
without a continuum of scalar tests.
