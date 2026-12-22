# Recovering a true fifth product from moving scalar spectra at 32

This note uses the charts in [CUBIC-LINE](CUBIC-LINE.md), [POLAR-LIFT](POLAR-LIFT.md), [DOUBLE-C-TRANSFER](DOUBLE-C-TRANSFER.md),
[ONE-LABEL](ONE-LABEL.md) and [ONE-DIRECTION](ONE-DIRECTION.md). Take all three A,B,C lists at 32.
A real label belongs to the list only if there is a true ordered
real lift. Write $\Lambda(Z)$ for those values of $H_6$ on the
ordinary centered monic degree-32 slice, and $\mathcal G$ for the
closure of this graph with labels compactified to $[1:u]\in\mathbb{RP}^1$.
At an ordinary point this closed graph gives exactly the original list.
Shrink the ordinary open in this note by the finitely many generic
requirements below. On the raw cone remove all nondominant histories,
and then normalize. Thus every sufficiently close actual response to a
point of this raw open comes from one of the indicated ordinary charts.

There is a test by **one curve of scalar probes**. The center may be
built using any weak polynomial in the full linear product space.
No algebraic pair incidence, selected inverse, label value, or factor
sign is part of the test. The competing six-product responses can vary
at every point, and even the matching label can change.

## 1. Statement

Let $E=\langle1,X,X^2,X^4\rangle$, $L=X^4+dX^2+eX$ and $H$
a monic centered octic without constant term. Put
$T=HL,\ V=E+\langle H,T\rangle$ and $h=\operatorname{res}(H/L)\ne0$.
Use any monic $P\in V^2$ of degree 24, where the square means
linear span. Put
$$
 D\in H+E,\qquad Z=PD+w,\qquad w\in V .
$$
Require only that $Z$ be ordinary. Then the following are equivalent.

1. $P$ is a true product of two monic twelves in $V$, modulo $V$.
2. The closed genuine scalar spectra at $Z$ and at
   $$
    Z(t)=Z+t^6D+t^7DX+t^8DX^2+t^9DX^4+t^{10}D^2+t^{11}T           \tag{1}
   $$
   intersect for every real $t$.
3. The intersection in item 2 is nonempty for infinitely many real
   $t$, with any independent choices of responses at each $t$.
4. For some genuine inverse at $Z$ its label differential
   $k=d u$ kills all six columns
   $$
                B=(D,DX,DX^2,DX^4,D^2,T).                         \tag{2}
   $$

Item 1 gives item 2 by changing only the old readouts of the first
five and then of the last product. All points on this curve are
limits of ordinary true points retaining the same limiting label,
by arbitrary small perturbations of the real ordered chart. If a
true product is exceptional at a guard, the same perturbation gives
the assertion. Item 2 implies item 3.

To pass from 3 to 4 one can restrict first to distinct nonzero
$t$ tending to zero. The list at $Z$ is finite. Some one value
recurs infinitely often. By single-target separation across A,B,C,
the analytic branch with this initial value is unique and its
restriction to (1) is constant. Taylor expansion gives the six
vanishings, since nonlinear terms first enter at order 12.

For general infinite sets use a polynomial $J(Z,U)$ obtained by
clearing denominators in the product of the three monic label
polynomials, for unlabelled geometric orbits. At the ordinary
center every root is simple. The polynomial vanishes for every
finite label on the closed genuine graph by continuity. The
recurring value $U_0$ at the center is finite. Hence
$J(Z(t),U_0)$ vanishes identically and the local simple root
gives the same Taylor argument. In particular it suffices to
take more than $11\deg_Z(J)\deg_U(J)$ distinct real times.
No ordinariness is required away from the center.

## 2. A quartic test and a coprime alternative

Here is the converse. On **one** ordinary geometric sheet at a
time take its covector $k=du$ at $Z$. The symbol $x$ below is a
trial octic sixth coefficient, independent of this sheet's own
label. Write $[Z]=(a,b,c)=(Z_{30},Z_{29},Z_{27}-Z_{30}Z_{29})$.
For a proposed octic of sixth and fifth coefficients $x,v$ the
necessary head $[Z]=3[H]+2[L]$ gives
$$
 d=(a-3x)/2,\qquad e=(b-3v)/2,\qquad
 w_H=(c+db)/3+(x-d)v .
$$
Here $w_H$ is its cubic coefficient, not the old readout $w$.
The head is necessary for any monic $P\in V^2$ of degree 24,
since $P=T^2+jTH+O(X^{16})$ and the correction at relative
drop four misses the next row. All covectors $k$ kill the free
space $E$.

Put $H_*=X^8+xX^6+vX^5+w_H X^3$. The first constraint in (2)
is
$$
         0=k(H_*)=C(x)+m(x)v,\qquad
   C(x)=k(X^8+xX^6+((c+db)/3)X^3),\quad m(x)=k(X^5+(x-d)X^3).
$$
These affine forms are independent generically. In particular
$m(x)\ne0$ at a solution and $v=-C(x)/m(x)$.
For $E_+=(X^4,X^2,X)$ as an ordered list, put
$$
   M_{ij}=k((E_+)_i(E_+)_j),\qquad
   D^\circ=H_*+\sum_i p_i(E_+)_i,\qquad
   p=-M^{-1}(k(H_*(E_+)_i))_i .
$$
The matrix $M$ is generically invertible. This determines $D$
up to its constant from the next three constraints. Since
$k(D)=0$, the fifth constraint gives
$$
                    f(x)=m(x)^2 k((D^\circ)^2)=0 .                 \tag{3}
$$
This has degree at most four. After multiplication by $m$ the
coefficients of $D^\circ$ are polynomials of degree at most two.

For the last constraint put $P'=[Z/D^\circ]_+$ using polynomial
quotient. The entries at $22,21,20,19,18,17,15$ agree with the
corresponding entries of $P$ whenever $D^\circ=D-D_0$.
Indeed $w/D^\circ$ has degree at most four. The constant
correction contributes a term of degree at most sixteen with
zero coefficient at fifteen. Use
$$
 \begin{aligned}
  s=P'_{22}/2,\quad t=P'_{21}/2,\quad
  \ell=P'_{19}/2-st,\quad j=P'_{20}-s^2,\\
  A=(P'_{18}-t^2-j(s+x))/2,\qquad
  B_5=(P'_{17}-2s\ell-j(t+v))/2,\\
  C_3=(P'_{15}-2sB_5-2tA-j(\ell+w_H+sv+tx))/2,\\
  T_*=X^{12}+sX^{10}+tX^9+\ell X^7+A X^6+B_5 X^5+C_3 X^3 .
 \end{aligned}                                                     \tag{4}
$$
This is the reduced twelve in (7a) of [PAIR-OBSTRUCTION](PAIR-OBSTRUCTION.md).
It follows also by subtracting $T_*^2+jT_*H_*$ from $P$ and
using the absence of row 15 in the remaining span of products.
Thus $k(T_*)=k(T)$ and
$$
                     g(x)=m(x)^4 k(T_*)=0 .                        \tag{5}
$$
Indeed the coefficient of drop $i$ in the quotient involves
at most $\lfloor i/2\rfloor$ entries of $D^\circ$ by centering.
The same bound holds for the expressions of drop $i$ in (4)
with $x,v,w_H$ counted at drops $2,3,5$. Hence (5) is a
polynomial of degree at most eight.

The decisive generic calculation is
$$
             \deg f=4,\qquad
       \gcd(f,g)=
       \begin{cases}1&\text{on A or B},\\x-u&\text{on C}.\end{cases} \tag{6}
$$
Here $u$ is the actual label of the chosen sheet. On C its own
readouts make $x=u$ a common root by the genuine variation in
item 1, or its complexification. To check the upper bounds use
[label_branch.py](label_branch.py) with the repository's [cubic_invariants.py](cubic_invariants.py) on
the Python path. The script uses the expanded polynomial charts,
one Jacobian at each of three integer inputs, and arithmetic modulo
1009. The interpolation uses more than eight different values
where $m$ is nonzero. The rank and degree checks give respectively
$$
 \begin{array}{c|rrr}
                    & A&B&C\\\hline
  \det D\Phi         &130&436&654\\
  \det M             &785&52&648\\
  [x^4]f             &386&681&307\\
  \gcd(f,g)          &1&1&x-2
 \end{array}
$$
The two affine forms are also checked independent in each case.
Since $f$ retains degree four, the rank of multiplication by $g$
modulo $f$ gives the desired upper bounds on the generic gcd
degrees, with no assumption that $g$ retains its degree. Every
nonvanishing used here holds on the ordinary set after removing
the images of the proper exceptions of the three square charts.

Consequently a genuine sheet satisfying (2) must be C with
its actual octic sixth coefficient equal to the **trial** $H_6$.
Its actual reduced octic, centered quartic and reduced twelve
then equal the trial ones by (3)–(4) and the preceding equations.
This gives the entire same $V$. On $h\ne0$ it recovers the same
$H$ with no constant and $T=HL$, by the invertible three-row
change in [SHARED-PREFIX](SHARED-PREFIX.md). The true $D^\circ$ is the trial one.

The constant of $D$ agrees as well. The formula
$$
       D_0=-\frac{\operatorname{res}(Z/(D^\circ H))}
                     {\operatorname{res}((D^\circ-H)L^2/H)}
$$
of DOUBLE-C-TRANSFER §2 uses only $P\in V^2$ and
$\deg w\le12$ here. Its denominator is nonzero on the true
ordinary C chart and now equals the trial denominator.
If $Z=P_iD+w_i$ is the actual lift, then
$P-P_i=[(w_i-w)/D]_+\in E$ since $[V/D]_+\subset E$.
For this last inclusion the only possible positive part from
the twelve is $L$ up to a constant. Hence the trial product
is genuine modulo $V$, as claimed.

## 3. A quantitative test with arbitrary switching

Use the max-product distance $B_{\rm pair}(Z,Z')$ of
ONE-LABEL (2), with both budgets equal to six. Thus both
respondents can change the entire program **and** perturb the
two scalar targets independently. For an ordinary $Z$ with at
least one true label define
$$
  \delta(Z,B)=\lim_{t\downarrow0}\frac1t
        \max_{\|\xi\|\le1} B_{\rm pair}(Z,Z+tB\xi).
                                                                  \tag{7}
$$
Give this statistic the value zero when the true list is empty.
In the nonempty case let $i$ range over all genuine unlabelled
inverses at $Z$, with labels $u_i$ and derivatives $k_i$.
Then
$$
 \delta(Z,B)=
   \max_{\|\xi\|\le1}\min_i
      \frac{|k_i B\xi|}{2(1+u_i^2+\|k_i\|)} .                      \tag{8}
$$
If $M_0$ is an upper bound on the total geometric count, (8)
lies between $1/(8M_0)$ times the minimum of the corresponding
row norms and that minimum. In particular $\delta=0$ on a
nonempty list exactly when item 1 holds.

For (8), the ordinary chart graphs near the base are finitely
many smooth true graphs with distinct labels. Compactness and
the positive separation force any responses of cost $O(t)$ to
come from the same local branch. Such responses always exist
uniformly in the test vector by taking nominal outputs.
Use the angle coordinate $\phi=\arctan u_i$ on that branch.
Its derivative is $l=k_i/(1+u_i^2)$. Chordal distance agrees
with absolute angle difference to first order. In units of $t$,
responses at cost at most $c$ may move each target by norm at
most $c$ and use a common trial angle within $c$ of each resulting
angle. The linearized condition is
$$
                     |lB\xi|\le 2c(1+\|l\|).
$$
Indeed the two perturbations in angle from the target changes
range over the full interval $[-c\|l\|,c\|l\|]$ independently.
Take their closest attainable pair and its midpoint. Restoring
the smooth graphs costs an error $O(t^2)$, uniform in $\xi$
and in the finite list. This proves (8). For the lower bound
on (8), each nonzero row removes from the unit sphere in
$\mathbb R^6$ a strip where the normalized absolute pairing is
below $1/(8M_0)$. The density of a signed coordinate on this
sphere is $8(1-x^2)^{3/2}/(3\pi)$, so their union cannot cover
the sphere. A zero row makes both bounds immediate.

## 4. A comparison allowing all presentations at degree 44

For the receiving scalar use the following **weak** parameters.
Choose any $V$ as in §1 and
$$
 \begin{aligned}
  A=(T+a_1)(T+a_2),\quad a_i\in\langle H,X^4,X^2,X\rangle,\\
  G\in V^2\text{ monic of degree }20,\qquad
  F=A+bG+I,\qquad Y=FG+w_7,\quad I,w_7\in V .
 \end{aligned}
$$
Choose also any $\tau\ne0$, $P=A+\tau G$, $D\in H+E$,
$w\in V$ and form $Z,B$ by §1. Keep only ordinary $Z$.
Restore any nonzero output scaling and input translation
$R=c_0 Y(X+b_0)$. Let $\theta$ be the list of all these real
coefficients, including the external ones. Write
$$
    \mu(Z)=\frac{\operatorname{dist}(Z,\Pi_{32}\setminus O)}
                   {\|Z\|},\qquad
    R_\theta=2+\|\theta\|+|\tau|^{-1}+|h|^{-1}+\mu(Z)^{-1},
$$
where $O$ is the ordinary **raw** open specified at the start.
One can include the zero leading locus in its complement.
Generic exclusions concern the sending target only.

These weak trials give a dense set of receiving targets even
before any condition on the lower real lists. Indeed ONE-DIRECTION
gives the weak representation over every monic centered $Y$.
The weak source is an open of a rational affine chart, using
the basis of $V^2$ from [PENCIL-44](PENCIL-44.md). The arbitrary monic
degree-20 $G$ has fifteen free coefficients. Over a fixed $A$
the choice of $G,\tau$ gives every monic $P\in V^2$ of degree
24 with $(P-A)_{20}\ne0$, since all the rows above 20 are
common to $A,P$. Consequently the probe $Z$ is dominant by
the ordinary C chart. The remaining exclusions can always be
approached by varying the weak parameters. The same dominance
of $Z$ holds on the genuine seven-product family with the
second marked product $P$ modulo $V$, by choosing its inputs
freely and allowing an independent shift of $G$ by $V$.
Every ordinary seven-product program has this form by choosing
the first mark as $A$ and the true normalized twenty as $G$.
Indeed its other mark equals $A+\tau G$ modulo $V$. Thus the
true family after the same exclusions gives a dense subset
of the dominant seven-product cone.

For some fixed constants $C\ge1$ and integer $b_*>0$, dependent
only on the above charts and ordinary exclusions, every such
trial with **nonempty** true list satisfies
$$
          \operatorname{dist}(R,K_{7,\rm dom})
                 \le C R_\theta^{b_*}\,\delta(Z,B).                \tag{9}
$$
In particular this estimate concerns all real weak presentations,
including ones with no second marked position over the complexes.
It does not suppose a priori that a prescribed value occurs in
a true spectrum.

Here are details giving the linear dependence in (9). In the
rest of this paragraph call a bound polynomial if it is bounded
by a fixed positive power of $R_\theta$ times a constant. On
an ordinary sending inverse all its parameters, derivative
entries, inverses of the guard scalars, and the coefficients
of a Bézout identity for (6) with the displayed right-hand
side are polynomially bounded. To see this, on each compact
set with $\|Z\|\le r,\ \mu(Z)\ge1/r$ the finitely many chart
lifts and their derivatives are bounded by ordinary continuation.
The coefficients for (6) can be taken by inverting the
multiplication by $g$ modulo $f$ in A,B, or by first dividing
both polynomials by $x-u$ in C and doing the same. This uses
only the stipulated nonzero denominators. The maxima are
semialgebraic in $r$ and have polynomial growth, for example
by a polynomial relation for their graphs and the root bound
after the finitely many zeros of its leading coefficient.
Since $\|Z\|$ is polynomially bounded in the trial parameters
this proves the assertion.

Fix a true sheet $i$ and put $\epsilon=\|k_i B\|$. We may
suppose $\epsilon$ smaller than the reciprocal of any fixed
polynomial bound used in the argument. Otherwise (9) for
this row, with a large enough exponent, follows already by
using zero and the polynomial bound on $\|R\|$. Write
$\simeq$ for equality up to polynomial times $\epsilon$.
Put $x=H_6$ at the trial. The first column gives
$C(x)+m(x)v\simeq0$ for the trial fifth coefficient $v$.
If $C',m'$ are the slopes of these forms, then
$$
            C'm-m'C=(C'+m'v)m-m'(C+mv).
$$
The nonzero constant on the left has polynomially bounded
inverse. Therefore $|m(x)|^{-1}$ is polynomially bounded
under our smallness assumption. The recovered $v$ in §2
is now $\simeq$ to its trial value. The same holds for the
recovered $D^\circ$ from the first four columns by bounded
inversion of $M$, and for $T_*$ from (4) by monic division.
The final two columns give $f(x)\simeq g(x)\simeq0$.
The Bézout identity excludes A and B and on C gives
$x\simeq u_i$. All rational recoveries of $v,D^\circ,T_*$ at
$x$ and $u_i$ therefore agree in this same sense, since their
denominators at both arguments have polynomially bounded
inverses. Recover $H,T,L$ by the nonsingular three-row change
with determinant $-h$. The constant of $D$ also agrees in this
sense by the residue formula in §2. Its denominator on the
actual sheet is bounded below by a reciprocal polynomial and
the trial denominator differs by at most polynomial times
$\epsilon$.

Transport $w$ to the genuine prefix by the same six coefficients
and denote the result by $\tilde w$. Put
$\tilde P=[(Z-\tilde w)/D_i]_+$ for the actual divisor $D_i$.
This is a true fifth product modulo the actual prefix by the
last step of §2. Also $\tilde P\simeq P$. Transport the two
shifts in $A$ to the actual prefix, giving $\tilde A\simeq A$.
Set $\tilde\tau=(\tilde P-\tilde A)_{20}\simeq\tau$, which
remains nonzero with polynomially bounded inverse. Take
$\tilde G=(\tilde P-\tilde A)/\tilde\tau$. Then $\tilde G\simeq G$
and the two true fifth products supply both directions.
The corresponding formula with the same $b$ and transported
$I,w_7$, followed by the same external scaling and translation,
is a genuine seven-product output $\simeq R$. This argument
uses finitely many polynomial bounds and smallness conditions,
so one exponent suffices. Finally (8) selects a genuine row
with $\epsilon$ at most polynomial times $\delta$. This proves
(9).

## 5. The two worst errors and the residual cost

With constants from (9) define for unit $f\in\Pi_{44}$
$$
 g_t(f)=\inf_{\theta:\,\mu(Z)>t}
       \big\{\|f-R\|+ C R_\theta^{b_*}\delta(Z,B)\big\},\qquad
 \Gamma=\sup_{\|f\|=1}g_0(f).                                       \tag{10}
$$
Use **all** weak presentations and all the additional trial
controls. Missing sending responses carry zero drift by definition.
The restriction $\mu>t$ uses the sending ordinary open only,
with no test of a lower or higher worst error.

Write $\mathcal E_{32},\mathcal E_{44}$ for the full raw worst
errors. For some constants $C_1,C_2,\alpha>0$ we have
$$
       \mathcal E_{44}\le \Gamma+C_1\mathcal E_{32}^{\alpha},
                  \qquad \Gamma\le C_2\mathcal E_{44}.              \tag{11}
$$
Indeed by §4 the true family gives zero drift on a dense
subset of the dominant receiving cone, so $g_0(f)$ is at
most its distance from $f$. The second bound follows by
[SEVEN-COMPETITION](SEVEN-COMPETITION.md) §1. If $t>\mathcal E_{32}$ every eligible
trial has a nonempty sending list. A near-optimal response
to $Z$ lies within the ordinary raw ball. The segment to $Z$
remains in that ball, so ordinary continuation and real
normalization give a true inverse at the center. Estimate
(9) therefore gives $\operatorname{dist}(f,K_{7,\rm dom})\le g_t(f)$.

The finite functions $g_t$ for sufficiently small $t$ are
semialgebraic, uniformly 1-Lipschitz in $f$, and decrease to
$g_0$ as $t\downarrow0$ by the infimum over the increasing
union. Their convergence is uniform on the compact sphere by
a finite net. Thus $\sup_f(g_t(f)-g_0(f))\le C_1t^\alpha$ for
small $t$, by the polynomial relation at zero as in
SEVEN-COMPETITION §7. Send $t$ down to $\mathcal E_{32}$,
or increase the constant for large sending errors. This
proves (11).

A consequence concerning **all** representations is the
following. Suppose six products are dense and $f$ has distance
$d>0$ from the full degree-44 cone. On every ordinary trial
with $\|f-R\|<d/2$, some single direction in the six columns
of (2), allowed to depend on the trial, separates the center
list from all neighboring true responses to first order.
The rate in (7) is at least $d/(2C R_\theta^{b_*})$.
Every genuine program at each nearby point competes in this
bound, including those with different histories. Moreover
in (1) each label through the center moves at order at most
eleven. The same statements hold whenever the individual
trial satisfies $\mu(Z)>\mathcal E_{32}$.

The distinction from an identified formal pair is the absence
of any prescribed common label or of a second formal product.
A first real marked direction with an arbitrary weak second
direction suffices, and the trial family is dense independently
of the unknown real seven-product coverage. The estimates
do not establish that $\Gamma$ vanishes.

## 6. A sphere test with no center label, derivative or branch selection

Use the bounded semialgebraic height $q(u)=u/\sqrt{1+u^2}$.
At the same ordinary center choose any $\rho>0$ such that
$Z+B x$ stays ordinary on $\|x\|\le\rho$. Form the following
compact set, taking the **union** of all true responses over
the sphere and forgetting which point they came from.
$$
        \Sigma_\rho=
         \bigcup_{\|x\|=\rho}\{q(u):u\in\Lambda(Z+B x)\}
                     \ \subset (-1,1).
$$
Then
$$
       P\text{ is true modulo }V
          \quad\Longleftrightarrow\quad
          \Sigma_\rho\text{ has an isolated point}.                \tag{12}
$$
If present that point is unique and equals $q(H_6)$. An
empty set has no isolated point. Equivalently, the intersection
of the genuine spectra over this sphere is nonempty. These are
statements for **every** allowed radius, however small. They
involve neither derivatives of inverses nor the genuine list at
the center. The ordinary-ball restriction is geometric, imposed
before considering the true lists.

Indeed the real ordered covers split over the ball in $x$.
After the exchanges the genuine height functions are a finite
list of analytic functions, strictly ordered on the whole ball.
The empty list is permitted. At each point use the trial
$$
 P_x=P+x_1+x_2X+x_3X^2+x_4X^4+x_5 D,\qquad
 w_x=w+x_6 T.
$$
The center there is $P_xD+w_x$, the columns (2) are unchanged,
and $P_x\equiv P\bmod V$. Thus if any one height function
has an interior stationary point, §§1–2 force $P$ true and
that height equal to $q(H_6)$. When $P$ is true this
label itself is present at **every** point of the closed
ball by the same actual product. It belongs to just one
of the ordered functions by separation. It is constant and
compactness leaves a positive distance from all other
height values over the sphere.

Every remaining height function has no interior stationary
point. Its maximum and minimum on the closed ball are
therefore both on the sphere and distinct. Since the sphere
is connected, the image of that function there is a nontrivial
closed interval. Its entire open-ball image is in the interior
of that interval. Taking their finite union proves (12).
For the intersection version, any value occurring at every
point of the sphere must occur on one analytic branch on
an open patch, by finiteness and closedness. Real analyticity
and connectedness make that function constant on the sphere.
The same maximum principle then identifies it as the one
constant branch.

The intersection test can also use a **fixed finite list**
of boundary points, in the coordinates $x/\rho$. Choose a
unisolvent list for the space of restrictions to $S^5$ of
polynomials of degree at most $\deg_Z J$. Such a list exists
by successively adding points of nonvanishing of a function
in the current kernel, and has size at most
$\binom{\deg_Z J+6}{6}$. If the lists at these points have
a common value $u_0$, the equation $J(Z+B x,u_0)=0$ holds
over the whole sphere by interpolation. The root stays
simple there and its true status at even one of the points
propagates by ordinary continuation. This proves the
intersection version without requiring the selected responses
at different sample points to be given as branches.

Here is a quantitative form of the **union** version. Select
$$
 \rho=\min\{1,\ \mu(Z)\|Z\|/[2(1+\|B\|)]\}.
$$
When $\Sigma_\rho$ is nonempty let $s(\theta)$ be the length
of its shortest connected component, taking a singleton to
have length zero. Use zero also for the empty case. Then for
some fixed constants $C',b'>0$ and every trial in §4 with
nonempty $\Sigma_\rho$ one has
$$
       \operatorname{dist}(R,K_{7,\rm dom})
               \le C'R_\theta^{b'}s(\theta).                       \tag{13}
$$
To see this put $a=\operatorname{dist}(R,K_{7,\rm dom})$
and assume $a>0$. At any point of this ball $P_x$ can be
used in the proof of (9). For the final reconstruction simply
subtract $x_1+x_2X+x_3X^2+x_4X^4+x_5D_i$ from the reconstructed
true product $\tilde P_x$, which leaves its class unchanged and
restores the approximation to $P$. All norm bounds are still
polynomial in $R_\theta$ since $\rho\le1$ and
$\mu(Z+Bx)\ge\mu(Z)/3$. For each height function $\phi_i$
the row estimate before the last use of (8) therefore yields
$$
                \|\nabla_x\phi_i(x)\|\ge a/(C''R_\theta^{b''})
$$
for fixed constants. Start at the center and follow the two
unit-speed gradient curves of opposite signs until the sphere
is reached. These curves do reach the boundary, since the
height is bounded and its derivative along one of the curves
is bounded away from zero with fixed sign. Smoothness on the
closed ball permits continuation until the boundary. Each
curve has length at least $\rho$. Hence the sphere interval
of this branch extends by at least
$\rho a/(C''R_\theta^{b''})$ to **both** sides of its center
height. Every connected component of the full union contains
one of these intervals. Finally $1/\rho$ is polynomially
bounded in $R_\theta$, giving (13).

Consequently (10)–(11) hold as well with the penalty
$C' R_\theta^{b'}s(\theta)$. A nonempty sphere is guaranteed
if $\mu(Z)>\mathcal E_{32}$ by the ordinary continuation
argument at the center. Only the raw sending error, ordinary
geometric guards and the **unlabelled set of heights over one
sphere** are used in this version. The union allows arbitrary
switching even if many genuine inverse branches coexist at
every scalar. It remains open here whether the shortest
component cost can always be made sufficiently small by
changing the weak presentation.

The [exact checks](moving-label-replay.txt) use python-flint and SymPy.
See [the finite sampling theorem](FINITE-HEIGHT-TEST.md) for a version
without a continuum of scalar tests.
