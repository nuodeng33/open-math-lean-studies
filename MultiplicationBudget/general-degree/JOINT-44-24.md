# A joint 44 and 24 readout controls history 39, with a transverse obstruction

All programs use real coefficients. Count only nonscalar products.
For monic centered polynomials $Y,S$ of degrees 44 and 24 with
$Y_0=0$, let $\rho_{44}(Y,S)$ be the infimum of the larger
of the two coefficient distances to the **same** seven-product
readout space intersected with $\Pi_{44}$.
In particular the second approximating readout need not have
degree at most 24. There is no bound on intermediate degrees.
Use $\rho_{24}(F,G)$ with six products as in [PAIR-OBSTRUCTION](PAIR-OBSTRUCTION.md).

**Results.** For the 56 comparison, history 39 admits a
dimension-preserving formula using this pair and just six more
scalars. All previous spaces and marks can be forgotten when
forming its upper output. A polynomial on the pair recovers the
only additional prefix needed. The worst defect obtained from
$\rho_{44}$ by §3 is equivalent up to constants to the worst
error of history 39 and bounds the full eight-product error
from above up to a constant. No converse bound for the full
union of 32 histories is assumed.

At every real inverse of history 39 of a general target, the **same
fixed upper target** admits an analytic arc of weak presentations
through that inverse. On either side, both relevant joint losses
are strictly positive and of exact first order in the arc parameter,
although the individual outputs are all regularly attainable.
A comparison ignoring either joint constraint cannot simply be
applied to each weak inverse separately.

## 1. Two outputs and six extra scalars

Use the standard history of [SEVEN-FLAG](SEVEN-FLAG.md), with the two earlier
high directions represented by $F,G$ of degrees $24,20$.
Let $E=\langle1,X,X^2,X^4\rangle$, $H,L$ the first
octic and quartic in centered form, $T=HL$,
$V=E+\langle H,T\rangle$, $W=V+\langle F,G\rangle$.
For any centered monic seven-product readout $Y$ of degree
44 and centered monic $S$ of degree 24 on that **same** space,
$$
 [Y]=4[H]+3[L],\quad [S]=2[H]+2[L],\quad [G]=[Y]-[S].
$$
Brackets are logarithmic drops $2,3,5$. In particular
$[H]=[Y]-3[S]/2$ and $[L]=2[S]-[Y]$.
The reduced prefix $V$ is polynomial in the pair by
PAIR-OBSTRUCTION (7a), using $S$ in place of the twenty-four
and the formal triple $[Y]-[S]$ in place of the three entries
of the twenty.

For clarity, put $g=[Y]-[S]$ and $g_{18}=g_2,\ g_{17}=g_3,$
$g_{15}=g_5+g_2g_3$, where $g_2,g_3,g_5$ are the three
components. Compute
$$
 \begin{aligned}
 s&=S_{22}/2,\quad t=S_{21}/2,\quad k=S_{19}/2-st,\quad
 j=S_{20}-s^2,\\
 u&=g_{18}-s,\quad v=g_{17}-t,\quad w=g_{15}-k-sv-tu,\\
 a&=(S_{18}-t^2-j(s+u))/2,\\
 b&=(S_{17}-2sk-j(t+v))/2,\\
 c&=(S_{15}-2sb-2ta-j(k+w+sv+tu))/2,\\
 H_*&=X^8+uX^6+vX^5+wX^3,\\
 T_*&=X^{12}+sX^{10}+tX^9+kX^7+aX^6+bX^5+cX^3 .
 \end{aligned}
$$
Thus $V=E+\langle H_*,T_*\rangle$ on the standard history.
These same formulas are defined on the whole ordered pair space.

Let $\sigma$ comprise the five coefficients of
$D-T_*\in E+\mathbb R H_*$, and define
$$
       \Psi(Y,S,\sigma,\alpha)=D Y+\alpha S .                      \tag{1}
$$
This is a polynomial in the two arrays and the six real controls.
For a true standard pair (1) is a genuine history-39 output.
Conversely let a centered monic history-39 output be given.
By [POLAR-LIFT](POLAR-LIFT.md) §5 or [COMMON-FIBER](COMMON-FIBER.md) §2 it is $D Y_0'+w$
with $D\in T+E+\mathbb R H,\ w\in W$ and $Y_0'$ a monic
degree-44 readout of the same seven-product space. Replace this
readout by $Y=Y_0'-(Y_0')_0$ and add $(Y_0')_0D$ to $w$.
The new $w$ is a freely chosen member of $W$, now with
**all eight** coefficients. On the dense open where its leading
coefficient $\alpha$ at 24 is nonzero write $w=\alpha S$.
This gives (1), and taking closure handles a zero leading
coefficient. The use of the constant of $Y$ is essential.
The count is $42+7+5+1=55$ because a normalized $S$ has
seven free readout coefficients in $W$.

## 2. All other ordered histories remain thin

Let $\mathcal T$ be the following image. Use every seven-product
space, take an actual readout $Y$ as normalized above, then a
second actual readout $Q$ of degree at most 43 with $Q_{24}=1$.
Retain $S$ by deleting the entries above 24 and entry 23 of $Q$.
This last deletion is only a definition off the ordinary history.
In the standard case the degree cutoff at 43 already implies
$Q\in W$, and this monic twenty-four is centered automatically.
Indeed the common centering of $Y$ centers the quartic from
which the two top directions were made, as in SEVEN-FLAG §2.

The dimension of $\mathcal T$ is at most 49, and the images
from all nonstandard histories have dimension at most 48.
To see this, count recorded monic bases of the register spaces
together with the first output, before projecting away any
coordinates. SEVEN-FLAG §1 bounds the count for degree 44 by
45, and by 44 for every history except the standard one.
Redundant programs at six or fewer products have the smaller
bound 38. These are counts for the recorded spaces **and**
the readout, so the count may be used even if an exceptional
history has a positive-dimensional fiber of choices of spaces.
Monic normalization, centering, and subtraction of the final
constant remove three dimensions. Indeed the three transformations
are invertible after recording the leading coefficient, the
translation and the removed constant. Translation preserves the
pivot degrees of every register space and the recorded product
history. Finally $Q$ adds at most seven dimensions, since the
space of readouts has dimension at most nine, one leading
coefficient is removed by the degree-43 cutoff, and its 24
entry is normalized.

On the standard history the first projection to $Y$ has
dimension 42 by dominance. For each such solution $S$
has seven independent readouts. The bound 49 is attained.
Applying (1) to the nonstandard part of $\mathcal T$
adds six dimensions to at most 48. Translation and scaling
restore at most two, for at most 56 in $\Pi_{56}$.
Consequently if $K_\Psi$ denotes the real closure of all
$$
                  \mathcal P=c_0\,\Psi(Y,S,\sigma,\alpha)(X+b_0)
                         \quad ((Y,S)\in\mathcal T,\ c_0\ne0),
$$
then
$$
               K_{39}\subseteq K_\Psi\subseteq K_{39}\cup Z ,
$$
where $K_{39}$ is the genuine history-39 cone closure and
$Z$ lies in a proper algebraic subset. The second inclusion
does not assert that every nonstandard projection is genuine.
This is why the worst, rather than individual, error comparison
uses polynomial avoidance.

## 3. Quantitative pair comparison

Use the maximum norm on pairs of Euclidean coefficient spaces.
There is a continuous finite weight $\Lambda(Y,S,\sigma,\alpha,c_0,b_0)$
bounded on compact parameter sets with
$$
 \operatorname{dist}(\mathcal P,K_\Psi)
           \le \Lambda \rho_{44}(Y,S).                              \tag{2}
$$
Here $\mathcal P$ is the same polynomial expression, now on
arbitrary normalized pairs. To construct the weight, on a nearby
pair of trial readouts $a,b$ divide $a$ by its leading
coefficient and translate both by the same shift centering $a$.
Remove the constant in the first output. In the second subtract
the appropriate multiple of the first to kill row 44, normalize
by its 24 coefficient, and delete the entries above 24 and at 23.
This rational retraction is the identity at $(Y,S)$.
Each actual pair of readouts in this neighborhood produces a
member of $\mathcal T$, since the two earlier linear changes
and the centering are allowed. Use half the distance to the
closed exceptional set of the rational retraction, capped at
$1/2$, as a positive radius $r$.
Take $\Lambda$ at least the maximum derivative norm of the
composite polynomial and retraction on this ball, and at least
$(1+\|\mathcal P\|)/r$. These choices by a maximum are continuous
by compactness and local continuity of the balls.
The mean value inequality proves (2) for trial errors below $r$.
For larger errors use $0\in K_\Psi$. Taking the infimum proves (2).

For an arbitrary $N$ define
$$
 \Theta(N)=\inf\{\|N-\mathcal P\|+\Lambda\rho_{44}(Y,S)\}
$$
over all normalized pairs and external controls as above.
Equation (2) gives
$$
            \operatorname{dist}(N,K_\Psi)\le\Theta(N)
                             \le\operatorname{dist}(N,K_{39}) .
$$
The upper bound uses only exact standard pairs in (1) with zero
joint loss. It also holds if the infimum is restricted to standard
weak presentations as in §4, including the one-mark family whenever
the chosen generic guards are imposed. By the cone comparison of
[SEVEN-COMPETITION](SEVEN-COMPETITION.md) §1,
$$
       \mathcal E_{56}\ \le\ \mathcal E_{39}
          \ \le C\sup_{\|N\|=1}\Theta(N)
          \ \le C\mathcal E_{39}.                                   \tag{3}
$$
Here $\mathcal E_{39}$ denotes the error for the one history.
One can obtain the full union instead by taking the minimum of
$\Theta$ and the distances to the other dominant-history closures
before taking the supremum, then using the same polynomial avoidance
for the missing nondominant images. Neither (2) nor (3) permits
substitution of two unrelated individually accurate inverse programs.

## 4. The exact dimensional loss in weak joint data

Use the following weak factor controls in the ordinary prefix of (1):
$$
 \begin{gathered}
 F,G\in V^2,\quad \deg F=24,\quad\deg G=20,\quad
                  F,G\text{ monic},\\
 Y=FG+w,\quad w\in V,\quad Y_0=0,\qquad
                  S=F+\eta G+v,\quad v\in V .                       \tag{4}
 \end{gathered}
$$
Without mark conditions the source has dimension
$8+16+15+5+1+6=51$ by the basis of [PENCIL-44](PENCIL-44.md).
With one actual mark impose
$F=A+bG+u,\ u\in V$, where $A$ is a product of
two monic twelves with zero constant shifts as in [ONE-DIRECTION](ONE-DIRECTION.md).
The dimensions are $8+8+15+1+6+5+1+6=50$.
All counts use $h\ne0$ and exclude only the stated generic
conditions. There are **two** and **one** more dimensions
respectively than the genuine joint readout set.

These dimensions hold in the $(Y,S)$ outputs themselves.
Indeed recover $V$ from those outputs as in §1.
At $h\ne0$ the original normalized octic representative is
recovered from the reduced twelve by [SEVEN-GENERIC-FIBER](SEVEN-GENERIC-FIBER.md) §3.
Apply the quadratic identity of [FIFTH-MARK](FIFTH-MARK.md) §2 with $S$ in
place of $P$ and the unknown scalar $b'=-\eta$.
The formal equation is $Y=(S+b'G-v)G+w$.
The derivation of (3)–(9) of FIFTH-MARK requires only that
$S\in V^2$ be monic of degree 24 with the indicated three
leading drops. No actual product representation of $S$
is used in that necessity or in the six linear equations.
Consequently there are at most two choices for $b'$,
and at every choice with the six-by-six determinant nonzero,
$G,v,w$ are then unique. This recovers $F$ as well.
We count just the open locus on which the determinant is
nonzero at the **chosen** root.

In the one-mark domain the position of $A$ and its inputs
also have only finitely many possibilities on a dense open
set. Use the first nonidentity position polynomial and require
positive first square and nonzero $\Delta$ at that mark.
The actual input difference is then recovered up to exchange
from the six square entries. The coefficient $u$ is fixed by
those factors and the position. The nonvanishings in both
counts are witnessed by [THREE-SHARED](THREE-SHARED.md) with
$S=F=A,\ Y=AG$. Indeed there $h=1,\ [S]_{TH}=0$
in the product basis, the two $H^2$ coefficients of $S,G$
are $-1/4,0$, and $[X^{-2}]S/G=-1$.
[CATALAN-TAIL](CATALAN-TAIL.md) §1 gives a nonzero six-by-six determinant at
the chosen root. The position polynomial is explicit in that
example. Thus the two weak images have dimensions 51,50.
In particular the genuine joint loss stays strictly positive
on a dense open part of either weak family, because zero loss
implies membership in $\overline{\mathcal T}$ by the retraction
in §3. This is a joint constraint even when $Y$ itself is
a regular seven-product image point.

## 5. The obstruction occurs on both sides of every general true upper inverse

Here is a more precise statement, keeping $N$ fixed.
For a general real centered monic $N$ of degree 56, take any
true inverse in the standard history 39, represented by (1)
with either of its actual marks first.
Locally there is a real analytic arc of one-mark presentations
(4), retaining (1) **with that exact same $N$**, with the true
presentation at parameter $\tau=0$, such that
$$
          \rho_{44}(Y(\tau),S(\tau))\asymp |\tau|,\qquad
          \rho_{24}(F(\tau),G(\tau))\asymp |\tau| .                 \tag{5}
$$
For every small $\tau$, $Y(\tau)$ and $S(\tau)$ separately
have true regular programs of budgets seven and six. The entries
of the lower pair are also separately obtainable over the four-gate
prefix in two additional products each.
Here the constants are local to the given inverse. If there is
no true history-39 inverse at the target, this assertion is empty.

**Ordinary true data.** Use the 49-dimensional chart consisting of
the normalized lower program and one free monic degree-24 readout.
The six extra parameters of (1) give the full upper chart on a
dense open set. Its differential has rank 55 at general points
by the actual history-39 dominance. Every exceptional proper
semialgebraic subset of this upper chart has image of smaller
dimension, so we can impose ordinary conditions at all its
representations of a general $N$. In particular the differential
to $(Y,S)$ in the 49 coordinates has rank 49 there, since the
upper map factors through this pair and the six extra parameters.
The target pair lies in the smooth embedded dimension-49 locus
of $\overline{\mathcal T}$, with its tangent space supplied
by those 49 parameters. Indeed the other strata have dimension
at most 48, hence their image under (1) has dimension at most 54.
Locally this smooth locus is already covered by the chart,
by the inverse function theorem on the stratum.

The one-mark map of §4 has differential of rank 50 at these
ordinary true points. To verify this, recover the inverse data
on its indicated sheet by analytic formulas. The Catalan root
$b'=-\eta$ is simple generically already at true points.
With $a_F$ the $TH$ coefficient of $F$ and $n$ the
$H^2$ coefficient of $G$ in the product basis, the other
root is $n-(a_F+\eta)/2$ by CATALAN-TAIL §1.
Equality removes only one value of the free $\eta$.
The six linear pivots are nonzero generically, for example
by specializing $S$ to the genuine first mark and using
FIFTH-MARK §4. The specified mark is a simple root of at
least one of the two position polynomials: the gcd of the
two quintics has degree two with two distinct roots at
general true points by PENCIL-44 §4. Its input difference
has the nonzero reconstruction guards there. Thus the
recoveries in §4 define a smooth local left inverse of
the one-mark map at the chosen true presentation.

For individual regularity of $Y$ use the lower full differential,
which is a generic condition on the standard upper chart. Its
normalization to constant zero costs only the independent constant
readout. For $S$ one can also see dominance directly over
the space of all monic degree-24 elements of $V^2$ at each
prefix. Write a desired element as $C^2+M$ modulo $V$
where $C=T+P/2,\ M\in(E+\mathbb RH)^2$.
Choose a nonzero real $l$, and use [PARALLEL-REPAIR](PARALLEL-REPAIR.md) §1 to solve
$fg\equiv M+2l^2H^2$ modulo $V$ with operands in
$E+\mathbb R H$. Then
$$
  2\big((C+lH)^2-((f-g)/(2\sqrt2))^2\big)
     -\big((C+2lH)^2-((f+g)/2)^2\big)
                       \equiv C^2+M\pmod V .
$$
These are two true marks at distinct positions.
[PENCIL-SELECTION](PENCIL-SELECTION.md) §4 proves dominance of this unrestricted first
factor projection as the prefix varies. Thus the projection
to $S$ is submersive at general points. All these regular
single-output properties persist nearby. They allow unrelated
program choices for the two members of the pair.

**Fixed-target curve and rates.** Adjoin the six parameters
of (1) to the one-mark source. This gives dimension 56 and
the upper map is submersive at the true points, since its
restriction to the 55-dimensional true source already has
invertible differential. The true source is contained via
the chosen first mark and the actual second direction. The
fiber at $N$ is locally a nonsingular analytic curve.
Use a parameter with nonzero velocity. The derivative of its
pair $(Y,S)$ cannot be tangent to $\overline{\mathcal T}$.
If it were, that derivative together with the six external
velocities would come from the true upper source, and the
invertible upper differential would force all these velocities
to vanish. The rank-50 statement then contradicts the nonzero
velocity in the one-mark source.

Distance of the pair to the smooth embedded locus is now
bounded below by a positive multiple of $|\tau|$ by taking
a local defining map of full rank. The retraction in §3 has
bounded derivative on a small neighborhood, so this also
bounds $\rho_{44}$ below up to a fixed factor. Its upper
bound follows by using the original true space.

Finally require the head guards of PAIR-OBSTRUCTION §§2–5
at the true pair $F,G$, permissible by the witness in §5
there. On compact subsets near these ordinary points,
$$
                 \rho_{44}(Y,S)\le C\rho_{24}(F,G) .                \tag{6}
$$
Indeed given two sufficiently close simultaneous readouts
in degree at most 24, use the normalization and solved
prefix of PAIR-OBSTRUCTION §5. Before forming the new product
subtract the row-24 multiple of the first readout from the
second. This produces two actual readouts of degrees 24 and
20, close to the prescribed $F,G$. Their real four-product
space is recovered smoothly. Project $w,v$ in (4) into it,
and use the same $\eta$ and these two readouts to give both
$Y',S'$ in one seven-product space. Neither exceeds 44,
and the errors are $O(\rho_{24})$ along a minimizing sequence.
There is no need to project a first-order error in the program
parameters through a singular inverse. For discrepancies
outside the given neighborhood use boundedness of the local
data. Equation (6) and approximation by the actual six-product
space at the center prove the second part of (5).

## 6. Consequences and scope

The strict individual perturbations of THREE-SHARED §4 can
simultaneously require positive $\rho_{44}(Y,S)$ and positive
$\rho_{24}(F,G)$ on the same flag. Use the one-mark domain
of §4 here and, in the upper output, write
$w_{\rm upper}=\alpha S$ with arbitrary nonzero $\alpha$
sufficiently small. The parameter $\eta$ and $v$ of $S$
remain free. Choose the generic one-mark points outside
$\overline{\mathcal T}$ by dimension and retain the strict
lower pair obstruction by openness. The other strict and generic
conditions apply on the same neighborhood by the dominance
in THREE-SHARED. Thus neither joint test is redundant even for
a flag with individually regular outputs at all three budgets.

For approximation of a **different** upper target the infimum
in §3 ranges over all these choices. A positive pair loss on
any one family cannot supply a positive upper error by itself.
In particular this does not establish an implication from
$\mathcal E_{44}=0$ to $\mathcal E_{56}=0$. It demonstrates
the additional obstruction that would have to be controlled
for an argument using these pairs.

## 7. Comparison on a neighborhood and the full two-dimensional fiber

In fact ordinary points admit both directions of (6) on a
**neighborhood in the full weak family**. For every general true
presentation as in §5 there are a neighborhood and constants
$c,C>0$ such that
$$
  c\,\rho_{24}(F,G)\ \le\
              \rho_{44}(Y,S)\ \le\ C\,\rho_{24}(F,G).               \tag{7}
$$
Allow all 51 coordinates in (4), with neither position required
to remain a product. There is no restriction on which actual
programs their two distances compare to. The normalization
$Y_0=0$ is retained.

For the new direction first make the local left inverse in §5
unambiguous for *all* nearby ordinary true pairs. In addition to
the guards there, require the Catalan equation with $S$ to have
nonzero determinants at both roots, with the seventh residual
nonzero at the wrong root. These are open algebraic conditions
on the true ordered source. They hold simultaneously at the
witness of FIFTH-MARK §4 by taking $S$ there equal to the reduced
product $P$. Subtracting a constant from the degree-44 output
does not affect the rows used in any of these tests. The displayed
nonidentities therefore hold generically even with the seven
coordinates of the monic readout free. The exceptional locus has
dimension at most 48 in the true 49-parameter source. The extra
six coordinates in (1) cannot cover a general upper target from it.
The same dimension argument avoids the closure of the projected
nonstandard pairs of §2.

The root selected by the remaining row and the six linear solves
now give an analytic function of $(Y,S)$ returning $(F,G)$
on the full local weak chart, by the necessity argument of §4.
In a small ambient neighborhood use the simple root continuation
and the same formulas, without requiring the remaining tests.
Any actual standard pair in that neighborhood must also use this
root, since the wrong residual stays nonzero.

Its recovered $F,G$ are simultaneous six-product readouts.
Apply the retraction of §3 to a near-minimizing pair in
$\rho_{44}$. These pairs can be taken arbitrarily close to the
center as the data approach it by using the true space there
as a competitor. All retracted pairs then lie in the standard
image. Both the retraction and recovery have bounded derivative.
Thus $\rho_{24}$ is bounded above by a constant times $\rho_{44}$.
The other direction was proved without any marked restriction
in the argument for (6).

This strengthens (5). Use all 51 weak coordinates and the six
external coordinates. At a general real true inverse of (1)
the fiber fixing the entire $N$ is a smooth analytic **surface**
through the inverse. For local analytic coordinates
$z\in\mathbb R^2$ on it, centered at the true point,
$$
                \rho_{44}\asymp\rho_{24}\asymp\|z\| .               \tag{8}
$$
Indeed the 51 coordinates are locally recovered analytically
from the pair by (4) and the reconstruction just proved. The
weak output derivative is onto since it is onto already on
the true source. A tangent to this surface whose pair derivative
is tangent to the true 49-dimensional image lifts to a tangent
of the true source with the same six external derivatives.
Since the upper output is fixed, all these derivatives must
vanish by invertibility on the true source. Injectivity of
the weak pair derivative then kills the surface tangent.
Projecting onto normal coordinates of the true image gives
an injective linear map on the two-dimensional tangent plane.
Its least singular value is positive. The same retraction
estimate as in §5 and a first-order expansion prove (8).

There is a useful way to get the two coordinates in (8) directly
from five-product distances. Choose disjoint closed short intervals
$I_i$ around the two genuine positions $t_i$ at the center,
each with $t_i$ in its interior. Put
$$
   d_i=\inf_{t\in I_i}\rho_5^{\,\sigma}(F+tG,H),\qquad
   \sigma=\operatorname{sgn}(2\operatorname{res}\sqrt H)
$$
as in [SIGNED-GLUING](SIGNED-GLUING.md). Here the choice is
locally fixed since the residue is generically nonzero. There
are analytic coordinates $z_i$ on the surface at the true point
in which
$$
          d_i\asymp |z_i|,\qquad
          \max(d_1,d_2)\asymp \rho_{24}\asymp \rho_{44}.             \tag{9}
$$

To prove this, use the ordered weak source (4). Before fixing $N$,
at a marked position $t$ the two square constraints are locally
independent equations. Indeed the four input-difference coordinates
are recovered smoothly up to a sign by positive first square
and nonzero $\Delta$, as in PENCIL-44. Their derivative has rank
four in the six-coordinate square target. One can therefore
use two analytic defining equations. Their norm is comparable to
the distance to the product condition with this position and
prefix. For the lower estimate, a nearby product has nearby
square data by the smooth quotient calculation. For the upper
estimate, change just the lower six quotient entries by projecting
onto the local square sheet. No other square input branch can
give an unobserved limit here, by the same signed scalar divisions.
[FIVE-JOINT](FIVE-JOINT.md) gives comparability to the moving
five-product distance as well. Requiring the indicated sign
does not change this estimate since the constructed upper bound
keeps the prefix.

At each of the two points varying the scalar position changes
at least one equation to first order, by simplicity of the
common root. Solve that equation for $t$, and take the remaining
equation as $z_i$. The minimum of the two-equation norm over
the interval is comparable to $|z_i|$: use the solved position
for one direction. For the other use the nonzero first derivative
to bound the distance to that position by a multiple of the first
residual, then use Lipschitz continuity of the other one.
Intervals can be taken sufficiently short from the outset.

With both positions still fixed, one can vary independently
the two lists of six square entries by varying the lower
six-vector of $F$ and that of $G$. The coefficient matrix
has scalar rows $(1,t_i)$ up to the common nonzero factor.
The adjusted constant of $w$ has no effect on these equations.
Thus the two solved constraints $z_i$ are independent on the
weak source. Their common zero set near the base point is exactly
the true source, by the reconstruction from two distinct real
marks in [MARKED-CURVE §3](MARKED-CURVE.md). Its tangent meets
the fixed-$N$ fiber trivially by the ordinary upper differential.
Consequently the $z_i$ restrict to coordinates on that fiber as
claimed.

This is a two-sided comparison of joint losses through three
successive budgets on the same neighborhood, retaining all
competing approximants in the distance functions as defined.
The nonzero losses can coexist with zero **individual** errors
throughout this neighborhood. The proof requires a true center
and gives no uniform bound at a singular or escaping center.

If rows above the requested degrees are allowed to be small and
nonzero, [the unrestricted flag obstruction](JOINT-LEAK-44.md)
still gives positive distance on the punctured one-mark arc for
general $N$. The linear rates here use the stated readout caps.
