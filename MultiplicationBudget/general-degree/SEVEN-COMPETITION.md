# Seven-to-eight comparison by competition among all real lower programs

Use the Euclidean coefficient errors $E_7=E(7,44)$ and
$E_8=E(8,56)$ of [WORST-ERROR](WORST-ERROR.md), for the **full** real same-degree
closures. We give an error comparison under geometric hypotheses
on a family of real response vectors. The hypotheses concern the
best scores in a competition among lower programs. They do not
demand a continuous inverse, a program valid on a whole region,
or even nonempty sets of competing programs at every point.
The lower error will be used precisely to ensure the last
property at a controlled tolerance.

**Result.** The boundary and balance conditions of §3 with uniform
constants imply
$$
                        E_8\le C E_7^{2\alpha/53} .                 \tag{1}
$$
In particular they imply $E_8>0\Rightarrow E_7>0$. Without
these hypotheses a positive gap relative to the sending error
forces either a boundary failure or a balance of at most twelve
maximizing real lower responses at one divisor. Formula (7)
gives the corresponding inequality with an explicit type of
geometric defect. We do not prove that either defect vanishes.
The final lift uses actual history 39, so the receiving estimate
holds as well when other eight-product histories are admitted.

## 1. The full error controls the regular charts up to a fixed constant

Here is a useful general observation on the same-degree models.
Write $K$ for the full closed cone, $K_0$ for the closure of the
regular outputs of the dominant charts, and $E,E_0$ for their
respective errors. Suppose
$$
                  K\subseteq K_0\cup\{P=0\}
$$
for a nonzero polynomial in the ambient coefficient vector.
Then $E\le E_0\le C_0 E$, with $C_0$ depending only on the
ambient dimension and the degree of $P$.

Indeed let $a$ be a unit vector with $d=\operatorname{dist}(a,K_0)>0$.
The polynomial $p(z)=P(a+dz/2)$ is nonzero. On polynomials of
degree at most $\deg P$ the maximum gradient norm on the unit
ball is bounded by $C_1$ times the maximum absolute value on
the half ball. This follows by equivalence of norms in finite
dimension, or by interpolation on a fixed grid inside the half
ball. Normalize that absolute maximum to one and choose a point
attaining it. On a ball of radius $b=1/(2+2C_1)$ about this
point the polynomial does not vanish. Scaling back gives a
ball of radius $bd/2$ missing the entire $K$, with center of
norm at most two since $d\le1$. Homogeneity yields $d\le4E/b$.
The proof never assumes that deleting nondominant images
preserves a positive error exactly.

At degree 44 the hypothesis follows from the single dominant
program history and the regular chart of [CUBIC-LINE](CUBIC-LINE.md), by the
generic classification and semialgebraic dimension. Only
a lower-dimensional set can be lost in taking the regular
locus and imposing generic prefix and mark guards. Its
closure is contained in a proper algebraic set. The same
argument works for the complete lists of dominant charts
at 32 and 56. In particular on any compact set of centered
monic lower inputs there is a constant $C_2$ such that
$$
        \inf_{x}\|Z_x-Z\|\le C_2 E_7 ,                             \tag{2}
$$
where $Z_x$ ranges over actual regular **centered monic** outputs
of the dominant seven-product chart. For small $E_7$ normalize
a close full-coefficient approximation by dividing by its
leading coefficient and translating by its center. The
normalization is uniformly Lipschitz in a fixed neighborhood
of the compact set, preserves these program choices and
fixes the centered monic inputs. For larger $E_7$ the estimate
follows on increasing the constant by using one fixed regular
program. The constants do not involve the unknown values of
either error.

## 2. Eleven response coordinates, using all seven-product inverses

Work first with centered monic $N$ of degree 56 in the compact
box $\mathcal B$ with $|N_j|\le1$ for $0\le j\le54$.
We may restrict $\mathcal B$ throughout to a dense subset.
The test parameter is the coefficient vector $d$ of
$$
                D=X^{12}+\sum_{j=0}^{10} d_j X^j,\qquad
                              Z_d=\pi_D N .
$$
Here $\pi_D,\rho_D$ denote quotient and remainder.
Work on any closed Euclidean eleven-ball $B$ in the $d$ space
of positive radius lying in $\|d\|\le R$, with $R$ fixed.
The ball may depend on $N$ and the tolerance used below.
All $Z_d$ lie in a common compact set by monic division.

Use **all** the real ordered choices $x$ of a monic centered
seven-product program on the ordinary dominant chart, using all
43 centered monic parameters including the four low readouts.
Its output is $Z_x$. Write
$$
 \begin{aligned}
 E_0'&=\langle1,X,X^2,X^4\rangle,\qquad
 V=E_0'+\langle H,T\rangle,\qquad T=HL,\\
 W&=V+\langle P_1,P_2\rangle,\qquad
                  P_i=(T+U_i)(T+U_i'),\quad U_i,U_i'\in E_0'+\mathbb RH ,
 \end{aligned}
$$
with the notation of [PENCIL-44](PENCIL-44.md). Use $h=\operatorname{res}(H/L)\ne0$.
A shift of either mark by $V$ is immaterial. The twentieth
coefficient of the difference is nonzero. The formulas may be
evaluated in the polar chart with positive spacing instead,
and a fixed order of its two positions. The span, its
projections and all residuals below are intrinsic to the
indicated spaces.

First compute a monic twelve $\widehat D$ in $V$ by matching
rows $8,4,2,1,0$ of $D$ in order, starting at $T$ and using
$H$ and the four old readouts. Let
$$
             a_x(d)=(D-\widehat D)_{10,9,7,6,5,3}\in\mathbb R^6 .
$$
This is the entire remaining discrepancy, so
$\|D-\widehat D\|=\|a_x(d)\|$. Normalizing the divisor at this
step is important because the later residue must use a divisor which
is actually available.

In $\Pi_{11}$ take the seven columns of $\rho_{\widehat D}W$
on $1,X,X^2,X^4,H,P_1,P_2$. Solve on rows
$0,1,2,4,8,10,11$ to match $\rho_{\widehat D}N$ and let
$b_x(d)\in\mathbb R^5$ be the remaining discrepancies in
rows $9,7,6,5,3$. Require this seven-row minor nonzero. The
linear combination used by the solve gives $w\in W$ with
$$
           \|\rho_{\widehat D}N-\rho_{\widehat D}w\|=\|b_x(d)\| .
$$
For every fixed $d$ the minor condition removes only a proper
algebraic subset of the parameter chart. For example at any
$H,L$ with $h\ne0$ take
$P_1=(\widehat D+H)^2$ and
$P_2=(\widehat D+H)(\widehat D+X^2)$.
Modulo the old five columns the last two give $H^2,HX^2$.
The first has row 11 equal to $h$, by dividing $H$ by the
quartic in $\widehat D=H(L+\ell)+f$, $f\in E_0'$, and using
centering on the remaining product of quartics. The second
has row 10 equal to one and row 11 zero. The required
degree-twenty difference is nonzero. This also gives a
nonempty open test in polar coordinates by taking the two
means and half-differences, and removing operand constants.
Thus one can impose this condition separately at every $d$
without changing (2). This does not require the solutions to
remain in one coordinate patch of a compactified inverse.

The response is the vector
$$
                     F_x(d)=(a_x(d),b_x(d))\in\mathbb R^{11}.
$$
For $\|Z_x-Z_d\|<\epsilon\le1$ and $\|F_x(d)\|\le1$, the following
bound holds for an **actual** lift with a constant depending
only on $R$.
$$
        \operatorname{dist}(N,K_{8,39})
                   \le C_3(\epsilon+\|F_x(d)\|).                    \tag{3}
$$
Indeed $\pi_{\widehat D}W\subseteq V$ by [COMMON-FIBER](COMMON-FIBER.md) §2.
Use the real seventh readout $Z_x-\pi_{\widehat D}w$,
multiply by $\widehat D$ and add $w$. This is a genuine
history-39 output
$$
      \widehat D Z_x+\rho_{\widehat D}w .
$$
The error is bounded by the residue discrepancy plus
$\|\widehat D\|_1\|Z_x-\pi_{\widehat D}N\|$. Since
$\|\widehat D-D\|\le1$, the quotient difference from $Z_d$
is bounded by a uniform Lipschitz constant times $\|a_x(d)\|$
on a compact set. This proves (3) without bounding any gate
operand, any inverse of a residue matrix or its condition number.

## 3. A competition and the two geometric tests

For each $N,d,\epsilon$, score a regular real lower program
$x$ by a continuous nonnegative function $s(x,d)$ which is
positive exactly when
$$
        \|Z_x-Z_d\|<\epsilon,\qquad
        \text{the stated guards and the residue minor hold}.
$$
Use a score tending uniformly to zero as $\|x\|\to\infty$
or at an excluded boundary, for each fixed tolerance and ball. For instance in ordered real
coordinates take
$$
    \frac{(\epsilon-\|Z_x-Z_d\|)_+}
         {(1+\|x\|)(1+\|F_x(d)\|)}
              \prod_{\text{guards }g}
                         \frac{|g|}{1+|g|}.                         \tag{4}
$$
Use the positive part for an open sign guard such as the spacing,
include all chart denominators, regularity and the residue
minor, and put the score equal to zero off the admissible chart.
For rational guards one can use numerator tests on their
nonvanishing domains, including all denominators as separate
factors. Equivalently use polar coordinates with the square
root of the spacing as positive parameter. Then all guards
can be taken polynomial after clearing nonzero denominators.
These choices give continuity, including at the excluded
boundary. The decay estimate is uniform for each fixed
$\epsilon\le1$. Additional continuous strictly positive
weights bounded by one may be chosen. The proof works for
any such choice. Neither optimization nor a continuous
selection of a program is being assumed as a theorem.

At $d$ where the supremum is positive it is attained. Denote
by $\mathcal R(d)$ the set of vectors $F_x(d)$ at **all**
maximizing lower programs. Where the supremum is zero take
this set empty. Here are tests with $\alpha>0$ and $L>0$ fixed.
Allow a continuous map $Q:B\to\operatorname{GL}_{11}(\mathbb R)$
to precondition the responses, including the identity.

1. **Boundary.** There is a continuous map
   $b:\partial B\to S^{10}$ of nonzero degree such that every
   $v\in\mathcal R(d)$ with $\|v\|>L\epsilon^\alpha$
   satisfies $\langle b(d),Q(d)v\rangle>0$ on $\partial B$.
2. **Interior and boundary ties.** Among any at most twelve
   members of $\mathcal R(d)$ with norms greater than
   $L\epsilon^\alpha$, zero is outside their convex hull.

The conditions only test positive maximizers. In particular
they are vacuous at any point where the lower problem has no
admissible program near the tested quotient. They are sufficient
if they hold for all sufficiently small tolerances and every
$N$ of the specified compact box, with uniform $R,L,\alpha$
but otherwise variable balls, scores and preconditioners.
We can take $\alpha\le1$ by decreasing it. The second test
is implied, for example, by the strict pairwise bound
$$
               \langle v,w\rangle>
                           -\|v\|\,\|w\|/11                        \tag{5}
$$
on the vectors being tested. Indeed any convex dependence
among at most twelve normalized vectors would pair with
one vector having coefficient at least $1/12$, contradicting
(5). One may test directions after any common invertible
linear change at that point. The boundary test also permits
the usual outward pointing test on a ball.

**Proof of the compact comparison.** Suppose
$C_2 E_7<\epsilon$, with $C_2$ as in (2) on the fixed compact
set for $Z_d$. Every point of $B$ then has positive score
supremum. This is the step using the worst sending approximation
over **all** inputs. In particular the result is not premised
on an independently constructed family already covering the
quotients in question. The score maximum is bounded away
from zero throughout the ball, by compactness using a
neighborhood of positive score at each point. Maximizing
parameters therefore stay in a bounded set a positive
distance from the excluded boundaries, for these fixed
$N,B,\epsilon$. The graph of $\mathcal R$ is compact by
continuity and passage to maximizing subsequences. These
bounds need not be uniform as $\epsilon$ tends to zero.
Indeed, given a sequence of maximizing programs over converging
base points, take any converging subsequence of their bounded
parameters. The same positive lower score bound holds in the
limit, so no denominator or strict guard can degenerate.
For each fixed competitor the maximizing inequality passes to
the limit by continuity of the zero-extended score. This proves
closedness of the maximizing graph without requiring a continuous
inverse even locally. The response vectors are continuous on
this compact graph.

We claim there is a $d$ with $0\in\operatorname{conv}\mathcal R(d)$
or with a maximizing response of norm at most
$L\epsilon^\alpha$. Otherwise take finite covers of the ball
by balls of radius tending to zero, choose one maximizing
response at the center of each and form continuous convex
combinations by subordinate partitions of unity. Apply
$Q(d)$ to these combinations. The resulting maps are
nonzero for all sufficiently fine covers. Indeed if a
sequence had a zero, pass the base points to a common limit,
reduce the convex combinations to at most twelve terms and
use compactness of the graph. The result is a forbidden
convex dependence at one base point. On the boundary these
maps have positive inner product with $b$ for the same reason. A violating term would limit to a violating boundary response.
Thus after normalization they extend to $B$ and on the
boundary are homotopic to $b$ by straight-line interpolation
and normalization. This contradicts nonzero degree. The
claim follows.

By the tie test and the elementary twelve-term convex hull
bound in dimension eleven, a small positive-score response
must occur. Estimate (3) gives
$$
          \operatorname{dist}(N,K_{8,39})
                         \le C_4\epsilon^\alpha                   \tag{6}
$$
for small enough $\epsilon$, independent of how many branch
changes or near-singular parameters occur. This proof requires
no uniqueness of a maximizing program even on the boundary.

## 4. From the compact comparison to ordinary worst error

Take a positive-error unit maximizer $p$ of the full receiving
budget and choose output sign with $c=p_{56}>E_8$ as in
WORST-ERROR. By [BOUNDARY-AXES](BOUNDARY-AXES.md), $|p_{55}|\le2^{66}\sqrt c$.
With $t=A/\sqrt c$ and a sufficiently large absolute constant
$A$, the normalized polynomial $p(tX)/(ct^{56})$ has top
coefficient one and its next and lower entries are all small.
Indeed the next has modulus at most $2^{66}/A$ and at drops
$j\ge2$ the bound is $c^{j/2-1}A^{-j}\le A^{-j}$.
Centering by its next coefficient divided by $-56$ is a
uniformly bounded operation. A fixed sufficiently large
$A$ puts the centered target inside $\mathcal B$ by continuity.
An estimate holding on a dense subset extends to the box
by continuity of distance to the closed receiving cone.

Undo the translation at a bounded norm cost, remove the
three free rows and apply the substitution $X\mapsto X/t$.
Its norm after those rows are removed is $t^{-3}$. Estimate
(6) thus yields
$$
       E_8\le C_5 c\, t^{53}\epsilon^\alpha
                       \le C_6 E_8^{-51/2}\epsilon^\alpha .
$$
Let $\epsilon$ decrease to $C_2 E_7$, with arbitrary positive
$\epsilon$ when $E_7=0$. If that threshold is too large to
apply the small-tolerance statement, $E_8\le1$ suffices after
increasing the constant. This proves (1).

## 5. An inequality without the two geometric assumptions

Here is the exact alternative supplied by the proof. Fix
$R\ge1$, $0<\epsilon<1$ and $N$ in the box. Choose any
allowed ball and score as above. Let the boundary penalty
be zero if there is a nonzero-degree map satisfying the
boundary test **on every positive-score maximizing response**,
and one otherwise. Let the tie penalty be the supremum
over $d\in B$ and convex dependences of at most twelve
positive-score maximizing responses of the minimum of one
and the smallest norm in the dependence. It is zero if
there is no dependence. Denote by $J_R(N,\epsilon)$ the
infimum over the balls and scores of the larger of the
two penalties. Let $J_R(\epsilon)$ be its supremum over
the box. No genuine upper inverse, or radius depending
on the unknown errors, occurs in these penalties. They
can be bounded by working only with lower programs,
division, and the directions of the eleven discrepancies.

For every $C_2 E_7<\epsilon<1$ we have
$$
                 E_8^{53/2}\le C_7\big(\epsilon+J_R(\epsilon)\big).  \tag{7}
$$
In fact for any ball and score with penalty strictly below
one the boundary argument forces a convex dependence.
Every term comes from an actual lower program. If the tie
penalty is below one, one of them has norm bounded by that
penalty, so (3) applies. For a penalty at least one the
bounded norm on $\mathcal B$ suffices. Now take the
infimum, the supremum and the same scaling as in §4.

In particular, if $E_7=0$ but some $N$ is at positive
distance from the full receiving closure, then at that
normalized $N$ and every sufficiently small tolerance
every boundary test of nonzero degree which succeeds
must have an interior tie of at most twelve real lower
maximizers whose discrepancies surround zero and whose
norms are **all bounded away from zero**. This is a
necessary condition for that combination of the two
budgets, with the lower candidates allowed to vary at
every divisor. The argument does not prove that these
directional ties or boundary failures are absent.

## 6. A second sufficient condition using one ordered scalar on a path

There is a different comparison which asks for a path in
**ten rational equations** without solving for a lower program
along it. The existence and traversal of a real lower sheet
is where density at seven products enters. The other assumptions
are geometric and are not verified here for all $N$.

### The common equations

Write $u=H_6$. It is a primitive coordinate for the unlabelled
degree-44 problem at general data. One way to see this is the
$S_m$ argument of [TERMINAL-MONODROMY-44](TERMINAL-MONODROMY-44.md). Two different values
occur on regular sheets, as is seen by the complex 41st-root
dilations of the nonzero sixth coefficient at $X^{44}+X^3$
of CUBIC-LINE. They persist generally. Equality of two
unlabelled values as algebraic functions would give equality
on every pair by double transitivity. Thus the values
are distinct and generate the unlabelled field. Write
$P_Z(U)$ for the monic minimal polynomial of $u$ of degree $m$.

Use a real Zariski open set of the **full 43** centered monic
lower coordinates, including the four low readouts, on which the
coefficients of that polynomial are regular, the roots are
simple, and all ordered covers in use are finite unramified
with their true program guards. This set exists by generic
finiteness, characteristic zero and the generic chart
classification. More explicitly one can remove all
nondominant lower images, the projections of the chart
boundaries in the projective closures of their graphs, and
the critical or exceptional values. The ordered realization
can be taken in the mean and half-difference coordinates
with the extra positive square root for the spacing.
The two sign choices of that root give the same unordered
pair. In particular an actual regular real solution lifts
continuously along any real path in this set, since the
finite covers are locally disjoint unions of graphs and
complex conjugation preserves the lifting. The open guards
cannot change sign along such a lift.

Set $Z=Z_d=\pi_D N$. For any ordinary lower sheet at $Z$,
the first coordinate of the response is
$$
       d_{10}-\widehat D_{10}
       =\frac{u-u_*}3,\qquad
                        u_*=N_{54}-4d_{10} .                       \tag{8}
$$
Indeed $Z_{42}=N_{54}-d_{10}$, $Z_{42}=4u+3L_2$ and
$\widehat D_{10}=u+L_2$.
The other ten coordinates of the response depend rationally
on $(N,d)$ and the **unlabelled** sheet of the lower map.
In particular the last five discrepancies depend on the
actual remainder as well as the quotient. To make the
parameter field explicit, use the polynomial change
$$
     (N,d)\longleftrightarrow (Z,d,B),\qquad
        Z=\pi_D N,\quad B=\rho_D N\in\Pi_{11},\quad N=DZ+B .
$$
Here $B$ is a remainder polynomial, unrelated to the balls
in §§2–3. The eleven divisor coordinates and the **twelve**
coefficients of $B$ are all independent over the lower target
field. At an arbitrary trial sheet, before the scalar
coincidence in (8), the vector in the residue solve uses
$\rho_{\widehat D}(DZ+B)$. In general it is not just $B$.
At a coincidence of all six divisor rows it becomes $B$.

The choices of factor order and of the two marks do not
affect the affine projection of the residue onto the
seven specified rows. Thus there is a vector of ten
polynomials
$$
                 R(N,d,U),\qquad \deg_U R<m,
$$
with coefficients rational in $(N,d)$, evaluating to these
ten coordinates on each sheet at its value $U=u$. This
uses the power basis in the field generated by $u$, extended
by all 23 independent divisor and remainder coordinates.
Equivalently interpolate at the $m$ roots of the minimal
polynomial. The degree restriction makes the representative
unique. Its first five coordinates are independent of $B$,
and the remaining five are affine in $B$ in the displayed
coordinates by linearity of the residue solve and the
interpolation at nodes independent of $B$.

In what follows restrict $(N,d)$ also to the open set where
the interpolation coefficients are regular and the residue
minor is nonzero on all sheets. That minor is not identically
zero by §2, so the product over all sheets gives a nonzero
test. These conditions are independent of the existence of
real sheets. The displayed change of parameters ensures
that these are genuine open conditions in the full data.
Along a path at fixed $N$ one always takes $Z=\pi_D N$
and $B=\rho_D N$ anew at the current $d$, without making
any extra change to the target.

### A path suffices

Suppose that for a dense set of centered monic $N$ in the
box there is a continuous path of real $d$ from $d^-$ to
$d^+$ staying in all the indicated opens and satisfying
$$
             R(N,d,u_*(d))=0 .                                  \tag{9}
$$
At the initial point let $u_*$ be strictly below **every**
real root of $P_{Z_d}$, and at the final point strictly
above every such root. One may instead test only real
roots corresponding to true programs, or reverse both signs.
For instance a pair of sufficient endpoint tests is
$u_*<-(1+\max |p_i|)$ and $u_*>1+\max |p_i|$ using the
nonleading coefficients $p_i$ of the corresponding monic
polynomials. These inequalities are not existence assertions
for real roots. Nor does (9) itself require
$P_{Z_d}(u_*)=0$.

Then $E_7=0$ implies $E_8=0$. Indeed the starting $Z_{d^-}$
lies in an ordinary lower unramified open set. By (2) and
the finite covering property, lower density supplies a
true real sheet there. Follow it along the path. Its real
$u$ must equal $u_*$ somewhere by continuity. At that
point (8) and (9) give all eleven exact zero discrepancies.
The product construction in (3) is exact. Closure gives
the result on the entire box and hence on all targets.

More generally suppose for every sufficiently small
$\epsilon>0$ and dense $N$ such a path exists with
$\|d\|\le R_0$ uniformly, (9) replaced by
$\|R(N,d,u_*(d))\|\le L\epsilon^\alpha$, and the initial
$Z_{d^-}$ at distance at least $\epsilon$ from the complement
of the chosen lower unramified open set in the centered
monic coefficient space. All other points of the path need
only lie in the indicated opens. If $C_2 E_7<\epsilon$
then a nearby actual lower program from (2) can be continued
along the short segment to $Z_{d^-}$ inside the open ball.
Continue to the crossing as above. There is **no dependence
on an inverse derivative bound or the interpolation norm**. At the crossing the polynomial value itself is the discrepancy,
since $u=u_*$. Here $Z_x=Z_d$ exactly, and
$\|D-\widehat D\|$ and the actual residue discrepancy
are each at most $L\epsilon^\alpha$. The proof of (3) with
zero lower-quotient error and the fixed bound $R_0$ gives
an upper error at most $C(R_0)L\epsilon^\alpha$. The scaling
of §4 proves (1) directly, here for any fixed $\alpha>0$.

A useful sufficient criterion for the exact paths uses a
cylinder $[a,b]\times B^{10}$ in coordinates $(u_*,d_{\ne10})$.
Require that the ten functions in (9) have no pole in the
cylinder and no common zero on its lateral side. Require nonzero
degree on the first ten-ball for the map given by those
functions. Assume the common zero set lies in the indicated
opens and satisfies the endpoint comparisons on the two end
faces. Then one component of that zero set joins the faces.
For a proof, otherwise divide its finitely many compact
semialgebraic components into those meeting the initial
face and all others. Choose disjoint relative open
neighborhoods of these two compact sets, the first avoiding
the final face and the second avoiding the initial face.
The degree on each slice of the first neighborhood is locally
constant in the cylinder parameter. Indeed near a fixed slice
isolate its compact zero set by a fixed open subset of that
slice with closure inside the neighborhood, and use compactness
to exclude new zeros elsewhere in that neighborhood for nearby
slices. Homotopy invariance on this fixed open subset applies.
This would propagate the nonzero degree to the empty final
slice. The contradiction proves the component assertion, and
semialgebraic connected components are path connected. The
test concerns ten residual equations and endpoint data,
with the last scalar crossing supplied by the lower budget.

### The correct norm of the ten discrepancies

The equality $u=u_*$ enforces **only** the row at degree ten
of the divisor. It does not make all other five rows agree.
To measure the residual without any bound on $d$, write the
ten entries of $R(N,d,u_*(d))$ as two polynomials $a,b$, placing
the first five entries on rows $9,7,6,5,3$ of $a$ and the last
five on rows $9,7,6,5,3$ of $b$. All other entries are zero.
Put
$$
        \widetilde D=D-a,\qquad
        \mathcal E(N,d)=
              \big\|\widetilde D\,\pi_{\widetilde D}(aZ_d)+b\big\|.
                                                                    \tag{9a}
$$
This expression uses only the ten rational discrepancies,
the trial divisor and the given upper data. It is defined
whether or not $u_*$ is a root of $P_{Z_d}$, since
$\widetilde D$ is always monic of degree twelve. The zero
set of (9a) is exactly (9). Indeed $b$ has degree below
twelve, and $a Z_d$ has degree at least 44 if $a$ is nonzero.

At a crossing of a genuine sheet with $u=u_*$ we have
$\widehat D=\widetilde D$ by (8) and all five other rows
of $a$. In particular $b=\rho_{\widehat D}N-\rho_{\widehat D}w$
for the actual old readout $w$ recovered in §2. The complete
reconstruction error of the true history-39 output is
$$
 \begin{aligned}
   N-(\widehat D Z_d+\rho_{\widehat D}w)
     &=aZ_d+B-\rho_{\widehat D}N+b\\
     &=\widehat D\,\pi_{\widehat D}(aZ_d)+b ,
 \end{aligned}
$$
since $N=\widehat D Z_d+aZ_d+B$ and $\deg B<12$.
Thus the error norm equals (9a), without any operator norm
estimate on polynomial division at infinity. Formula (9a)
is the weighted residual used in §7. A bound on the raw
ten-vector alone need not give a uniform bound on the
receiving error for unbounded divisors.

## 7. Qualitative paths already imply a power estimate

Here is a strengthening that does not require an a priori
bound on the divisor, a quantitative separation from the
exceptional set, or even an exact solution of (9).
All endpoint cuts in this section may use **all** real roots
of $P_Z$, so that the path criterion itself can be checked
on the unlabelled algebraic problem without testing any
positive real marking. The lift in §6 remains essential to
obtain an actual program.

For $N\in\mathcal B$ and $\eta>0$ let $\mathcal C(N,\eta)$
be the open set of all real $d\in\mathbb R^{11}$ satisfying
the algebraic open conditions of §6 and
$$
                  \mathcal E(N,d)<\eta .
$$
Say that $d^-,d^+$ are a crossing if they are in the same
connected component of this set and meet the two strict endpoint
cuts of §6, in either order. Define a full-coordinate lower
open set $\mathcal O$ by taking the ordinary 43-coordinate lower open of
§6 and undoing monic normalization
and translation with nonzero leading coefficient. In particular
all lower histories other than the dominant one and all possible
new boundary images are absent on $\mathcal O$. Put
$$
         m(Z)=\frac{\operatorname{dist}(Z,\Pi_{44}
                                      \setminus\mathcal O)}{\|Z\|}.
$$
Here and below $Z$ at a cut is the monic polynomial of actual
degree 44. This margin is positive at every eligible endpoint.

**Qualitative hypothesis.** On a dense subset of $\mathcal B$,
crossings exist for every $\eta>0$. Neither their locations
nor the sizes of their endpoint margins need be uniform.

Under just this hypothesis there exist constants $C>0$ and
an integer $a\ge1$, independent of the two budget errors, such
that
$$
                     E_8\le C E_7^{\,2/(53a)} .                   \tag{10}
$$
The exact path hypothesis of §6 certainly implies the qualitative
one. A useful feature is that even if every crossing goes to
infinity as $\eta\downarrow0$, the estimate does not acquire
a factor from the size of its divisor.

To prove this, let $\lambda>0$ and define
$$
 \begin{aligned}
 J(\lambda)=\sup_{N\in\mathcal B}
     \min\Big\{1,\ \inf \big\{
         \|N-N'\|+\eta:\ &N'\in\mathcal B,\quad 0<\eta\le1,\\
                   &d^-,d^+\text{ a crossing at }(N',\eta),\\
                   &m(Z_{d^-})>\lambda\big\}\Big\}.
 \end{aligned}                                                     \tag{11}
$$
The endpoint quotient in (11) is formed using $N'$.
An empty inner set gives the outer value one at that $N$.
The function $J$ is semialgebraic. Indeed the condition on
components is semialgebraic by applying
[Hardt triviality, Theorem 2.18](https://arxiv.org/pdf/1102.4050#page=10)
to the parameter projection of the sets $\mathcal C(N',\eta)$.
On each piece of the resulting finite partition, the relation
of lying in one fiber component is a finite union of products
of the corresponding components in a fixed fiber, transported
by the semialgebraic trivialization. The remaining conditions,
distances, infima and suprema are semialgebraic by quantifier
elimination. No closedness of the fibers is needed.

The qualitative hypothesis implies $J(\lambda)\to0$ as
$\lambda\downarrow0$. For any small tolerance take a finite
net by points in the dense subset of the compact box, then
choose a crossing for each such point with smaller $\eta$.
Take $\lambda$ below the minimum of their finitely many
strictly positive starting margins. This proves the limit.
The graph of $J$ is one-dimensional and semialgebraic, so it
satisfies a nonzero polynomial equation $P(\lambda,J)=0$.
For instance multiply the nonzero polynomials in a sign
description after observing that the graph has empty interior.
Cancel a common power of $\lambda$ so $P(0,z)$ is nonzero
as a polynomial. Its zero at $z=0$ has some finite order $a$.
For small positive $\lambda$ we obtain
$$
              c J(\lambda)^a\le |P(0,J(\lambda))|
                              \le C'\lambda .
$$
This derivation of the exponent uses only the path data.

For $E_7<\lambda$ every crossing used in (11) admits a true
lower lift. Indeed the ball about the starting input of radius
$m(Z_{d^-})\|Z_{d^-}\|$ is contained in $\mathcal O$. Since
$E_7$ bounds the distance to the **full** lower closure,
this ball contains an actual lower output. The defining
conditions on $\mathcal O$ select the ordinary dominant
chart there. Continue a real solution along the segment back
to $Z_{d^-}$ and then along the crossing. Equation (8) has
a zero there. At that point the lift uses the actual $\widehat D$
and the exact lower quotient. By (9a) its error is below
$\eta$ without any bound involving $\|D\|$. The triangle
inequality now bounds the error at $N$ by $\|N-N'\|+\eta$.
Thus for small $J(\lambda)$ the uniform receiving error on
the box is at most $J(\lambda)$. The cap at one causes no
problem in this range.

Apply §4 to get
$E_8^{53/2}\le C'' J(\lambda)$ when $E_7<\lambda$ and
$\lambda$ is sufficiently small. If $E_7>0$ is small take
$\lambda=2E_7$. If $E_7=0$ let $\lambda$ tend to zero.
All larger values of $E_7$ are covered by increasing the
constant in (10) using the fixed smallness threshold just
obtained. This proves the strengthened result.

In particular the remaining hypothesis here concerns the
geometry of the **common ten** equations on the permissible
open set, or arbitrarily small values of the weighted residual (9a). It asks for
neither an eleventh equation nor the existence of real
lower-program lifts. We have not established this hypothesis
for every general high target.




## 8. The common ten equations have actual transverse arcs

This last check uses the original history 39 without changing
its coefficient assignment. At a general regular realization
the ten equations (9) have a smooth local arc, and the
distinguished real lower sheet crosses on that arc with
a nonzero first derivative. This verifies a local feature
of the test. It does not supply the global endpoint cuts
on every competing real sheet.

For clarity, take the ordinary square ordered coordinates
for the upper program
$$
             N=D Z_{\bar x}+w,\qquad
       D\in T+\langle H,E_0'\rangle,\qquad
                w\in\langle E_0',H,P_1,P_2\rangle .
$$
Here and in this display $\langle H,E_0'\rangle$ is the
span of the octic and the four low entries. These coordinates
consist of the 43 entries of the lower program, five for the
divisor and seven for the readout. They are the chart of
CUBIC-LINE after the triangular changes of §2 there and
COMMON-FIBER §2. Assume its Jacobian is invertible, the
indicated residue minor is nonzero, and the corrected
quotient $Z=\pi_D N$ has a regular lower lift $x$ in the
ordinary open of §6. Specifically $x$ is obtained by
adding $\pi_Dw\in V$ to the six-coordinate readout of
$\bar x$. These are open algebraic conditions at the
general parameters. The corrected lower program and the
original lower program differ by a triangular change, since
the added term is independent of the lower final readout.

The joint map to $(Z,d)$ fails to be dominant because the divisor
belongs to the selected lower space. But the map to
$(Z,d_8,d_4,d_2,d_1,d_0)$ is dominant by setting the upper
readout to zero and varying the five independent entries
of the divisor, together with the lower program.
These five entries are the only ones used in forming
$\widehat D$ on **any** competing sheet. Thus the test of
the residue minor on every sheet holds over a general
upper program by the independent-parameter argument
of §2. The interpolation in §6 has no other essential
denominator here. Indeed the actual data of each regular
sheet are regular functions locally, and interpolation
uses only differences of distinct primitive values after
the residue solves. One may work on these opens using the
symmetric interpolation formula, without deleting points
where an unreduced rational expression has zero denominator.
Together with the known dominance and regularity of the
upper chart, this verifies nonempty real open data for
the hypotheses of this paragraph. The monic coordinates
of the **unrestricted** trial $(N,d)$ in §6 are unaffected
by this restriction at a genuine solution.

Keep $N$ fixed and let $d$ vary near the chosen point.
Use the regular lower inverse at $x$ to lift $Z_d$ to
$x(d)$, with $x(d_0)=x$. Solve the seven residue rows for
$w(d)$ and construct the actual output of (3). This is a
smooth variation of the original 55 coordinates. Subtract
$\pi_{\widehat D}w(d)$ from the lower readout and use
$\widehat D$ as divisor. The seven-row minor ensures that
$w(d_0)$ equals the original upper readout in the chosen
coordinates. All these formulas hold on one ordinary open
neighborhood.

Consider the 11-coordinate response $F(d)=F_{x(d)}(d)$.
If a vector $v$ is killed by its derivative, the six
divisor discrepancies give $\mathrm d\widehat D(v)=v$ in coefficient
coordinates. The map $d\mapsto \widehat D Z_d+
\rho_{\widehat D}w(d)$ has zero derivative on $v$ by the
error identity in §2. The difference in the quotients is
first-order zero when the two divisor derivatives agree,
and the remaining five discrepancies have zero derivative.
Thus the 55-coordinate upper realization has a variation
in the kernel of its differential. The only possible
variation is zero. Its actual divisor derivative is then
zero, forcing $v=0$. This proves that $DF$ is invertible.

On this distinguished real branch
$R(N,d,u(d))=F_{\rm tail}(d)$ and
$u(d)-u_*(d)=3F_1(d)$. Polynomial division in the scalar
variable therefore gives
$$
       R(N,d,u_*(d))=F_{\rm tail}(d)+F_1(d)\,C(d)
$$
for an analytic ten-vector $C$. At the exact base point
$F=0$. Replacing its tail by the common residual preserves
invertibility there by a triangular row operation. Thus the
map $(F_1,R(N,d,u_*))$ is a local diffeomorphism. Its inverse
on the line $(s,0)$ gives the arc in (9), with
$u-u_*=3s$. Only the selected sheet is used in this local
argument.
