# A compulsory index on attainable open sets and the removal of scale

Consider the two comparisons of [BOUNDARY-INDEX-67](BOUNDARY-INDEX-67.md).
Use its synchronized centers (§8), ordinary active target coordinates
with the logarithmic head, and the displayed compression and assignment.
All error estimates below refer to the original full real same-degree
problem. We keep the names $\mathcal E_n$ with **degree** subscripts.

**Obstruction.** Every nonempty finite family of the ascending trials
in that note has $\mathcal R_{6\to7}>0$, independently of the two
unknown errors. There is a nonempty open set of **regularly attainable**
degree-44 targets on which every signed count in the family is $+1$
with every ray bounded away from zero, throughout a common open set
of reference parameters. This holds even if the seven-product image
is dense. The same conclusion holds going down if only A is used as
the receiving assignment, without a restriction on the genuine
sending history at degree 44. The proof does not apply to the whole
descending list including B and C.

The obstruction is caused by a scale of weight four in the
**receiving** program. It applies also to loss of any designated
positive scale bounded below on the whole assigned family, with the
corresponding change of weight. We give a quantitative version and
then change the comparison so that small copies of a test set can
no longer force this failure.

## 1. A bounded trial cannot follow an entire dilation orbit

Let $n$ be the receiving degree. Denote input dilation on the
active entries by
$$
          (S_t y)_i=t^{n-i}y_i,\qquad t>0 .
$$
The logarithmic head entries have weights $2,3,5$, since subtracting
the product in the fifth drop preserves its weight. Use ordered
centered charts as in [POLAR-LIFT §1](POLAR-LIFT.md).
At 44 let $\omega=|[X^{20}]\, (P_2-P_1)|$, with both marks
monic of degree 24. At 32 for A use $\omega$ equal to the
absolute value of the degree-12 coefficient of the half-difference
of the two monic degree-16 factors. An opposite constant shift
does not affect this definition.

There is an open ball $B_0$ of receiving targets of compact closure
consisting of ordinary regular image points and a finite $L>0$ such
that **every** inverse in the indicated chart of **any** point of
$S_t B_0$ has
$$
                         0\le\omega\le Lt^4.                       \tag{1}
$$
Indeed the regular image is open and nonempty at either degree
by [ALL-LINES](ALL-LINES.md). Restrict it to the nonempty Zariski
open on which the square chart has finite unramified fibers and no
poles of the inverse data, and take a compact ball in the intersection.
These ordinary properties follow from dominance and equal dimensions
by localizing the coordinate rings, as in
[THREE-CROSSINGS §2](THREE-CROSSINGS.md). At 44 the domain used is
the ordered one with nonzero spacing, allowing both orders of the
marks. At 32 one may shift constants into the normalization of
POLAR-LIFT. Finiteness over the compact ball gives the uniform bound
at $t=1$. Sending each monic degree-$a$ register $P$ to $t^aP(X/t)$
is a bijection of the chart data for these two targets, using
triangular basis changes for corrections. In particular the
coefficient of a degree-$a$ direction in a degree-$b$ operand is
multiplied by $t^{b-a}$. Both definitions give (1). This also
follows from the difference of the actual products before reduction.
The argument never assumes that the generic finite inverse locus
is unchanged by arbitrarily chosen exceptional guards.

Let $M\ge1$ bound the absolute value of the compressed scalar that
is put through the positive coordinate change in each assignment.
The compact domain and (3) in that note provide such a bound, even
at an inverse escaping to infinity. Indeed each scalar after
compression is bounded by $\max|D|/A$ and the synchronized shifts
of the center remain bounded. Thus the assignment forces
$$
        \omega=w+\sqrt{1+w^2}
           \ \ge\frac{1}{M+\sqrt{1+M^2}}\ \ge\frac1{3M}.            \tag{2}
$$
This uses the actual spacing at 44 and $K_{T_A}$ at 32. It also
holds at the default. At a zero of the response the resulting
ordered program would realize the entire target. By (1)–(2)
this is impossible as soon as $Lt^4<1/(3M)$, even though
$S_t B_0$ is regularly attained. More quantitatively an assignment
hitting such a target must have
$$
             -w=\tfrac12(\omega^{-1}-\omega)
                 \ \ge\frac1{2Lt^4}-\frac{Lt^4}{2}.
$$
This obstruction applies to every point of the domain, before
selecting a particular inverse by its score.

## 2. Strictly positive common index radius

By [ALL-LINES](ALL-LINES.md), the sending chart list has a
regular image neighborhood of a nonzero multiple of the cubic
axis with zero head, inside the reference box. Accordingly choose
a ball $B_1$ in the interior of the reference **tail** box and
an open neighborhood $B_2$ of the zero head so that $B_2\times
B_1$ is regularly attained by the sending list. For every
sufficiently small $t$ the common reference $p_0=(L_0(a),\alpha)$
belongs to that product throughout $S_t B_0\times B_1$.
Here $a$ is the head of $S_t y$ and $L_0$ is the fixed polynomial
in (8) of BOUNDARY-INDEX-67. Use all three charts for the six-product
sending list.

At every good pair the ordinary reference has a real sending
orbit. Hence there is no default ray. The proof of (10) in
BOUNDARY-INDEX-67 uses only the absence of a zero in this
particular assignment on the bottom of its homotopy. Thus the
actual count is $+1$ for every trial. For $t\le1$, take a ball
of radius $c t^{n-3}$ inside $S_t B_0$ with a buffer of the
same radius. This is possible because $n-3$ is the largest
active weight. The assigned outputs are outside $S_t B_0$,
including at boundary rays. On the rays the head and all
pivot entries agree. Thus
$$
                \lambda\ge c'\,t^{n-3}\min_j s_{\min}(Q_j)
$$
by the norm bound of (11) in BOUNDARY-INDEX-67, where $s_{\min}$
denotes the least singular value. The good pairs contain an open
dense set by the finite list and semialgebraicity. Shrinking
inside it proves the claim on the original radius $\mathcal R$.

There is a uniform form independent of the degrees and number
of exceptional hypersurfaces. Let $\mathcal R_{\rm ae}$ require
the conditions in (14) of BOUNDARY-INDEX-67 for almost every
pair in the ball. Taking $t=c_0 M^{-1/4}$ for a fixed small
$c_0$ proves
$$
    \mathcal R_{\rm ae}\ \ge\
      c_1\min(1,\min_j s_{\min}(Q_j)) M^{-(n-3)/4}.               \tag{3}
$$
The constants only need the two chart choices, their ordinary
balls and the head normalization. This argument uses common
$\alpha$. In the unsynchronized scheme the reference inputs
can differ, and a shared open set of regular inputs would
have to be justified separately.

## 3. A comparison on one shell, uniform in the number of trials

Fix $0<\eta<1/4$ and take as receiving region
$$
             \mathcal A=\{y:\eta/2<\|y\|_\infty<2\eta\}
$$
in the active coordinates with logarithmic head. This is an
ordinary cubical shell, not a claim of a uniform bound on the
inverse parameters on that shell. For each synchronized trial
let $\sigma$ and $\lambda$ have their original meanings. Use
$\lambda/s_{\min}(Q)$ in the length tests. Let $\mathcal R_{\rm sh}$
be the supremum of zero and the radii $r<1$ of open balls in
$\mathcal A\times(-1,1)^h$ on which for almost every pair
**every trial** has
$$
       \sigma=1,\qquad
       \lambda/s_{\min}(Q)\ge r\quad\text{on all actual rays}.     \tag{4}
$$
Use any fixed nonempty finite or countable list in the same
direction with the common reference, allowing the scales and all
extra exceptional sets to vary. The choices have no required
uniform bounds. Either use all three receiving charts when
available or restrict the list. With $n_s,n$ the sending and
receiving degrees of that comparison,
$$
       \boxed{\displaystyle
       \mathcal E_n^{(n-3)/2}
              \le C(\mathcal E_{n_s}+\mathcal R_{\rm sh}) .}     \tag{5}
$$
Here $C$ is independent of the list. No choice of trial is made
by evaluating either error.

**Proof.** Work with the projection to active coordinates of
the closure of the full dominant chart list at the receiving
degree, using its closure in active space. Each such chart
supports arbitrary values of the four omitted rows. Call this
closed active set $K$.
 If the full error is positive the normalization
of BOUNDARY-INDEX-67 §5 gives a target $y_*$ in the ordinary
active box at distance at least $c\mathcal E_n^{(n-3)/2}$
from $K$. Indeed a genuine chart approximation can restore the
omitted coefficients before undoing the input transformations.
This part requires no equality of the full error and a reduced
error after omitting thin histories.

As $0\in K$, we have $y_*\ne0$. Choose the unique $t>0$ with
$\|S_t y_*\|_\infty=\eta$. It is bounded below by a fixed positive
constant because $y_*$ is bounded and all the weights are positive.
The equality $S_t K=K$ implies
$$
 \operatorname{dist}(S_t y_*,K)\ge
       \min_i t^{n-i}\operatorname{dist}(y_*,K).
$$
The minimum includes only the active indices. Therefore a ball
$B$ of radius $r_0=c'\mathcal E_n^{(n-3)/2}$ in the shell has
distance at least $r_0$ from $K$. Every assigned receiving
polynomial at a ray is in $K$ and matches the head and pivot
entries. This proves the length test with $r_0/\sqrt 2$, for
all choices of $Q$, even if they become ill-conditioned.

Choose **one fixed** nonzero polynomial $D_0$ on the sending
target which deletes the branch and pole values of the complete
dominant sending list. Its nonzero locus has locally constant
real fiber counts. Take a product ball of radius comparable to
$r_0$ in $B\times(-1,1)^h$. Apply the polynomial avoidance
argument of [SEVEN-COMPETITION §1](SEVEN-COMPETITION.md) there
to $D_0(L_0(a),\alpha)$, a nonzero polynomial since $L_0$ is
a polynomial automorphism. This gives a subball of radius
$\gamma r_0$ uniformly separated from those zeros by at least
$\gamma r_0$, using a smaller fixed $\gamma$ if necessary.

It follows that $p_0$ stays at distance at least $c''r_0$
from $D_0=0$, since a small change of $p_0$ lifts at bounded
cost by varying $a,\alpha$ alone. If the sending error exceeds
a fixed multiple of $r_0$, (5) follows. Otherwise a regular
sending approximation within this distance exists by
[TWO-WAY-READOUT §1](TWO-WAY-READOUT.md). The ordinary reference
therefore has a real sending orbit throughout the subball.
For each trial, outside a null subset of this subball, its
additional guards hold and its count is defined. The union of
these exceptional sets is null, **without** deleting a neighborhood
of each of their zero sets. At all remaining points (17) of
BOUNDARY-INDEX-67 applies to each trial with the same $p_0$.
Thus all counts are one. This gives (5).

In particular one can use a sequence of increasingly permissive
trials. For a fixed countable list $\mathcal R_{\rm sh}$ is the
decreasing limit of its finite initial radii, with the almost
everywhere convention. To see this, take a positive $r$ below
the limit. Choose balls of radius $r$ for the initial segments,
take a subsequence of their centers converging in the compact
closure, and use every smaller concentric ball about the limit.
Each is contained in all sufficiently late balls, so for each
finite initial segment its tests hold almost everywhere there.
Take the countable intersection and then let the smaller radius
increase to $r$.

## 4. Which part of the comparison is still open

**Subsequent audit.** [SCALED-INDEX-67 §§2 and 6](SCALED-INDEX-67.md)
shows that one may remove the sending-error term altogether from
(5) using a small open set of regular sending references at each
relevant head. Thus proving vanishing of this synchronized defect
on the shell already suffices for receiving density on its own.
With the large list of §7 there, the defect even detects exactly
the zero test of the receiving problem. The estimate with the
sending term remains valid and gives no separate evidence
for cross-budget propagation.

Near the monomial the first step of (1) is unavoidable, even on a
fixed regular cone with a well-conditioned angular inverse. Moving
to a shell removes the forced small scale and preserves any true
positive gap. It does not bound the inverse at a singular angular
direction. Equation (5) is an estimate with a remaining index
condition. It does not prove the existence of a list with zero
radius on the shell. In particular the finite trial obstruction in
§§1–2 cannot disprove local convexity.

For applying the two tests simultaneously, the reference head maps
of the original assignments are precisely inverse. In the direction
of the reference from 44 to 32 and back they are
$$
       (a,b,c)\mapsto(2a/3,2b/3,3c/4+ab/36),\qquad
       (a,b,c)\mapsto(3a/2,3b/2,4c/3-ab/12).
$$
They commute with the dilation. This identity concerns the three
formal entries, and imposes no relation on the two real fibers or
on the existence of a hole in one of the two nonhead sections.
