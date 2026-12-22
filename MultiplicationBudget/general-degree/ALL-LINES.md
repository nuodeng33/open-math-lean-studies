# Both ends of every active line and simultaneous real projection tests

Use the [same-degree cost model](TYPICAL-COST.md).
In degree $n=32,44,56$ use budgets $6,7,8$ respectively.
Center and make the target monic. The active coordinates are
$$
   I_n=\{3,5,6,\ldots,n-2\},\qquad N=n-5,\qquad w_i=n-i .
$$
The remaining four coordinates in $E=\langle 1,X,X^2,X^4\rangle$
can be restored by readout in the charts used here. A regular
program means a real program in a square chart whose centered
coefficient derivative is invertible. In particular it gives
interior of the budget image. It need not minimize cost at
an individual exceptional point.

## 1. Full axes and all lines

**Theorem.** For each $j\in I_n$, both
$X^n+X^j$ and $X^n-X^j$ have regular programs. At 32 this
uses [J15](../degree32/function-field-abc/J15/README.md),
which gives all three charts. The new conclusions at 44
and 56 use only the two [polar charts](CUBIC-LINE.md).
At 56 the single history 39 suffices.

More quantitatively put $\delta=2^{-102}$. The simultaneous
sufficient condition, with a single choice of $j$, is
$$
         Y_j\ne0,\qquad
         |Y_i|\le\delta\,|Y_j|^{w_i/w_j}
                          \quad(i\in I_n,\ i\ne j).                 \tag{1}
$$
Indeed scale by $s=|Y_j|^{1/w_j}$ and apply the inverse on
the normalized box in §2 to $s^{-n}Y(sX)$ with the free slots
set to zero. Restore them linearly and undo the dilation.
For odd $j$, reflection in $X$ supplies the opposite sign.
The inverse is real analytic and semialgebraic on each of
the resulting regions with its sign fixed, using a slightly
larger open box for local analyticity at the faces.

For **every** real line $Y(t)=A+tB$ in the centered monic
space with an active direction, both tails have regular exact
programs. Take $j$ largest with $B_j\ne0$ among the active rows.
For $i>j$ the numerator on the left of (1) stays bounded.
For $i<j$ it grows at most linearly and $w_i/w_j>1$.
Both comparisons are strict eventually. The thresholds can be
made uniform on a compact set of bases and directions with
$j$ fixed and $|B_j|$ bounded away from zero. This proves the
line assertion, including all lower coefficients independently.
In particular changing one coefficient by a large amount
never requires that the other chart parameters stay bounded.

For use with the **actual** open gap, suppressing the four
free entries is justified at 32 and 44 by
[the classification](SYNTHESIS.md). At 56 we only use
a sufficient family of inexpensive programs, so the other
histories can only shrink the missing set. The conclusions on
regular **inclusion** at 56 allow all values of the four entries.

## 2. Two independent checks of the boxes

The tables [degree 44](axes-44.txt) and [degree 56](axes-56.txt)
contain one row per indicated axis and sign. After $j$ and the
sign the entries are the ordered 43 or 55 parameters of
CUBIC-LINE, in units of $10^{-17}$. They are initial points.
The signs at every even index are separate. Reflection suffices
at the odd indices. This gives 58 and 76 rows respectively.

The [checker](axes_full.py) makes two **independent** contraction
checks on every row. Let $R$ be the centered coefficient residual,
with the tested signed monomial subtracted. In each check let
$z_0$ be its refined dyadic center, $B$ a fixed dyadic approximate
inverse, $r=2^{-68}$, and $Z=z_0+[-r,r]^{n-1}$. The checker verifies
$$
 \begin{gathered}
 \kappa>0\text{ on }Z,\qquad
 \|B\|_\infty<2^{32},\qquad
 \|B R(z_0)\|_\infty<2^{-132},\\
                \sup_Z\|I-B\,DR\|_\infty<1/4 .
 \end{gathered}                                                     \tag{2}
$$
The first test uses [integer boxes](dyadic_chart.py) with
denominator $2^{224}$ on the expanded polynomial chart.
Three Newton proposals starting from rounded seed coordinates
supply the center. The second uses the original two products
with their real square root and division, [reverse derivatives](seven_cubic_reverse.py)
and 320-bit Arb intervals. It starts again at the rational
seeds, uses four point proposals and takes midpoints for the
fixed inverse. Both evaluations undo the cubic reference term
in the original scripts before subtracting the indicated axis.
The formal leading and next row are exact identities in both
charts. In particular no program is truncated to force a degree.

For a target displacement $\|b\|_\infty\le2^{-102}$,
$z\mapsto z-B(R(z)-b)$ is a contraction of $Z$ into its
interior since
$$
              2^{-132}+2^{32}2^{-102}+r/4<r .
$$
The derivative test implies both invertibility of $B$ and
regularity of the chart throughout the box. It gives an actual
inverse, analytic by the implicit function theorem and
semialgebraic by uniqueness in the box. This proves (1).
The numerical proposals used local least squares, reusing
neighboring axis solutions after dilation and reflection and
solving the missing signs separately. Reproduction needs the
integer tables and Python with python-flint, with assertions
enabled. The optimization software and its floating-point
decisions play no role in (2).

| Command | Axis cases | Verified integer maxima for $\|B\|,\|BR\|,\|I-BDR\|$ |
|---|---:|---|
| `python -B axes_full.py 44` | [58](axes-44-replay.txt) | below $2^{18},2^{-194},2^{-31}$ |
| `python -B axes_full.py 56` | [76](axes-56-replay.txt) | below $2^{19},2^{-198},2^{-36}$ |

## 3. Every proper affine projection has a global real section by programs

Let $P:\mathbb R^N\to\mathbb R^s$ be an arbitrary surjective
affine map with $s<N$. It admits a right inverse whose values
are regular programs at the original budget. The choice of
**target** is polynomial in the projected value, and the choice
of all program coefficients is Nash (real analytic and
semialgebraic). One can also work on the full centered monic
space if the kernel contains a direction with an active entry.

Choose an affine section $A(b)$ and one nonzero active kernel
direction $v$. Take $j$ to be its highest active index. Put
$$
 s_b=C(1+\|b\|^2),\qquad
                Z(b)=A(b)+s_b^{w_j} v/|v_j| .                       \tag{3}
$$
Here $A(b)$ is interpreted in the centered monic slice, $v$ as
a displacement. Normalize by $s_b$ and suppress $E$. Uniformly
in $b$, the normalized coefficients differ from the prescribed
axis by a quantity tending to zero with $1/C$. Indeed all
$A_i(b)$ grow at most linearly in $\|b\|$, every weight is
at least two, and the other active nonzero entries of $v$ have
strictly greater weights than $w_j$. Choose one sufficiently
large positive $C$ and apply the same box on the entire
projected space. Restoring the free entries does not change
the projection identity for the actual target $Z(b)$. This
proves the assertion. With a line in an affine fiber in place
of (3), both tails of that line are available.

**Adaptive queries.** A deterministic test may choose real
affine functionals of the active target successively using the
previous answers, with arbitrary intervening calculations.
After any transcript whose linear parts span dimension less
than $N$, the compatible inputs contain a whole affine line.
Later questions in the transcript remain identical along this
line, by induction. Consequently there is a regular exact
program consistent with every such transcript. Even an oracle
returning the complete real inverse set of a lower problem
specified by the previous answers cannot distinguish the
inputs. If an open gap exists, a test of gap membership correct
on all inputs must read $N$ independent linear combinations on
every positive instance. This is an information statement in
the stated query model. It does not lower-bound arbitrary
nonlinear algorithms.

**Comparing costs.** In particular consider any full-rank
affine map from the active 44 target to the active 32 target.
Over **each** lower target, including any hypothetical open gap,
there are regular seven-product upper targets.
The same applies from 56 to 44 and from 56 to 32. Therefore
any proof that projected **all** inexpensive inputs into the
lower closure by such a map would by itself imply the entire
lower closure, independently of upper density. At a genuine
open lower gap the upper regular inputs projecting into it
include a nonempty ambient open set. No such conclusion relies
on an assumed existence of that gap.

## 4. A simultaneous separation result

Let $P_i$ be a finite list of surjective affine maps from the same
real parameter space into any of the three active target spaces.
Fix a sublist $J$ and a compatible assignment of targets on $J$.
Write $W$ for the intersection of the linear kernels on $J$.
Suppose
$$
             W\not\subseteq\ker DP_i\qquad(i\notin J).
$$
Then the targets in $J$ can be retained exactly while **every**
other test has a regular program. Choose $v\in W$ outside
the finite union of the indicated proper subspaces of $W$.
Both tails of the line in that direction through a lift of
the assignment work simultaneously, by §1.
In particular this applies to one chosen test whenever no
other test factors affinely through it. Open expensive tests
on $J$ then coexist with all other tests inexpensive on an
open set. For comparisons factoring through each other see
[the distinct fixed division results](REAL-QUOTIENTS.md).

There is also a test **inside** any one putative gap at an
input degree $n$. In the active chart scale the input via
$Y_j\mapsto t^{n-j}Y_j$, $t>0$. Prescribe finitely many affine
output tests $P_i(Y)$ of degrees $r_i$. For each $i$ assume that
among its nonzero linear entries $(a,j)$, with $a$ the output
index, the largest ratio
$$
                             (n-j)/(r_i-a)                          \tag{4}
$$
occurs in a unique row. On a general input, all these projected
targets are regular for every sufficiently large $t$. The
winning row has a nonzero top coefficient, while all its rivals
have strictly smaller normalized growth. Apply (1) at the
receiving degrees. Input scaling is free and gives a connected
path inside the same open gap if the initial point belongs to
one. Condition (4) holds for a general affine comparison, for
example whenever the highest active output row receives the
input cubic. It need not hold for equal-drop division. A gap at
56 here is taken on the full centered slice, scaling the free
coefficients as well and using the active part for the queries.

## 5. Nonlinear tests with a real root at infinity

Let $P:\mathbb R^N\to\mathbb R^s$, $s<N$, be polynomial, with
entries of positive degrees $d_i$ and ordinary leading forms
$H_i$. Suppose $H(v)=0$ at a real vector $v$ with nonzero
highest active entry $v_{n-2}$ and $DH(v)$ of full rank $s$.
Then $P$ has a global Nash section by regular programs as in §3.

Take an $N$ by $s$ matrix $W$ with $DH(v)W$ invertible.
The equations
$$
 \sum_{\ell=0}^{d_i}\epsilon^{d_i-\ell}
       P_{i,\ell}(v+Wz)=c_i,\qquad
        P_i=\sum_{\ell=0}^{d_i}P_{i,\ell}
$$
with $P_{i,\ell}$ homogeneous of degree $\ell$ determine
$z$ analytically and semialgebraically near
$(z,\epsilon,c)=(0,0,0)$. Set
$\epsilon=(C(1+\|b\|^2))^{-1}$ and $c_i=\epsilon^{d_i} b_i$.
For all large $C$ this works uniformly in $b$ and gives
$P(\epsilon^{-1}(v+Wz))=b$. The top active entry has size
bounded below by a positive constant times $\epsilon^{-1}$,
and every other entry has size $O(\epsilon^{-1})$. The
normalized target thus lies in a common top-axis box, proving
the claim.

In particular this holds for **general** polynomial maps of
any prescribed odd positive degrees when $s<N$. Restrict the
leading forms to a fixed $(s+1)$-dimensional coordinate space
containing the top active axis. Generically the projective
common roots form a transverse finite complete intersection
avoiding the hyperplane with top entry zero. These are open
algebraic conditions by properness of projective space applied
to the failure incidences. They hold, for instance, for
$z_i^{d_i}-z_0^{d_i}$ with $z_0$ the top entry. The number
of points is $\prod d_i$, by the projective intersection
formula (or by continuation from this example in the connected
complex open set of transverse systems). Conjugate pairs leave
a real point when this number is odd. At that point the
projective derivative condition gives the required rank.

## 6. Size of possible gaps in all affine slices

Let $A$ be a positive-dimensional affine subspace of the
active coordinates, with $j$ its largest nonconstant index.
If there is a next largest nonconstant index $k$, then in
a ball of radius $R\ge1$ in $A$ about a fixed center,
all targets not covered regularly lie in
$$
                        |Y_j|\le C_A R^{w_j/w_k}.                  \tag{5}
$$
Indeed the entries with indices above $j$ are fixed, and
the other entries are bounded by $O_A(R)$ or constant.
Outside (5) choose $C_A$ large enough to apply (1).
Slice integration therefore bounds the fraction of such
targets by $O_A(R^{-(j-k)/(n-k)})$. Their distance to the
regular image within the slice is $O_A(R^{w_j/w_k})$ too,
by moving in a direction changing $Y_j$ and using (5) on
the ball of radius $2R$ for large $R$. With only one varying
index the exception is bounded. On the full active space the
fraction is $O(R^{-1/3})$. This is a statement for ordinary
Euclidean balls. Weighted boxes adapted to dilation need not
have vanishing exceptional proportion.

The complement of the regular image contains no unbounded
convex subset. Indeed the closure of such a subset would
contain a ray, by taking a sequence going to infinity and
converging directions of segments from a fixed point.
The complement is closed because a regular image is open.
The ray contradicts §1.

None of these conclusions proves that the regular image is
dense. In particular a missing open set could be unbounded
along weighted dilations, with no entire ray in ordinary
coordinates. Nor does the theorem assign any of the three
extra typical costs.
