# O8 — spectral restrictions for convergent pairs without a radius bound

Fix $L\ge4$, $0<\varepsilon\le1$, and use the original simultaneous
logistic update. Work on trajectories on which exactly two units
survive after the last death, and their parameters converge to finite
limits. Write $a$ for the vector of the two readouts,
$z_{ji}=[u_j\cdot x_i]_+$ and put a star on limiting quantities.
Use the **step-scaled** symmetric matrix
\[
 Q=\frac{\eta}{4}\sum_i\omega_i z_{\cdot i,*} z_{\cdot i,*}^{\top},
 \qquad 0\le q_-\le q_+ \quad\text{its eigenvalues}.
\]
No bound on parameters, activations, initial radius or convergence
rate is imposed. Let $B=2L+1$, $\omega_*=\min_i\omega_i$ and $N=L^2$.
All nullity statements are under any absolutely continuous initial
law. The statements hold for each sufficiently small **fixed** step.

**First bounds, at every positive diversity.** Off the finite-time
readout-zero events one necessarily has
\[
 q_-\le 2-\eta^2\omega_*^2/16 .
\]
Almost surely one also has
\[
 q_+\le 2+2(L+1)\big(N(N-1)+2\big),                         \tag{1}
\]
and the last bound can be replaced by $2+4(L+1)^2$ when both hidden
limits are nonzero. In particular each limiting activation is bounded
almost surely by a data constant times $\eta^{-1/2}$. This is a
bound at the step in use, including on unrestricted Gaussian support.

**Exclusion away from three spectral boundaries.** Use the ranges
\[
 (L,\varepsilon)\in
 \{4\}\times(0,28/55)\ \cup\
 \{5\}\times(0,110/239)\ \cup\
 \{6\}\times(0,16/37).
\]
Fix $0<\delta<1/4$. At sufficiently small steps depending also on
$\delta$, the convergent two-survivor event with
\[
 \begin{split}
 &Q_{12}>0,\qquad q_-\ge\delta,\qquad
 |q_--2|,\ |q_+-2|\ge\delta,\\
 &\hspace{40mm}|q_++q_--2|\ge\delta
 \end{split}                                                 \tag{2}
\]
is null. In particular one eigenvalue may be strictly above two.
There is no positive lower threshold for $Q_{12}$ and no separation
required between $q_+$ and $q_-$. The trace restriction prevents
opposite readout multipliers of almost equal magnitude. The result
does not infer nullity at a fixed step by taking a union over
$\delta$.

This addresses a different scale from the
[bounded activation theorem](UNIFORM-TWO-BOUNDED-ROWS.md). In
particular the bound in (1), which grows in activation units as the
step decreases, cannot simply be substituted into its step condition.

## 1. Identities at a convergent endpoint

Discard frozen units and the null finite-time boundary events by
[finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md).
At a finite limit the actual logistic residuals
$\beta_i=\omega_i/(1+\exp(y_i f_i))$ are bounded below on a tail.
The separator $v=(0,-1,1)$ has $v\cdot y_i x_i\ge1$.
Since every surviving mask is nonempty, convergence of each hidden
vector forces its readout to tend to zero. Thus all logits tend to
zero, and the limiting readout increments give balance
\[
       H_j(u_{j,*})=0,\qquad
       H_j(u)=\tfrac12\sum_i\omega_i y_i[u\cdot x_i]_+ .
\]
Use $H$ for the two-vector of these functions and $w_j=u_j-u_{j,*}$.
On late masks $M$ let $K_M$ have column $j$ in hidden block $j$
equal there to $\tfrac12\sum_{i\in M_j}\omega_i y_i x_i$.
Then
\[
 H=K_M^\top w,\qquad \|K_M\|\le B,\qquad
 \|K_M a\|^2\ge\omega_*^2\|a\|^2/8.
\]
Here $w$ concatenates the two displacements. These identities use
only the true limiting strict gates with arbitrary tied statuses.
The updates are
\[
 a'=(I-Q)a+h+e,\quad h=\eta H,\quad
 w'=w+\eta K_M a+O_{\rm path}(\eta\|a\|^2),\quad
                  \|e\|=o_i(\|a\|).                         \tag{3}
\]
Indeed, integration in the readouts gives the exact coefficient
$I-Q_i$, where $Q_i$ tends to $Q$ by the sigmoid derivative at
zero, and $e=(Q-Q_i)a$. The hidden expansion follows by the same
derivative bound using bounded gates on this particular converging
trajectory. A time error denoted by $o_i$ tends to zero for the
actual endpoint and step. Tail resets can make it as small as
needed relative to any fixed positive constants of that trajectory.

Expanding (3) gives
\[
 \Delta(\|w\|^2+\|a\|^2)
  =\|a+a'\|^2+2a^\top(Q-2I)a+
                \eta^2\|K_M a\|^2+o_i(\|a\|^2).
\]
A violation of the bound on $q_-$ forces eventual strict increase
despite convergence to zero. This is the vector form of the
[one-live energy comparison](ALTERNATION-AND-NULL-FAST-LIMITS.md#1-energy-about-the-actual-limiting-point).

### Expansion in one readout direction

The derivative of a permitted analytic mask extension at the
endpoint is
\[
                \begin{pmatrix}
                  I-Q&\eta K_M^\top\\
                  \eta K_M&I
                \end{pmatrix}.                              \tag{4}
\]
For nonzero $u_{j,*}$ the tied inputs are collinear as points
$(p,c)$ in the grid, so at most $L+1$ are tied. Their normals
lie in one plane and give at most $2(L+1)$ strict masks near
the endpoint. If $u_{j,*}=0$, the $N$ planes through zero in
three dimensions give at most $N(N-1)+2$ strict masks. Indeed each
additional plane after the first adds at most twice the number of
earlier planes by the lines induced in it. Under a violation of
(1) at least one row is nonzero. Let $K$ be the corresponding
product bound on the number of masks, using the sharper bound
when both rows are nonzero.

If $q_+>K+2$, the readout coordinate along a unit top eigenvector
has linear multiplier $1-q_+$ with magnitude greater than $K+1$.
On its orthogonal complement the block-diagonal part of (4) has
norm at most one by the bound on $q_-$. For small enough step
and on a small bounded ball around that endpoint all the relevant
derivatives differ from this block-diagonal reference by at most
$1/8$. For two states using the same mask, integrate that analytic
extension on the segment joining them. When the complementary
difference has norm at most the absolute leading difference, the
leading difference expands by at least $K+1/2$ and the complementary
difference is at most $3/2$ times the old leading one. Thus this
cone persists.

Slice by all but the leading coordinate. On a prescribed word
of $n$ masks in the ball, the initial slice diameter is at most
the ball diameter times $(K+1/2)^{-n}$. There are at most $K^n$
words. Fubini gives zero volume. For each strict and tie pattern
use a countable cover by such balls, with one reference eigenbasis
per ball, and countably many tail times. This proves (1) and its
sharper variant, including paths with no readout reversals.
Since $q_+\ge\eta\omega_i z_{ji,*}^2/4$, the activation bound
follows.

## 2. A drift estimate forces fast decay

For now use only $q_-\ge\delta$, both distances from two at least
$\delta$, and a fixed upper bound on $q_+$ as in (1).
The following estimates are deterministic. Constants $c,C$
may change between uses and depend on the data and $\delta$,
independently of the step and endpoint. Write $P=I-Q$,
$A=\|a\|$ and $d=a'-a$, with time indices as needed.
On a sufficiently late tail take $\|e\|\le\eta^2 A$. By
Lipschitz continuity of $H$ and $\|\Delta u\|\le B\eta A$,
\[
       \|\Delta h\|\le C\eta^2 A,\qquad
       d'=P d+f,\qquad \|f\|\le C\eta^2(A+\|d\|).            \tag{5}
\]
This follows by differencing the readout equations. No smooth
continuation across a switching boundary is needed.

We claim that on any sufficiently late block of a fixed large
integer length $T$,
\[
        \sum a_i^\top\Delta h_i
             \ge \eta^2\sum(c A_i^2-C\|d_i\|^2).             \tag{6}
\]
Use the [finite drift estimate, §1](REVERSAL-CURVATURE-WINDOW.md#1-finite-drift-estimate-along-a-sign-excursion)
on one row at a time. On a constant-sign segment for that row,
with sign $s$, it gives
\[
 s\Delta_{\rm seg}H_j\ge
           c\eta\sum |a_j|-C\eta\max |a_j| .
\]
Indeed its velocity on clock $\eta |a_j|$ has a common strictly
positive signed separator projection and is uniformly close to
the corresponding signed half-gradient because the *joint*
training logits tend to zero. These are exactly the inputs to
the finite geometric estimate.

For a row whose readout varies by at most $\epsilon$ times
its initial magnitude on the block, freeze the factor $a_{j,i}$
in the sum at its initial value. The error is at most
$C\epsilon\eta^2 T$ times the initial square by
$|\Delta h_j|\le C\eta^2 |a_j|$. Thus first choosing $\epsilon$
small and $T$ large gives (6) on this row with a positive
coefficient on its squared readouts. In the other case the
initial magnitude is at most
$\sqrt{T\sum d_j^2}/\epsilon$ by Cauchy–Schwarz. All magnitudes
on the block have the same upper bound up to a constant factor,
so $\sum a_j^2\le C_{T,\epsilon}\sum d_j^2$. The Lipschitz
estimate alone now suffices. This proves (6).

Set $E=h^\top Q^{-1}h$. Since $Q^{-1}h=a+Q^{-1}(d-e)$, the
nonnegative quadratic term in $\Delta E$ and (5)–(6) give
\[
       E_{n+T}-E_n\ge \eta^2\sum_{i=n}^{n+T-1}
                          (c A_i^2-C\|d_i\|^2).             \tag{7}
\]
The error $C\eta^2\|d\| A$ is absorbed by Young's inequality
and $C\eta^4 A^2$ by taking small steps.

Let $d^s,d^u$ be the projections onto the stable and unstable
readout subspaces of $P$, with multipliers of absolute value
at most $1-\delta$ and at least $1+\delta$, respectively.
On a finite interval $[n,m)$, forward summation on the stable
space and backward summation on the unstable space give
\[
 \sum_{i=n}^{m-1}\|d_i\|^2
 \le C(\|d_n^s\|^2+\|d_m^u\|^2)+
                    C\eta^4\sum_{i=n}^{m-1}(A_i^2+\|d_i\|^2). \tag{8}
\]
For either sum the convolution kernel is bounded by a geometric
sequence. Cauchy–Schwarz with these weights followed by summation
costs at most the square of its sum. This also covers an empty
unstable space.

Sum (7) through $m=n+kT$, insert (8), absorb the small multiples,
then let $k\to\infty$. As $h_m,d_m\to0$ this yields
\[
            E_n+c\eta^2\sum_{i\ge n}(A_i^2+\|d_i\|^2)
                                \le C\eta^2\|d_n^s\|^2 .     \tag{9}
\]
One can keep the $\|d_i\|^2$ sum by adding it with coefficient
$\eta^2$ on both sides before applying (8). In particular
$\|h_n\|\le C\eta\|d_n^s\|$ and the unstable backward sum in
(5) gives $\|d_n^u\|\le C\eta^2\|d_n^s\|$. Hence
$A_n\asymp\|d_n^s\|$ by (3), (9) and the uniform bounds on
$Q,Q^{-1}$. Iterating the stable part of (5) gives
\[
 A_{n+k}\le C(1-\delta/2)^k A_n,\qquad
 \|w_n\|\le C\eta A_n,\qquad
                 a'=Pa+O(\eta^2 A).                        \tag{10}
\]
For the middle bound sum the hidden steps. For the last use
balance and the Lipschitz bound on $H$. These conclusions allow
singularity of the stable multiplier.

## 3. Selecting a common rate even at small positive overlap

Use (2) from now on and write $c_*=Q_{12}>0$. We will use
$c_*$ only for this entry. Constants denoted by $c,C$ in bounds
remain independent of it. Both strict active sets are nonempty
since $q_->0$. Fix a small data constant $\zeta>0$ to be chosen
in §4. There are two alternatives on a late tail.

* $A'\le 2\zeta A$ at every step.
* There is a stable eigenvalue $\lambda$ of $P$ with
  $\zeta\le|\lambda|\le1-\delta$ such that each readout has
  the same signed ratio estimate
  \[
                  a'_j/a_j=\lambda+O(\eta^2).               \tag{11}
  \]

Here are the details. At fixed $c_*>0$ take also
$\|e_i\|\le c_*\eta^2 A_i$ on the tail. By summing the hidden
increments $|h_{j,i}|\le C\eta^2\sum_{k\ge i}|a_{j,k}|$.
When both readout modes are stable we can therefore use
\[
      |a'_{j,i}-(Pa_i)_j|\le C\eta^2(|a_{j,i}|+c_*A_i).
                                                               \tag{12}
\]
To verify it take $r=1-\delta/4$ and
$V_j=\sup_{k\ge0}r^{-k}|a_{j,i+k}|$, finite by (10).
Since $|P_{jj}|\le1-\delta$, (3) gives
\[
 r V_j\le r|a_{j,i}|+(1-\delta/2)V_j
                             +C c_* A_i+C\eta^2 V_j ,
\]
using (10) and the geometric bound for the future sum. Absorb.
The separated-mode argument below allows an unstable readout
mode and uses the original bound on $h_j$ instead of (12).

### Distinct absolute multipliers

If the two absolute multipliers differ by at least $\delta/4$,
the direction of $a$ is eventually within $O(\eta^2)$ of one
eigenline. This is the spectral cut comparison of
[the coupled symmetric proof, §1](COUPLED-SYMMETRIC-RETURN.md#1-coordinates-and-a-spectral-estimate)
applied to (10), with absolute values of the two multipliers.
Explicitly the ratio of the larger-mode magnitude to the smaller
one increases by a factor at least $1+c$ in the range
$[K\eta^2,1/(K\eta^2)]$ for large fixed $K$, and the region
above that interval persists by the increasing comparison map.
The lower comparison is
$(|\lambda_{\rm large}|t-C\eta^2(1+t))/
 (|\lambda_{\rm small}|+C\eta^2(1+t))$ there, valid even
with a zero smaller multiplier. A selected unstable line would
contradict convergence. If the selected multiplier has absolute
value below $\zeta$, (10) gives the first alternative.

Otherwise write $a=x v+y v^\perp$ with $v$ the selected unit
eigenvector of eigenvalue $\lambda$, and $\mu$ the other
eigenvalue. Then $A\asymp|x|$, $|y/x|=O(\eta^2)$.
We need the stronger component estimate
\[
                         |y/x|\le C\eta^2 c_* .              \tag{13}
\]
Indeed $|v_1 v_2|=c_*/|\lambda-\mu|$ by the spectral
decomposition of $P$. For $U_i=\sup_{k\ge i}|y_k/x_k|$,
the original bound on $h$ and (10) give
\[
   |y_{i+1}-\mu y_i|\le C\eta^2(c_*+U_i)|x_i|,\qquad
   |x_{i+1}/x_i-\lambda|\le C\eta^2 .
\]
In the first bound the contribution through $v$ in the future
readout sum has coefficient
$\sum_j |v_j(v^\perp)_j|=2|v_1v_2|$. Let $U=\lim U_i$.
If $|\mu|<|\lambda|$ the forward ratio inequality gives
$(|\lambda|-|\mu|)U\le C\eta^2(c_*+U)$ by taking upper
limits. If $|\mu|>|\lambda|$ use
$|\mu||y_i/x_i|\le (|\lambda|+C\eta^2)|y_{i+1}/x_{i+1}|
+C\eta^2(c_*+U_i)$ to obtain the same bound with the gap
reversed. Absorb and reset the tail to get (13), using the
fixed positive $c_*$ only for that reset. Each $|v_j|\ge c c_*$
by the bounded spectrum. Thus (13) and the two scalar recurrences
give (11) with uniform error.

### Nearby absolute multipliers

The trace condition forces the two eigenvalues to have the
same sign in this case and magnitudes at least $3\delta/8$.
Both are stable by §1 and their proximity. Choose
$\zeta<\delta/4$. Multiply both readouts by that common sign
to the power of the time index and reflect one coordinate if
needed to get a symmetric matrix with positive diagonal entries
$p_1,p_2$ and positive off-diagonal $c_*$. By (12) the actual
step of this transformed vector is multiplication by a matrix
whose diagonal entries are $p_j+O(\eta^2)$ and off-diagonal
entries $c_*(1+O(\eta^2))$. Indeed split the error using
$|a_j|+c_*A\le C(|a_j|+c_*|a_{3-j}|)$.
All four entries and the determinant are positive for small
steps. Same-sign coordinates keep their signs, and two opposite
signs cannot interchange in one step by the determinant inequality.
Thus the transformed signs stabilize.

Now $c_*|a_{3-j}|\le C|a_j|$ on a tail. For agreeing signs this
holds after a single step by the positive coefficients and
bounded entries. For disagreeing signs it is necessary to
preserve the signs. Put $z=|a_2/a_1|$ and use $\chi=1$ for
agreement of the transformed signs, $-1$ otherwise. The two
magnitude multipliers are within $O(\eta^2)$ of
\[
              h_1=p_1+\chi c_* z,\qquad
              h_2=p_2+\chi c_*/z .
\]
For $\chi=-1$ one also needs a uniform positive lower bound for
these multipliers. Indeed $z\in[c c_*,C/c_*]$, and both the
current and next ratios are in this range. If the first multiplier
tended to zero as the step decreases, $c_*z$ would approach
$p_1$, forcing the second uniformly positive by
$p_1p_2-c_*^2\ge(3\delta/8)^2$. Thus $z_{\rm next}/z$ would diverge
despite $z\ge c/c_*$ and $z_{\rm next}\le C/c_*$. The other
case is symmetric.

As in [the two-coordinate comparison](UNIFORM-TWO-BOUNDED-ROWS.md#4-a-componentwise-mode-estimate-without-a-gap-between-decay-rates),
the ratio has $|h_1-h_2|\le C\eta^2$ eventually. For detail
the upper and lower update maps are
\[
     z\longmapsto
        \frac{(p_2\pm C\eta^2)z+\chi c_*}
             {p_1\mp C\eta^2+\chi c_*z}.
\]
They are increasing by positivity of the determinants. For
opposite signs one can restrict to the interval where both
$h_j$ exceed half their uniform lower bound. Outside
$|h_1-h_2|\le K\eta^2$ the ratio grows for $h_2>h_1$ or shrinks
for $h_1>h_2$ by a factor separated from one by order $\eta^2$.
If $h_2-h_1$ increases with $z$, each such exterior region
persists and contradicts the fixed ratio bounds. If it decreases
with $z$, the middle interval traps by the monotone comparisons,
and the exterior drift forces entry. At its center $h_1=h_2$,
the common multiplier is an eigenvalue of the transformed matrix.
Since the functions move in opposite directions, both multipliers
are within $O(\eta^2)$ of this value on the band. Undo the sign
transformations to get (11).

## 4. Volume and the required mask count

Put $p_j=1$ if the limit of row $j$ has no training ties and
$p_j=2$ otherwise. Both strict sets are nonempty. After the
strict and tie sets are fixed, each hidden endpoint lies in a
fixed linear subspace of codimension at least $p_j$ by balance.
For multiple ties use any two independent tied normals. For
one tie use the strict gradient and its independence from that
normal by the [all-sector check](verify_o8_period_two.py).
Thus geometric decay of $A$ at upper ratio $d<1$ places the
hidden coordinates in a bounded tube of volume
$O(d^{(p_1+p_2)n})$ at time $n$ on a bounded localization,
by summing the future increments.

For completeness the pullback uses **only stable readout
coordinates** as the fixed initial slice variables. Keep the
unstable readout coordinate, if present, together with the
hidden coordinates. At a reference endpoint the derivative
in (4) without the off-diagonal blocks contracts the fixed
part by at most $1-\delta$, and has least expansion one on
the retained part. In a small convex ball all relevant branch
derivatives differ from this reference block-diagonal matrix
by at most $2B\eta$. Thus for two states using the same mask
with fixed-part difference no larger in norm than the retained
difference, the updated retained distance is at least
$1-4B\eta$ times the old retained distance and the updated
fixed-part distance is at most $1-\delta+4B\eta$ times it.
Integrate the chosen analytic extension on the joining segment.
The cone persists for small steps. Hence on an initial slice
and prescribed word the retained output map is injective with
inverse Lipschitz constant at most $(1-4B\eta)^{-n}$, as in
[the fast-limit proof](ALTERNATION-AND-NULL-FAST-LIMITS.md#3-why-the-fast-tail-has-zero-volume).
In a bounded ball the possible extra retained readout coordinate
costs only a bounded factor in terminal volume. The initial volume
per word on the slice is therefore at most
\[
             C d^{(p_1+p_2)n}(1-4B\eta)^{-8n}.               \tag{14}
\]
All choices can be localized to countably many balls with one
basis per ball, as explained below. No determinant is divided
by a possibly zero multiplier.

In the first alternative of §3 choose $\zeta$ also so small
that $4(L+1)^2(2\zeta)^2<1/2$. The full mask count per step
is at most $4(L+1)^2$, so (14) gives nullity in this case.
Otherwise write $r=|\lambda|\in[\zeta,1-\delta]$, an absolute
readout multiplier, and take $d=r+O(\eta^2)$ strictly above
the late magnitude ratios. A row with $p_j=1$ has no mask cost.
For a row with $p_j=2$ we will bound the logarithmic word count
per original step on a countable localization by
\[
                         \tfrac32\log(1/r).                 \tag{15}
\]
The bound applies to the whole list used on that localization.
It leaves a uniform strict margin in (14) for both rows together.

### The scalar count

We repeatedly use a bounded scalar at single steps or at pairs
of consecutive steps, with a two-branch update
\[
           x_+=\beta x+b_{\rm side}+O(\eta^2)+o_i(1)
\]
and the left offset strictly greater than the right offset.
Here $\beta=r^{-1}$ or $r^{-2}$ respectively and the offsets
depend continuously on $r$. The side is determined by the
sign of $x$, and a side specifies the entire mask on the
step or pair. For fixed limiting $r$ the
[weak scalar word estimate](WEAK-RETURNS-AND-CURVATURE.md#1-a-scalar-bound-without-an-arithmetic-test)
counts $O((n+1)\beta^n)$ words of length $n$ even when
both choices are allowed at each zero. Choose a finite block
length with count strictly below $\beta^{3n/2}$. The same
list covers all nearby parameters and small enough errors.
Otherwise extract a converging sequence of bounded states
and one forbidden word satisfying the limiting weak conditions.
Use a finite cover of the compact range of $r$ with strict
slack and reset the time errors at fixed step. Concatenating
the lists gives (15), with division by two for pairs.

## 5. Fixed and alternating signs

By (11) either both signs stabilize or both strictly alternate
on a tail. In the latter case the sign phase may be different
on the two rows. For each row, on a step of magnitude $A_j=|a_j|$
the hidden increment is
$\eta a_j(h_M+o_i(1))$ with $h_M$ the unsigned-orientation
half-gradient of its actual mask. The errors come from joint
logits tending to zero. The ratio to the next magnitude is
$r+O(\eta^2)$ and is uniformly above zero and below one.
For any tied input its gate divided by $\eta A_j$ is bounded
on a tail by summing the future steps of this row. These facts
are sufficient for all the following comparisons.

For eventual fixed signs the geometry in
[the two-survivor classification](TWO-BOUNDED-OVERLAP.md#1-classification-before-volume-estimates)
applies up to the zero-slope comparison. On the zero-slope
side any exit undershoots by $o_i(\eta A_j)$, and the next
step restores a positive distance of order $\eta A_j$ on
that side. All subsequent adverse motion there is
$o_i(\eta A_j)$ by the uniform geometric ratio, so no recurrence
is possible. Otherwise a changing row has only one changing
tie $X$ with projections of its oriented gradients strictly
positive on the off branch and strictly negative on the on
branch. Divide its gate by $\eta A_j$. The next ratio gives
the single-step scalar count of §4 with offsets those two
projections divided by $r$. This proves (15).

The remaining sections concern alternating signs. We examine
each row separately, using pairs with positive first readout in
the orientation specified for that row. Write $m,n$ for the
masks at the positive start and the negative middle, referring
only to ties. Write $m',n'$ for the next pair and $r_1,r_2$
for the successive magnitude ratios on the two steps.
Displacements from start to start and middle to middle in
units of $\eta$ times the corresponding initial magnitude are
\[
            h_m-r_1 h_n+o_i(1),\qquad
                 -h_n+r_2 h_{m'}+o_i(1).                   \tag{16}
\]
Here reversing orientation negates readouts and gradients together.
Use $r_1,r_2=r+O(\eta^2)$, with both at most $1-\delta/2$.
All strict comparisons with fixed positive gaps hold eventually
at sufficiently small fixed steps.

### Single ties and the length-four persistent ray

At a single tie, both projected slopes are nonzero in the stated
open ranges by the [weak opposite-slope enumeration](verify_o8_positive_decision.py).
If any step moves the gate strictly outward on its current side,
the mask is unchanged in the middle. By (16) the pair continues
strictly outward, and the same applies forever at this parity.
This contradicts the zero gate limit. Hence opposite slopes
are impossible since one parity would always move outward.
Same strict slopes force the side at each parity.
The resulting word is eventually periodic.

At the persistent length-four ray $(16,-1,-4)$ apply
[the two-gate comparison](PERIOD-TWO-EXCLUSION.md#3-two-ties-on-the-persistent-length-four-ray).
Its only dynamic inputs are sign alternation, ratios uniformly
bounded above by a constant below one, and vanishing errors
in (16). In particular the top-weight ratio
$(4-3\varepsilon)/\varepsilon$ exceeds four in our range.
The word is again eventually periodic.

### Several positive ties

By the [exact projection enumeration](verify_o8_positive_decision.py)
every tied projection is strictly positive on every mask at all
isolated multiple rays in the ranges of the theorem. Hence
$m,m'\subseteq n$. When all ties have positive label, the
projection of $h_{m'}$ on each tie is no larger than that of
$h_n$. Thus every tied gate decreases strictly between middles
by (16), and its convergence to zero forces it to be positive at
all late middles. Therefore $n$ is always the full set $F$.

At a change of starts let $D=h_{m'}-h_m$. Every changed input
contributes strictly positively to the product of $D$ with the
displacement, so $D\ne0$. By (16)
\[
          D\cdot(h_m-r h_F)\ge-\|D\|(O(\eta^2)+o_i(1)).
\]
As the list of gradients is finite, expanding squares shows
that $\|h_m-r h_F\|^2$ strictly increases at every sufficiently
late change. Hence the starts stabilize as well. We use this
same finite-potential argument for changes involving only
negative labels at middles with starts fixed, replacing
$h_m-rh_F$ by $-h_n+r h_m$ and using the second formula of (16).

### A mixed pair of ties

This includes the persistent rays at lengths five and six
after reversing the orientation. In the chosen orientation let
$P$ have positive and $Z$ negative label. The gradient is
\[
       h_{pz}=(a+\alpha p)P-(b+\gamma z)Z,\qquad
           a,b,\alpha,\gamma>0
\]
where $p,z$ are the bits. The $P$ projection is strictly
positive on all masks. The $Z$ projection is also strictly
positive except that it can be zero at $01$ on the length-five
persistent ray $(10,-1,-3)$. These are the finite checks below.

A positive start with $p=1$ gives a middle with $p=1$ and
weakly larger $z$ by the strict projections there. The pair
increment $(1-r_1)h_{1z}+r_1\gamma(z_{\rm mid}-z)Z$ up to the
vanishing error strictly increases both gates. It would repeat,
so all late starts have $p=0$. Choose
\[
 P\cdot Z/\|P\|^2<\rho<\|Z\|^2/(P\cdot Z),\qquad
                    J(u)=(Z-\rho P)\cdot u .
\]
Thus $J(P)<0<J(Z)$ and $J(h_{pz})<0$, strictly decreasing
in either bit. Between middles $J$ increases strictly:
if the middle has $z=1$, the next start $0z'$ has $z'\le1$.
If $z=0$ then the middle's strict $Z$ projection gives $z'=0$.
Thus the next start is a subset in both cases and (16) applies.
As $J$ tends to zero, it is negative at middles, excluding
middle $01$. A middle with $z=0$ would keep the gate negative
and strictly decrease it between middles since
$Z\cdot h_{p0}\ge Z\cdot h_{00}>0$. Consequently every late
middle is $11$.

Only $00,01$ can occur at starts. The scalar
$x=Z\cdot u/(\eta A_j)$ at starts satisfies
\[
      x_+=r^{-2}(x+Z\cdot h_{0z}-r Z\cdot h_{11})
                                     +O(\eta^2)+o_i(1).
\]
The left offset exceeds the right by $r^{-2}\gamma\|Z\|^2$.
This proves (15), including the case of the zero projection.

### Vertical mixed ties

At each length the only remaining ray is $(2-L,1,0)$ at
diversity $4/11,1/3,6/19$ respectively. The ties have fixed
position $p=L-2$ and coins $1,\ldots,L$ except $p$, with
exactly the two largest coins positive. Write
$X_c=(1,p,c)$ and $T=X_L\cdot u$. The masks are prefixes
and suffixes by affinity. Call them low or high according as
$T<0$ or $T>0$. All projections are strictly positive.
The functional
\[
                     J(u)=X_1\cdot u-(L-1)u_2
\]
has $J(h_m)<0$ strictly decreasing under every addition of a tie.
Indeed $J(X_c)=1+p^2-(L-2)c$ has sign opposite to the label
and the strict gradient also gives a negative value. Hence $J$
increases between middles by (16) and $m'\subseteq n$.
It tends to zero, so at every late middle $J<0$.
A proper nonempty prefix has $X_1\cdot u>0$ and $u_2<0$,
hence cannot be a middle. A zero middle would have next start
zero and all gates strictly decreasing between middles,
also impossible. Thus all middles are high.

No positive start contains both positive ties. Otherwise the
middle can add only negative ties, so every projection strictly
increases between starts. This repeats contrary to convergence.
In particular a high start is the single highest bit alone.
The following table lists projections of $h_m$ onto $X_L$,
in units of $\varepsilon/(2L^2)$.

| Length | Maximum low | Minimum high | Maximum high |
|---|---:|---:|---:|
| 4 | 115 | 275 | 292 |
| 5 | 235 | 615 | 650 |
| 6 | 439 | 1141 | 1228 |

If $r>0.44$, a low start would make $T$ strictly decrease
between starts since $r_1>0.43$. The same sign and decrease
would persist, impossible. Thus the start is fixed at the
highest bit. At any middle omitting the lower positive tie
only the highest bit would be on. The next start has that
same mask. Every projection then decreases between middles,
perpetuating this omission and contradicting the zero limit.
Thus middle changes involve only negative labels and stabilize
by the finite potential above.

If $r\le0.44$, every high start increases $T$ between starts
since $r_1<0.45$. This is impossible by repetition, so starts
are low. On each tied input the least high projection exceeds
the greatest low projection, as follows by testing the two
extreme coins. Hence all middle gates decrease between middles
and are positive there. There are at most five choices per
pair, because the middle is full and the start low. For these
words use the bound $\tfrac12\log 5$ per step instead of (15).
It still satisfies (15) since $5(0.44)^3<1$.
This completes the word counts.

## 6. Localization and scope

Use a common bounded open ball of derivative control in (14),
a fixed choice of strict and tied sets, sign phases, a tail
start, a rational upper ratio $d$, integer tube bounds and
a word list for each row. For a periodic tail one can specify
the word itself. A fixed one-step alignment difference between
the two pair decompositions costs only a bounded prefix or suffix.
The scalar cases use finite block lists from §4, with strict
slack in (15). All data needed for the localizations are
countable. A real multiplier or endpoint need not be fixed
within a localization. The word rates and rational upper ratios
of any nonempty such choice satisfy the negative total bound
in (14) by comparison with any one trajectory supplying them.
Indeed the loss of at least $\tfrac12\log(1/r)$ per row in
(14) exceeds the $O(\eta)$ cost and the $O(\eta^2)$ slack of
the rational upper ratio. Take Borel supersets if desired using
the ball, tube and finite word tests. Fubini and finite-time
absolute continuity finish the proof of (2)'s nullity.

Run `python -B verify_o8_pair_curvature.py` with SymPy. It replays
the single and multiple tie sieve, checks the mixed projections,
and verifies the vertical comparisons by exact arithmetic.

Independent AI review checked the fast drift, separated and
nearby multiplier cases, mask counts and volume comparison.

The unrestricted width-two problem remains open. The proof
requires convergence for its spectral analysis. Even among
convergent paths the exclusion (2) leaves small first eigenvalue,
critical curvature near two, nearly opposite multipliers of equal
magnitude and exactly disjoint limiting supports. Neither a
threshold depending on $\delta$ nor the scaled bound (1) gives
a single-step exclusion of all these cases.
