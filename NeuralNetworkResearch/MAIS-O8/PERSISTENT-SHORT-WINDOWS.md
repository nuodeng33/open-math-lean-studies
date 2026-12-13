# O8 — short mask windows on four persistent rays

Consider the width-one simultaneous logistic update with fixed
$0<\varepsilon\le1$. Use $x=(1,p,c)$, $y=\operatorname{sgn}(c-p)$,
$0\le p\le L$, $1\le c\le L$, $p\ne c$ and the original weights
$\omega_x=\varepsilon/L^2+(1-\varepsilon)\mathbf1_{c=L}/L$.

**Theorem.** For every sufficiently small fixed positive step,
under absolutely continuous initialization the event of infinitely
many readout reversals and convergence to the specified positive
hidden ray has measure zero in each of these cases.

| $L$ | Ray | Tied $(p,c)$ in bit order |
|---:|---|---|
| 8 | $(12,-1,-2)$ | $(8,2),(6,3),(2,5),(0,6)$ |
| 13 | $(37,-2,-3)$ | $(11,5),(8,7),(5,9),(2,11)$ |
| 14 | $(35,-2,-3)$ | $(13,3),(10,5),(4,9),(1,11)$ |
| 16 | $(105,-5,-7)$ | $(14,5),(7,10),(0,15)$ |

The step bound can depend on the data. The same result holds
after resetting at any finite time to one train-live row,
by [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
and countable union. No assertion is made about other directions
at these lengths.

These [persistent rays](PERSISTENT-CLASSIFICATION.md) have no
active or tied top input. On some masks a positive tie has zero or
negative projection, preventing direct use of the
[mixed-tie potential](TIED-MASK-POTENTIAL.md). We keep the
actual projection signs, test words of up to five pairs and
analyze the surviving classes below. The
[integer and rational replay](verify_o8_persistent_short_windows.py)
is part of the finite calculations.

## 1. Coordinates and pairs

Write $Z,Q,P$ for the first, penultimate and last tied inputs
in the table. At lengths with four ties write $B_2$ for the
second. A letter denoting an input also denotes its signed
evaluation on $u$ when used as a scalar gate. The bit for the
first entry is the least significant. Tied points are collinear
in $(p,c)$, so the mask of active ties is a prefix or suffix.
Call the full mask $f$ and the empty one $0$.

Use [convergence](REVERSAL-ENDPOINTS.md) and
[alternation](ALTERNATION-AND-NULL-FAST-LIMITS.md). Outside
their null sets and the finite-time zeros, we can work on a
strictly alternating tail converging to $(0,u_*)$, where $u_*$
is on the ray. All strict training signs are fixed there. Put
\[
 \sigma=\varepsilon/(2L^2),\quad h=\eta\sigma,\qquad
 g_m=\sum_{x\ {\rm strictly\ active}} y_x x+
                              \sum_{x\ {\rm in}\ m} y_x x .
\]
Thus at mask $m$, the half-weight correlation is
$H(u)=\sigma g_m\cdot u$ and $g_m\cdot u_*=0$. The update at
a step with readout $a$, magnitude $A=|a|$ and sign $s$ has form
\[
  u'=u+h a g_m-\eta a^2 V_i,\qquad
  a'=-q_i a+\eta H(u),\qquad q_i\longrightarrow q=Q_\infty-1 .
\]
Here $V_i$ is bounded along the tail and has strictly positive
inner product with every input, by integrating the positive
sigmoid derivative on the active inputs as in
[the two-gate argument](L6-NINE-TENTHS.md#1-the-ray-and-the-ratios).
We have $q_*:=1/(256L^2)<q<1$. Write $\kappa=1-q$.

Use the following data, given by the columns
$D_m(X)=X\cdot g_m$ in tie order. Dashes indicate no $B_2$.

| $L$ | $m$ | $Z$ | $B_2$ | $Q$ | $P$ |
|---:|---:|---:|---:|---:|---:|
|8|0|−432|−299|−33|100|
|8|1|−501|−354|−60|87|
|8|3|−556|−400|−88|68|
|8|7|−529|−372|−58|99|
|8|8|−419|−280|−2|137|
|8|12|−392|−252|28|168|
|8|14|−447|−298|0|149|
|8|15|−516|−353|−27|136|
|13|0|−2433|−1178|77|1332|
|13|1|−2580|−1302|−24|1254|
|13|3|−2704|−1416|−128|1160|
|13|7|−2603|−1312|−21|1270|
|13|8|−2355|−1084|187|1458|
|13|12|−2254|−980|294|1568|
|13|14|−2378|−1094|190|1474|
|13|15|−2525|−1218|89|1396|
|14|0|−3469|−2290|68|1247|
|14|1|−3648|−2436|−12|1200|
|14|3|−3794|−2562|−98|1134|
|14|7|−3714|−2476|0|1238|
|14|8|−3422|−2224|172|1370|
|14|12|−3342|−2138|270|1474|
|14|14|−3488|−2264|184|1408|
|14|15|−3667|−2410|104|1361|
|16|0|−5706|—|−530|4646|
|16|1|−5928|—|−679|4570|
|16|3|−5779|—|−529|4721|
|16|4|−5630|—|−379|4872|
|16|6|−5481|—|−229|5023|
|16|7|−5703|—|−378|4947|

For any of these masks $g_m=\alpha P-\beta Z$ with
$\alpha,\beta>0$. Thus $H$ is positive for a proper nonempty
suffix and negative for a proper nonempty prefix. For distinct
masks the two gradients are independent. Also
$g_m\cdot g_n\ge\|g_0\|^2$, strictly unless $m=n=0$.
These assertions follow by the vector sums above and are tested
by the replay.

Let $C=|a'|$, $r=C/A$, $A_+=|a''|$, $D=A_+/A$, with first
and second masks $m,n$. The following apply at either sign.
\[
 \begin{split}
  r&=q_i-s\eta H(u)/A,\\
  D&=q_i+\delta_i-(1-q_{i+1})r,\qquad
  \delta_i=\eta(H(u')-H(u))/a
                       =h^2\bar g_i\cdot g_m+o(1),\\
  (u''-u)/(h A)&=s(g_m-rg_n)+o(1).                          \tag{1}
 \end{split}
\]
The segment average $\bar g_i$ lies in the convex hull of
the mask gradients. In particular $\delta_i=O(h^2)+o(1)$
and $D\le1+O(h^2)+o(1)$. As in
[the alternating recurrence](TIED-MASK-POTENTIAL.md#1-alternation-and-stretches-with-every-tied-input-off),
$r$ and its reciprocal are bounded on each fixed trajectory tail,
using (1) twice. All $o(1)$ here are on the fixed tail. In
limits with $\eta\to0$ we take these errors as small as needed
first. This allows late starting times to depend on the trajectory.

From here on use a pair symbol $(m,n)$ for a positive start and
negative middle. If the symbol is eventually constant its basin
is null. Equal masks use the fixed-mask theorem, and unequal masks
use [two-step instability](PERIOD-TWO-EXCLUSION.md#4-null-basin-for-two-alternating-masks)
by the independence check.

## 2. Two finite word tests

There are two regimes. In the first use any compact subinterval
of $[q_*,1)$, called the ordinary range. As $\eta\to0$ all
late ratios equal $q+o(1)$ uniformly after the tail choices by
[the middle-range estimate](PERIOD-TWO-EXCLUSION.md#1-consecutive-magnitudes-in-the-middle-range).
The second test uses the limit $\eta\to0$, $q\to1$, called
the near regime. It yields a fixed neighborhood $q>1-\chi$
at sufficiently small step. After finding this neighborhood
one uses the compact range $[q_*,1-\chi]$ in the first test.
In either test we include **weak** limiting equalities at
gate boundaries.

### Transition test

A one-step change on input $X$ must have direction
$\operatorname{sgn}(sD_m(X))$, counting a zero projection
as strictly decreasing at either sign by the quadratic
correction. For two consecutive pair symbols require all
three such one-step tests. Also consider each triple of
successive masks $x,y,z$ in the four vertices. At a gate
whose bit differs between $x,z$, put $e=1$ for entry and
$e=-1$ for exit. With $s$ the sign at $x$, set
\[
               a=e s D_x(X),\qquad b=e s D_y(X).
\]
A change needs $a-rb\ge-o(1)$ by (1).

* In the ordinary range on a closed testing interval
  $[l,r_0]\subseteq[0,1]$ containing the limiting value,
  require $a\ge\min(lb,r_0b)$. If $a=b<0$ forbid the change
  also when $r_0=1$, since the actual limit under consideration
  is strictly below one.
* In the near regime, if at least two distinct gates change
  over the four vertices, require $a\ge b$. The justification
  of unit ratios on such windows is given below. Otherwise,
  for $a<b$ require either $a>0$ and favorable orientation,
  or $b<0$ and unfavorable orientation. Here favorable means
  $sH>0$ at the first proper nonempty mask of the triple,
  using the initial sign $s$ throughout. There must be a
  partial mask since only one bit changes. Indeed $a<b$
  needs a ratio bounded strictly below or above one,
  respectively. The intervening case $a\le0\le b$ is
  impossible even when $a=0$, using the lower ratio bound
  on each fixed trajectory first. The difference in $\eta H$ from the start
  to any of the three states costs at most $C h^2 A(1+r)$
  by the hidden velocity bound. Thus a favorable orientation
  gives $r\le1+o(1)$, an unfavorable one $r\ge1-o(1)$
  as the parameters approach the near limit. When $a=b<0$
  also forbid the change if $x$ itself has favorable strict
  sign. For this last test, at fixed $q<1$ we eventually
  have $r\le1-\kappa/2$ on such steps.
* In both regimes, if $a=b=0$ no entry is possible because
  both quadratic corrections decrease the gate.

### Window test

For a word of $d$ pairs use all $2d$ successive pre-steps,
starting at a positive readout. In the ordinary regime,
measure gate values in units of $h$ times the first magnitude.
In the limit the shifts at steps $i=0,\ldots,2d-1$ are
$(-q)^i D_{m_i}(X)$, where $m_i$ is the mask at that step.
For each step and gate use the interval of shifts from
$q\in[l,r_0]$, adding interval endpoints independently.
The accumulated shifts are measured up to but excluding the
tested pre-step.

In the near regime skip this test unless two or more distinct
gates change in the word. Otherwise use $q=1$ in the shifts.
Indeed write $A_{\max}$ for the largest amplitude in the
fixed window. Each changing gate starts at absolute distance
at most $C h A_{\max}$ from zero. Two distinct inputs span
the tied plane, so every $H$ in the window is
$O(h A_{\max})$ with data constants. By (1) consecutive
magnitudes differ by $o(A_{\max})$ as $q\to1,\eta\to0$
on sufficiently late windows. All magnitudes are therefore
asymptotically equal, and the scaled displacements have
the claimed limits. This also proves the assertion used in
the four-vertex test.

The initial gate values are $a_0+b_0 c$ for two common real
variables and the coin coordinate $c$, since the ties lie
on one line parametrized by $c$. For each on test impose
$a_0+b_0 c$ at least minus the upper accumulated shift,
and for off impose at most minus the lower. Require feasibility.
For every lower bound $w_i$ at $c_i$ and upper $v_j$ at $c_j$
require $b_0(c_j-c_i)\le v_j-w_i$. These inequalities in one
unknown suffice by elimination of $a_0$. They define a closed
condition even if the initial gate values have no chosen
uniform bound, since the slopes $c_j-c_i$ are fixed.

### Iterating the tests

Start with the graph on pair symbols, with edges passing the
transition and two-pair window tests. Every infinite walk
eventually remains in one strongly connected component since
the graph is finite. A singleton gives a constant symbol
or has no cycle. Within each remaining component replace
vertices by allowed edges, extending each word by one pair
with the indicated overlap. Retain an edge between the new
words only if their concatenation with that overlap passes
the next window test. Continue up to windows of five pairs.
At that point a vertex records four successive pairs.

In the ordinary range we may finish a component earlier
when the maximum count $M_k$ of paths of $k$ edges from one
vertex has $M_k r_0^{4k}<1$, or $M_k=1$. Test $1\le k\le30$.
In fact there are at most a fixed factor times $M_k^j$ words
of $jk$ additional pairs after a bounded initial word.
At the limiting $q<1$ this has growth strictly below $q^{-4}$
per pair. Section 3 gives the corresponding null statement.
No path-count cutoff is used in the near regime.

All finite tests on the limiting displacements apply on
sufficiently late tails for steps small enough in a neighborhood
of the tested parameter. For precision, at any ordinary value
$q'<1$ use a testing interval containing it. A forbidden fixed
word realized arbitrarily late with $\eta\to0$ and $q\to q'$
would satisfy every necessary limiting inequality at $q'$,
contrary to the test. The same reasoning at one works with
the stated near exceptions, including the strict comparisons
taken first on each fixed tail. There are only finitely many
tested words. Discarding a finite prefix to enter a recurrent
component is needed only after the forbidden words disappear.
This gives the asserted transfer at each refinement.

## 3. The ordinary range

The replay starts with $[0,1]$, bisects seven times and
bisects individual intervals further as needed. Here are
the counts of final closed intervals. The last two columns
count intervals still needing the respective arguments after
the path-count tests.

| $L$ | Total | Scalar | Returns at length 16 |
|---:|---:|---:|---:|
| 8 | 128 | 1 | 0 |
| 13 | 130 | 0 | 0 |
| 14 | 135 | 17 | 0 |
| 16 | 142 | 20 | 4 |

**Scalar case.** Two pair symbols remain, with one phase of
the pair common to both. At the other phase some gate $X$
distinguishes the two masks. In order off, on write these
as $m_0,m_1$ and let $n$ be the common mask. With $s$ the
readout sign at the varying phase the replay checks
$s D_{m_0}(X)>s D_{m_1}(X)$. At these pre-steps use the
coordinate $x=X\cdot u/(h A)$. From one to the next,
\[
             x_+=q^{-2}(x+sD_{m_i}(X)-sqD_n(X))+o(1)
\]
in the ordinary limiting test. The coordinate is bounded
on the chosen compact range by summing the future hidden
movements with ratios uniformly below one. The
[weak scalar word bound](WEAK-RETURNS-AND-CURVATURE.md#1-a-scalar-bound-without-an-arithmetic-test)
gives growth rate at most $q^{-2}$, strictly below $q^{-4}$.
This also works when several bits of $m_i$ differ. The single
coordinate determines the whole symbol.

**Volume transfer.** For each ordinary limiting value $q'$
and component, it suffices that the weak words of length $n$
have growth rate strictly below $(q')^{-4}$. One can take
a finite block with count $M$ and $M(q')^{4n}<1$.
Shrink a parameter neighborhood and take small steps so that
every late block occurs among these weak words. This follows
by taking limits of the bounded scaled coordinates as in
[the scalar transfer argument](SCALAR-SWITCH-ENTROPY.md#3-transfer-to-the-actual-logistic-pairs).
The graph path count above also gives such a block after
absorbing the fixed starting-word factor. Take $b<q'<d<1$
positive with $M d^{6n}<b^{2n}$ and all late amplitude ratios
below $d$ in that neighborhood.

All the limits lie on a fixed line. At each limiting point
the analytic extensions of the masks have absolute Jacobian
determinant $q+\eta^2\sigma^2\|g_m\|^2>b$ after shrinking
the neighborhood. Use bounded balls of injectivity on each
extension with the same lower bound. The image after $2nj$
steps has volume at most a constant times $d^{6nj}$
because the readout and the two coordinates orthogonal to
the line are $O(d^{2nj})$ by the tail displacement bound.
Summing the initial volumes over at most $M^j$ words costs
a factor $b^{-2nj}$ per word. The result tends to zero.
Use countably many balls, bounds and start times as usual.
A finite subcover supplies a common small-step choice on
the ordinary compact range.

## 4. The remaining ordinary returns at length sixteen

The last test of §3 leaves only $0.983\le q\le0.990$,
positive starts of mask 3 and middles in $\{0,4,6,7\}$,
with at least one zero middle separating all nonzero
middles. Use the weak limiting dynamics at negative
middles in the scaled coordinates of §3. Write $Z,P$ now
for the two scaled gates. Put
\[
               a=5706-5779q,\qquad b=4721q-4646 .
\]
From one middle to the next,
\[
 (Z',P')=q^{-2}(Z+a-d_Z,\ P+b-d_P),
\qquad
\begin{array}{c|rrrr}
 m&0&4&6&7\\ \hline
 d_Z&0&76&225&3\\
 d_P&0&226&377&301
\end{array}                                                    \tag{2}
\]
by the projection table. The coordinates stay in a common
bounded interval, including for limits of the actual late
paths on the compact range. Use the following restrictions
on bounded two-sided weak trajectories. They suffice for
finite-block transfer. Indeed a fixed word occurring arbitrarily
late on actual tails as step tends to zero and the parameter
tends to the tested value would extend to such a trajectory.
Take limits with increasingly many preceding and following
steps after entering the component, using compactness and
a diagonal subsequence. The phase and the component are fixed
by subselection.

A nonzero middle is preceded by a zero. Its $P$ lies in
$[0,b/q^2]$, so if $b<0$ no such middle occurs. At any point
a value $P<-b/(1-q^2)$ is impossible by boundedness and (2).
Likewise $Z\ge-a/(1-q^2)$ is necessary.

* At $q\le0.98620$ one has $b<377q^2(1-q^2)$, by testing
  at the right endpoint and monotonicity. Thus mask 6 sends
  $P$ below its allowed lower bound. At $q\ge0.98635$ one
  has $a<225(1-q^2)$, by the left endpoint and differentiation.
  Mask 6 there sends $Z\le0$ below its allowed lower bound.
* Mask 7 has $Z\ge0$ and is followed by 0. It is impossible
  for $q\le0.98635$ since $a>3$. Throughout the testing
  interval it must actually be followed by **two** zeros.
  Indeed $b/q^2<32$, $b<30$ and
  $32+b-301+q^2 b<0$, so $P$ two steps later in (2)
  is strictly negative. This would contradict the $Z$ signs
  if $a>8/5$, since $(1+q^2)8/5>3$. If $a\le8/5$, then
  $a<76(1-q^2)$ by checking at the point of equality
  $a=8/5$ and differentiating. Thus mask 4 is impossible
  here by the lower bound on $Z$.

Outside $[0.98620,0.98635]$ there is consequently at most
one possible nonzero symbol in addition to 0 at each parameter.
The scalar test of §3 on $P$ applies since its jump in (2)
is downward.

Inside this small interval the nonzero symbols are 4 and 6.
For a nonzero middle with drop $d_P=d$, let $j\ge1$ be the
distance in pairs to the next nonzero one. The initial value
$P$ is at most $b/q^2$. The final value is nonnegative and
the one just before it is nonpositive, since $j\ge2$.
Multiplying (2) through by powers of $q^2$ shows
\[
       b\sum_{i=0}^{j-2}q^{2i}
           \ \le\ d\ \le\
          b/q^2+b\sum_{i=0}^{j-1}q^{2i}.                       \tag{3}
\]
The replay divides the interval into fifteen equal parts
$[l,r_0]$. In (3) replace the left expression by its value
at $l$, the right by its value at $r_0$ except that the
denominator of the first term is set to $l^2$. This only
relaxes the test since $b>0$ is increasing. For $j<120$
count both drops passing this test, and for $j\ge120$
allow both unconditionally. On each part the sum over
permitted $(d,j)$ of $0.98635^{4j}$ is less than $4/5$,
using a geometric series for the tail. All comparisons
are rational.

This gives strictly smaller growth than $q^{-4}$. Indeed
increase the base $0.98635^4$ slightly to some $s<1$ with
the total weight still below one, by convergence of the
geometric series. The sum of $s^{\text{length}}$ over
concatenations of complete returns is then finite. Leading
zeros and a last symbol followed by zeros cost only another
finite factor, also allowing all-zero words. Thus there are
$O(s^{-n})$ length-$n$ words. This completes the ordinary
test, including its weak-boundary convention.

## 5. Near one

Use windows of five pairs as in §2. The following list
reports projections of the recurrent components to their
pair symbols. Singletons of the word graph only give
eventually constant pairs and are omitted. Use
\[
 \begin{split}
 \mathcal C_8&=\{(0,0),(0,8),(1,0),(1,1),(3,0),(3,1)\},\\
 \mathcal C_{13}&=\mathcal C_8\cup\{(8,8),(8,12)\},
 \qquad \mathcal C_{14}=\mathcal C_{13},\\
 \mathcal C_{16}&=\{(0,0),(0,4),(1,0)\}.
 \end{split}
\]
The finite checks use the following alternatives.

* At lengths 8 and 13 there is $\mathcal C_L$ and there
  is the strict alternation of $(7,3),(7,15)$.
* At length 14 there is one component contained in
  $\mathcal C_{14}\cup\{(3,3),(7,3),(7,7),(7,15)\}$,
  with the extra edges treated in §6.
* At length 16 there is $\mathcal C_{16}$, the strict
  alternation of $(3,1),(3,7)$, and the four classes
  in the table below.

For either of the strict alternations listed, the four steps
change at least two gates. Over one cycle the displacement
in units of $h$ times the initial amplitude tends, in the
near test, to $Q-P$ as a vector. Its projection at $Z$ is
strictly positive. But the starting $Z$ is always positive,
so perpetual strict increase is impossible. As in §2, this
uses a fixed strict margin in the limiting displacement to
exclude all sufficiently close parameters on late tails.

### The classes $\mathcal C_L$

Here we use the proof of
[the sign-dependent barrier](TIED-MASK-POTENTIAL.md#2-a-barrier-that-can-change-the-sign-of-its-starting-step)
with its hypotheses checked only where needed. Omit the
penultimate tie $Q$ at lengths 8 and 16, where it stays
off in these classes. At lengths 13 and 14 retain it.
The retained ties have both labels and the projections
on $g_0$ have exactly their label signs. In the latter two
cases $Q$ need not have the correct projection sign on
every other mask. The graph checks that every actual
**change** on these edges has the direction of its label
times the readout sign. In particular this holds on the
edges from middles to the next starts within the class.
At $P,Z$ the projection signs are strict on every mask.

To give the details, take $e=g_0/\|g_0\|$ and a perpendicular
unit $v$ in the tied plane positive on all ties. At either
sign $s$ put $p=s e\cdot u$, $z=v\cdot u$ and
\[
 \rho_s=\min_{y_i=s}\frac{v\cdot x_i}{s e\cdot x_i},\qquad
               l_s=\rho_s s e-v ,
\]
using the retained ties. The minimum is attained at $P$
for positive sign and $Z$ for negative sign. The replay
checks $l_s\cdot x_i\le0$ on all retained ties and
$l_s\cdot s g_m>0$ on every mask. In this check one may
use $g_0$ and a cross product with the ray in place of the
unit vectors, since both sides of the resulting functional
are scaled by the same positive factor. All $g_0\cdot g_m$
are positive. The gradient products in §1 give exactly
[the all-off stretch and neutral density argument](TIED-MASK-POTENTIAL.md#1-alternation-and-stretches-with-every-tied-input-off)
with $c_0=h^2\|g_0\|^2$. Discarding the neutral null set,
\[
              2\kappa>h^2\|g_0\|^2,                          \tag{4}
\]
and on a stretch of empty masks $\sum A_i^2\le C A_{\rm first}^2$.
This conclusion uses the product check on **all** masks and
so also holds in §6.

The barrier $-z+\rho_s[p]_+$ is $O(A^2)$ from above.
Indeed when it is positive and $p\ge0$, $sH\ge0$ follows
as in the cited proof by the projection at the minimizing
tie and the signs on $g_0$. The two-step test against
$l_s$ gives a strict gain at least a fixed multiple of $A$
since $s(g_n-g_m)$ is a positive sum of the changing inputs
or zero. For $p<0$ one has $z<0$. Any active retained ties
then have label $-s$, giving a strict gain in **one** step
by testing against $-v$. From an empty mask use the two-step
test against $-v$, with strict gain if the second mask is
nonempty. The remaining empty pairs lose at most $O(A^2)$
each, paid by the stretch bound. These comparisons, with
the new sign at each start, give the asserted bound by
the same contradiction with convergence as in that proof.

In particular $z\ge-O(A^2)$. A missing $Z$ at a positive
start or missing $P$ at a negative middle now forces
$sH\ge-O(A^2)$ by the projection on $l_{-s}$, just as in
[the forced-status argument](TIED-MASK-POTENTIAL.md#3-the-forced-statuses).
Hence $r\le1-\kappa/2$, and the strict projection on this
input and the sign of the change terms would decrease
its negative value perpetually on that phase. Thus both
required bits must be on. No symbol of $\mathcal C_L$
has both, a contradiction.

### Four more classes at length sixteen

| Pair symbols | Additional edge condition |
|---|---|
| $(3,0),(3,4)$ | — |
| $(7,4),(7,6)$ | — |
| $(6,4),(7,4)$ | — |
| $(6,4),(6,6),(7,6)$ | Each $(7,6)$ is preceded by $(6,4)$ |

At a start 6 we have $H>0$, so $r\le1-\kappa/2$.
At a start 7 in the table the $Z$ gate turns off in the
next step, so its positive value is bounded above by
$(5703+o(1))h A$. Since $P>0$ there and $g_7$ is a
positive multiple of $P$ minus a positive multiple of $Z$,
$r\le1+O(h^2)+o(1)$. At a start 3 in the first class
both $Z,Q$ turn off, so the unit-ratio comparison of §2
applies. In particular $D$ in (1) approaches one uniformly
in the near test on these four classes.

In the first two classes $0<Z/(hA)<6000$ at every late
start. The pair increment of $Z$ divided by $hA$ is below
$-50$ in both cases, by the table and the preceding upper
bounds on $r$. The smallest limiting gap is $5779-5706=73$.
Since $D$ is arbitrarily close to one, the normalized
positive $Z$ would decrease by at least 25 per pair.
In the third class the positive starting $P$ always
increases, with limiting lower gap $4947-4872=75$.
In the last class it increases at every start 6, by at
least $150hA$ on $(6,4)$ and strictly on $(6,6)$ since
$\kappa>0$ is fixed on the tail. At $(7,6)$ the loss
is at most $77hA$. Combine this step with the preceding
$(6,4)$, which has $D<1.01$ eventually. Thus $P$ increases
strictly on successive blocks even in this class. All
four possibilities contradict convergence.


## 6. The remaining component at length fourteen

Call $(3,3),(7,3),(7,7),(7,15)$ the four special pairs.
The replay checks these restrictions within the component.

* A start 7 coming from a different start must follow $(3,3)$.
* After $(3,3)$ the symbol is $(3,3),(7,3)$ or $(7,7)$.
* After $(7,3)$ the start is 7. After $(7,7)$ it is 7 or 3.
* The symbol $(7,15)$ immediately follows $(7,3)$ and the
  start after it is 3.

We show that a sufficiently late $(3,3)$ traps the trajectory
in the special pairs and forces growth of a normalized coordinate.
Set
\[
 R=B_2-\frac{86}{98}Q,\qquad
 U=\frac{R\cdot u}{hA},\qquad V=\frac{Q\cdot u}{hA},
 \qquad K=121324 .
\]
Here $R\cdot Q=0$, $g_7=-(K/2476)R$, $\|g_7\|^2=K$,
$g_3=g_7-Q$, $g_{15}=g_7+P$ and $2P=3Q-B_2$.
Thus
\[
 R\cdot g_3=R\cdot g_7=-2476,\qquad R\cdot g_{15}<-2476 .
\]

At $(3,3)$ the middle $B_2$ is on, so the initial
$B_2\cdot u/(h A)>2562$ by its slope and the negative
quadratic correction. Since $V<0$, here $U>2562$.
At a start 7 we have $V>0$ and $P\cdot u<0$, so $U>0$.
In all four special pairs $V\ge-(98/86)U$. By (1),
\[
 r=q+h^2\left[(K/2476)U+\mathbf1_{m=3}V\right]+o(1),
 \qquad
 \delta_i\le h^2(K+1238)+o(1).
\]
Indeed the first step has at most one changing gate,
$\|g_3\|^2=K+98$, $g_7\cdot Q=0$ and $g_7\cdot P=1238$.
In particular $r>.99$ sufficiently near one on the late
tail. Also $U$ is bounded on this **fixed** trajectory at
special starts, by the ratio bound and $K/2476>98/86$.

Use a subscript $+$ for the next start, whether or not it
is special. On each special pair
\[
 \begin{split}
 D(U_+-U)&\ge2476(r-1)+(1-D)U+o(1)\\
 &\ge \kappa[(1+r)U-2476]-5000 h^2 U+o(1).
 \end{split}                                                    \tag{5}
\]
The last estimate uses $1238+2476(98/86)<5000$.
For $U\ge2562$ this is at least $\kappa U/2$ eventually
by (4), since $\|g_0\|^2=109307$. As $D<2$, we obtain
$U_+\ge(1+\kappa/4)U$. In particular the lower threshold
2562 has a fixed positive slack at the next start.

To continue this estimate from a late $(3,3)$ it suffices
to show that every return to a start 3 is again $(3,3)$.
By the graph the only cases requiring proof follow $(7,7)$
or $(7,15)$.

* After $(7,7)$ the gate $Q$ has just gone from positive
  to negative with zero linear increments on both steps.
  Hence $V_+=o(1)$ by the quadratic errors and the fixed
  ratio bounds. Thus $B_2\cdot u_+/(hA_+)=U_++(86/98)V_+$
  exceeds 2562 by a fixed slack.
* A return after $(7,15)$ completes the two pairs
  $(7,3),(7,15)$. The four pre-steps change both $P$ and
  $Q$. By the near window comparison, including the
  following start, the displacement in units of $hA$ at
  the beginning of those pairs approaches
  $2g_7-g_3-g_{15}=Q-P$. Its product with $B_2$ is 20.
  At the beginning $B_2\cdot u/(hA)>2562$ since $V>0$
  there and the growth estimate already applies. The
  ratio of the final to initial amplitude approaches one.
  Using the lower bound 2562 before dividing by this
  ratio gives $B_2\cdot u_{\rm final}/(hA_{\rm final})>2567$
  for sufficiently close parameters.

In both cases at the resulting start 3 the next $B_2$
therefore stays on, by its slope $-2562$ and the vanishing
scaled correction. Also $Q$ stays off by its negative slope.
Collinearity forces middle 3. This proves the induction.
Perpetual growth in (5) contradicts boundedness of $U$.

Consequently no late $(3,3)$ occurs. There can be no new
entry to a start 7, leaving either the class $\mathcal C_{14}$
of §5 or an all-7 tail of starts. On the latter $(7,15)$
is impossible. Only $Q$ can change status, and
$Q\cdot g_7=0>Q\cdot g_3$. This is null by
[the zero-slope theorem](GENERAL-ZERO-SLOPE.md) or by
fixed-mask exclusion if $Q$ too stabilizes. This finishes
the proof.

## 7. Replay

Run [the exact checks](verify_o8_persistent_short_windows.py)
with `python -B verify_o8_persistent_short_windows.py` in
this directory. They use the grid helpers of the
[mixed-tie replay](verify_o8_tied_mask_potential.py).
Separate AI audits checked the ordinary and near-critical
arguments, including the length-fourteen induction and the
weighted length-sixteen returns. The 535 ordinary intervals cover $[0,1]$ separately at
each length as tabulated in §3. The largest return weight
bound rounds to 0.789808 from above. The near graph has
respectively 2, 2, 1 and 6 nonsingleton components.
These checks concern the rational inequalities and finite
words. They do not determine a numerical step threshold.
