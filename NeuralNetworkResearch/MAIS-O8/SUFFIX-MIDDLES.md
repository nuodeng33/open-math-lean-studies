# O8 — mixed ties with suffixes at negative middles

Work at width one with the original simultaneous logistic
update, fixed $L\ge4$ and $0<\varepsilon\le1$. A balanced
multiple-tie ray is **isolated** here if its balance equation
holds at just one diversity. We require at least one strictly
active input at its limit.

**Result.** At lengths seven and eight, for every sufficiently
small fixed positive step, the basin of infinitely many readout
reversals converging to an isolated multiple-tie ray of
nonnegative probe preactivation is null under absolutely
continuous initialization. The step bound may depend on the
data. The result applies after any finite reset to just one
train-live unit by [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
and countable union.

The [isolated sieve](verify_o8_isolated_sieve.py) leaves 12
directions at length seven and 20 at length eight in this
scope. Sections 1–5 give sufficient conditions at **any**
length and cover all but one of the 32 directions. Section 6
uses a separate argument for the last one. The
[rational replay](verify_o8_suffix_middles.py) is part of the
finite checks. The result does not address persistent directions
or the event of eventual readout signs.

## 1. Geometry and notation

Use the convergent strictly alternating tails of
[reversal convergence](REVERSAL-ENDPOINTS.md) and
[alternation](ALTERNATION-AND-NULL-FAST-LIMITS.md), discarding
their exceptional sets and all finite readout and gate zeros.
The limit is $(0,u_*)$, with $H(u_*)=0$ and
$q=Q_\infty-1\in(1/(256L^2),1)$. Write $\kappa=1-q$.

We can reverse all labels and the readout together. Suppose
the $d\ge2$ tied inputs in line order are
\[
 X_i=(1-t_i)Z+t_iP,\quad
 0=t_0<t_1<\cdots<t_{d-1}=1,\qquad
 y_i=\begin{cases}-1&i<k,\\1&i\ge k,\end{cases}
 \qquad 0<k<d .
\]
Use the same letter for an input and its evaluation on the
current hidden row where convenient. A mask is the set of ties
with positive evaluations, represented by the sum of $2^i$ for
its members. Thus all possible masks are prefixes and suffixes.
Write $F=2^d-1$ for full and $0$ for empty. The **lower**
masks are the proper prefixes including zero. The **upper**
masks are the nonempty suffixes missing some positive tie.
Let $\mathcal M$ be the union of these two lists. In particular
every upper mask misses $Z$ and at least one positive tie.

Write the half-weights as $\omega_i/2=\sigma w_i$ with a
common $\sigma>0$. Use $h=\eta\sigma$. For each prefix or
suffix $m$ set
\[
 g_m=\sum_{\rm strict\ active}w_i y_i x_i+
                         \sum_{X_i\in m} w_i y_i X_i,\qquad
 D_m(X)=X\cdot g_m .
\]
All $g_m$ are in $u_*^\perp$. We require the following tests.

1. Each $g_m=a_mP-b_m Z$ with $a_m,b_m>0$, and
   $\mu=\min_{m,n}g_m\cdot g_n>0$. For $m\in\mathcal M$,
   $g_m,g_F$ are independent.
2. $D_m(X_i)>0$ whenever $X_i$ is off in $m$, or whenever
   all positive ties are on in $m$. This permits wrong or
   zero projections at active ties on other masks.
3. For some $\rho>0$ the linear functional $J=P-\rho Z$
   satisfies $y_iJ\cdot X_i>0$ and $J\cdot g_m>0$ for every
   $i,m$. The replay uses the midpoint between the largest
   $(P\cdot X_i)/(Z\cdot X_i)$ on negatives and the smallest
   on positives.
4. With the negative ties fixed off, the
   [positive-tie criterion](POSITIVE-MULTIPLE-TIES.md#1-statement-and-geometry)
   holds for the positive ties. To check it, require
   $g_0\cdot X_i>0$ for positive ties and that
   $u_*\cdot(g_S\times X_i)$ has a common strict sign for
   every subset $S$ of positive ties and positive $X_i$.
   The latter is a linear determinant test whose minimum
   after orientation is obtained by including each summand
   with negative contribution. These tests imply the cited
   slope inequalities by taking the first coordinate along
   $g_0$, since the gradients have positive first coordinate.

Here and below there are additional tests in the sections
where they are used. By test 1, $H(u)=\sigma g_m\cdot u$ is
strictly negative at every nonempty proper prefix and strictly
positive at every nonempty proper suffix. By test 3,
$J\cdot g_n>J\cdot g_m$ for every strict inclusion $m\subsetneq n$.

### Estimates on a tail

Use positive start $A$, negative middle $-C$ and next positive
start $A_+$. Their masks are $m,n,m_+$ and the next middle
has mask $n_+$. Set $r=C/A$, $t=A_+/C$ and $D=A_+/A$.
At every negative step no off tie can enter by test 2.
Thus $m_+\subseteq n$ even when $m\subseteq n$ fails.

Recall from [the alternating recurrence](PERSISTENT-SHORT-WINDOWS.md#1-coordinates-and-pairs)
that for pre-step index $i$ with signed readout $a_i$ and
mask $m_i$,
\[
 \begin{split}
 u_{i+1}&=u_i+h a_i g_{m_i}-\eta a_i^2 V_i,\qquad
 a_{i+1}=-q_i a_i+\eta H(u_i),\qquad q_i\to q,\\
 \delta_i&=\eta(H(u_{i+1})-H(u_i))/a_i
            =h^2\bar g_i\cdot g_{m_i}+o(1).
 \end{split}
\]
Here $V_i$ is bounded with strictly positive input projections
on the converging tail, by the integrated sigmoid derivative.
The segment average $\bar g_i$ is a convex combination of the
listed gradients. At a positive start $i$, with middle row $u'$,
\[
 \begin{split}
 r&=q_i-\eta H(u)/A,\qquad t=q_{i+1}+\eta H(u')/C,\\
 D&=q+\delta_i-\kappa r+o(1),\\
 (u_+-u)/(h A)&=g_m-rg_n+o(1),\\
 (u'_+-u')/(h C)&=-g_n+t g_{m_+}+o(1).                 \tag{1}
 \end{split}
\]
Consecutive magnitude ratios and reciprocals are bounded on
the fixed tail by the positive two-step recurrence, as in
the cited argument. Moreover
\[
                         2\kappa\ge h^2\mu .             \tag{2}
\]
Indeed $|a_{i+1}|+(1+\kappa)|a_i|$ has increment
$(\delta_i-2\kappa+o(1))|a_i|$ by that recurrence, and
must tend to zero.

All $o(1)$ in (1) are taken first on each fixed trajectory.
We distinguish two small-step comparisons.

* In the ordinary range take $q$ in a compact subset of
  $[1/(256L^2),1)$. Late ratios are uniformly close to $q$
  as the step shrinks, by the
  [middle-range estimate](PERIOD-TWO-EXCLUSION.md#1-consecutive-magnitudes-in-the-middle-range).
* In the near range take the limit $\eta\to0,\ q\to1$.
  Any fixed finite window with changes on two distinct ties
  has all ratios approaching one on sufficiently late tails.
  Each changing tie is within $O(h A_{\max})$ of zero there
  using the maximum magnitude in the window. The two inputs
  span $u_*^\perp$, giving $H=O(h A_{\max})$ throughout.
  The readout recurrence proves the comparison, including
  one additional following vertex if needed.

Thus a contradiction with a strict limiting gap in the second
comparison works in some fixed neighborhood of one at small
enough step. Otherwise take parameters tending to this limit
and arbitrarily late violations, making the fixed-tail errors
as small as required. Cover the remaining compact range by
ordinary neighborhoods. We use $\kappa>0$ as a fixed quantity
only in comparisons made on the fixed tail.

## 2. Full positive starts cannot recur

First exclude any proper suffix start containing all positive
ties. There $H>0$. In fact, any start containing all positives
and with $H\ge0$ has $r\le1-\kappa/2$ on the late tail.
All tied gates increase on the positive step. Thus $g_m-g_n$
is a nonnegative combination of newly active negative inputs.
The pair displacement in (1) has leading vector
$(1-r)g_m+r(g_m-g_n)$, strictly positive on every tie.
It increases $H$ too, since every gradient along the joining
segment contains all positive ties and has positive product
with $g_m$ and every tied input. The conditions persist,
contradicting convergence.

In the ordinary range any full start increases all gates over
its pair by $r<1$ bounded away from one and $n=F$. It would
remain full forever, again impossible.

In the near range impose these tests for entry to full.

* $D_m(P)<D_F(P)$ for nonempty proper prefixes $m$.
* If $D_0(P)\ge D_F(P)$, require
  $6b_F(D_0(Z)-D_F(Z))<\mu$.
* For every upper $m$ with $D_m(X_i)\ge D_F(X_i)$ on
  every missing tie, require
  $6g_F\cdot(g_F-g_m)<\mu$.

An entry to full at the next start requires $n=F$ by
containment. The first test forbids entry from nonempty
proper prefixes since $H<0$ there gives $r\ge q-o(1)$.
At zero or an upper mask at least two gates enter the middle.
Consequently $r,D$ approach one in the near comparison.
For each missing input the weak limiting inequality must be
$D_m(X_i)\ge D_F(X_i)$.

We claim at such a new full start
\[
                     r_+\le q+h^2\mu/4.                    \tag{3}
\]
Indeed $(r_+-q)/h^2=-g_F\cdot u_+/(hA_+)+o(1)$ at fixed
step. From an upper start $g_F\cdot u>0$, so by (1) the
limiting upper bound is $g_F\cdot(g_F-g_m)$. From zero
use $P\cdot u_+>0$ and $Z\cdot u<0$ to obtain the upper
bound $b_F(D_0(Z)-D_F(Z))$. Both are strictly below
$\mu/6$. This proves (3) with slack for sufficiently close
parameters, taking the errors after division by $h^2$ small
on each fixed tail.

At a full start satisfying (3) for its own ratio, (2)
gives $r\le1-\kappa/2$. The middle and next start are full
by strict gain on every gate. Both $\delta_i,\delta_{i+1}$
equal $c+o(1)$ for $c=h^2\|g_F\|^2$. Applying the two-step
recurrence once more gives
\[
 D(r_+-r)=-\kappa(D-r^2)+o(1),\qquad
 D-r^2=(q-r)(1+r)+c+o(1)\ge c/2+o(1).
\]
Thus the ratio decreases and (3) persists on the fixed
tail. This excludes entry since the positive gates would
increase forever. An eventually full sequence of starts
has a fixed mask and is null by
[fixed-mask exclusion](ZERO-DIVERSITY-FINITE-DECISION.md#52-any-finite-limit-with-an-eventual-nonempty-fixed-mask-has-a-null-basin).
Hence we may take every late start in $\mathcal M$.

## 3. Negative middles have positive $J$

Suppose $J\cdot u'\le0$ at a late middle. Its mask cannot
be a nonempty proper suffix. If it is a nonempty proper
prefix then $H(u')<0$. This also holds at zero, since
$P\cdot u'\le\rho Z\cdot u'$ and $a_0\rho>b_0$.
The last inequality follows from
$\rho>(P\cdot Z)/\|Z\|^2$ and $D_0(Z)>0$.
Thus in either case $t\le1-\kappa/2$, so
$-J\cdot g_n+tJ\cdot g_{m_+}$ is strictly negative by
containment and test 3 of §1.

If $n=F$, then $m_+\ne F$. Some tie therefore has middle
value at most $O(h C)$ by its exit, with data constants
on the late tail. Both endpoints $Z,P$ have positive
values. Since $P\le\rho Z$, every tie has value at least
$\min(1,1/\rho)P$. Hence $H(u')\le\sigma a_F P=O(\sigma h C)$
and $t\le1+O(h^2)+o(1)$. The strict inclusion $m_+\subsetneq F$
makes the same increment strictly negative for small steps.

In all cases $J$ would strictly decrease between middles
forever, contradicting its zero limit. Hence $J>0$ there.
Every middle is full, a proper suffix or zero.

## 4. Reduction to full middles

Use the following finite comparison for a proper nonempty
suffix $n$ and $m'\subsetneq n$ in $\mathcal M$. Such an
$m'$ is zero or upper. Require
\[
               D_n(X_j)>D_{m'}(X_j)
             \quad\text{for each missing negative tie of }n .
                                                            \tag{4}
\]
We allow one exception described below.

Suppose $n_+$ adds a negative tie missing in $n$. Suffixes
are nested, so $n_+\supsetneq n$.

* For $m_+\subsetneq n$, the step from $m_+$ to $n_+$
  adds at least two distinct gates. Thus $t\le1+o(1)$ in
  the small-step comparisons of §1. Test (4) precludes
  this entry by (1), since the missing tie also has
  $D_{m_+}>0$.
* For $m_+=n$ a proper nonempty suffix, $n$ misses a
  positive tie. The entry to $n_+$ would add that one
  too. Again $t\le1+o(1)$. But the old middle has
  $P\cdot u'\ge hC(D_n(P)+o(1))$ since $P$ stays on
  at the intervening start. Here $D_n(P)>0$ follows from
  $D_n(Z)>0$ and the exterior form by strict Cauchy–Schwarz.
  By affinity, every negative tie has value at most
  $-c P\cdot u'$ for some data constant $c>0$, since
  the intervening positive tie between it and $P$ is off
  at the old middle. Its gain between middles is at most
  $o(hC)$ by (1), a contradiction.
* At $n=0$, $m_+=0$. A missing negative input
  $X_j=(1-t_j)Z+t_jP$ has deficit at least
  $(1-t_j)|Z\cdot u'|$. The exact negative quadratic
  corrections in both steps give a gain of at most
  $hC(t-1)D_0(X_j)$. On the late tail
  $t-1\le\eta H(u')/C\le h b_0 |Z\cdot u'|/C$.
  This cannot cover the deficit at small step.

### Optional exception

Allow (4) to fail for the single pair $(n,m')=(F-1,M)$
where $F-1$ contains a negative tie and $M$ is the largest
upper suffix. In this case require
\[
           D_M(X_j)>\max(D_{F-1}(X_j),D_F(X_j))
                              \quad\text{for every }j .
\]
No transition from a smaller suffix or zero to $F-1$ or $F$
can occur on the late tail, since such a transition would add
a negative tie and the preceding argument applies. Hence either
the exception eventually disappears, or all late middles belong
to $\{F-1,F\}$. In the latter case a start $M$ gives $H>0$
and $r\le1-\kappa/2$. Its pair increment is strictly positive
on every input by the displayed test, using also positivity
of every $D_M$ (which follows from $D_F>0$). The next start
must again be $M$ since larger masks containing $M$ contain
all positive ties. This contradicts convergence and excludes
the exception. The replay uses this option for the two rays
$(-4,1,0)$ at $L=7,8$.

### Stabilized negative statuses

Thus the set of negative ties at middles can only shrink
eventually. If it becomes empty, the negative ties are
permanently off also at starts by containment. Apply test 4
of §1 and the positive-tie theorem with the inactive ties
omitted. Its proof uses only the actual tail and segments
between its states, on which the omitted gates stay off.

Otherwise the middle suffix is fixed, since a suffix
containing a negative tie contains every positive tie. If
it is proper, $Z$ is missing. Each intervening start misses
a positive tie, and by containment in this proper suffix it
misses all negatives as well. Thus there are at least two
entries to the next middle. Now $t\le1+o(1)$ in the
small-step comparisons, and (4) forces a perpetual strict
decrease of $Z$ between middles. This is impossible.
We need only consider **full middles** from now on.

## 5. Starts paired with full middles

In the near range $r\ge1-o(1)$ in the small-step comparison.
This follows from $H<0$ at nonempty proper prefixes and
the two-entry estimate at all other starts. Since
$J\cdot g_m<J\cdot g_F$, (1) gives a strict decrease of
$J$ at starts, forcing $J>0$ there. This eliminates all
nonempty proper prefixes. Hence negative ties never occur
at starts and only positive ties can change. All starts now
give the two-entry estimate, so $r$ is arbitrarily close
to one. The next paragraph gives stabilization.

**Finite potential.** Suppose only positive ties change
between starts. If $r$ is sufficiently close to a common
number $q'$ at all starts, then $\|g_m-q'g_F\|^2$ strictly
increases at each change. In fact $v=g_{m_+}-g_m$ satisfies
$v\cdot(u_+-u)>0$ at every change, by summing over the
changed ties. Hence $v\ne0$ and by (1)
\[
 2v\cdot(g_m-q'g_F)+\|v\|^2
      \ge \|v\|^2-2\|v\|(\|g_F\||r-q'|+o(1))>0
\]
using the minimum nonzero norm of such differences.
There are only finitely many values. In the near range
take $q'=1$. Any constant start $m$ with full middle
has null basin by independence and
[two-step instability](PERIOD-TWO-EXCLUSION.md#4-null-basin-for-two-alternating-masks).

### Ordinary graph

Form the set of endpoints $0,1$ and all
$D_m(X_i)/D_F(X_i)$ strictly between them, for
$m\in\mathcal M$. At each endpoint $b$ test the graph
on $\mathcal M$ with edge $m\to l$ if for every changed
bit
\[
       (2\mathbf1_{X_i\in l}-1)
                 (D_m(X_i)-bD_F(X_i))\ge0.                   \tag{5}
\]
For each limiting ordinary value $q'$ use the first endpoint
$b\ge q'$. Any edge allowed at $q'$ is allowed at $b$ by
the choice of endpoints. All other edges violating (5)
at $b$ are thus forbidden late for a neighborhood of $q'$
at sufficiently small step, by (1). A tail remains within
one strongly connected component $G$. Singletons give fixed
pairs. Require each nonsingleton to pass at least one test
below.

1. $|G| b^4<1$. This gives the strict word bound of
   [the volume argument](PERSISTENT-SHORT-WINDOWS.md#3-the-ordinary-range).
   Indeed the number of $j$-pair words is at most $|G|^j$
   and the limiting line gives three shrinking coordinates.
2. All masks in $G$ have the same negative ties. Use the
   finite potential above at $q'$.
3. Two masks have identical positive statuses and form the
   whole component. They are nested prefixes since a proper
   upper suffix contains $P$ and no negative tie. Any differing
   negative bit $X$ gives
   $D_{\rm off}(X)>D_{\rm on}(X)$, by positivity of input
   products. Apply the scalar argument below.
4. $G=\{0,1,3\}$ with at least two negative ties, and the
   three-mask test below holds.

**Scalar argument.** For the two possible symbols in test 3
use $x=X\cdot u/(hA)$ at starts. On a compact ordinary
range these coordinates are bounded by summing future hidden
increments since all late magnitude ratios are uniformly
below one. Limiting words obey the weak scalar map
\[
 x_+=(q')^{-2}(x+D_m(X)-q'D_F(X)),
\]
with either symbol allowed at zero. By the
[weak scalar estimate](WEAK-RETURNS-AND-CURVATURE.md#1-a-scalar-bound-without-an-arithmetic-test)
their growth rate is at most $(q')^{-2}<(q')^{-4}$.
The cited volume argument applies to a sufficiently long
fixed block. Its transfer to a neighborhood uses compactness
of the scaled coordinates and weak inequalities. There are
only finitely many components and a finite cover of the
ordinary compact range. Tail resets, volume bounds and
local injectivity balls can be chosen countably as in
that proof.

### Three-mask test

Let $T=X_1$, $P=\lambda T-(\lambda-1)Z$, $\lambda>1$,
and put
\[
 R=P-\frac{P\cdot T}{Z\cdot T}Z,\qquad R\cdot g_F>0,\qquad
 B=\max_{m\in G}\frac{R\cdot g_m}{R\cdot g_F}.
\]
Require $0<B<1$, $D_1(Z)>B D_F(Z)$,
$D_0(P)>B D_F(P)$ and
\[
 \min_{b\in\{3/4,B\}}
   b^2\big(D_0(P)-b D_F(P)\big)
     +\lambda\big(D_3(T)-B D_F(T)\big)>0.                   \tag{6}
\]
For $q'<3/4$ the raw volume bound holds at $q'$.
For $q'>B$, $R$ strictly decreases between starts.
Thus $R>0$, excluding both nonempty prefixes. In the
remaining range $3/4\le q'\le B$ a transition $1\to0$
is impossible by the increment at $Z$. A transition $3\to0$
would have $T>0$ before the transition and $Z<0$ just after
it. Hence at the new start $P>\lambda T$ in evaluations.
Over the next pair of type $(0,F)$ this forces $P$ to
become positive. In detail the value two pairs after the
initial 3, divided by $hA$ of that initial start, has
limiting lower bound
\[
 \lambda(D_3(T)-q'D_F(T))+
          (q')^2(D_0(P)-q'D_F(P))>0 .
\]
Use (6), since $b^2(D_0(P)-bD_F(P))$ has no interior
minimum on the interval. This contradicts all three
allowed masks. So zero is either permanent or eventually
absent. In the latter case use the scalar argument on
1 and 3. Every comparison has strict slack on a neighborhood
of the tested $q'$. This proves the all-length criterion.

## 6. The remaining signed case at length eight

Take $\varepsilon=2/3$, $u_* \parallel (17,-1,-2)$ with
positive multiplier. In order the ties are
\[
 Z=(1,7,5),\quad (1,5,6),\quad (1,3,7),\quad P=(1,1,8).
\]
Only $Z$ is negative. Use weights 2 except 10 in the top
row, so $\sigma=1/384$. The projections are

| Mask | $Z$ | Second | Third | $P$ |
|---:|---:|---:|---:|---:|
| 0 | −438 | 132 | 702 | 1272 |
| 1 | −588 | 0 | 588 | 1176 |
| 3 | −456 | 124 | 704 | 1284 |
| 7 | −342 | 240 | 822 | 1404 |
| 8 | 42 | 672 | 1302 | 1932 |
| 12 | 156 | 788 | 1420 | 2052 |
| 14 | 288 | 912 | 1536 | 2160 |
| 15 | 138 | 780 | 1422 | 2064 |

Here $g_0=(10,-194,182)$. All gradients have the exterior
form in §1. Distinct masks have independent gradients, and
$g_m\cdot g_n>\|g_0\|^2$ unless $m=n=0$. The positive-only
test holds. The containment used in §§2–5 is no longer
assumed.

Apply the [short window tests](PERSISTENT-SHORT-WINDOWS.md#2-two-finite-word-tests)
directly with these gradients. Their derivation uses only
the recurrence (1), the exterior form to sign the partial
masks, strict negative correction at zero slopes, independence
for constant unequal pairs and the affine line of ties. All
are valid here. The ordinary test finishes by the graph path
counts or constant pairs on the 64 closed intervals
$[i/64,(i+1)/64]$, $0\le i<64$.

Near one use the five-pair test. A start 14 is impossible
by the first paragraph of §2, which uses only 14 and 15
as possible masks along the two-step comparison. Both
have all projections positive. Remove these starts from
the projected pair graph in each remaining component and
again take strongly connected components. Singletons are
null by the constant-pair argument. The only nonsingleton
has symbols
\[
 (0,0),(0,8),(0,12),(1,0),(8,8),(8,12),(8,14),(12,12),(12,14).
\]
In particular $Z$ is off at every middle and can occur at
a start only in $(1,0)$. Every actual change at either
phase has the direction of the label times the readout
sign, checked also on transitions between pairs.

We give the adaptation of the
[mixed-tie barrier](TIED-MASK-POTENTIAL.md#2-a-barrier-that-can-change-the-sign-of-its-starting-step).
Take $e=g_0/\|g_0\|$ and unit $v\perp e$ in $u_*^\perp$
positive on the ties, possible since the projections on
$e$ have the label signs and input products are positive.
For sign $s$ write
\[
 p=s e\cdot u,\quad z=v\cdot u,\quad
 \rho_s=\min_{y_i=s}\frac{v\cdot X_i}{s e\cdot X_i},
 \quad l_s=\rho_s s e-v,\quad
 \Phi_s=-z+\rho_s[p]_+ .
\]
The minimizing ties are $P$ for positive sign and $Z$
for negative sign, by the line order and the opposite
signs at the endpoints. We have $l_s\cdot X_i\le0$ and
$l_s\cdot s g_m>0$ by the exterior form. Indeed $l_s$
annihilates the minimizing tie and is strictly negative
on the other endpoint.

As in [the empty-stretch proof](TIED-MASK-POTENTIAL.md#1-alternation-and-stretches-with-every-tied-input-off),
the product bound on all masks permits exclusion of the
neutral equality by the sparse-word volume estimate.
On consecutive empty stretches the sum of the squared
amplitudes is bounded by a constant times the first
squared amplitude. The barrier therefore satisfies
$\Phi_s\le O(|a_i|^2)$ at both signs. To check the needed
comparisons when $\Phi_s>0$, split according to $p$.

* For $p\ge0$ and $z<0$, opposite-label ties are off and
  $sH\ge0$ by the $g_0$ term and the active contributions.
  For $0\le z<\rho_s p$ at a positive start the same
  conclusion follows by linear interpolation from the
  positive projections of $g_m$ on $e$ and $P$.
  At a negative middle this subcase is impossible, as it
  would make $Z$ active. Thus the two-step test against
  $l_s$ gives a strict gain of order $|a_i|$ using
  $s(g_{m_{i+1}}-g_{m_i})$ a nonnegative sum of inputs.
* For $p<0$ we have $z<0$ and only opposite-label ties
  can be active. With a nonempty mask the one-step test
  against $-v$ gives the same gain. At an empty mask test
  two steps against $-v$, gaining strictly at that order
  if the next mask is nonempty. Consecutive empty pairs
  lose only $O(|a_i|^2)$ in total from their first step.

As in the cited proof, a late barrier larger than the
empty-stretch allowance would remain positive and each
strict gain would more than cover the next stretch,
contradicting convergence. In particular $z\ge-O(|a_i|^2)$.
If $P$ is missing at a middle then
$sH\ge-O(|a_i|^2)$ by
[the forced-status estimate](TIED-MASK-POTENTIAL.md#3-the-forced-statuses)
using $l_{-s}\cdot(-s)g_m>0$.
The next magnitude ratio is at most $1-\kappa/2$. Since
$D_m(P)>0$ on every mask, the increments at $P$ between
middles are strictly negative whenever it is missing, by
the sign of the change terms. This would propagate forever.
Hence $P$ is always on at late middles. This removes
$(1,0)$, so $Z$ is permanently off at both phases.
The positive-tie theorem now finishes as in §4.

## 7. Exact replay and scope

Run `python -B verify_o8_suffix_middles.py` in this directory.
The script enumerates the isolated directions using primitive
cross products and the exact balance root, restricting to
nonnegative probe preactivation. The first three tests use
[positive ties](POSITIVE-MULTIPLE-TIES.md) with simultaneous
label and readout reversal if needed,
[co-directed pairs](WEAK-RETURNS-AND-CURVATURE.md#consequence-for-the-mixed-two-gate-theorem)
and [the signed projection test](TIED-MASK-POTENTIAL.md).

| $L$ | One label | Co-directed | Signed | §§1–5 | §6 | Total |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 91 | 39 | 3 | 12 | 0 | 145 |
| 8 | 154 | 63 | 4 | 19 | 1 | 241 |

Here are the twelve new cases at length seven. The last
column gives negative and total tie counts.

| Diversity | Ray | $k/d$ |
|---:|---|---:|
| $7/58$ | $(-3,2,-1)$ | $1/3$ |
| $7/36$ | $(22,-1,-3)$ | $1/3$ |
| $21/74$ | $(-5,3,-1)$ | $1/3$ |
| $3/7$ | $(-4,1,0)$ | $3/6$ |
| $21/41$ | $(-3,1,0)$ | $2/6$ |
| $7/12$ | $(-2,1,0)$ | $1/6$ |
| $42/61$ | $(39,-2,-5)$ | $1/2$ |
| $35/46$ | $(-10,3,1)$ | $1/3$ |
| $441/550$ | $(-7,3,1)$ | $1/3$ |
| $36/43$ | $(-8,2,1)$ | $1/3$ |
| $147/173$ | $(-7,2,1)$ | $1/4$ |
| $98/111$ | $(-5,2,1)$ | $1/3$ |

The script lists the directions at both lengths and checks
274 ordinary graph endpoints in §5 at length seven and
425 at length eight. The three-mask test is needed at
length eight for $4/61$ and $8/71$. These calculations
use exact integer or rational comparisons. They give no
numerical step threshold.
