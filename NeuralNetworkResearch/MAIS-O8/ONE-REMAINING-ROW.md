# O8 — one row outside any number of locked rows

At positive diversity and any fixed finite width, take
a sufficiently small fixed positive step depending only
on the data and width. Remove training-dead rows and
consider the event $E$ where at least one live row
locks and at most **one** remaining live row never locks. Use the [usual cone](BOUNDED-OFFSETS-AND-DIAGONAL.md#1-improved-sign-lock-step-size)
and exclude finite readout zeros and gate ties.

**Theorem.** Almost surely the strict probe verdict on
$E$ stabilizes. More precisely let $V$ be the unbounded
locked rows and $Z_{\rm dead}$ the sum of the frozen probe
logits of the dead rows. Then $V$ is nonempty, and

* if $V$ contains a negative row, the probe tends to
  minus infinity,
* if all of $V$ is positive, the strict verdict eventually
  equals $\mathbf1_{\{Z_{\rm dead}>0\}}$.

No bound is imposed on the number, frequency, magnitude
or coverage of training errors. In particular with three
survivors the last row can reverse indefinitely and both
other rows can have arbitrary relative growth and signs.
The result leaves open simultaneous forcing of several
unbounded reversing rows.

## 1. A size comparison that does not pool the residuals first

Let $U$ be all locked live rows. On a tail write
$t_j=\operatorname{sgn}(a_j)(0,-1,1)\cdot u_j$ for
$j\in U$, $R_j$ for its active residual sum (without
$\eta$), $Y_j=a_j^2+\|u_j\|^2$, and
\[
                S=\sum_{j\in V}t_j^2,\qquad
                S_U=\sum_{j\in U}t_j^2.
\]
The cone gives $Y_j\le C t_j^2$,
$\Delta(t_j^2)\ge\eta t_j^2 R_j$ and
$(t'_j)^2\le2t_j^2$. If the remaining row is absent
or has eventual fixed sign, every unbounded row locks
by eventual entry and [the bounded-survivor theorem](INTERACTING-BOUNDED-SURVIVORS.md)
and [tilted barrier](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md)
give the verdict, with [the frozen-offset simplification](LEFTMOST-POSITIVE-RESIDUAL.md)
for a positive group. Thus suppose there is one
infinitely reversing row of squared norm $X$.

Use [outside-logit forcing](OUTSIDE-LOGIT-FORCING.md)
with $l$ equal to the training outputs of $U$.
For its charge $Z$ at each step we have
\[
 \sum_i\beta_i|l_i|\le(B/2)\sum_{j\in U}Y_j R_j,\qquad
 \|\Delta l\|_\infty\le3B^2\eta\sum_{j\in U}Y_j R_j .
\]
Indeed take absolute values before summing the rows
for the first bound. For the second, each individual
output change satisfies the single-row Lipschitz
estimate of [the earlier proof](FORCED-REVERSAL-BUDGET.md#1-setup-and-the-estimate-to-be-proved).
Thus $\eta Z\le C\Delta S_U$, and (1) there gives
\[
                  \max_{i\le k} X_i\le C_{\rm init}+C\eta S_{U,k}.
                                                               \tag{1}
\]
The product $Y_j R_j$ is summed for each row separately.
Using a product of their two sums would not justify this
comparison if a much smaller row supplied the residuals.

The network is necessarily unbounded, since otherwise
a live locked row has $R_j$ bounded below and hence
$t_j$ divergent. Therefore $S_U$ is unbounded
and $V$ is nonempty. Bounded rows in $U$ change $S_U$
from $S$ by at most a trajectory constant. For the
squared norm $E_i^{\rm out}$ of **all** rows outside
$V$, we get for $M_k=\max_{i\le k} E_i^{\rm out}$
\[
                  M_k\le C_{\rm init}'+C\eta S_k,\qquad
                      S_k\nearrow\infty .                    \tag{2}
\]
The coefficient $C$ is independent of path and step.

## 2. Uniform coverage on histories of small relative size

We need the [historical coverage lemma](SMALLER-REVERSING-GROUPS.md#1-coverage-with-a-historical-bound)
with tolerance independent of the small step. More
precisely, fix any group $G$ of unbounded locked rows
with the same sign and let $T=\sum_{j\in G}t_j^2$.
There exist $\zeta>0,\eta_0>0$ independent of path
and step such that, on each path for $0<\eta\le\eta_0$
and at all sufficiently late vertices $k$,
\[
   \max_{l\le k} \|\Theta_{G^c,l}\|^2\le\zeta T_k
   \ \Longrightarrow\
   s f_{G,k}(x_i)\ge c_0 T_k\quad(y_i=s),\qquad
                       c_0=1/(16L m).                        \tag{3}
\]
Here $s$ is the common sign and $m$ the width. The
largest-$t$ row alone provides this bound. The start
of the tail may depend on the path and step.

Otherwise choose counterexample paths with steps
$\eta_j\to0$ and historical ratios $\epsilon_j\to0$,
each with arbitrarily late violating vertices. Choose
one vertex per path so the largest group coordinate
$R=\max_{i\in G}t_i$ tends to infinity and its value
at the cone reset is $o(R)$. Take the largest row at
that vertex, orienting its sign positive as in the
historical lemma. Choose $b_j\downarrow0$ sufficiently
slowly that $b_j R\to\infty$, the reset coordinate
is $o(b_j R)$ and $\epsilon_j=o(b_j^2)$. From its
first crossing of $b_j R$ the tested row has
$t\ge b_j R$ and the outside logits satisfy a bound
$\delta_j t^2$ with $\delta_j\to0$. Its starting
coordinate is $O(b_j R)$.

Use a threshold $\sigma_j\to0$ with
$\sigma_j\ge\eta_j$, $\delta_j=o(\sigma_j)$ and
$\sigma_j (b_j R)^2\to\infty$, for example the maximum
of $\eta_j,\sqrt{\delta_j},1/(b_j R)$.
On any stretch where the maximum rectified wrong gate
$W$ of this row is at least $\sigma_j t$, its active
residual sum is at least $\omega_*/2$. Indeed the
wrong output has size at least $\sigma_j t^2/2$
in the group orientation and all other group outputs
are nonnegative. On a prefix ending at scale $r$,
the matching gates above $\sigma_j r$ have combined
residual at most $\exp(-\sigma_j t r/4)$ at each
pre-step, eventually uniformly. Thus
[the displacement bound (5)](QUIET-STRETCH-EXCLUSION.md#2-a-uniform-bound-on-the-wrong-gates)
absorbs the large matching term with cutoff $\sigma_j$.
On an initial stretch starting at $t_0=O(b_j R)$ it gives
\[
          (r-t_0)/L\le D\le2C_1(B^2 t_0+2\sigma_j r).
\]
Hence the initial stretch ends at scale $O(b_j R)$,
including the possible last update. All subsequent
stretches enter with $W=O(\sigma_j t)$ by the jump
bound, and the same inequality from entry gives
$W=O(\sigma_j t)$ throughout.

Now the gate jump bounds are $o(t)$ and the starting
terms of both intercept estimates in
[the finite-suffix calculation](SUBLINEAR-OFFSET-COVER.md#3-two-intercept-bounds-with-the-entry-terms-retained)
are $O(b_j R)$. Use its fixed $\xi$ and replace the
two scales $T^{3/4},T^{7/8}$ there by $b_j R$ times
a fixed constant and $\sqrt{b_j}\,R$ respectively.
The entry terms divided by the second scale tend to zero.
The calculation requires only the wrong-height and
step bounds just obtained. It gives every matching
gate at least $R/(8L)$ at the terminal vertex. Since
$R^2\ge T_k/m$ and $|a|\ge R/2$, this proves (3)
by contradiction.

## 3. The case of a common sign

With $G=V$ take the step small enough that (2) implies
$M_k\le\zeta S_k$ eventually. We may choose $\zeta$
still smaller in advance, independently of $\eta$.
On this tail (3) gives exactly the estimates needed in
[the reversal excursion argument](SMALLER-REVERSING-GROUPS.md#2-consequences-inside-a-dominated-interval):
in the common positive orientation, the matching
residual sum $P$ satisfies $P\le e^{-c_0 S/2}$, each
opposite residual is at least
$(\omega_*/2)e^{-B\zeta S}$, and
$\Delta S\ge(\eta/m)SP$. Choose $4B\zeta<c_0/2$.
The proof of (6) there applies on this entire tail,
so the reversing row is bounded. In particular every
unbounded row has fixed eventual sign. The cited
bounded-survivor and frozen-offset theorems give the
claimed almost-sure verdict. This does not require
all bounded rows to have strictly nonzero limiting
readouts.

## 4. Both signs

Uniformly for sufficiently small fixed steps there
exists $b>0$ such that on every path in this case
both $S_\pm=\sum_{j\in V:\,\operatorname{sgn}(a_j)=\pm1}t_j^2$
are eventually at least $b S$. To see this, if false,
take steps tending to zero with arbitrarily late
violations for fractions tending to zero. Take a
subsequence with fixed minority sign. Let $G$ be the
majority group and $R=T_k$ its squared scale at a
violating horizon. Choose the horizons sufficiently
late along their respective paths that $R\to\infty$,
the initial constant in (2) is $o(R)$ and the minority
has its permanent matching anchor active from before
the majority first reaches $\nu R$. Here $\nu>0$ is
a fixed small number. This last condition is possible
by the [anchor argument](SMALLER-REVERSING-GROUPS.md#4-opposite-locked-groups-cannot-be-separated-in-scale)
on each path. Choose each horizon also so that this first
crossing occurs after the path-specific onset of (3)
and any pre-reset squared norm maximum is $o(R)$.
At the first crossing time $l$ we have
$\nu R\le T_l\le2\nu R$. The historical squared norm
outside $G$ is $o(R)$ up to $k$, by (2), minority
monotonicity and the cone bound.

Throughout $[l,k]$, (3) gives actual matching margins
at least $c_0\nu R/2$. The minority anchor's margin
is at most $o(R)$ since $G$ can only reduce it. After
waiting on each path until its minority anchor row
has $t\ge1$ before $l$, the monotone growth of its squared
coordinate gives
\[
                        \eta(k-l)\le C R\,e^{o(R)} .
\]
This bound keeps the step factor when the step varies
between the chosen paths. For $N_i=\|\Theta_{G,i}\|^2$
the cone radial absorption on $[l,k]$, discarding
negative-label costs in the majority orientation, yields
\[
 R/2\le N_k
      \le 2N_l+C\eta(k-l)R e^{-c_0\nu R/2}
      \le4 C_B\nu R+o(R),\qquad N_l\le C_B T_l .
\]
Choose $\nu<1/(16C_B)$, a contradiction. This proves
the uniform $b$.

Finally let $T_-=\sum_{j\in V_-}|a_j|t_j\ge b S/2$,
using the original signs. By (2), all logits outside
$V$ are eventually at most $C'\eta S$ in absolute
value on the training set and probe. The
[tilted barrier proof](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md#4-global-probe-barrier-without-residual-convergence-or-fixed-masks)
needs only an offset at most $T_-/(64h)$ in its strip
estimate, and at most $c_*T_-/2$ when passing from
the group to the full probe. Both thresholds are fixed
positive fractions independent of step, where
$c_*=\omega_{h,1}/(4096B^3)$. Take the step small
enough for both. The proof gives $f_k(X_*)\le-c_*T_-/2$
eventually, proving divergence to minus infinity.

For completeness the case of no reversing row in §1
also has $V$ nonempty: a live locked row prevents a
bounded trajectory because of its active residual lower
bound on any bounded set. All uses of smallness above
are compatible because (1), the tolerance in (3), the
minority fraction and the final strip thresholds can
be chosen uniformly before the last decrease of the
step bound.
