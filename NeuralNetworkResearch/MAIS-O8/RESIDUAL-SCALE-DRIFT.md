# O8 — separating residual scales along the actual hidden path

Use the [arbitrary-mask cap problem](POLYNOMIAL-CAP-DRIFT.md)
at positive diversity, $L\ge4$ and any fixed finite width $m$.
At every state of a finite trajectory including its endpoints
suppose $\|a\|\le H$ and $z_{ji}=[u_j\cdot x_i]_+\le H$,
where $H\ge1$. Let $B=2L+1$, $v=(0,-1,1)$, so
$\|x_i\|\le B$ and $y_i v\cdot x_i\ge1$. Write
\[
 m_i=y_i\sum_j a_j z_{ji},\quad
 \beta_i=\omega_i/(1+e^{m_i}),\qquad
 R_j=\sum_{i:z_{ji}>0}\beta_i,\quad g_j=\sum_i y_i\beta_i z_{ji}.
\]
The simultaneous steps are $\Delta a_j=\eta g_j$ and
$\Delta u_j=\eta a_j\sum_{i:z_{ji}>0}y_i\beta_i x_i$.
Use the sums $Q=\sum_k\|g_k\|^2$ and
$D=\sum_{k,j}a_{j,k}^2 R_{j,k}$ over the pre-steps.

**Theorem.** For data and width constants $c,C>0$,
\[
     \eta H^6\le c\quad\Longrightarrow\quad
            \eta Q\le C H^2,\qquad \eta D\le C H^6.           \tag{1}
\]
No bound on negative gate depths is needed. Gates may
switch arbitrarily, and rows can die. For width two the
corresponding initial cap grows as $\eta^{-1/6}$, improving
the [tenth-power estimate](SHARPER-CAP-DRIFT.md). In the
same three selection ranges the Gaussian error in the
ordinary-probability bounds decreases to $O(\exp(-c'\eta^{-1/3}))$
at fixed Gaussian scale.

The key distinction is between a long path and a long
time. When both endpoint masses are controlled by the
mean mass, positive gain holds once the **sum** of the
masses is sufficiently large. The proof uses an auxiliary
parametrization of discrete steps. It takes no continuous
time limit in the selection question.

## 1. A long-path lemma with bounded endpoint masses

Fix the finite inputs and a sign $s\in\{-1,1\}$. Use
positive weights $b_i$ with $\sum_i b_i\le1$ and the
frozen function
\[
              F(w)=\sum_i s y_i b_i[x_i\cdot w]_+ .
\]
For vertices $w_0,\ldots,w_T$ write
$r_k=\sum_{i:x_i\cdot w_k>0} b_i$, $S=\sum_{k<T}r_k$
and $h=S/T$, with $T>0$. Assume
\[
 w_{k+1}-w_k=\sum_{i:x_i\cdot w_k>0} s y_i b_i(1+e_{ik}) x_i .
\]
For each fixed $K\ge1$ there are $\delta>0$ and $S_0$
depending only on the data and $K$ such that
\[
 \max |e_{ik}|\le\delta,\quad r_0,r_T\le K h,\quad S\ge S_0
      \quad\Longrightarrow\quad F(w_T)-F(w_0)\ge S^2/(4T).    \tag{2}
\]
In particular the gain coefficient is independent of $K$.

Suppose otherwise. Take a sequence with $S\to\infty$,
$\max|e_{ik}|\to0$ and the endpoint tests, violating (2).
Pass to subsequences throughout, holding $s$ fixed.
On $[0,1]$ give pre-step $k$ an interval of length $r_k/S$
and interpolate the displacements $(w_k-w_0)/S$ linearly.
A zero-length step has zero displacement and can be skipped.
The mesh tends to zero. The curves have uniformly bounded
speed and tend uniformly on a subsequence to a Lipschitz
curve $w$. On each positive-length cell take
\[
             \alpha_i^{(n)}=\mathbf1_{x_i\cdot w_k>0} b_i/r_k ,
\]
where $n$ indexes the sequence. These densities sum to one.
Take limits of their primitives uniformly and differentiate,
giving weak limits $\alpha_i$ against all integrable tests
by approximation with step functions. Thus almost everywhere
\[
 w'=\sum_i \alpha_i s y_i x_i,\quad
 \alpha_i\ge0,\quad\sum_i\alpha_i=1,\qquad
              s v\cdot w'\ge1,\quad\|w'\|^2\ge1/2.             \tag{3}
\]

Pass to limits of $x_i\cdot w_0/S$ in the extended real
line and write $l_i$ for this limit plus $x_i\cdot w$.
On compact subintervals of a strict sign region the
pre-step signs eventually agree with it, including at
infinite limits. Hence $\alpha_i$ vanishes on $l_i<0$.
On $l_i=0$ one has $x_i\cdot w'=0$ almost everywhere,
by the level-set property of absolutely continuous functions.

### Removing larger scales

Extract limits for every ratio of two members of the
finite list consisting of the $b_i$ and $h$. Group
quantities whose ratio has a finite positive limit, and
order the classes from larger to smaller. Consider a
class above $h$, with representative $b$, and let
$c_i=\lim b_i/b$ for the members of this class.
All its gates are inactive at the two endpoints eventually
since $b_i/h\to\infty$. We claim that each $l_i\le0$
everywhere in this class. Work downwards, assuming this
already for all higher classes.

Let $O$ be the union of the positive regions of this
class. On any compact subinterval where one of its
gates $i$ is positive, $r_k\ge b_i$ in all corresponding
cells for large $n$. Thus lower classes have zero limiting
density there. For the positive gates of the current
class we have $\alpha_i=c_i \nu$ for a common finite
nonnegative density $\nu$ on $O$. Indeed the ratios
$\alpha_i^{(n)}/(b_i/b)$ coincide with $b/r_k$ wherever
the gates are simultaneously positive. Apply this on a
countable cover of strict regions and intersections.
Inactive and tying gates, including every higher class,
have zero contribution to (3) dotted with $w'$.
For
\[
               \Phi=\sum_{i\text{ in class}}s y_i c_i[l_i]_+
\]
with identically negative infinite inputs giving zero,
we have $\|w'\|^2=\nu\Phi'$ almost everywhere on $O$.
Thus $\Phi'>0$ there, and $\Phi'=0$ almost everywhere
elsewhere. The endpoints of this Lipschitz function
are both zero. It follows that the open set $O$ is
empty, proving the claim at every higher scale.

### The mean scale

Now take the class of $h$ and $c_i=\lim b_i/h$ for its
input members. The smaller classes have zero limiting
density on the **whole** interval since
$\int\alpha_i^{(n)}\le T b_i/S=b_i/h$.
Define $\Phi$ as above for the current class, subtracting
each initial rectified evaluation. At a positive infinite
initial value the difference means $x_i\cdot w$, and at
a negative infinite value it is zero. Thus
\[
            \frac{F(w_T)-F(w_0)}{hS}\longrightarrow\Phi(1).
\]
Indeed the higher classes contribute exactly zero at
both endpoints, and the rectified differences divided
by $S$ are bounded, even for the smaller classes.

Where no mean-scale gate is positive, (3) dotted with
$w'$ would give zero almost everywhere. Thus the union
of their positive regions has full measure. On this
union again $\|w'\|^2=\nu\Phi'$ for a common density.
Now $\int\nu\le1$. On each compact subinterval with
a fixed positive mean-scale gate, $\nu$ is the local
weak limit of $h/r_k$. These pre-limit densities have
integral at most $Th/S=1$ over all nonempty cells.
Take finite unions of such subintervals, subdividing
at their endpoints, and exhaust the open union.
This argument need not exclude singular concentration
of ordinary time on a set of zero path length.
Consequently $\nu>0$ almost everywhere and
\[
          \Phi(1)\ge \tfrac12\int_0^1\nu^{-1}\ge\tfrac12
\]
by Cauchy–Schwarz. This contradicts the failure of (2).

## 2. Choosing the endpoints by a repeated mask

For $0<\gamma\le1$ call an input deep on row $j$ if
$z_{ji}>0$ and $z_{ji}\ge\gamma|a_j|$, irrespective of
its margin. Write
\[
 r^d_j=\sum_{i\text{ deep on }j}\beta_i,\qquad
                 D_d=\sum_{k,j} a_{j,k}^2(r^d_{j,k})^2 .
\]
For all sufficiently large integers $N$ and sufficiently
small fixed $c_1>0$ suppose
\[
                    \eta H^2 N\le c_1,\qquad
                    \eta N\le c_1\gamma .                    \tag{4}
\]
We prove the finite estimate for $G=\log 2$ minus training loss
\[
 \frac{G_{\rm end}-G_{\rm start}}{\eta}
       \ \ge\ c_2(Q+D_d)-C_2\big(N^{-1}D+NH^2\big).           \tag{5}
\]
All constants are independent of $H,N,\gamma$.

Fix a row. Divide the pre-steps into consecutive bins of
$N$ steps and a possible shorter remainder. In each full
bin choose a most frequent activation mask of this row
and cut at its median occurrence, choosing either median
in case of a tie. There are at most $2^{L^2}$ masks.
For sufficiently large $N$, each side of the cut in its
bin has at least $c_3 N$ occurrences of the chosen mask,
even excluding the cut. Keep the intervals between
consecutive cuts, the pre-steps including the left cut
and excluding the right. Each interval of length $T$
has $c_3 N\le T\le2N$. Up to $3N$ steps are left
uncovered, including the case of fewer than two cuts.

For a kept interval starting at $a$ take
$b_i=\beta_{i,a}$. The logit change per step is at most
$C\eta H^2$ by the cap, also through switches. The
logarithm of the logistic residual has derivative of
absolute value at most one in the margin. Consequently
all the individual ratios $\beta_{i,k}/b_i$ are within
$\exp(\pm C c_1)$ over the interval, including the final
vertex. Define $r_k,S,h$ as in §1 using the actual masks
and these $b_i$. Since both endpoint masks occur at least
$c_3 N$ times among the pre-steps, both endpoint masses
are at most $(2/c_3)h$. Thus $K$ in §1 is fixed before
choosing any thresholds in (4).

Let $M$ be the maximum of $|a_j|$ over the pre-steps.
On zero $M$ this row contributes nothing. If its pre-step
readouts differ by more than $\epsilon_0 M$ then
\[
       \sum_{\rm interval}a_j^2R_j\le T M^2
                \le \epsilon_0^{-2}\eta^2 T^2
                                    \sum_{\rm interval}g_j^2 .
\]
This pays for both the desired $D_d$ and the possible
negative hidden gain in units of $1/\eta$, by
$|W_{j,k}|\le B^2\eta a_{j,k}^2R_{j,k}$, where
\[
           W_{j,k}=a_{j,k}\sum_i y_i\beta_{i,k}
                                       (z_{ji,k+1}-z_{ji,k}).
\]
On other intervals use the common sign $s$ and scale
$w_k=u_{j,k}/(\eta M)$. The updates obey §1 with
$1+e_{ik}=(|a_{j,k}|/M)\beta_{i,k}/b_i$. Choose
$\epsilon_0,c_1$ sufficiently small for (2), taking
$\epsilon_0<1/2$. These choices need no bound away from
zero for any $b_i$.

## 3. Comparing the actual and frozen gains

On the last kind of interval let $b=a+T$ be the final
time. Denote $\sum_{k=a}^{b-1}g_{j,k}^2$ by $Q_I$.
For each fixed $\mu>0$, by shrinking $c_1$ if necessary,
\[
 \left|(\eta M^2)^{-1}\sum_{k=a}^{b-1} W_{j,k}
     -\frac{|a_{j,a}|}{M}\big(F(w_b)-F(w_a)\big)\right|
       \le\mu S^2/T+C_\mu\eta^2 N^2 Q_I/M^2 .                \tag{6}
\]

Indeed apply the [summation by parts](SHARPER-CAP-DRIFT.md#1-a-row-on-a-short-interval)
to $b_{ik}=|a_{j,k}|\beta_{i,k}/M$. Each difference
$b_{ik}-b_{i,k-1}$ has magnitude bounded by
$C b_i(\eta H^2+\eta |g_{j,k-1}|/M)$. Its multiplier
in the discrepancy, up to sign, is the difference
of the rectified evaluations at $w_b,w_k$. This has
size at most $C S$ and vanishes unless one of the two
gates is active. Their union over input indices has
frozen mass at most $r_b+r_k$. Now
$\sum_{a\le k<b}(r_b+r_k)\le (K+1)S$. This bounds the
first error by $C_K\eta H^2 S^2$, and the other by
$C(\eta/M)S\sqrt{TQ_I}$ since $r_k\le1$.
Use (4) and Young's inequality to obtain (6).

At every pre-step of this interval each deep gate stays
active throughout the whole interval. Its initial
value for this comparison at the deep step is at least
$\gamma M/2$, and the variation costs at most
$2 B^2\eta NM$. Shrink $c_1$ in (4) accordingly.
The total residual of these gates at any given step is
at most $C S/T$ since their frozen mass enters every
$r_k$. Thus the interval charge in $D_d$ is at most
$C M^2 S^2/T$. For $S\ge S_0$, (2) and (6) with
$\mu<1/16$ supply a positive multiple of this, after
the squared readout error. For $S<S_0$ the endpoint
test gives
\[
        |F(w_b)-F(w_a)|\le C(r_a+r_b)S\le C_K S^2/T .
\]
Here only gates active at either endpoint contribute.
So both the potential deficit and the desired gain
cost, up to the readout error, at most
$C M^2 S^2/T\le (C'/N)\sum_{\rm interval}a_j^2R_j$,
using $S\le S_0$, $T\ge c_3 N$ and comparability
of pre-step magnitudes and residuals.

Sum over disjoint intervals separately for each row.
The uncovered steps cost $C N H^2$ altogether.
This yields
\[
    \eta^{-1}\sum_{j,k} W_{j,k}\ge
           c D_d-C(N^{-1}D+\eta^2N^2Q+NH^2).
\]
By [the simultaneous increment formula](POLYNOMIAL-CAP-DRIFT.md#4-summing-the-simultaneous-steps)
we can add $Q-C\eta H^2(Q+D)$ on the right to obtain
a lower bound on the scaled actual gain. Absorb the
errors using (4), reducing $c_1$ once more. This proves (5).

## 4. The cap and selection estimates

Use [the displacement and truncated square proof](POLYNOMIAL-CAP-DRIFT.md#2-using-a-truncated-readout-square)
with $\gamma=c_0 H^{-2}$, $c_0$ sufficiently small
and $\eta\le\gamma$. Its deep charge restricted to
margins at most one is at most $C D_d$, since each
such residual is at least $\min_i\omega_i/(1+e)$.
Consequently
\[
                  D\le C_4 H^4(\eta^{-1}+Q+D_d).             \tag{7}
\]
Take $N=\lceil C_5 H^4\rceil$ with $C_5$ sufficiently
large to absorb $C_2 D/N$ from (5) using (7), apart
from $O(1/\eta)$. Then $\eta H^6$ sufficiently small
ensures (4). Since $|G_{\rm end}-G_{\rm start}|\le C H^2$
and $\eta N\le1$, we get $Q+D_d\le C H^2/\eta$.
Apply (7) once more for (1). The finite-endpoint
conclusion on any capped tail follows as in the cited proof.

In [the width-two stopping argument](POLYNOMIAL-CAP-DRIFT.md#5-width-two-and-growing-initial-caps)
take the initial cap $D_0=d_0\eta^{-1/6}$ for small
fixed $d_0$ and stopped cap $H=6K_0(D_0+1)$. Then (1)
applies throughout the stopped segment. The total
increase of each imbalance is at most
$B^2\eta^2D\le C\eta H^6$, which can be made at most
one by the choice of $d_0$ and step bound. Also
$\eta H^2=O(\eta^{2/3})$ on the convergent alternative.
The same projection, escape and endpoint tests apply.
For
\[
 (L,\varepsilon)\in
   \{4\}\times(0,28/55)\ \cup\
   \{5\}\times(0,110/239)\ \cup\
   \{6\}\times(0,16/37)
\]
the strict probe indicator thus stabilizes almost surely
under an absolutely continuous law on the initial cap.
The [Gaussian probability bracket](POLYNOMIAL-CAP-DRIFT.md#6-selection-under-the-original-gaussian-law)
around the positive stopping sum has upper error
\[
             (1+2L^2)\exp(-d_0^2\eta^{-1/3}/(2 B^2\sigma^2)).
\]
The constant in the step condition is existential.
The positive error at a fixed step leaves the full
ordinary limit open.

## 5. Finite checks

Run `python -B verify_o8_residual_scales.py` for exact
clock, endpoint and displacement calculations. The replay
checks 1,152 median windows and 10,537 positive-length
arc steps, with 1,829 mask changes. The separate
`verify_o8_sharper_cap.py` replay tests the product
perturbations and simultaneous updates. The asymptotic
argument for (2) was separately reviewed by an AI agent.
Neither replay estimates a uniform length threshold.
