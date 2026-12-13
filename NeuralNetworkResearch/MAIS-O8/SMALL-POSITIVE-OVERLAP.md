# O8 — small positive overlap is necessary at large full-rank states

Use the simultaneous width-two iteration with positive
diversity, \(L\ge4\), and an absolutely continuous initial
law. Fix \(\eta>0\) and a finite training-logit bound
\(C\ge1\). Both rows are to stay live. Use the
[activation notation](DIVERGENT-SCALE-LOGITS.md) and put
\[
 \begin{gathered}
 Z_{ij}=[u_j\cdot x_i]_+,\quad P_j=\max_i Z_{ij},\quad
 P=\max(P_1,P_2),\quad s=s_2(Z),\quad A=\|a\|,\quad f=Za,\\
 m_i=y_i f_i,\qquad \beta_i=\omega_i/(1+\exp m_i),\qquad
 H_i=\beta_i(1-\beta_i/\omega_i),\qquad
 M_{12}=\sum_i H_i Z_{i1}Z_{i2},\\
 L_s=\max\big(\{Z_{ij}: Z_{i1}Z_{i2}>0,\ j=1,2\}\cup\{0\}\big).
 \end{gathered}
\]
Thus \(L_s\) is the largest height at a shared input.
The subscript here denotes sharing. The singular value
\(s\) refers to the actual matrix, without normalization.
The positive weights sum to one, and \(B=2L+1\) bounds
the input norms. Use the Euclidean and Frobenius norms
unless specified. The hidden update and the Lipschitz
rectifier give \(\|Z'-Z\|\le H A\) with \(H=\eta L B^2\).

**Theorem.** For some \(\delta>0\) and \(D<\infty\)
depending only on the data, step and \(C\), almost surely
on
\[
             P_t\to\infty,\qquad A_t=o(P_t),\qquad
                        \|f_t\|\le C\ \text{eventually},
                                                               \tag{1}
\]
arbitrarily late vertices satisfy
\[
        s\ge\delta P,\qquad
          0<M_{12}\le D\,\frac{L_s+P^{-3}}{P^3}.              \tag{2}
\]
For \(0<\eta<1/B^2\) the readout condition in (1) is
automatic by [the scaled zero-output obstruction](LOSS-OSCILLATION-ON-ESCAPE.md#1-a-scaled-zero-output-obstruction).
A countable union over integer logit bounds allows any
path-dependent finite bound, with corresponding constants.

At the vertices (2), all shared products are \(O(P^{-2})\)
since \(L_s\le P\) and the \(H_i\) have a positive lower
bound. Moreover some shared input has one strictly
positive height \(O(P^{-3})\). If \(L_s<P^{-3}\)
this holds immediately. Otherwise use an input attaining
\(L_s\) and divide its product bound from (2) by \(L_s\).
Exactly disjoint masks do not qualify. In particular,
eventually fixed disjoint masks cannot support (1)
outside a null set.

The proof joins two estimates for differences of actual
trajectories. Near rank one a leading readout direction
is available. In a region of two large singular values
we keep both readout differences of one sign, allowing
arbitrarily unequal magnitudes and even exact disjointness.
The intervening mask sequences are unrestricted.

## 1. Column sizes during a passage of large absolute rank

All deterministic arguments now start on a tail of liveness
and bounded logits. There are fixed \(K\ge1\) and \(C_1\)
such that on any interval of vertices where \(s_t\ge K\),
\[
  \sum_{t=p}^{q-1}A_t^2\le C_1,\qquad
   \big|\|u_{j,q}\|^2-\|u_{j,p}\|^2\big|\le C_1
                     \quad (p\le q\ \text{in the interval}). \tag{3}
\]
Indeed choose \(K\) large enough for the
[pointwise estimate and block gain](BOUNDED-PRODUCT-ABOVE-RANK-THRESHOLD.md#2-uniform-gain-on-complete-blocks),
including the factor two required at the start of a block.
Sum that gain on consecutive full blocks. The improvement
is uniformly bounded, and the last fewer than \(N\) steps
have \(A_t\le C/K\) by \(s_t A_t\le C\). This proves the
first assertion. The change in a single hidden norm squared
is \(2a_j\Delta a_j+\|\Delta u_j\|^2\), where here the
increments are one training step. The same pointwise
estimate gives \(\|\Delta a\|\le C_2 A/s\), and
\(\|\Delta u_j\|\le\eta B A\). This proves the second.

We will use in **both time directions** the consequence
\[
          P_j(q)\le C_3\big(P_j(p)+1\big)
                   \quad\text{for any ordered pair of vertices}.       \tag{4}
\]
For detail, traverse the steps between them starting at
\(p\) in the chosen direction, and write \(u\) for row \(j\).
The step is in the span of inputs active at its **forward**
pre-step. Let \(\Pi\) project onto the span of all inputs
used on previously traversed steps. At the current vertex
\(u-u_p\) belongs to that span, so by (3)
\[
       \|\Pi u\|\le\|\Pi u_p\|+\sqrt{C_1},\qquad
       \|u-u_p\|\le2\|\Pi u_p\|+\sqrt{C_1}.
\]
For an input \(x\) used on the next traversed step,
\(x\cdot u\ge-\eta B^2 C/K\). This allows for a gate
active only at the other endpoint of a reversed step.
Thus
\[
 -\eta B^2 C/K-B(2\|\Pi u_p\|+\sqrt{C_1})
           \le x\cdot u_p\le P_j(p).
\]
When adding \(x\) increases the span, the new orthogonal
coordinate of \(u_p\) is
\((x\cdot u_p-x\cdot\Pi u_p)/\|(1-\Pi)x\|\).
Every nonzero denominator is bounded below by a grid
constant. Simultaneous additions may be processed one
at a time, since the preceding displacement stays in
the enlarged span. At most three increases, starting
at zero, give \(\|\Pi u_p\|\le C_4(1+P_j(p))\), proving
(4) by the displacement bound. This is the
[active-span argument](TWO-REVERSERS-LARGE-READOUTS.md#11-displacement-and-growth-of-active-gates)
with its reverse-step allowance. It uses no bound on
initial negative depths.

In particular, every maximal interval \(s_t\ge K\)
is finite if \(P_t\to\infty\). Fix \(0<\alpha<1\)
to be chosen below. Mark such an interval if some vertex
\(p\) in it has \(s_p\ge\alpha P_p\). Then throughout
each sufficiently late marked interval
\[
                         \min_j P_j(t)\ge c_\alpha P_t       \tag{5}
\]
for a uniform \(c_\alpha>0\). Indeed \(P_j(p)\ge
\alpha P_p/L\) by the column norm bound. Apply (4)
from \(t\) to \(p\) for this lower bound and from
\(p\) to \(t\) for the upper bound on \(P_t\). The
additive constants are harmless on a sufficiently late
tail. The choice of \(K,C_3\) preceded \(\alpha\).

## 2. The two-state comparisons

We describe a pair of states with the same activation
bits on the training set. The first is the reference
state and the second has a tilde. Both have logit norm
at most \(C\). Order the coordinates as readouts
and then hidden vectors. Let
\[
 \Delta=\widetilde\theta-\theta=(p,q),\qquad
 p=\widetilde a-a,\qquad q=(q_1,q_2),\qquad
 q_j=\widetilde u_j-u_j .
\]
A prime on a difference denotes its value **after**
one simultaneous update of the two states. Signs of
all differences can be reversed together in inequalities
homogeneous in the difference, without changing the
reference trajectory.

Use the [exact secant identity](SECANT-EXPANSION.md#the-full-update-difference)
\[
       \Delta'=(I-\eta G+\eta J)\Delta,\qquad
       G=\sum_i\kappa_i w_iw_i^\top,\qquad \|J\|\le B.        \tag{6}
\]
Here \(w_i\) is the gradient of the signed bilinear margin
at the midpoint in the common mask, and
\(\kappa_i\) is the positive divided difference of the
negative sigmoid residual between the two endpoint margins,
using the derivative at equality. Thus
\(c_C\omega_i\le\kappa_i\le\omega_i\) for some \(c_C>0\).
With bars for arithmetic means and \(b_{ij}\) the common
activity bit,
\[
 w_i=y_i(\bar Z_{i1},\bar Z_{i2},
                \bar a_1 b_{i1} x_i,\bar a_2 b_{i2} x_i).
\]
The matrix \(J=\sum_i\bar\beta_i\nabla^2 m_i\) has only
the readout-hidden blocks within individual rows.

We impose \(P,\widetilde P\ge P_0\),
\(A\le\varepsilon P,\ \widetilde A\le\varepsilon\widetilde P\)
for a sufficiently small tolerance \(\varepsilon\) and
large lower threshold \(P_0\). Whenever
\(\|\Delta\|\le 2\|p\|\), the inequalities
\[
 \|\Delta\|\le 2\varepsilon(P+\widetilde P),\qquad
                   |\widetilde P-P|\le B\|\Delta\|
\]
give \(\|\Delta\|\le8\varepsilon P\) and
\(\widetilde P\asymp P\) for small \(\varepsilon\).
In particular \(\|\widetilde Z-Z\|\le C_5\varepsilon P\).
All constants denoted by \(C_i\) below may depend on
the data, step, logit bound and previously fixed tolerances.

### 2.1. Near rank one

Write \(r\) for a nonnegative unit leading right singular
vector of \(Z\), and \(e=(r,0)\). Whenever \(s/P<1\)
its line is unique, since \(s_1(Z)\ge P\). Use the cone
\[
                         |r^\top p|\ge\|\Delta\|/2.          \tag{7}
\]
We recall the following quantitative form of
[moving readout expansion](MOVING-READOUT-DIRECTION.md).
Given fixed \(0<\nu\le1/2\) and \(0<\rho<1/8\), for
sufficiently small \(\zeta,\varepsilon\) and sufficiently
large \(P_0\), if
\[
 s/P\le\zeta,\qquad \|\Delta\|\le2\|p\|,\qquad
                        |r^\top p|\ge\nu\|\Delta\|,
\]
then the difference expands by an arbitrarily prescribed
fixed factor, and its new unit direction is within
\(\rho\) of \(e\) up to sign. The next leading line
of the reference state is also within \(\rho\) of \(e\).
Statements about directions are for nonzero differences.

Indeed \(Z=(Zr)r^\top+E\) with \(\|E\|_{\rm op}=s\).
Hence (6) has \(G=\lambda ee^\top+E'\), where
\[
 \lambda=\sum_i\kappa_i(Zr)_i^2\ge c_*P^2,\qquad
 \|E'\|_{\rm op}\le C_6(\zeta+\varepsilon)P^2 .
\]
The positive \(c_*\) uses the minimum weight, and
\(C_6\) can be fixed before the tolerances. The
remainder after subtracting \(-\eta\lambda e(e^\top\Delta)\)
from \(\Delta'\) is bounded by
\((1+\eta B+\eta C_6(\zeta+\varepsilon)P^2)\|\Delta\|\).
This proves the two claims about the difference after
the indicated choices. For the line transport,
\(\|Z'-Z\|\le H A\le H\varepsilon P\) by the hidden
update. Its leading singular value is at least \(P/2\).
Project \(r'=(Z')^\top l'/s_1(Z')\), with \(l'\) a unit
leading left singular vector, onto \(r^\perp\) to bound
that component by \(2(\zeta+H\varepsilon)\). This proves
the transport assertion, including after a mask change.
In particular (7) is restored at the next vertex.

### 2.2. Where both singular values are large

Fix \(\delta>0\). At any reference vertex with
\(s\ge\delta P,\ \|\Delta\|\le2\|p\|\), taking
\(\varepsilon\) small depending on \(\delta\) gives
\(\widetilde s\ge\delta P/2\) and
\(s_2(\bar Z)\ge\delta P/2\) by the matrix distance
bound. Thus **both** readout vectors have norm at most
\(2C/(\delta P)\), even if the second trajectory has
different passage times. It follows that
\[
 \begin{gathered}
    \|p\|\le C_7/P,\qquad P'/P=1+O(P^{-2}),\\
    \|\Delta'\|\ge c_8 P^2\|\Delta\|,\qquad
    \|q'\|\le C_8\|p\|,\qquad
    \|q'\|\le C_9 (P')^{-2}\|p'\| .                          \tag{8}
 \end{gathered}
\]
Indeed the pure readout block of \(G\) is at least
\(c_*\delta^2 P^2 I/4\) in quadratic form. The mixed
blocks have norm \(O(1)\) and the hidden block has norm
\(O(P^{-2})\) by the displayed formula for \(w_i\).
The reverse triangle inequality in the readout part of
(6) gives \(\|p'\|\ge c P^2\|p\|\) for some \(c>0\)
and large \(P_0\), proving (8). These constants can
be fixed uniformly for all sufficiently small
\(\varepsilon\) once \(\delta\) is fixed.

### 2.3. Keeping one sign in the two readout differences

In the range of §2.2 use the additional cone conditions
\[
 \begin{gathered}
        p_1,p_2\ge0\quad\text{up to a common sign},\qquad
        \|q\|\le C_9 P^{-2}\|p\|,\\
        \|q_i\|\le\epsilon_1 P^2 |p_i|\quad(i=1,2),           \tag{9}
 \end{gathered}
\]
with \(\epsilon_1>0\) small to be fixed. For large
\(P_0\) these imply \(\|\Delta\|\le2\|p\|\).
Let \(\chi\) indicate nonempty overlap at the reference
state, let \(\bar L_s\) here denote the maximum of the
**midpoint** heights on its shared inputs (zero if
none), and define
\[
                       T=(L_s+P^{-3})/P^3 .
\]
With (9), the change of any height between the states
is at most \(B\|q\|\le C_{10}P^{-3}\) by (8)'s
input size bound \(\|p\|\le C_7/P\).
Thus \(\bar L_s\le C_{11}(L_s+P^{-3})\).
The common mask assumption is important here.

Orient the input difference so \(p_i\ge0\).
For the two row indices \(i,b\) with \(i\ne b\),
(6) implies
\[
 \begin{aligned}
  -p_i'&\ge c_{12} P^2 p_i+c_{12} M_{12}p_b
                -C_{12}\big(p_i+\|q_i\|+\chi T(p_i+p_b)\big),\\
  \|q_i'\|&\le C_{12}\big(p_i+\|q_i\|+
                                      \chi P^2 T(p_i+p_b)\big).
 \end{aligned}                                                \tag{10}
\]
For the first inequality the diagonal readout term
uses the full-rank lower bound. The cross entry of
the pure readout block is
\(\sum_k\kappa_k\bar Z_{ki}\bar Z_{kb}\ge c_C M_{12}/4\)
since the heights at the midpoint are at least half
their nonnegative reference values and \(H_k\le\omega_k\).
The within-row mixed blocks, including \(J\), are bounded.
The block from \(q_b\) to \(p_i'\) is supported only on
shared inputs and has norm \(O(\bar L_s/P)\)
there. Multiplication by the joint bound in (9)
costs \(O(\chi T)(p_i+p_b)\). This proves the first line.
For the second line the cross block from \(p_b\) to
\(q_i'\) is again \(O(\chi\bar L_s/P)\), and
that from \(q_b\) to \(q_i'\) is \(O(\chi P^{-2})\).
After (9) their combined cost is
\(O(\chi P^2 T)(p_i+p_b)\), since \(P^2T\ge P^{-4}\).
There are no cross blocks at all if \(\chi=0\).

Fix \(\epsilon_1\) small enough that
\(C_{12}\epsilon_1\le c_{12}/4\), then take \(D\)
sufficiently large. Suppose either
\[
                  \chi=0\quad\text{or}\quad M_{12}>D T .      \tag{11}
\]
For large \(P_0\) the first line of (10) gives
\[
                -p_i'\ge c_{13} P^2 p_i+c_{13} M_{12}p_b
                  \qquad(c_{13}=c_{12}/2).
\]
The second line gives \(\|q_i'\|\le\epsilon_1(P')^2|p_i'|\).
In detail, \(P'\ge P/2\), so the desired right side
is at least \(\epsilon_1 c_{13}(P^4 p_i+P^2 M_{12}p_b)/4\).
The diagonal errors fit for large \(P_0\) since \(T\le2/P^2\).
For the cross error choose \(D\) so that
\(C_{12}/D\le\min(c_{12}/2,\epsilon_1 c_{13}/4)\).
If \(\chi=0\) and \(p_i=0\), (9) gives \(q_i=0\)
and the same row of the new difference vanishes.
This covers the boundary of the cone. Together with
the global hidden estimate in (8), this proves that
(9) is preserved up to the common sign at the next
vertex, irrespective of its new mask.

## 3. Joining the comparisons

We spell out the choices and switching times. Fix a
desired expansion factor \(\lambda>2^{2L^2}(1+\eta B)\).
First choose \(0<\alpha<1\) small enough in §2.1 for
\(\nu=1/2,\ \rho=1/16\) and this expansion factor.
Make the marking in §1 using this \(\alpha\).
From (5) take \(0<d<1/8\) sufficiently small that
whenever a marked vertex has \(s/P\le 2\delta\)
with \(\delta\) small enough, both components of
its leading \(r\) are at least \(4d\). Indeed each
column has norm at least \(c_\alpha P\), and
\[
       \|Z_{\cdot i}\|\le s_1(Z)|r_i|+s,\qquad
                           s_1(Z)\le\sqrt2 L P .
\]
Now choose \(0<\delta<\alpha/4\) small enough also
for §2.1 with \(\nu=d,\ \rho=d/2,\ \zeta=2\delta\).
After \(\delta\) choose \(\varepsilon\) small enough
for all these uses and §2.2. Fix \(C_9\) in (8),
then \(\epsilon_1,D\) as in §2.3. Take \(P_0\) large
enough for all bounds, including expansion by at least
\(\lambda\) in (8).

On the reference trajectory call a vertex inside if
it belongs to a marked interval and \(s\ge\delta P\).
Call a maximal run of inside vertices a core. Outside
cores \(s/P<\alpha\) on the late tail, since
\(K/P<\alpha\). A vertex with \(s/P\ge\alpha\)
itself belongs to a marked interval. At every boundary
vertex of a core, meaning its first or last inside
vertex, \(s/P\le2\delta\) sufficiently late. Indeed
the neighboring outside vertex must belong to the same
marked interval, since an inside vertex has
\(s\ge\delta P\) and one step changes \(Z\) by
\(o(P)\) from \(A=o(P)\). That neighbor has
\(s/P<\delta\), and the ratios change by \(o(1)\).
There is no infinite core by (4) and \(P\to\infty\).

Start the comparison at an outside vertex with (7).
At a pre-step outside, §2.1 preserves (7), including
for entry into the next core. At a first core pre-step
apply §2.1 with the stricter tolerance \(d/2\). The new
difference points within \(d/2\) of the old \(e\), up
to sign. Both readout components are therefore at least
\(3d\|\Delta'\|\) in absolute value and have one sign.
The global bound on \(q'\) in (8) applies simultaneously,
and the individual bounds in (9) follow from component
size for large \(P_0\). This supplies (9) at the next
vertex. For a one-vertex core, §2.1 already restores
(7) there.

For any interior core pre-step, provided (2) fails
at this vertex, (11) holds and (9) propagates. At the
last pre-step of a longer core, (9) and the lower
components \(4d\) give
\[
           |r^\top p|\ge 4d(|p_1|+|p_2|)
                        \ge d\|\Delta\| .
\]
Apply §2.1 at this pre-step to restore (7). Every
comparison just used has expansion at least \(\lambda\).
The cores depend only on the reference path and can
be chosen with knowledge of the future. No common
assignment of cores to different trajectories is
needed. In fact (11) was only required on the interior
of the cores.

## 4. Nullity and scope

Suppose (1) holds and only finitely many vertices
satisfy (2). There are arbitrarily late vertices
with \(s<K\) by (4). Reset at such a vertex after
the last exception and all required tail bounds.
One can require throughout the comparison
\(P\ge P_0,\ A\le\varepsilon P\), the logit bound,
and \(P\) sufficiently large for (5). Also require
the neighboring ratio estimates from §3 throughout.
These hold eventually on each path. Starting with
\(s<K\) ensures any marked interval used in the
future starts after the reset. Only countably many
reset times are needed.

Partition the reset states by a finite list of unit
readout directions, assigning the first direction
with absolute scalar product at least \(1/2\) against
the leading line. A finite list exists by compactness,
and the partition is Borel by the simple leading
singular value at reset. In each part, intersect
with a ball of integer radius \(R\). On any line
parallel to its assigned readout direction, two
such initial states start in (7). If their first
\(n\) masks agree, the preceding argument bounds
their initial distance by
\[
                      2R((1+\eta B)/\lambda)^n
\]
since the full parameter norm grows by at most
\(1+\eta B\) per step. The comparison works for
every finite prefix, including a prefix terminating
in the middle of a core. There are at most
\(2^{2L^2 n}\) words of masks, so the sum of these
fiber length bounds tends to zero. All path
restrictions are Borel by countable unions and
intersections of finite-time conditions. Fubini,
then finite-time absolute continuity and a countable
union over balls and resets, prove the theorem.

The argument leaves open infinitely many visits to
the small positive overlaps in (2). It does not
control an unbounded trajectory that repeatedly
returns to bounded \(P\), or the strict probe
verdict on general trajectories.

## 5. Finite checks

Run `python -B verify_o8_small_overlap.py`.
The [replay](verify_o8_small_overlap.py) uses the standard
library. It checks 2,700 rational inequalities for the
passage from (10) to (9), 5,717 allowed transition words
and 900 prescribed pairs of actual one-step updates at
80-digit precision. The latter include disjoint masks,
two scales of small overlap, ordinary overlap and nearly
proportional columns. The secant identities agree in all
cases. For an illustrative component tolerance of
\(10^{-4}\), 52 of the smallest positive-overlap pairs
fail that component bound after one step. This tolerance
is a numerical example. The estimates choose the overlap
threshold after the component tolerance and make no
preservation claim on the exceptional set (2).
The replay does not establish a threshold for the actual
dynamics or test infinite-time nullity numerically.
