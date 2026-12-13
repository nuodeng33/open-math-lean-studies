# O8 — motion on a narrow readout band

Use the simultaneous updates, inputs, $B$, separator $v$
and ordinary/external split of [the two-row estimate](TWO-REVERSER-ESCAPE.md).
Write $w_i=\eta\beta_i$, $z_{ji}=[u_j\cdot x_i]_+$,
$F_i=y_i\sum_j a_j z_{ji}$, $A=\|a\|$. We allow arbitrary
nonnegative weights with the same update formulas. In this
note a margin refers just to the rows considered.

There is no uniform bound on the hidden coordinates, even
relative to $A$. The comparison below keeps track only of
their **displacements**. All statements concern finite
intervals of updates with both end vertices included and
nonzero individual readouts at vertices.

## 1. A limiting comparison

Consider a sequence of intervals satisfying the following
conditions as the sequence index tends to infinity.

* $A=1+o(1)$ uniformly and $\max_k\sum_i w_{ik}=o(1)$.
* The total variation contributed by external updates,
  summed in norm separately for readout and hidden vectors,
  is $o(1)$. Their total mass is also $o(1)$.
* Ordinary inputs have $F_i>0$ at use. Each input ever
  used as ordinary on the interval has $F_i\ge-o(1)$
  at **every** vertex of that interval, uniformly.

These assumptions can be obtained by rescaling all
parameters by the same positive scalar and dividing the
margin tolerance by its square. In particular
\[
 \sum_{k,i\ {\rm ordinary}} w_{ik} F_{ik}
                   + \tfrac12\sum_k\|\Delta a_k\|^2=o(1) .  \tag{1}
\]
Indeed expand $A'^2-A^2$ and telescope, using the
external readout variation and nonnegativity. This also
gives a uniform $o(1)$ bound for all individual jumps of $a$.

Suppose a fixed set $S$ of strong coordinates has each
$|a_j|\ge c>0$ throughout. Assume either these are all
the coordinates or there is just one additional coordinate
$b$ with $\sup|b|=o(1)$. Call ordinary inputs active in
at least one strong row shared. Write $p_k$ for their
total weight. Then
\[
             \sum_k p_k=o(1),\qquad
             \operatorname{diam}\{a_k\}=o(1).               \tag{2}
\]

### Controlling the single small coordinate

We may restrict to $\sum p_k\le 2$ for now. If there is
a small coordinate, every nonshared ordinary use is
exclusive to it with $b y_i>0$. Hence its exclusive
hidden updates are positive combinations of the $x_i$,
even across sign changes. Set $d_{ik}=|b_k|w_{ik}$ for
these uses and zero otherwise, $V=\sum d_{ik}$. All
other hidden movements of this row together have length
$o(1)$, by the shared clock bound and the external
assumptions. At each exclusive use, the gate height is
at least the sum of preceding $d$ for the same input
minus $o(1)$, since $x_i\cdot x_l\ge1$. Thus
\[
 V^2/L^2 \le \sum_i(\sum_k d_{ik})^2
 \le 2\sum_{ik}d_{ik}z_{bi,k}+o(1)V+\sum_{ik}d_{ik}^2
 \le o(1)+o(1)V .
\]
Here (1) bounds the first sum and $\max d_{ik}=o(1)$.
Consequently the whole hidden path of the small coordinate
has length $o(1)$.

### Anchors for arbitrary subintervals

Put $s_k=\sum_{l<k}p_l$ measured from the first vertex.
For vertices
$l\le n$ we seek the comparison
\[
 \begin{split}
  0\le{}& a_{S,l}\cdot(a_{S,n}-a_{S,l})\\
       &+\sum_{l\le k<n}\sum_{i\ {\rm shared}}w_{ik}y_i
              \sum_{j\in S} a_{j,l}(z_{ji,l}-z_{ji,k})
            +o(1).                                          \tag{3}
 \end{split}
\]
First we establish it on crossing-free intervals. Then
we prove that such intervals have uniformly small clock
length, allowing interpolation at a nearby crossing.

If there is no small coordinate or it does not change
sign on the subinterval, take $q=a_l$. At each shared
use, $y_i\sum_j q_j z_{ji,l}\ge-o(1)$. Sum with the
weights and insert the heights at use. This gives the
right hand side of (3) as an upper bound up to $o(1)$. Indeed the readout
part on strong rows telescopes up to external variation,
and the small-coordinate shared readout part is bounded
above by $q_b(b_n-b_l)+o(1)=o(1)$, since exclusive
readout terms paired with $q_b$ are nonnegative.
The small-coordinate height changes cost $o(1)$ by its
path length.

If the sign changes, choose adjacent vertices $d,d+1$
of a crossing in the subinterval. Take a convex combination
$q$ of their readouts giving $q_b=0$. At the gates of
vertex $d$, we still have $y_i\sum_j q_j z_{ji,d}\ge-o(1)$
on every relevant input, since the hidden jump is $o(1)$.
This interpolation does not multiply a small readout
jump by a potentially large height. Use the anchor
at $d$ for the whole sum from $l$ to $n$. More precisely,
\[
 0\le q_S\cdot(a_{S,n}-a_{S,l})
     +\sum_{l\le k<n}\sum_{i\ {\rm shared}}w_{ik}y_i
           \sum_{j\in S}q_j(z_{ji,d}-z_{ji,k})+o(1).        \tag{4}
\]

### Why (3) forces zero clock length

Whenever (3) holds on **all** subintervals, the strong
hidden displacement over $[l,n]$ has norm at most
$2B(s_n-s_l)+o(1)$ by the update. Therefore (3) and
the uniform readout radius give
\[
          \|a_{S,n}-a_{S,l}\|^2\le C(s_n-s_l)^2+o(1).       \tag{5}
\]
Suppose the clock length stays bounded below along a
subsequence. Restrict to a fixed positive clock length
strictly inside it. The clock mesh tends to zero.
After passing to a subsequence on this compact interval,
we have the following Lipschitz limits.

* The strong readouts have limit $a(s)$, of constant
  norm one. The strong hidden coordinates **minus their
  initial values** tend to $U_j(s)$.
* The shared cumulative weights of input $i$ and their
  restrictions to uses active at row $j$ have limits with
  densities $\lambda_i(s)$ and $\lambda_{ji}(s)$.
  Thus $0\le\lambda_{ji}\le\lambda_i$,
  $\sum_i\lambda_i=1$ and
  $\sum_{j\in S}\lambda_{ji}\ge\lambda_i$ almost everywhere.
* Each strong height minus its initial height has limit
  $Z_{ji}(s)$. To see this, take limits of initial
  preactivations in the extended real line. The differences
  are either those of the rectifier at a finite shifted
  input, or those of a linear or zero function at a
  positive or negative infinite shift.

These compactness statements follow by (5), the analogous
hidden bound and the clock bound on cumulative weights.
One may sample the last vertex at or before each clock
time. Repeated times have vanishing oscillation by the
same estimates. Uniform convergence on a subsequence
follows from a diagonal extraction on a countable dense
set and the common modulus up to $o(1)$.

In the limit the update and the gate rule give almost
everywhere
\[
 U'_j=a_j\sum_i y_i\lambda_{ji} x_i,\qquad
           \lambda_i Z'_{ji}=\lambda_{ji}\,x_i\cdot U'_j .  \tag{6}
\]
Away from a finite shifted tie the bit is eventually locally
constant, and on a tie set the scalar preactivation and
its positive part both have derivative zero almost
everywhere there. This accounts for weak limits of bits
at ties. The sums against the clock converge by uniform
convergence of integrands and cumulative weights,
or directly by approximation of continuous functions
by step functions.

At a common differentiability and density point $s$ in
the interior, pass (3) to the limit on $[s,s+h]$.
Its first term is $-\|a(s+h)-a(s)\|^2/2$. The second
is
\[
 \int_s^{s+h}\sum_i\sum_{j\in S}
   \lambda_i(r)y_i a_j(s)(Z_{ji}(s)-Z_{ji}(r))\,dr
             =-\tfrac12 h^2\sum_{j\in S}\|U'_j(s)\|^2+o(h^2)
\]
by (6). Thus all these velocities vanish almost everywhere.
But $v\cdot U'_j/a_j\ge\sum_i\lambda_{ji}$, and every
shared use touches a strong row. This contradicts
$\sum_i\lambda_i=1$. The clock length must vanish, and
(5) gives vanishing diameter.

### Restoring crossings

Apply the preceding conclusion first on arbitrary
crossing-free subintervals. Their clock lengths and
readout diameters tend uniformly to zero, since otherwise
one could select a violating sequence. For an interval
with a crossing choose the **first** such step in (4).
Its anchor then satisfies
$q_S=a_{S,l}+o(1)$ by the crossing-free prefix and the
small jump. Likewise its strong heights differ from those
at $l$ by $o(1)$. The coefficients $q_S$ are replaced
only against the endpoint readout difference and bounded
height differences. This yields (3) on every interval.
The argument after (5) proves (2) under $\sum p\le2$.
For longer intervals truncate at the first clock length
at least one, which is at most two eventually, a
contradiction.

## 2. Consequences for two and three rows

For **two** rows on a sequence as in §1, the diameter
of the readout path tends to zero, and on each interval
some row (possibly depending on that interval) stays
bounded away from zero throughout with total ordinary
active mass $o(1)$. For **three** rows its diameter
still tends to zero.

Here are the details of the reduction. For either width,
if the minimum of the absolute readouts is at least
$c>0$ somewhere along a subsequence, it cannot drop to
$c/2$ anywhere on those intervals for large indices.
Otherwise take a segment between the levels, reversing
the choice of endpoints in time if needed. Small jumps
keep every coordinate above $c/3$ in magnitude there.
Apply (2) with all rows strong, contradicting the
diameter. Thus all are strong throughout in this case.

In the remaining case the smallest magnitude is uniformly
$o(1)$. For two rows the large index is fixed by small
jumps and $A\to1$ uniformly, so (2) applies. For three
rows repeat the level argument with the **second**
largest magnitude. On a segment above $c/3$ the two
strong indices cannot change because the remaining one
is uniformly small. Apply (2) to the strong pair. Thus
either that pair persists throughout with vanishing
diameter or both smaller magnitudes are uniformly $o(1)$,
which also gives vanishing diameter by small jumps.
These subsequence arguments give the stated uniform
conclusions. The small coordinate is always allowed to
change sign repeatedly.

## 3. A scale-independent two-row bound

There are constants $\delta>0$ and $C$ depending only
on the inputs such that the following is sufficient.
On one interval of **two** rows let
\[
 \begin{gathered}
  1-\delta\le A\le1+\delta,\qquad
  \max_k\sum_i w_{ik}\le\delta,\qquad\sum_k e_k\le\delta,\\
  \text{total external readout and hidden variations}\le\delta .
 \end{gathered}
\]
Here $e_k$ is the external mass. Assume every ordinary
input has positive margin at use and margin at least
$-\delta$ at all vertices whenever used anywhere as
ordinary. Then
\[
                         \sum_{k,j}a_{j,k}^2r_{j,k}\le C,   \tag{7}
\]
where $r_j$ includes all active weights. In particular
there is **no hidden norm factor** in (7).

Indeed by §2, for sufficiently small $\delta$, a fixed
row stays above $1/2$ in magnitude with ordinary active
mass at most one. Otherwise take $\delta\downarrow0$.
Its charge is bounded. Apply the exclusive estimate in
§1 to the other row, now with bounded quantities in place
of vanishing ones. The radial sum at ordinary uses is
bounded by the readout square identity, the nonexclusive
hidden movement is bounded, and the exclusive update
always has the correct sign. Thus $V^2\le C(1+V)$,
bounding the remaining charge as well.

For **three** rows, under the same hypotheses with
sufficiently small $\delta$, some fixed row stays
above $1/3$ in magnitude and has constant sign by
the small jump estimate. This follows by the same
compactness argument from §2. We make no assertion
here of bounded active mass for that row.
See [the application](THREE-REVERSER-ESCAPE.md).
