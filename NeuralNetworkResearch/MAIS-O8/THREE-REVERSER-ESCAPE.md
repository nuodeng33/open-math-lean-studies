# O8 — vanishing loss with at most three unbounded rows

Take positive diversity, any fixed finite width and any
fixed positive step. As in [the two-reverser result](TWO-REVERSER-ESCAPE.md),
exclude finite readout zeros, a null event for Gaussian
initialization. No bound on the number of bounded rows
is needed.

**Theorem.** If the loss tends to zero and at most three
rows are unbounded, then [escape](FOUR-LOG-ENTRY.md)
occurs. In particular, at **width three**, loss tending
to zero is equivalent almost surely to escape. On these
trajectories the full direction converges, the minimum
margin is $\log k+\log\log k+O(1)$ and
\[
          \lim_{k\to\infty}\frac{f_k(X_*)}{\log k}
                       \le-\frac{h}{h+1},
          \qquad h=\lceil L/2\rceil .
\]
The rates and probe statement use [the stationary levels](POSITIVE-MARGIN-LEVELS.md),
[the probe comparison](DIAGONAL-COVER-MARGIN.md) and
[directional convergence](DIRECTION-CONVERGENCE.md).

If at most two unbounded rows reverse sign infinitely
often the earlier result already applies, even with
additional unbounded rows of fixed sign. The new case
has exactly three unbounded rows, **all** reversing.
The bounded rows have bounded logits. Consequently after
a finite reset the three rows alone have strictly positive
signed logits at **every** training input and vertex.
We use the actual weights of the entire network. Put
$\tau_k=\sum_i w_{ik}$, $w_i=\eta\beta_i$, so that
$\tau_k\to0$.

## 1. An estimate on one band

Let $A=\|(a_1,a_2,a_3)\|$ and let $H$ be an upper bound
for the joint norm of the three rows throughout a finite
interval. The readout square identity gives
\[
          (A')^2-A^2=2\sum_i w_i F_i+\|\Delta a\|^2\ge0,
\]
where $F_i$ is the margin of these three rows alone.
Write $r_j=\sum_{i:u_j\cdot x_i>0} w_i$. There are
constants $\delta>0,C<\infty$ depending only on the data
such that on any interval of vertices with
$M\le A\le(1+\delta)M$, $M>0$, and $\tau\le\delta$,
\[
                           \sum_{k,j}r_{j,k}a_{j,k}^2
                                                 \le C H^2 . \tag{1}
\]
Sums here run over updates between the specified vertices.

Apply [the narrow-band comparison](NARROW-READOUT-BANDS.md#3-a-scale-independent-two-row-bound)
after rescaling the parameters by $1/M$, with all inputs
ordinary. Relabel so that row one has fixed sign and
$|a_1|\ge M/3$ throughout. Then with $v=(0,-1,1)$
the signed increments of $v\cdot u_1$ are at least
$(M/3)r_1$. Consequently
\[
               \sum r_1\le C H/M,\qquad
               \sum a_1^2 r_1\le C M H .                    \tag{2}
\]

It remains to estimate the pair of rows two and three.
Write $W=\|(a_2,a_3)\|$. Declare the inputs active on
row one external to this pair. Their mass is $r_1$.
The ordinary contributions to the pair's readout update
have nonnegative dot product with its current readout,
since row one is inactive on those inputs. The decreases
of $W$ are therefore at most $BH r_1$ per step, giving
\[
                       \sum |\Delta W|\le 2M+2BH\sum r_1 . \tag{3}
\]

Start a piece at $W=P>0$ and include steps while both
\[
       \sum(|\Delta W|+BH r_1)\le\gamma P,\qquad
                       M^2\sum r_1\le\gamma P^2              \tag{4}
\]
hold cumulatively. Here $\gamma>0$ is a sufficiently
small data-dependent constant. The next step, if present,
is counted separately as a boundary, and the construction
restarts after it. On a piece $W/P$ stays within $\gamma$
of one. The external readout variation is at most
$\gamma P$, while the external hidden variation is at
most $2BP\sum r_1\le 8B\gamma P$ since $P\le2M$.
The total external mass is at most $4\gamma$.

Crucially, if input $i$ is ever ordinary on this piece,
its height in row one vanishes there. Throughout the
piece its height in that row is at most
$2B^2 M\sum r_1$, by the bound on the hidden movement
of row one. Hence the signed output of the pair on $i$
at **every** vertex is at least
\[
                  -4 B^2 M^2\sum r_1\ge-4 B^2\gamma P^2.
\]
At ordinary uses it is strictly positive. Rescaling by
$1/P$ now meets all hypotheses of the two-row estimate
in the narrow-band comparison. Choose $\gamma$ small
enough for its tolerance and $\delta$ no larger than
either step cutoff. The charge of the pair on the piece
is at most $C P^2$. Its boundary step also costs at
most $C P^2$ using just the pre-step $W$ and $\tau\le1$.

Each nonfinal piece including its boundary violates at
least one inequality of (4). Multiplying the first budget
by $2M\ge P$ when charging that violation and allowing
$4M^2$ for a final piece, we get
\[
  \sum_{\rm pieces}P^2\le
     C\left(M^2+M\sum(|\Delta W|+BH r_1)+M^2\sum r_1\right)
                    \le C H^2
\]
by (2) and (3). This proves (1). In particular no lower
bound on $M/H$ has been used.

## 2. An imbalance contradiction

Reset late enough for the [never-locked estimate](SQUARED-RESIDUAL-ESCAPE.md#1-rows-that-never-lock)
and (1). All three rows reverse infinitely often and
therefore never lock after the reset. Let $D_n$ be the
maximum of one, their reset squared joint norm and all
individual imbalances $\|u_j\|^2-a_j^2$ from reset through
$n$. The joint squared norm up to $n$ is at most $C_1D_n$.
On any band $[l,n]$ as in §1, use this bound for $H^2$.
The exact imbalance identity gives
\[
 D_n-D_l\le B^2\sum_{l\le k<n,j} r_{j,k}^2a_{j,k}^2
             \le C_2\left(\sup_{k\ge l}\tau_k\right)D_n .    \tag{5}
\]
A single step crossing bands satisfies the same bound
directly, with a possibly larger constant. Thus the
logarithmic increase of $D$ per band or crossing step
is arbitrarily small on a sufficiently late tail.

Starting from that tail, group the nondecreasing $A$
greedily into successive bands, each with lower endpoint
its first value $M$ and upper endpoint $(1+\delta)M$.
The first vertex above the upper endpoint begins the
next band. Even if a step jumps over many levels, the
number of bands and crossing steps through $n$ is at most
$C_3(1+\log(A_n/A_{\rm start}))$. If $A$ stays bounded,
(5) on finitely many bands bounds $D$, a contradiction.
Otherwise it gives $\log D_n=o(\log A_n)$, impossible
since $A_n^2\le C_1D_n$. This rules out the new case.

The argument does not yet treat three reversing rows
alongside an additional unbounded fixed-sign row or four
reversing rows. In particular it neither proves loss decay
from random initialization nor evaluates the ordinary
selection limit on the complementary event.
