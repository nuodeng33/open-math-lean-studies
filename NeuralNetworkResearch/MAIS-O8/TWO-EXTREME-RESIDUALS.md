# O8 — both extreme residuals and the size of positive escape

Use the original fixed-step logistic update at any fixed finite
width, $L\ge4$, $0<\varepsilon\le1$. Assume the set $U$ of
unbounded units is nonempty and **each** of them has eventually
positive readout. All other units are bounded, including any
training-dead units. Take a sufficiently small positive step
depending on the data and width, as in
[the left endpoint proof](LEFTMOST-POSITIVE-RESIDUAL.md).
There is no restriction on the initial scale, or on signs of
the bounded companions. Write
\[
     P=(1,0,1),\quad Q=(1,L-1,L),\qquad
         \beta_i=\omega_i/(1+\exp(y_i f_i)),\qquad
          x_i=(1,p_i,c_i),\quad y_i=\operatorname{sgn}(c_i-p_i).
\]
These are the actual residuals including all companions.
Let $a_j$ be the readout, $u_j=(b_j,u_{j1},u_{j2})$,
$t_j=u_{j2}-u_{j1}$, $w_j=u_{j1}+u_{j2}$ and
$S=\max_{j\in U}t_j$ on a sufficiently late tail.

**Theorem.** On every such path, as $n\to\infty$,
\[
 \begin{split}
       \max_{j\in U}a_{j,n}\asymp S_n&\asymp\sqrt{\log n},\\
       \sum_{k<n}\eta\beta_{P,k}&\asymp\log\log n,\qquad
       \sum_{k<n}\eta\beta_{Q,k}\asymp\log\log n.               \tag{1}
 \end{split}
\]
Each endpoint separately contributes a positive amount of
residual on every sufficiently late interval on which $S$
grows by a sufficiently large fixed factor, in the precise
sense of §3. For $c_i-p_i\ge2$,
\[
                \sum_{k\ge n}\eta\beta_{i,k}\le C e^{-k_0 S_n^2}
                                                                  \tag{2}
\]
for some $C,k_0>0$. The constants can depend on the path and
the actual fixed step. For $c_i-p_i=1$ and $1<p_i+c_i<2L-1$,
\[
              \sum_{k\ge n}\eta\beta_{i,k}\le C S_n^{-2}
                                           =O(1/\log n).
\]
Thus **exactly two** positive examples have divergent residual
sums. Also the number of steps up to $n$ on which at least
one row in $U$ activates a negative example is
$\Theta(\log\log n)$. Under an absolutely continuous initial
law, every bounded survivor with eventually positive readout
eventually has strictly negative gates on **all** inputs
$c_i-p_i=1$ and all negative examples. Here and below
a negative gate means a negative preactivation. Its limit may
be zero. Each such bounded positive
survivor converges with a tail bounded by $C e^{-k_0 S_n^2}$.

## 1. Tail bounds and the physical time scale

Use the [coverage and cone bounds](QUIET-STRETCH-EXCLUSION.md#3-every-correct-gate-is-eventually-large)
as in [the arbitrary-width argument](LEFTMOST-POSITIVE-RESIDUAL.md#4-the-residual-and-strict-verdict-at-arbitrary-finite-width).
Write $B=2L+1$, $M=3B/2$, $J=2L-1$. Simultaneously for all
$j\in U$ on a common tail,
\[
 \begin{split}
    &t_j\to\infty,\qquad t_j/2\le a_j\le M t_j,\qquad
       \|u_j\|\le B t_j,\qquad
       u_j\cdot x_i\ge t_j/(8L)\quad(y_i=1),\\
    &\Delta t_j=\eta a_j\sum_{i\ {\rm active\ on}\ j}
                              |c_i-p_i|\beta_i,\qquad
                0\le\Delta t_j\le\eta MLt_j .
 \end{split}                                                     \tag{3}
\]
In particular $S$ is nondecreasing with consecutive ratio at
most two. The other units have uniformly bounded logits on
the full training set. Put $R^+=\sum_{y_i=1}\beta_i$. All
positive inputs have full logits between $c S^2$ and $C S^2$
eventually by (3), using the current largest row for the lower
bound. All negative inputs have residuals at least a positive
path constant $\beta_*$ since the unbounded rows only add
nonnegative logits. Thus
\[
          c e^{-C S^2}\le R^+\le C e^{-c S^2},\qquad
  \frac{\eta R^+}2\le\frac{\Delta t_j}{t_j},\qquad
            a'_j\le a_j(1+C\eta R^+).                          \tag{4}
\]
The last bound discards all negative terms and uses (3).

For a sufficiently late interval $[s,t]$ of states, take
$j$ maximal in $t_j$ at $s$ and sum the middle bound in
(4), using $0\le\Delta t_j/t_j\le1$. Taking maxima in the
last bound also gives
\[
 \sum_{s\le k<t}\eta R^+_k\le4\log(S_t/S_s),\qquad
          S_t\le2M S_s\exp\left(C\sum_{s\le k<t}\eta R^+_k\right).
                                                                  \tag{5}
\]
In particular (4) and the first inequality imply
$c(n-s)e^{-C S_n^2}\le C'\log(S_n/S_s)$ at fixed step. This
gives $S_n^2\ge c'\log n$ eventually (take logarithms and
absorb the logarithm of the logarithm into $C S_n^2$).

For the other bound put $A=\max_{j\in U}a_j$. Then
$A'\le A(1+C\eta e^{-c' A^2})$. On an increasing step
$0<(A')^2-A^2\le C\eta A^2 e^{-c'A^2}$, bounded and tending
to zero. Hence $e^{c'A^2/2}$ has increments bounded above by
a constant on all steps by the mean value theorem, including
decreases. This gives $A^2=O(\log n)$, proving the first
line of (1).

## 2. Logit comparisons

Set $W=\sum_{j\in U}a_j w_j$ and $T=\sum_{j\in U}a_j t_j$.
For a positive example put $l=p_i+c_i$ and $d=c_i-p_i$.
Its unbounded logit is
\[
        F_i=\sum_{j\in U}a_j b_j+lW/2+dT/2,\qquad T\ge S^2/2 .
\]
The comparison $\beta_i/\beta_h\le C\exp(F_h-F_i)$ for
positive $i,h$ follows by boundedness of the companion logits
and $F_h\to\infty$. Since $1\le l\le J$ and $d\ge1$,
$F_i\ge\min(F_P,F_Q)+(d-1)T/2$. Thus if $d\ge2$ the residual
is at most $C e^{-S^2/4} R^+$. Split the tail at first
crossings of $2^r S_n$, $r\ge0$. By the first inequality
of (5) and the bounded overshoot, each segment uses bounded
total $\sum\eta R^+$. The geometric-scale exponential sum
proves (2).

For fixed $K>0$ the same comparison gives
\[
 \begin{array}{ll}
 W\ge-K:\ R^+\le C_K\beta_P,&
 W<-K:\ \sum_{i\ne Q,\ y_i=1}\beta_i\le C e^{-K/2}R^+,\\
 W\le K:\ R^+\le C_K\beta_Q,&
 W>K:\ \sum_{i\ne P,\ y_i=1}\beta_i\le C e^{-K/2}R^+ .
 \end{array}                                                     \tag{6}
\]
Indeed the only positive inputs with $l=1,J$ are $P,Q$
respectively. No limiting ratio of the expanding units is
needed.

## 3. Neither endpoint can be missed over a long increase

For each $E=P,Q$ there are $F>1$, $\mu>0$ and a tail
such that
\[
          S_t\ge F S_s\quad\Longrightarrow\quad
                    \sum_{s\le k<t}\eta\beta_{E,k}\ge\mu          \tag{7}
\]
for any two states $s<t$ in this tail. If false, take intervals
$[s,t]$ with $s\to\infty$, $S_t/S_s\to\infty$ and endpoint
sum tending to zero.

Write $E'$ for the **other** endpoint. For any intermediate
state $r$ with $S_r/S_s\to\infty$, (6) gives
\[
   \sum_{s\le k<r}\eta a_{j,k}
        \sum_{i\ne E',\ y_i=1}\beta_{i,k}=o(S_r)
                         \qquad (j\in U).                       \tag{8}
\]
Indeed the part controlled by $C_K\beta_E$ is $o_K(S_r)$
for fixed $K$ by $a_{j,k}\le M S_r$. The other part costs
$C e^{-K/2}S_r$ by (3), since
$\eta a_j R^+\le\Delta t_j$. Take the upper limit on intervals
and then increase $K$. The same bound holds simultaneously
on all prefixes through $r$, as this sum is nonnegative.
Below a statement at all such intermediate states is uniform
on any portion whose least scale divided by $S_s$ diverges.
Otherwise one could choose a violating state on a subsequence.

### 3.1. A small sum at P

Take $E=P$. The increment of $w_j-Jb_j$ is
\[
         \eta a_j\sum_{i\ {\rm active\ on}\ j}
                                    y_i\beta_i(p_i+c_i-J).
\]
Negative examples contribute nonnegatively and $Q$ gives
zero. Thus throughout $[s,r]$, $w_j\ge Jb_j-o(S_r)$ by
(8) and the $O(S_s)$ initial term. A pulse on row $j$
means some negative training input is active on that row.
At any such step $b_j+l w_j/2>t_j/2$ for some $1\le l\le J$.
It follows that $w_j\ge k t_j-o(S_r)$ with fixed $k>0$,
for instance $k=1/(2/J+J)$. The next step preserves this
bound with $k$ replaced by $k/2$ using
$|\Delta w_j|\le J\eta M t_j$ and (3) at sufficiently small
step. On a step without a pulse,
$\Delta w_j\ge\Delta t_j$ since $p_i+c_i\ge c_i-p_i$
at each positive input. Applying this from the last pulse,
or from $s$ if none, gives $w_{j,r}\ge k t_{j,r}/2-o(S_r)$.
Hence $W_r>0$ at every sufficiently late intermediate
state with $S_r/S_s\to\infty$ by (3), using the maximizing
row and the finite number of others.

Choose the subinterval from the first crossing of
$\sqrt{S_s S_t}$ to $t$. Uniformly $W>0$ there, so
$\sum\eta R^+=o(1)$ there by (6). This contradicts (5)
since the scale ratio on this subinterval tends to infinity.
Thus (7) holds for $P$.

### 3.2. A small sum at Q

Take $E=Q$. Now use a different slope. Exactly
\[
    \Delta(2b_j-t_j-w_j)=
         2\eta a_j\sum_{i\ {\rm active\ on}\ j}
                                     y_i\beta_i(1-c_i).         \tag{9}
\]
Every negative example contributes nonnegatively since
$c_i\ge1$, and $P$ gives zero. Thus
$2b_j-t_j-w_j\ge-o(S_r)$ on $[s,r]$. At any step without
a pulse on this row the gate of $(1,2,1)$ is nonpositive,
so $2b_j-t_j+3w_j\le0$ and $w_j\le o(S_r)$.
On that step the increase of $w_j$ is at most
$J\eta a_j R^+=o(S_r)$ uniformly by (4). At any late pulse,
\[
                   \Delta w_j\le-\tfrac12\eta\beta_* a_j       \tag{10}
\]
by the lower bound on a negative residual and $R^+\to0$.
Starting at $s$ if necessary, we conclude for every row
\[
                             (w_{j,r})_+=o(S_r).                \tag{11}
\]

We claim that in fact $|w_{j,r}|=o(S_r)$ at all intermediate
states satisfying **both** $S_r/S_s\to\infty$ and
$S_t/S_r\to\infty$. Suppose instead that for some row
$w_{j,r}\le-\nu S_r$ along a subsequence with fixed $\nu>0$.
Then $t_{j,r}\ge c_\nu S_r$ by (3). Take a fixed $D>4M$
and stop at the first $r'$ with $S_{r'}\ge D S_r$, so
$S_{r'}\le2D S_r$. Through this portion all positive parts
of all slopes are $o(S_r)$ by (11) and fixed $D$. As long
as $w_j\le-\nu S_r/2$, $W<0$ by $a_j\ge t_{j,r}/2$ and
the finite number of other rows. Up to the first exit or
$r'$, therefore, the positive increases in $w_j$ total at
most
\[
    J\sum\eta a_j R^+\le C_D S_r\sum_{s\le k<t}\eta\beta_{Q,k}
                         =o(S_r),
\]
by (6), including the step into a proposed exit. The exit
is impossible. Consequently $\sum_{r\le k<r'}\eta R^+=o(1)$,
contradicting (5) and the choice of $D$. This proves the claim.

Finally take the portion from the first crossing of
$S_s(S_t/S_s)^{1/3}$ to the first crossing of
$S_s(S_t/S_s)^{2/3}$. Its ratio tends to infinity and the
two-sided slope estimate holds uniformly throughout,
including both endpoints. No step there with
$t_j\ge S/3$ can be a pulse on this row, by (10) and (3):
the slope would decrease by a fixed positive multiple of
$S$ while its size at both ends is $o(S)$. Here the step
is **fixed**. But at the end of this portion choose a
maximizing row with $t_j=S_{\rm end}$. From its first
crossing of $S_{\rm end}/3$ within the portion, where it
is at most $2S_{\rm end}/3$, it has no pulses since $t_j$
is nondecreasing. Therefore $w_j$ increases by at least
$S_{\rm end}/3$ by $\Delta w_j\ge\Delta t_j$ there. This
contradicts the same two-sided estimate. This proves (7)
for $Q$ as well.

Iterate (7) at first crossings of the factor $F$. The
overshoot factor is at most two, so the number of complete
crossings through $n$ is at least $\log S_n/\log(2F)-O(1)$.
This gives the two lower bounds of (1), and (5) gives
the upper bounds.

## 4. Interior points on the nearest positive diagonal

Here $d=1$, $1<l<J$. Section 2 gives
\[
                          \beta_i\le C e^{-|W|/2} R^+ .        \tag{12}
\]
The strict distance in $l$ from both endpoints is essential.
A step is called quiet if no unit in $U$ activates a negative
example. Activities of bounded units are not part of this test.

First we need an approximate balance on each unbounded row.
Write $I_j=\|u_j\|^2-a_j^2$. From the exact identity
$\Delta I_j=\|\Delta u_j\|^2-(\Delta a_j)^2$,
$\|\Delta u_j\|\le B\Delta t_j$ and (3),
\[
       I_{j,n}\le C_{\rm path}+B^2\eta M L
                         \sum_{k<n} t_{j,k}\Delta t_{j,k}
             \le C_{\rm path}+\tfrac12 B^2\eta M L t_{j,n}^2.
\]
The sums start on a tail. Make the step sufficiently small
in the fixed data and reset late to obtain $I_j\le t_j^2/16$.

On a quiet step $\Delta a_j,\Delta w_j\ge0$, and
\[
  \Delta(a_j w_j)\ \ge\
       \eta\sum_{i:y_i=1}\beta_i
               \big(l_i a_j^2+w_j(u_j\cdot x_i)\big) .
\]
In the following identity write $b,w,t,a,I$ for that row,
$l=l_i,d=d_i$. Completing squares gives
\[
 \begin{split}
  a^2+(w/l)(u\cdot x_i)
    &=b^2+t^2/2+w^2+(bw+d t w/2)/l-I\\
    &\ge (b+w/(2l))^2+t^2/4+
             (1-1/(4l^2)-d^2/(4l^2))w^2-I
      \ \ge\ 3t^2/16 .
 \end{split}
\]
Use $1\le d\le l$ and $(t+d w/l)^2\ge0$.
Summing and using the upper bounds in (3) also gives
\[
                  c\eta S^2 R^+\le\Delta W
                                     \le C\eta S^2 R^+ .       \tag{13}
\]
Thus $W$ increases on every quiet stretch with no restriction
on the individual signs of $w_j$. By (4) each such increment
is at most one eventually.

Use successive segments from a starting scale $D$ to the
first crossing of $2D$, starting at any sufficiently late $n$
and restarting at the actual endpoint scale. The ratio of
ending to starting scale is at most four. By (5) the total
$\sum\eta R^+$ is bounded there. Hence by (4) and (3) the
ratio of ending to starting $t_j$ is bounded separately
for **every** row, even one that is small relative to $S$.
Each pulse on a row multiplies its $t_j$ by at least
$1+\eta\beta_*/2$. Consequently the number of nonquiet
steps per segment is bounded by a fixed path constant.
Their contributions to (12) cost at most $C e^{-cD^2}$
by (4).

On each remaining quiet stretch, (12)–(13) give
\[
      \sum\eta\beta_i
       \le C D^{-2}\sum e^{-|W|/2}\Delta W
       \le C' D^{-2}\int_{\mathbb R}e^{-|z|/2}\,dz .
\]
Indeed the intervals have disjoint interiors and length
at most one, so the integrand differs by at most a fixed
factor from its initial value. Sum over the bounded number
of stretches and then over the increasing scales. This proves
the asserted tail bound on the interior diagonal.

The same decomposition shows that the total number of nonquiet
steps up to time $n$ is $O(\log\log n)$. It is also
$\Omega(\log\log n)$: on a quiet stretch let a row be maximal
in $t$ at its start. Every training gate of that row increases
by at least $\Delta t_j/L$ since input inner products are at
least one. A negative gate has to stay nonpositive until the
end of the quiet stretch, so $t_j$ can grow by at most a fixed
factor there, allowing one final increment by (3). The first
inequality in (5) with this row's own ratio, followed by its
second inequality for $S$, bounds growth of $S$ by a fixed
factor on the stretch. A single nonquiet step also grows
$S$ by at most a factor two. Use (1) to conclude.

## 5. Bounded surviving rows

For absolutely continuous initialization, the
[bounded companion proof](INTERACTING-BOUNDED-SURVIVORS.md#7-strict-verdict)
gives eventual absence of negative training inputs and
eventual readout signs on the stated class, up to a null set.
Consider a bounded survivor whose eventual readout sign is
positive. Its readout is then nondecreasing and bounded away
from zero. Every training preactivation increases strictly
by positivity of the input products and liveness. If $P$
or $Q$ ever had a positive gate on this tail, it would
remain active. The bounded row's separator coordinate would
increase by at least a fixed multiple of $\eta\beta_P$ or
$\eta\beta_Q$ respectively at every later step, contradicting
(1). Hence both gates are strictly negative at every such
finite time, and the same holds at all intermediate points
$c-p=1$ by linear interpolation. The remaining active inputs
all satisfy $c-p\ge2$. Both readout and hidden increments
are bounded by a fixed multiple of their summed residuals
times $\eta$ on this bounded row. Consequently (2) gives
convergence at the stated rate.

In fact its hidden coefficients $(b,u_1,u_2)$ on this
tail satisfy $u_2>0$, $u_1<0$, $b<0$. Otherwise if
$u_2\le0$ the maximum on the training rectangle is at
$(0,1)$ or $(L,1)$, both inactive. With $u_2>0$ and
$u_1\ge0$, $Q$ maximizes among positives. Finally use the
gate at $P$. The limiting $u_1$ is strictly negative:
if zero, the limiting gate at $Q$ bounds all limiting
positive gates above by zero, contrary to the strict
increase of a currently positive gate. This also places
every limiting negative-example gate strictly below zero,
by comparison with $(c-1,c)$ at fixed coin. No strict
limit claim on the two endpoint gates is required.

For any bounded **negative** survivor on the same class,
gates decrease while the readout increases. After the last
mask change, if one of $P,Q$ is active, its gate and the
readout must both tend to zero. Otherwise the divergent
residual sum forces unbounded motion in the readout or the
separator coordinate. We do not conclude nullity for these
joint zero limits here.

The argument concerns positive escape with bounded companions.
It does not presume that all trajectories enter this regime,
or that conditional residual sums themselves decide the
unrestricted selection problem.

## 6. Checks

Independent AI review checked both endpoint contradictions,
the arbitrary-width bounds and the interior diagonal estimate.
Run `python -B verify_o8_extreme_residuals.py` for 89,426
grid checks, 8,000 exact squared-term comparisons and
11,500 finite log-residual comparisons. These verify finite
identities and inequalities only. The long-time assertions
use the proof above.
