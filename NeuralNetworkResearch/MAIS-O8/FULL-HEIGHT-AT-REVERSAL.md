# O8 — the full activation height at most of the squared movement

Use the two infinitely reversing survivors, fixed training
masks, positive diversity and nonzero readouts of
[reciprocal heights](RECIPROCAL-HEIGHTS.md). Reset time
on the fixed-mask tail. Write $I_j$ for row $j$'s fixed
active set, $Z_j$ for its maximum activation, $R_j$ for
the sum of the actual residuals $\beta_i$ on $I_j$,
and
\[
 f_j=|a_j|R_j,\qquad D_2(T)=\sum_{k<T,j} f_{j,k}^2,\qquad
 N^2=\sum_j(\|u_j\|^2+a_j^2).
\]
The data are $x_i=(1,p_i,c_i)$,
$y_i=\operatorname{sgn}(c_i-p_i)$, $B=2L+1$, $L\ge4$.
Each active set contains both labels, since the readout
on a one-label mask is monotone.

**Theorem.** Suppose neither active set contains the
other. Given any $\epsilon>0$, there are $C>0$ and
a sufficiently small positive step bound depending
on the data and $\epsilon$ such that at any such fixed
step and every horizon the pairs $(j,k)$ failing
\[
             Z_j\le C\sqrt\eta\,R_j Z_l,\qquad l=3-j          \tag{1}
\]
have total weight at most $C_{\rm init}+\epsilon D_2(T)$,
using weight $f_{j,k}^2$. Consequently for every prescribed
$\delta>0$ and sufficiently small fixed step depending
on the data and $\delta$,
\[
              \max_{k\le T}N_k^2\le C_{\rm init}
                                          +\delta\eta^2 D_2(T). \tag{2}
\]
Initial constants can depend on the path and step and
are independent of $T$. The hypotheses extend to certain
nested masks as specified in §6.

There is a similar ordering with respect to the
**readout** derivative squares, and small overlap
even across rows, in §5.
The comparison concerns the **full** height on the row
producing squared hidden movement. In particular no
assumption that its wrong gates span its mask is needed.
The coefficient in (2) can be made arbitrarily small
by the choice of upper step bound. Thus divergence would
require almost complete cancellation of the two squared
increment sums in the imbalance identity. The proof looks
ahead from a tested state to the first opposite readout
sign, which can occur arbitrarily late.

## 1. Orientations that need analysis

Test row $j$ with sign $s$. Call label $s$ correct and
label $-s$ wrong in this orientation. Use the sets
\[
 A=I_j,\qquad B'=I_l,\qquad X=A\setminus B',\quad
 Y=B'\setminus A,\quad W=\{i\in A:y_i=-s\}.
\]
The letter $B'$ here denotes a mask. The number $B$
bounds input norms.

It suffices to work with
\[
               W\subseteq B',\quad X\ne\varnothing,\qquad
                         \exists d\in Y,\ y_d=s .              \tag{3}
\]
Indeed the reciprocal theorem covers failures of the
first requirement by an arbitrarily small fraction of
the weight. The second holds by noncontainment. If
the first holds and the third fails, all of $X$ has
label $s$ and all of $Y$ has label $-s$. For this
mask pair the high cancellation event $\mathcal X$
of [the radial estimate](RADIAL-BLOCK-COST.md) is
empty at every step. There all inputs active on the
larger-readout row have strictly positive margin,
so its exclusive points determine its sign. The
two signs must be opposite, making every exclusive
input of the other row correctly classified too.
This contradicts positive hinge. Thus (1) of the
radial estimate with no selected blocks bounds both
$N$ and the sum of squares of the increments. By the
separator it bounds $D_2$ as well. Such a pair satisfies
the theorem with an initial constant alone.

## 2. A static observation at the opposite sign

For masks and orientation satisfying (3), keep their
preactivation signs fixed and write
\[
  H=\max_{i\in W} z_{ji},\qquad P=Z_j,\qquad Q=Z_l,
  \qquad z_{hi}=[u_h\cdot x_i]_+.
\]
There are data constants $K_0,c_0>0$ such that
\[
       P>K_0 H,\qquad s a_j<0
       \quad\Longrightarrow\quad
       \|(g_j,g_l)\|\ge c_0\min(P,Q),\qquad
       g_h=\sum_i y_i\beta_i z_{hi}.                           \tag{4}
\]
Neither the relative magnitudes nor the sign of $a_l$
are prescribed. In particular the row $j$ in (4)
now has the **opposite** sign to the tested orientation.

First we verify an affine bound. Choose any $e\in X$,
$d$ as in (3), and $w\in W$. These three grid points
are noncollinear. Otherwise the restrictions of the
two affine functions to their line have opposite
active choices at $e,d$ and are both positive at $w$.
Then $w$ lies strictly between $e,d$, which have the
same label opposite to $w$, impossible by the linear
label functional. Write a maximizing input $i$ of
height $P$ as
\[
                       x_i=\alpha x_e+\beta x_d+\chi x_w .
\]
These coefficients sum to one, are bounded by grid
constants and any nonzero coefficient is absolutely
bounded below by a positive grid constant. Here
$\beta$ without an input index is a coefficient.

For $K_0$ large, $i$ has label $s$. Either some exclusive
$e'\in X$ has $z_{je'}\ge c_1P$, or a maximizing $i$
is shared and satisfies
\[
                         Q\le C_1 z_{lw}.                     \tag{5}
\]
To prove the second alternative choose $c_1$ small and
$K_0$ large compared to the coefficient bounds. Since
$u_j\cdot x_d\le0$ and the other two terms contribute
at most $P/2$ together, we have $\beta<0$. Necessarily
$\alpha>0$, since if $\alpha\le0$ then $\chi>0$ and
the signed separator $s(0,-1,1)$ would be negative at
$i$. On row $l$,
\[
   0<z_{li}=-\alpha|u_l\cdot x_e|-|\beta|z_{ld}+\chi z_{lw}.
\]
This bounds the absolute preactivations of all three
basis points by a grid constant times $z_{lw}$, proving
(5).

In the first alternative the exclusive height contributes
at least $\omega_* c_1P/2$ to $s g_j$, while all wrong
inputs together can oppose this by at most $H$. In the
second, if $\beta_i\ge c_2$ at the maximizer, then
$s g_j\ge c_2 P-H$ as well. Choose $c_2>0$ sufficiently
small. It remains to treat $\beta_i<c_2$, which forces
margin at least a fixed large $D$ at $i$. Write
$b=-s a_j>0$ and $v=s a_l$. Then
\[
               vQ\ge v z_{li}\ge bP+D,\qquad v>0 .
\]
At $w$ the margin is at most $bH-vQ/C_1<0$ for
$K_0>C_1$. Its contribution to $s g_l$ is at most
$-\omega_*Q/(2C_1)$. Put $G=\sum_{y_h=s}\beta_h z_{jh}$.
All positive contributions to $s g_l$ together satisfy
\[
  \sum_{y_h=s}\beta_h z_{lh}
       \le \frac{1/e_{\rm nat}+bG}{v}
       \le Q\left(\frac1{D e_{\rm nat}}+\frac GP\right),
\]
where $e_{\rm nat}=\exp(1)$. Indeed apply the logistic
positive-work bound to $m_h=vz_{lh}-bz_{jh}$.
If $G\ge\omega_*P/(8C_1)$, use $s g_j\ge G-H$.
Otherwise take $D$ large to obtain $s g_l\le-c Q$.
Choosing $c_2$ after $D$ and $K_0$ large after the
other constants proves (4).

## 3. Charging a bad sign run once

At a tested pair satisfying [the reciprocal bounds](RECIPROCAL-HEIGHTS.md)
put $r=R_j$ and retain $H,P,Q$ from §2 at this state.
Then for a constant $c>0$ depending on the reciprocal
exception allowance,
\[
        Q\ge c H/(\eta r),\qquad |a_l|\le C\sqrt{\eta r}\,H .
                                                               \tag{6}
\]
If $P\le K H/\sqrt\eta$ for a fixed large $K$, then
(6) gives (1) with constant $K/c$. We bound the weight
violating this intermediate comparison.

In each sign run of each row which contains such a
violation among the tested pairs, choose the first
violating time $k<T$, and let $n>k$ be the first
opposite sign of row $j$. Apply
[the sign-run estimate](RECIPROCAL-HEIGHTS.md#1-every-remaining-part-of-a-sign-run)
to this suffix, including the update into $n$. It yields
\[
 \max_{k\le t<n}|a_{j,t}|+\sum_{k\le t<n}\eta f_{j,t}
     \le C H,\qquad
 \sum_{k\le t<n}\eta^2 f_{j,t}^2\le C\eta H^2 .                \tag{7}
\]
In particular every preactivation on $j$ moves by
at most $C H$ from $k$ through state $n$. Thus
$Z_{j,n}\ge P/2$ and
$\max_{i\in W}z_{ji,n}\le C H$.
The hypothesis $P>K H/\sqrt\eta$ makes (4) applicable
at $n$, for sufficiently small step.

For row $l$ use the orthogonal projection $\Pi_l$ on
the span of its fixed active input vectors. We have
\[
        Z_l/B\le\|\Pi_l u_l\|\le C Z_l .
\]
For the upper bound use a basis of those active inputs.
The perpendicular component is constant, so
$I_l^{\parallel}=\|\Pi_l u_l\|^2-a_l^2$ has the exact
increment $\|\Delta u_l\|^2-(\Delta a_l)^2$.
At $k$ it is at least $Q^2/(2B^2)$ by (6).
Hence either
\[
       \sum_{t=k}^{n-1}(\Delta a_{l,t})^2\ge Q^2/(4B^2)
       \quad\text{or}\quad Z_{l,n}\ge c_3 Q .                \tag{8}
\]
In the second case (4) at state $n$ gives
$\|\Delta a_n\|^2\ge c_4\eta^2\min(P,Q)^2$.
By (6) we also have $Q\ge K H/\sqrt\eta$ at sufficiently
small step depending on $K$ and the reciprocal constants.
In both cases,
\[
              \sum_{t=k}^{n}\|\Delta a_t\|^2
                               \ge c_5 K^2\eta H^2 ,          \tag{9}
\]
where $c_5$ depends only on the data. The possible
large step **after** the sign change is included in (9).

For all runs with $n<T$ the intervals in (9) overlap
at most twice per row, since only a reversal state
can be common. Thus (7)–(9) bound the combined
exceptional weight of these runs by
\[
       \frac{C}{K^2}\sum_{t<T}\|g_t\|^2
                      \le C_{\rm init}+\frac{C'}{K^2}D_2(T)
\]
using the [imbalance estimate](RESIDUAL-PERSISTENCE.md#3-from-velocities-to-persistence).
A run with $n\ge T$ costs at most $C H^2/\eta$ by (7).
There is at most one such run per row. By (6) and
[the historical bound](FIXED-MASK-RESIDUAL-TIME.md#3-removing-the-maximum-loss-term-on-reversing-paths)
this is at most
\[
          C_\epsilon\eta Q^2
              \le C_{\rm init}+C'_\epsilon\eta^3D_2(T).
\]
First allocate a fraction of $\epsilon$ to the original
reciprocal exceptions, then take $K$ large and the
step sufficiently small for the two estimates above.
This proves (1).

## 4. The record estimate and necessary cancellation

Write $N_*=\max_{k\le T}N_k$. A good pair for (1)
has
\[
       \|\Pi_j u_{j,k}\|^2\le C_\epsilon\eta N_*^2 .
\]
On any prefix through a given state $t\le T$ start
at the last good pre-step for $j$, if there is one.
Its imbalance $I_j=\|u_j\|^2-a_j^2$ is bounded above
by this same quantity plus the constant perpendicular
square. Its own update can add at most $B^2\eta^2 N_*^2$.
All subsequent increases up to $t$ are bounded by the
hidden squared steps at exceptional pairs. If there is
no such good pre-step use the initial imbalance instead.
Consequently
\[
   \sum_j\max_{t\le T}(I_{j,t})_+
       \le C_{\rm init}+C_\epsilon'\eta N_*^2+
                                      2B^2\epsilon\eta^2 D_2(T).
\]
Use the [post-reversal comparison (22)](TWO-REVERSERS-LARGE-READOUTS.md#5-iteration-and-proof-of-the-theorem)
$N_*^2\le C_{\rm init}+C_B\sum_j\max_{t\le T}(I_{j,t})_+$.
Choose $\epsilon$ sufficiently small for the requested
$\delta$, then take the step small to absorb the term
with $N_*^2$. This proves (2).

For example, by the exact summed imbalance and the
separator, (2) implies
\[
 \left|\sum_{k<T}\|\Delta a_k\|^2-
        \sum_{k<T,j}\|\Delta u_{j,k}\|^2\right|
    \le C_{\rm init}+
                        2\delta\sum_{k<T,j}\|\Delta u_{j,k}\|^2 .
\]
Thus a fixed fractional discrepancy along unbounded
horizons forces convergence at sufficiently small step.
A uniform bound for $D_2$ gives a finite balanced
zero-readout endpoint by
[the fixed-mask consequence](RESIDUAL-PERSISTENCE.md#4-what-a-nonconvergent-reversing-pair-would-require).
Neither (1) nor (2) proves that bound when both sums
diverge with almost complete cancellation.

## 5. Joint concentration for both kinds of movement

Under the same hypotheses, for any $\nu>0$ and
sufficiently small fixed step depending on the data
and $\nu$,
\[
 \begin{split}
 \sum_{k<T,j}\frac{Z_{j,k}^2}{Z_{1,k}^2+Z_{2,k}^2}g_{j,k}^2
                  &\le C_{\rm init}+\nu D_2(T),\\
 \sum_{k<T}\|f_k\|\,\|g_k\|
                  &\le C_{\rm init}+\nu D_2(T).                \tag{10}
 \end{split}
\]
Here $f_k$ and $g_k$ are the two-component vectors at
the same step. Thus large readout jumps must also
concentrate on the row with smaller activation maximum,
but away from the steps with large hidden movement.

Discard a finite initial prefix through the first
reversal of each row. Both projected imbalances
$J_h=I_h^\parallel$ from (8) are then nonnegative.
Indeed a reversal gives
$|a_h'|\le\eta B\|\Pi_hu_h\|$ and
$\|\Pi_hu_h'\|\ge(1-\eta^2B^2)\|\Pi_hu_h\|$
by the pre-step bound $|a_h|\le\eta B\|\Pi_hu_h\|$.
This gives positivity at sufficiently small step.
It persists by
\[
 J_h'\ge (1-\eta^2\|H_h\|^2)J_h,\qquad
 H_h=\sum_{i\in I_h} y_i\beta_i x_i ,
\]
using $g_h=\Pi_hu_h\cdot H_h$ in the exact increment.
In particular $|a_h|\le \|\Pi_hu_h\|\le C Z_h$.

Write $J=(J_1,J_2)$ and
$\pi_h=(J_h+J_h')/(\|J\|+\|J'\|)$ at a step, setting
both weights to zero if the denominator vanishes.
Then $0\le\pi_h\le1$ and
\[
 \|J'\|-\|J\|=
   \sum_h\pi_h\big(\|\Delta u_h\|^2-(\Delta a_h)^2\big).
                                                               \tag{11}
\]
On a good pair for (1), also imposing the first
readout comparison of [reciprocal heights](RECIPROCAL-HEIGHTS.md),
$|a_l|\le C_\epsilon\sqrt\eta |a_j|$, we have
$J_l\ge Z_l^2/(2B^2)$ for sufficiently small step.
Indeed $|a_j|\le C Z_j$ and
$Z_j\le C_\epsilon\sqrt\eta Z_l$. Also
$J_j+J_j'\le C Z_j^2$ by the pre-step bounds and
$\|\Delta u_j\|\le\eta B|a_j|$. Thus
$\pi_j\le C_\epsilon'\eta$ on such pairs.
Bound the total positive terms in (11) by
$B^2\eta^2\sum_{h,k}\pi_h f_{h,k}^2$.
First taking the exception allowance small and then
the step small gives by telescoping
\[
        \sum_{k<T,h}\pi_{h,k}g_{h,k}^2
                             \le C_{\rm init}+\nu' D_2(T)     \tag{12}
\]
for any prescribed $\nu'>0$. The initial value
$\|J\|/\eta^2$ is a trajectory constant at fixed step.

If $|g_j|>2B f_j$, then $|a_j|<Z_j/(2B)$ since
$|g_j|\le Z_j R_j$. Thus $J_j\ge 3 Z_j^2/(4B^2)$,
and $\pi_j\ge c Z_j^2/(Z_1^2+Z_2^2)$ by the same
upper bounds as above. In the complementary case
$g_j^2\le 2B f_j|g_j|$. Use (12) and the
[same-row overlap estimate](FIXED-MASK-CONTACTS.md#5-consequences-and-exact-checks)
with sufficiently small allowances to give the first
line of (10).

For the second line it remains to control the two
cross products $f_j|g_l|$. On good pairs for (1),
$Z_l^2/(Z_1^2+Z_2^2)\ge1/2$ at sufficiently small
step, so the sum of $g_l^2$ there admits the same
arbitrarily small allowance by the first line.
Elsewhere the sum of $f_j^2$ admits one by (1).
Use Cauchy–Schwarz on each part and the global
$\sum\|g\|^2\le C_{\rm init}+B^2 D_2(T)$.
This gives the second line after reducing the
allowances once more. All estimates use the
same finite horizon.

## 6. Additional nested masks

For equal masks neither ordering can carry a nonnegligible
weight by [the fixed-mask residual estimate](FIXED-MASK-RESIDUAL-TIME.md#4-positive-row-sums-and-time-pairs).
For a strict inclusion $A\subset B'$ the larger mask
is the union and is covered by the same estimate, using
(3) there. All the above conclusions, including (10),
therefore hold if for each sign $s$ on the smaller
mask there exists a
$d\in Y$ with
\[
                   \operatorname{span}\{x_i:i\in W\cup\{d\}\}
                                             =\mathbb R^3 .
\]
One can omit from this requirement orientations already
excluded by [the affine cone tests](FIXED-MASK-CONES.md),
allowing for their exceptional weight too.

To see the extension, the only new point is (5).
If $W$ already spans then $P\le C H$ always.
Otherwise choose a basis $x_{w_1},x_{w_2},x_d$.
Express the maximizing input $x_i$ in this basis.
For $P\gg H$ its coefficient at $x_d$ must be
negative with $u_j\cdot x_d<0$. Row $l$ is positive
on $d$ and on $i$. Thus both $z_{li}$ and $z_{ld}$
are bounded by a constant times
$\max(z_{lw_1},z_{lw_2})$, and this bounds the full
$Q$ by the basis formula. Choose $w$ to attain that
maximum. The argument after (5) and §§3–4 now apply.
For other nested pairs the small wrong-height estimate
still holds, but this proof need not bound the full
height on the moving row.

Run `python -B verify_o8_full_height.py` for the finite
affine, opposite-sign and run accounting checks.
These are tests of the inequalities, without numerical
claims about step thresholds or the existence of
nonconvergent trajectories.
