# O8 — a polynomial step condition at an arbitrary activation cap

Consider simultaneous logistic descent at any fixed finite width
$m$, length $L\ge4$ and diversity $0<\varepsilon\le1$. As in
[the coupled update](MULTI-LIVE-BOUNDED-CONVERGENCE.md#2-a-common-direction-for-the-coupled-network-on-a-short-block),
write $B=2L+1$, $v=(0,-1,1)$,
$z_{ji}=[u_j\cdot x_i]_+$, $f_i=\sum_j a_j z_{ji}$,
$m_i=y_i f_i$, $\beta_i=\omega_i/(1+\exp m_i)$,
$\omega_*=\min_i\omega_i>0$,
\[
  g_j=\sum_i y_i\beta_i z_{ji},\quad
  R_j=\sum_{i:z_{ji}>0}\beta_i,\quad
  h_j=\sum_{i:z_{ji}>0}y_i\beta_i x_i,\qquad
  \Delta a_j=\eta g_j,\quad\Delta u_j=\eta a_j h_j .
\]
In particular $R_j\le v\cdot h_j\le L R_j$ and
$\|h_j\|\le B R_j$. All constants here can depend on the
fixed data and width. Freeze training-dead units as in the
original update.

**Theorem.** On any finite segment of $n$ steps, including
its two endpoint states, suppose
\[
           \|a\|\le H,\qquad \max_{j,i}z_{ji}\le H,\qquad H\ge1 .
\]
There exist constants $c,C>0$ independent of this cap and
initial state such that
\[
   0<\eta\le c H^{-38}\quad\Longrightarrow\quad
   \eta \sum_{k<n}\left(\|g_k\|^2+\sum_j a_{j,k}^2R_{j,k}\right)
                              \le C H^6 .                        \tag{1}
\]
In fact the term for $g$ alone costs at most $C H^2$.
There is no bound on negative gate depths. The bound also
holds through arbitrary deaths. On a tail in this rectangle
at this step all survivors converge to finite balanced
zero-readout endpoints. At width two, §6 deduces a stretched
exponential bound for the Gaussian selection problem.

The obstacle in using the minimum residual in a bounded-region
proof is its exponential dependence on $H^2$. We use two
estimates instead. A geometric estimate controls how long
a row can keep moving using only gates near zero. A separate
partition of time for each row allows arbitrarily long gaps
between steps of substantial residual. All partitions use
the actual simultaneous trajectory.

## 1. Displacement from small active heights

We use a finite-dimensional observation. Let $u_0,\ldots,u_n$
have steps in the span of a chosen subset $S_k$ of a fixed
finite input set, plus errors $e_k$. Suppose for $i\in S_k$
the absolute value of the input functional on **both** ends
of step $k$ is at most $d$. Then
\[
             \|u_n-u_0\|\le C\left(d+\sum_{k<n}\|e_k\|\right).  \tag{2}
\]
Indeed induct on the dimension of the span $V$ of all the
chosen subsets. Dimension zero is immediate. Select a
basis in order of first appearance, inserting simultaneous
inputs in any order. Before the step where each basis member
is chosen the prefix has smaller span, hence bounded
displacement by induction. Each basis functional at the
starting vector is therefore at most the right side of (2)
in absolute value after a constant change. Thus the starting
projection on $V$ has such a bound, since the finite input set
admits only finitely many bases. Reverse the steps to bound the
ending projection, possibly with a different basis. The
orthogonal displacement costs only the errors. This proves
(2) and extends the [span observation](TWO-REVERSERS-LARGE-READOUTS.md#51-historical-maxima)
to perturbed steps.

Omit time subscripts inside sums unless needed. All sums over
time in what follows are over the $n$ pre-step states. Define
\[
 \begin{split}
 Q&=\sum_k\|g\|^2,\qquad D=\sum_{k,j}a_j^2 R_j,\qquad
 P=\sum_{k,i:m_i>1}\beta_i,\\
 D_*&=\sum_{k,j} a_j^2
       \sum_{i:m_i\le1,\ z_{ji}>0,\ z_{ji}\ge\gamma |a_j|}\beta_i ,
 \qquad 0<\gamma\le1 .
 \end{split}
\]
Here $Q$ is a scalar sum, unrelated to the endpoint Gram
matrix used later. Call the terms of $D_*$ deep and the
terms with margin greater than one light. We first show
\[
 D\le C\left(D_*+H^2P+
                \gamma\left(H^2/\eta+\sum_{k,j}|a_j g_j|\right)\right)
                       \qquad(\eta\le\gamma).                   \tag{3}
\]

Fix a row and begin a band at a nonzero readout of magnitude
$M$. Stop just after the first step leaving the same-sign range
$[M/2,2M]$ in magnitude or at the horizon. Restart at the
next state (the endpoint of the last step), skipping any
zero pre-step readouts, which cost nothing in $D$.
On a band all pre-step signs agree. The separator implies
\[
 \sum_{\rm band}\eta |a_j|R_j
                   \le\sqrt2\,\|u_{j,\rm end}-u_{j,\rm start}\|.
\]
In (2) use only the active inputs with $m_i\le1$ and
$z_{ji}<\gamma|a_j|$. Both endpoint functionals are
$O(\gamma M)$ since the one-step hidden motion is at most
$2B\eta M$. The remaining errors have norms bounded by
$B\eta |a_j|$ times the active residual on the complementary
inputs, all of which are light or deep. Multiply (2) by
$2\sqrt2 M/\eta$ and use $M\le 2|a_j|$ at the pre-step states.
The band's contribution to $D$ costs at most a constant times
its light and deep contributions plus $C\gamma M^2/\eta$.

Each completed exit pays $M^2\le4\sum_{\rm band}|a_j\Delta a_j|$,
since total variation is at least $M/2$ including the exit step.
There is at most one remaining band per row, with $M^2\le H^2$.
This proves (3), including jumps across zero.

## 2. Using a truncated readout square

Write $\ell=\omega_* /(1+e)$, so a margin at most one
has residual at least $\ell$. On a row with such an active
input $|a_j g_j|\le(a_j^2R_j/\ell+g_j^2)/2$. Otherwise
$|a_j g_j|\le H^2\sum_{i:m_i>1}\beta_i$. Hence
\[
                  \sum_{k,j}|a_j g_j|\le C(D+Q+H^2P).         \tag{4}
\]

Put $h=1/(4mH)$ and use the convex function
$W(a)=\sum_j(a_j^2-h^2)_+$. At a step call a row large
when $|a_j|>h$. The convexity inequality at the old state
gives
\[
            W(a')-W(a)\ge 2\eta\sum_{j\ {\rm large}}a_j g_j .
\]
For a light input the large rows' joint margin is at least
$3/4$ since omitted logits total at most $1/4$ in absolute
value. For $m_i\le1$, a large row's negative contribution
in absolute value before multiplication by $\beta_i$ is
bounded by $\gamma a_j^2$ on shallow gates, and by
$H |a_j|\le4m H^2 a_j^2$ on deep gates. Thus
\[
                      P\le C(H^2/\eta+H^2D_*+\gamma D).        \tag{5}
\]
This retains the full margin when two large readouts almost
cancel. Combining (3)–(5), take $\gamma=c_0 H^{-2}$ for a
sufficiently small data constant $c_0>0$. Absorbing the
$C(1+H^2)\gamma D$ terms gives
\[
                      D\le C_0 H^4(1/\eta+D_*+Q).              \tag{6}
\]
This step costs polynomial factors only. No use of the
smallest positive residual along a particular path was made.

## 3. A hidden gain estimate with a separate clock for each row

Write $G$ for the improvement over loss $\log2$. Define the
actual hidden contribution at a step, keeping the old residuals,
by
\[
              W_{j,k}=a_{j,k}\sum_i y_i\beta_{i,k}
                                        (z_{ji,k+1}-z_{ji,k}).
\]
In particular $|W_{j,k}|\le B^2\eta a_{j,k}^2 R_{j,k}$.
For $0<t<\ell/4$ put $T=\lceil C_1 t^{-7}\rceil$,
with a sufficiently large fixed $C_1$. We claim that if
\[
          \eta H^2 T\le c_1 t^2,\qquad
          \eta T\le c_1\gamma,                               \tag{7}
\]
then
\[
 \eta^{-1}\sum_{j,k} W_{j,k}
       \ge c_2 D_*-C_2 t D-C_2\eta^2 T^2 t^{-4}Q-C_2 T H^2 . \tag{8}
\]
The constants $c_1,c_2,C_2$ are independent of $H,t,\gamma$.
We use the rank-three length estimate
[(2) of the growing-ball proof](GROWING-GAUSSIAN-BALLS.md#1-a-length-estimate-with-rank-in-place-of-gate-count).

Fix one row and call a **vertex** quiet when $R_j<t$.
Include time $n$ in this test. Partition steps as follows.

* Between consecutive quiet vertices at distance at most $T$
  keep the entire interval as a short block.
* For a gap of length greater than $T$, divide the steps into
  blocks of lengths between $T$ and $2T$, with possibly one
  quiet pre-step at the very beginning of the first block.
  All remaining pre-steps have $R_j\ge t$. Call these long
  blocks.
* Treat the portions before the first and after the last quiet
  vertex the same way if their lengths are at least $T$.
  Otherwise set them aside. If there are no quiet vertices,
  apply this convention to the entire segment.

The set-aside cost, including the desired deep gains, is
$O(TH^2)$ per row after division by $\eta$. For each other
block take $M$ the largest pre-step $|a_j|$ on that block.
Zero $M$ costs nothing. Fix a small constant $\epsilon>0$.
If any two pre-step readouts differ by more than
$\epsilon t^2 M$, Cauchy–Schwarz gives
\[
     \sum_{\rm block} a_j^2 R_j\le 2T M^2
                   \le C\eta^2 T^2 t^{-4}\sum_{\rm block} g_j^2 .
\]
Charge both the possible loss and the deep gains on such
blocks to the $Q$ term in (8).

On every remaining block the pre-step magnitudes are at
least $M/2$ and all signs agree. Across any such block every
residual varies by at most $C\eta H^2 T$ since
$\|\Delta a\|\le C\eta H$, $\|\Delta u\|\le B\eta H$,
all rectified values are at most $H$ and the sigmoid is
Lipschitz. The variation in any gate functional of the
row is at most $2B^2\eta T M$. Hence if some pre-step
contains a deep input, that input is active and has residual
at least $\ell/2$ at every vertex in the block by (7),
including the endpoint. In particular a short block has
no deep contribution.

### Short blocks

Freeze $a_j$ and $\beta_i$ at the first vertex. By (7) and
the pre-step comparison their products change by at most
$C(\epsilon+c_1)t^2 M$ per input from those frozen values.
The error in the hidden gain on the whole block divided by
$\eta$ is at most $C(\epsilon+c_1)t^2 M^2\sum R_j$, since
$|\Delta z_{ji}|\le B^2\eta |a_j| R_j$. The frozen expression
telescopes. A gate which is zero at both ends contributes
**exactly zero** to that expression, even if its residual is
large and it changes many times in between. Any gate active
at one end has frozen residual at most $t+C\eta H^2 T\le2t$
because both ends are quiet. Its net change is at most
$B^2\eta M\sum R_j$. The total lower bound is therefore
$-Ct\sum a_j^2R_j$ in the scaled units of (8).
This is why no error per short block or per activation is needed.

### Long blocks

Omit the possible initial quiet step temporarily, at absolute
cost at most $B^2 M^2$ in scaled units. For the other
$l\ge T-1$ steps freeze the residuals at the start of this
portion and use the common sign $s$ of the row. With $w$
a hidden vector, use
\[
    F(w)=s\sum_i y_i\beta_{i,\rm start}[x_i\cdot w]_+,\qquad
                          w_k=u_{j,k}/(\eta M).
\]
The normalized steps have norms at most $B$, and their
projection on $s v/\sqrt2$ is at least
$1/(\sqrt2 B)$ times their norm and at least $t/(2\sqrt2)$.
Their distance to the frozen gradient on the current mask
is at most $C(\epsilon+c_1)t^2$. Use the length estimate with
$d=t/4$ and $\rho=1/(\sqrt2 B)$. The frozen gain is at least
\[
                   k_1 t^2 l-C_3 t^{-5}.
\]
If there is any deep contribution we may instead take
$d=\ell/8$, by persistence throughout the block. Then the
gain is at least $k_2 l-C_4$ with $k_2>0$ fixed.
The scaled actual gain divided by $M^2$ differs from the
frozen one by at most $C(\epsilon+c_1)t^2 l$, using the
same product estimate as for short blocks with the frozen
readout now $s M$. Fix $\epsilon,c_1$ small enough first,
then $C_1$ large enough to absorb the endpoint costs and
the omitted step. In particular $t^2(T-1)$ dominates $t^{-5}$
with an arbitrarily large fixed factor. We obtain nonnegative
gain in all cases, and gain at least $c_2$ times the block's
deep sum if present since that sum is at most $2T M^2$.
Adding all rows and blocks proves (8).

## 4. Summing the simultaneous steps

Expanding each logit increment with the old readout and
old activation gives
\[
 \frac{G_n-G_0}{\eta}
   \ge Q+\eta^{-1}\sum_{j,k}W_{j,k}-C\eta H^2(Q+D).             \tag{9}
\]
Indeed the bilinear remainder per step is bounded by
$C\eta^2(\|g\|^2+\sum_j a_j^2R_j)$ by the activation
increment bound. The logistic second derivative is bounded,
and the squared logit change per input is at most
$C\eta^2 H^2(\|g\|^2+\sum_j a_j^2R_j)$ by the cap at both
ends and $R_j^2\le R_j$. No differentiability through a
gate change has been assumed.

Take $t=c_3 H^{-4}$ with $c_3>0$ sufficiently small after
fixing (6) and the uniform constants in (8). Then
$T\le C H^{28}$. Taking $\eta\le c H^{-38}$ with $c$
sufficiently small enforces (7), $\eta\le\gamma$ and
$\eta^2 T^2 t^{-4}$ arbitrarily small. Moreover the
coefficient $C(t+\eta H^2)$ of $D$ in the combined lower
bound times $C_0 H^4$ can be made smaller than
$\min(1,c_2)/4$. Thus (6), (8), (9) imply
\[
          Q+D_*\le C\big(|G_n-G_0|/\eta+1/\eta+T H^2\big)
\]
after a fixed rescaling of constants, or directly
$Q+D_*\le C H^2/\eta$ using $|G_n-G_0|\le C H^2$ and
$\eta T\le1$ before rescaling. Substitution into (6)
proves (1).

At fixed step and fixed cap on a tail, apply (1) to ever
longer finite horizons. Every live row has a positive
trajectory-dependent lower bound on $R_j$ since the logits
are bounded. Thus after the last death the surviving readouts
are square summable. The [cluster-point argument](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
gives actual convergence and balance, using the exact
imbalance identity. A global lower bound independent of the
cap was unnecessary.

## 5. Width two and growing initial caps

For an absolutely continuous initialization discard the null
sets of finite-time readout zeros and training gate ties as
in [the finite-time argument](ZERO-DIVERSITY-FINITE-DECISION.md).
Choose the step sufficiently small for the fixed-data
[large-record escape lemma](INITIAL-CAP-WIDTH-TWO.md#1-a-forced-escape-alternative-at-any-positive-diversity).
There is a data constant $d_0>0$ such that we can now take
\[
             D_0=d_0\eta^{-1/38},\qquad
                \|a_0\|\le D_0,\quad Z_0\le D_0,\quad
                         Z=\max_{ji}z_{ji} .                    \tag{10}
\]
Negative depths need no bound. While both units live put
$M=3(D_0+1)$ and $K_0=8C_{\rm proj}$ with the constant
of [the active gate projection estimate](TWO-REVERSERS-LARGE-READOUTS.md#11-displacement-and-growth-of-active-gates).
Stop at the first $\|a\|\ge M$ or $Z\ge K_0 M$. On the stopped
path, including the endpoint, $\|a\|\le 2M$ and $Z\le2K_0 M$
by the one-step estimates. Take $H=2K_0 M$ and $d_0$ small
enough that $\eta H^{38}\le c$ for all sufficiently small
steps. This choice is possible since $K_0$ is fixed.

On every such prefix the imbalance of each unit increases
by at most $B^2\eta^2 D\le C\eta H^6=o(1)$ by (1).
Thus each hidden squared norm increases by at most $4M^2+1$
for small enough steps. The cited projection estimate gives
$Z\le C_{\rm proj}(D_0+\sqrt{4M^2+1})<K_0 M$. A stop with
both units still live must therefore be a strict increase
to a readout norm above the escape threshold, with
$Z\le K_0\|a\|$. If both survive, this gives an unbounded
unit of eventually fixed sign. If no stop or death occurs,
(1) forces convergence. In the latter case the norm of
the step-scaled limiting activation Gram matrix is at most
$\eta H^2/2=O(\eta^{18/19})$.

## 6. Selection under the original Gaussian law

Use the three alternative ranges
\[
   (L,\varepsilon)\in\{4\}\times(0,28/55)
    \ \cup\ \{5\}\times(0,110/239)
    \ \cup\ \{6\}\times(0,16/37).
\]
At width two for all sufficiently small fixed steps,
the strict probe indicator $V_k$ is almost surely eventually
constant on (10) under any absolutely continuous initialization.
Indeed at a death and in the escape case apply
[the width-two verdict proof](INITIAL-CAP-WIDTH-TWO.md#2-an-initial-cap-limit).
For a convergent pair use [the small-curvature result](NEARLY-SINGULAR-PAIR.md)
and [the disjoint result](DISJOINT-PAIR-SCALES.md) at fixed
cutoffs since the last norm bound tends to zero. The verdict
with two survivors is zero up to a null set in both convergent
and escape cases. The same argument applies on ever entering
(10) with two live units by finite-time absolute continuity.

For the independent Gaussian initialization of scale $\sigma>0$,
let $P_S$ be the [positive stopping sum](INITIAL-CAP-WIDTH-TWO.md#3-probability-by-finite-stopping-events)
at the actual step, with no initial cap in that sum.
Write $q_\eta(k)=\Pr(V_k=1)$. Then
\[
 \begin{split}
 P_S &\le \liminf_k q_\eta(k)\le\limsup_k q_\eta(k)
                                       \le P_S+E_\eta,\\
 \Pr(V_k\text{ does not stabilize})&\le E_\eta,\qquad
 E_\eta=(1+2L^2)\exp\left(-\frac{d_0^2}{2B^2\sigma^2}
                                                  \eta^{-1/19}\right).
 \end{split}                                                     \tag{11}
\]
The stopping verdict is correct whenever it fires. On (10)
the positive event is exactly eventual positivity off a null
set by the same stopping proof. The tail for $\|a_0\|$ is
$\exp(-D_0^2/(2\sigma^2))$. Each initial preactivation has
variance at most $B^2\sigma^2$, so the Gaussian one-sided
bound and a union over $2L^2$ inputs and rows give (11).
One may also use the smaller probability of never stopping
and never entering (10) with both units live.

This improves the [previous power bound](GROWING-GAUSSIAN-BALLS.md)
to a stretched exponential. It does not show that the error is
zero at a fixed step or give a stopping-time tail. The
sufficient step and $d_0$ for (11) are not evaluated here.

## 7. Checks

Independent AI review covered the cap dependence, endpoint
persistence, row partitions and probability quantifiers.
Run `python -B verify_o8_polynomial_cap.py`. The replay checks
the partition on 12,282 binary strings and block-length
choices, and exact power comparisons for (7) and absorption.
On 3,780 simulated steps including 101 with switching it
tested the truncated-square, hidden-increment and loss
inequalities. The simulation uses a convenient fixed step
to test those finite inequalities only. It does not establish
a numerical sufficient step for the theorem.
