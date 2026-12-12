# O8 — a lower bound on the size at entry into fixed masks

Consider the original simultaneous iteration at width two,
$L\ge4$, positive diversity and sufficiently small fixed
step $\eta$. Suppose that from some time $n$ onward the
two surviving rows have fixed training masks, neither
readout vanishes at finite times and both readouts change
sign infinitely often. Put
\[
   Z_t=\max_{j,i}[u_{j,t}\cdot x_i]_+,\qquad
   A_t^2=\sum_j a_{j,t}^2,\qquad
   N_t^2=A_t^2+\sum_j\|u_{j,t}\|^2 .
\]
Define the squared scales
\[
        S_0(\eta)=\eta^{-3}\log(1/\eta),\qquad
        S_1(\eta)=\eta^{-19/6}.
\]

**Theorem.** Unless the parameters converge to a finite
balanced zero-readout endpoint, at **every** $t\ge n$
\[
                        1+A_t^2+Z_t^2\ge c S_0(\eta).          \tag{1}
\]
For nonnested masks one can replace $S_0$ by $S_1$.
The positive constants and step thresholds depend on the
data alone. There is no initial bound on inactive depths.
The inequality concerns the state **before any further
growth**, even if the next reversal is arbitrarily late.

For example, for each fixed $D>0$ the probability under
the original Gaussian law that both readouts reverse
infinitely often and both surviving masks stay fixed
from some time at most $D/\eta^2$ is bounded by
\[
             16\exp\big(-c_D S_0(\eta)/\sigma^2\big),          \tag{2}
\]
with $S_1$ available for nonnested masks. This is an
unconditional probability of the specified trajectory
class, not a conditional probability given stabilization
of the masks. Section 4 allows a longer transient as well.

## 1. Uniform costs after a reset

Reset at the proposed time $t$. All subsequent indices
in §§1–3 start here. Use the notation of
[the excursion theorem](CLOCK-EXCURSIONS.md), in particular
$f_j=|a_j|R_j$, $D_2(T)=\sum_{k<T,j} f_{j,k}^2$,
$d_k=\Delta\theta_k/\eta$ with readout part $g_k$,
and $B=2L+1$. Project the hidden vector of row $j$
onto the span of the inputs in its mask by $\Pi_j$.
The perpendicular component stays constant. Write
\[
 M=1+A_0^2+Z_0^2,\qquad
 U_k=A_k^2+\sum_j\|\Pi_j u_{j,k}\|^2,\qquad
 U_*=\max_{k\le T} U_k,\qquad
 J_j=\|\Pi_j u_j\|^2-a_j^2 .
\]
By the finite choice of bases in the active spans,
$U_0\le CM$. Also $Z_k^2\le B^2 U_k$. Keep all
actual preactivation signs when using the mask geometry.
Only the norm estimates use projections.

At a reversal of one row,
$|a_j'|\le\eta B\|\Pi_j u_j\|$ and
$\|\Pi_j u_j'\|\ge(1-\eta^2B^2)\|\Pi_j u_j\|$.
Thus the projected squared norm of that row just after
the reversal is at most twice its new $J_j$ for small
step. On every sign run, **including the initial one
of each row separately**, the
[remaining-run estimate](RECIPROCAL-HEIGHTS.md#1-every-remaining-part-of-a-sign-run)
bounds the maximum pre-step readout and the total
hidden motion by a constant times the largest wrong
activation at the start of the run. The next reversal
exists even when it is beyond the horizon. Hence
\[
           U_*\le CM+C\sum_j\max_{k\le T}(J_{j,k})_+ .         \tag{3}
\]
On a first run the sum of $f_j^2$ and of $g_j^2$
on that row is at most $CM/\eta^2$. For the former
use $\max f_j\le C\sqrt M$ and
$\eta\sum f_j\le C\sqrt M$. For the latter use the
run estimate for squared readout jumps, adding the
exit jump of size at most $C\eta\sqrt M$ by the
pre-step projected norm. These bounds charge only the
individual row. In particular there is no wait until
**both** rows have reversed.

The exact increment
$\Delta J_j=\eta^2(\|a_j H_j\|^2-g_j^2)$ with
$H_j=\sum_{i\in I_j} y_i\beta_i x_i$ and
$J_j'\ge(1-\eta^2\|H_j\|^2)J_j$ give
\[
     U_*\le C(M+\eta^2D_2),\qquad
     \sum_{k<T}\|d_k\|^2\le C(M/\eta^2+D_2).                  \tag{4}
\]
Here and below $D_2$ without argument refers to $T$.
For the second bound use $J_{j,k}\ge\min(J_{j,0},0)$.

## 2. The initial term in the residual estimates

It is essential to control the initial terms in the
previous proofs uniformly as the reset varies. Write
$D^*=M/\eta^2+D_2$. For the normalized improvement
$\Psi=-K^{-1}\log(e^{K\ell}-1)$ of the active union,
the bound on the absolute margins is $C U_*$.
The product inequality for $K\ge1/\min_i\omega_i$
gives $\Psi\le C U_*$. Also $\Psi\ge-\ell$ and
$\ell\le C(1+U_*)$. Thus the maximum rise of $\Psi$
is at most $C\eta^2 D^*$ by (4).
In the [variable-mesh square estimate](FIXED-MASK-RESIDUAL-TIME.md#2-a-variable-mesh-square-identity)
take clock width $N=c_0/\eta$. Its right side is at
most $C(ND^*+N^2\eta D^*)\le C N D^*$.
The [time-pair proof](FIXED-MASK-RESIDUAL-TIME.md#4-positive-row-sums-and-time-pairs)
and [bin calculation](RECIPROCAL-HEIGHTS.md#2-a-residual-time-partition)
therefore give $\sum B_J\le C D^*$ for single bins
and for the triples of the excursion proof, including
the squared readout derivatives by (4). Parameter
differences here are unchanged under projection.
The first and last bins, or an entire short horizon,
cost at most $C N U_*\le C(M/\eta+\eta D_2)$ in
$f_j^2$ weight.

Consequently for any fixed $\epsilon>0$ the discards
in [clock excursions](CLOCK-EXCURSIONS.md#1-a-segment-on-both-sides-of-the-tested-state)
cost at most $C_\epsilon M/\eta^2+\epsilon D_2$
in total at small step. Indeed the two thresholds there
multiply the bin sum by arbitrarily small constants in
succession. On every retained pair, writing $a=|a_{j,k}|$
and $r=R_{j,k}$, that proof and the wrong-height estimate give
\[
       \eta r a^2\ge c\log(1/\eta),\qquad
                  Z_{l,k}\ge c a/(\eta r),\quad l=3-j .       \tag{5}
\]
For the latter, at the selected state the largest
wrong height is at least $c a$ by the sign-run bound.
At a typical state inside the excursion this height
has changed by at most $C\eta ar$ and all tested
margins are positive. The other readout has magnitude
at most $C\eta ar$ and the tested one at least $a/2$.
The necessary partner gate there is at least
$c a/(\eta r)$. Its change back to the center also
costs at most $C\eta ar$.

By (5) every retained pair has $U_k\ge c S_0(\eta)$
since $r\le1$. If $D_2$ diverges, take the first
horizon ending immediately **after** the first pre-step
with $U_k\ge c S_0$. Such a step must exist by the discard
estimate with $\epsilon=1/2$. Apply the discard estimate
again to the horizon **ending at state $k$**, with
pre-steps strictly before $k$. There are no retained pairs
on that shorter horizon, irrespective of how the bins
change with its end. Thus $D_2(k)\le C M/\eta^2$,
also valid if $k=0$. Apply (4) up to and including state
$k$ to obtain $c S_0\le U_k\le CM$. This proves (1)
by [the finite energy implication](RESIDUAL-PERSISTENCE.md#4-what-a-nonconvergent-reversing-pair-would-require).

## 3. Uniform initial terms for the power estimate

For nonnested masks assume $D_2$ diverges. The
[hinge test](HINGE-MASKS.md#1-why-a-second-orientation-test-is-needed)
then gives $R\ge\omega_*/2$ throughout. With
$\lambda=\eta^{1/3}$ we claim
\[
       U_*\le C(M+\eta^2\lambda D_2),\qquad
       \sum_{k<T,h}|\pi_{h,k}|(f_{h,k}^2+g_{h,k}^2)
                               \le C(M/\eta^2+\lambda D_2),   \tag{6}
\]
where $\pi_h=(J_h+J_h')/(\|J\|+\|J'\|)$, zero for
zero denominator. Unlike the reset used in
[the power estimate](POWER-PULSES.md#1-a-quantitative-projected-imbalance-estimate),
$J_h$ may be negative at first.

Here are details to apply that calculation. Use its
single bins with (4) and §2 above. A short horizon
costs $C(M/\eta+\eta D_2)$ in $f_h^2$. The two
fractional discards in §1.1 there cost $C\lambda D^*$.
In the run discard of §1.2 use the actual preactivation
signs and the projected comparison at the selected
partner, which has $J_l\ge Z_l^2/(2B^2)$ by (8)
there, regardless of its prior signs. Runs ending
before $T$ cost $C\lambda\sum\|g\|^2\le C\lambda D^*$.
The unfinished runs cost at most
$C\eta U_*/\lambda^2\le C(M/\eta^2+\lambda D_2)$
by (4). In the remaining weighted sum we still have
$|\pi_j|\le C Z_j^2/Z_l^2$ at selected pairs since
$|a_j|\le C Z_j$ by the sign-run bound, and the next
projected state of row $j$ is bounded by $C Z_j$
in norm. Thus the same sum of $r^2$ in a bin gives
$C\lambda D^*$ for the remaining weighted $f_j^2$.

Every negative $\pi_h$ is on the initial run of its
own row, including possibly its exit step, since after
the first reversal $J_h\ge0$ persists. Its entire charge
against $g_h^2$ is at most $CM/\eta^2$ by §1. The
exact telescope
\[
    \|J'\|-\|J\|=\eta^2\sum_h\pi_h(\|a_h H_h\|^2-g_h^2)
\]
now bounds the remaining positive weights on $g_h^2$
by summing, and bounds the total positive increments
of $\|J\|$ by $C(M+\eta^2\lambda D_2)$. Apply (3)
to finish (6).

For the local power bound use the same fixed allowances
as in [the localization proof](POWER-PULSES.md#2-localizing-the-small-partner-derivative).
The cost of (9) there and the full-height restriction
at the center is at most $C_\epsilon M/\eta^2+\epsilon D_2$
for any prescribed allowance. Indeed §2 handles the
triples. For the full-height restriction repeat the
run discard of [the height estimate](FULL-HEIGHT-AT-REVERSAL.md#3-charging-a-bad-sign-run-once)
with a large **fixed** threshold multiplier. Its charges
are at most an arbitrarily small multiple of
$\sum\|g\|^2$ plus $C_\epsilon\eta U_*$ for the final
runs. Use (4). On the resulting excursions
$\pi_l\ge c$ throughout as in that localization proof.
In checking its denominator one may use
$|J_j|\le C Z_j^2$ even on an initial run, by §1.

To require $\sum_{\mathcal I}g_l^2\le C_\epsilon\lambda f^2$
we sum on boundedly overlapping excursions and divide
the second bound of (6) by $C_\epsilon\lambda$.
This is the one additional loss of $1/\lambda$ on
the initial term. The velocity and crossing arguments
of [§§3–5 of the power proof](POWER-PULSES.md#3-a-bound-on-how-quickly-the-hidden-velocity-can-grow)
are local, with no horizon charges. Thus except for
weight $CM/(\eta^2\lambda)+D_2/2$ we have both (5)
and $\eta r a^2\ge c\eta^{-1/6}$, fixing all the
allowances to sum to at most $1/2$. Every such pair
requires
\[
         U_k\ge c\,a^2/(\eta^2 r^2)
                 \ge c\,\eta^{-19/6}r^{-3}\ge c S_1(\eta).
\]
Apply the first-crossing argument of §2 with $S_1$.
Up to the first such state the earlier weight is
at most $CM/(\eta^2\lambda)$. The improved historical
bound in (6) cancels this loss and gives $M\ge c S_1$.

## 4. A transient of arbitrary masks

Return to the original time and allow arbitrary changes
of masks before $n$. The exact radial identity and
$\|d_k\|^2\le B^2 N_k^2$ imply
\[
 N_{k+1}^2\le (1+B^2\eta^2)N_k^2+4\eta/e,\qquad
 N_n^2\le e^{B^2\eta^2 n}
                   \left(N_0^2+\frac{4}{e B^2\eta}\right).
\]
Indeed the linear term in the squared norm increment
is $4\eta\sum_i\beta_i m_i\le4\eta/e$. This uses the
actual gates at the pre-step, including zero gates.

Let $S$ be the appropriate scale in (1). For the event
in (2), [finite endpoint exclusion](ZERO-DIVERSITY-FINITE-DECISION.md#52-any-finite-limit-with-an-eventual-nonempty-fixed-mask-has-a-null-basin)
and the finite-time null-set argument there allow us
to assume divergence of $D_2$ and nonzero readouts.
If $n\le n_*$, then $1+B^2 N_n^2\ge c S$. Consequently
\[
 N_0^2\ge c' S e^{-B^2\eta^2 n_*}-\frac{4}{e B^2\eta}
\]
at small step. This one lower bound works for all the
possible reset times, with no union cost. In eight
independent Gaussian coordinates
$\mathbb E\exp(N_0^2/(4\sigma^2))=16$ by direct
integration. Taking $n_*=D/\eta^2$ and applying Markov's
inequality proves (2). More generally for
$n_*=\alpha\eta^{-2}\log(1/\eta)$ with $0<\alpha<2/B^2$
the same argument gives $16\exp(-c_\alpha \eta^{B^2\alpha}S/\sigma^2)$.

These bounds say nothing about the probability of masks
continuing to change beyond the allowed transient. Even
for fixed masks the Gaussian tail bound is positive at
fixed step. The full ordinary probe limit remains open.

## 5. Finite checks

Run `python -B verify_o8_fixed_mask_entry.py`. On rational
projected updates the replay checked 8,160 row steps,
including 1,696 negative telescope weights, 458 strict
reversals and 23 runs with different first reversal
times. The drives in these checks are prescribed. On
actual simultaneous logistic iterations it checked
2,016 transient steps including 620 mask changes. The
tests cover the local identities and norm bounds.
They do not estimate the unknown constants or infer
the infinite-time conclusion from a finite trajectory.
