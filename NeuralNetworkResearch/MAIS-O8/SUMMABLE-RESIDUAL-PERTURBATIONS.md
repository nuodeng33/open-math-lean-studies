# O8 — allowing summable changes of the residuals from bounded companions

Use the notation of [outside-logit forcing](OUTSIDE-LOGIT-FORCING.md),
abbreviated O, and its parent
[the forcing proof](FORCED-REVERSAL-BUDGET.md), abbreviated F.
We compare residuals at each **actual vertex**, without
running an auxiliary trajectory.

Let $l$ be a chosen sequence of outside training logits.
The reference residual at the current row state is
\[
       \beta_i^\circ=\omega_i/(1+\exp(y_i(l_i+a[z_i]_+))).
\]
The actual update uses arbitrary positive $\beta_i\le\omega_i$.
Assume $d_k=\sum_i|\beta_i-\beta_i^\circ|$ is summable.
The row reverses infinitely often with no vertex readout
zeros. Then for sufficiently small fixed positive step
\[
 \max_{j\le n} X_j\le C_{\rm init}+C\eta^2\sum_{k<n}
       \left(\sum_i\beta_{i,k}|l_{i,k}|+
                    \frac{\|\Delta l_k\|_\infty}{\eta}\right). \tag{1}
\]
Here $X=\|u\|^2+a^2$. In particular the logit charge
uses the **actual** residual weights. The coefficient
$C$ and the step cutoff depend only on the data,
not on the sum of the errors.

## 1. A bound before absorption

Reset to a tail with $d_k\le\eta$, possible at each
fixed step. Call the expression in parentheses in (1)
$Z^0_k$ and set
\[
             Z=Z^0+(1+X)d,\qquad Q=(\Delta a)^2+\eta Z .
\]
We establish O (1) with this larger charge. All
movements and the variables $g,h,R$ in the actual
iteration use $\beta$, including in the time changes
and sign tests. Only the clipped potential $P$, its
optimizer and the hidden gain $J$ of F §4 are defined
using $\mathcal L$ and the reference $l$, thus using
$\beta^\circ$ for evaluations at the current vertex.
The potential comparisons below use the **fixed**
penalty of F §5.1.

### Large readouts

In O §1 the segment inequalities (2) are unchanged
because they use only actual weighted logits. A wrong
input with $A z_i>|l_i|$ now has residual at least
$\omega_*/2-\eta\ge\omega_*/4$. Therefore the window
proof of O (4) holds with $\epsilon<\omega_*/8$.
The same reduction of a constant applies to the lower
bound on $R$ on stretches with $W>\rho M$. The upper
bound on matched signed increments in O (3) can be
replaced by $C\delta M+4t/M$. In fact on the terms
$Az_i\le2|l_i|$ use the actual logit charge. On the
remaining matching terms the reference contribution
is at most $4/M$ per unit time and the additional
absolute derivative is at most
\[
                 B\sqrt X d\le 2B X d/M\le 2B Z/M
\]
since $A\ge M/2$. On the high wrong stretches,
the group of large matching gates in $\mathcal D$
has residual sum at most $e^{-bM^2/4}+\eta$. This
is small enough for the absorption by $D/(2C_1)$
on choosing $M_0$ large and the step small. Thus
the same segment and marked-interval proofs apply,
with data constants enlarged. The displacement estimate
uses nonnegative weights and no logistic identities.

### One-step envelope

Let $g^\circ=\sum_i y_i\beta_i^\circ[z_i]_+$.
On an unmarked step $A,A'\le H$ and
$|g^\circ-g|\le B\sqrt X d$. Use the same $J$ as
above, evaluating along the actual hidden increment.
F (14) and the bound on $|\hat b-a|$ apply with
$g^\circ$. In particular in the lower bound on
$P'-P$ before F (15) the difference of hidden gains
costs at most
\[
 C\eta\left((1+H/2) A R|g^\circ|/\sqrt\lambda+
                                      \eta H^2 A^2R^2\right)
\]
for the fixed penalty $\lambda\ge1$. This follows
by integrating the reference derivatives along the
same segment with $\|\Delta u\|\le B\eta A R$.
For the change of center the extra term of unknown
sign is bounded by
\[
     \lambda\eta|\hat b-a|\,|g-g^\circ|
     \le \eta |g^\circ| B\sqrt X d\le C\eta X d .
\]
Indeed $(\hat b-a)g^\circ\ge0$ by optimality. In the
hidden gain error we can replace $|g^\circ|$ by $|g|$
at cost at most $C\eta(1+X)d$ since $A\le H$.
The change of reference offset costs at most
$2\|\Delta l\|_\infty$. Multiply by $K\eta$ in the
potential $V$. After division by $\eta^2$ all extra
charges are at most $C_K Z$. Thus F (13) still holds
with a larger constant, with $|J|\le\eta B^2 A^2 R$
from Lipschitz continuity. Use the same fixed choices
of $\lambda$ large and the step small as in F §5.1.

For F (15) use the lower bound $\omega_*/4$ for a
wrong $Az_i>|l_i|$, and the actual $Z$ bound otherwise
as in O. F (16) follows.

### Complete blocks

In F §4 choose $r=\omega_*/(2(1+\exp(2)))$ in the
definition of light steps and use this value in (12)
and all subsequent choices. This still gives the
required strict inequalities. On a light step every
active input has reference margin greater than two,
since $\beta^\circ_i\le R+\eta<2r$ for small step.
The pointwise dichotomy with $Az_i>|l_i|$ in O §2
now gives the same two block contradictions with
actual $R$ and $\ell_0=\omega_*/4$.

To verify the compactness step explicitly, on violating
blocks $S=\sum R\to\infty$, $\eta S\to0$, the estimates
(18)–(20) of F hold by the preceding one-step bounds.
For each finite limiting offset the reference residual
therefore converges uniformly to the constant used in
F §4.3. Its actual vertex residual has the same uniform
limit since $d\le\eta$. For indices with divergent
offset, their combined actual pre-step residuals have
sum $o(S)$ by the actual charge in $Z$. In the reference
hidden gain their integrated effect after normalization
is at most
\[
        \frac C S\sum_k R_k
                  \big(e_k+d_k+C\eta M^2 R_k\big)=o(1),
\]
where $e_k$ is their combined actual residual and $M\le H$
the block maximum readout magnitude. Thus the telescoping
limit of $J$ and the category velocity projection
of F (23)–(24) both hold. In particular $M$ need not
have a positive lower bound. All light-step comparisons
of wrong contributions use actual weights multiplying
the reference logit magnitude and the same bound
$A[z_i]_+\le2|l_i|+O(\eta M^2S)$ from O. This proves
F (17) with the larger $Z$ and adjusted constants.

The marked-interval summation and the estimates at
reversal times in O §3 only need these conclusions
and the variation bound for $l$. They give
\[
                  \max_{j\le n} X_j
                \le C_{\rm init}+C\eta^2\sum_{k<n} Z_k .
\]
In these sums one may reset once more so that
$C\eta^2\sum^{\rm tail}d_k<1/2$. The previous prefix
is absorbed into the initial constant. Moving the term
in $\max_{j\le n} X_j$ to the left proves (1).

## 2. Application to an arbitrary number of bounded rows

**Theorem.** At any finite width and positive diversity,
for sufficiently small fixed steps, almost surely on
the event of an unbounded trajectory and **at most one
infinitely reversing readout**, there is an unbounded
fixed-sign row and the strict probe verdict stabilizes.
A negative unbounded fixed-sign row forces the probe to
minus infinity. Otherwise the verdict is positivity of
the frozen offset. No test has to succeed on the bounded
companions. In particular, if no row ever passes the
permanent tests and at most one readout reverses forever,
the entire trajectory is bounded.

Indeed remove dead rows. With no reverser the assertion
follows directly from [the results on bounded companions](INTERACTING-BOUNDED-SURVIVORS.md),
[the left endpoint](LEFTMOST-POSITIVE-RESIDUAL.md) and
[the tilted barrier](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md).
Otherwise take the sole reversing row as the controlled
one. Partition the others into unbounded fixed-sign
rows $V$ and bounded fixed-sign rows $B_0$.

Use the training logits of $V$ as $l$, ignoring $B_0$
**only in the reference**. For each $j\in B_0$ its signed
separator coordinate is eventually nondecreasing,
bounded, and has increments at least $\eta|a_j|R_j$.
Thus $\sum_k |a_{j,k}|R_{j,k}<\infty$ for the actual
active residuals $R_j$ at the fixed step. The total
omitted logits $b_i$ are uniformly bounded on this
trajectory, say by $D$. Since the log of the sigmoid
residual is 1-Lipschitz,
\[
 d_k\le e^D\sum_i\beta_i|b_i|
       \le C_{\rm path}\sum_{j\in B_0}|a_j| R_j .
\]
This gives the required summability with no bound
on $\sum|\Delta a_j|$ and no prescribed radius for
the companions. Dependence on that radius enters only
the reset and initial constant, not the step threshold.

Now $V$ locks. By (1) and the rowwise charges of
[one remaining row, §1](ONE-REMAINING-ROW.md#1-a-size-comparison-that-does-not-pool-the-residuals-first)
the reversing squared norm has historical maximum
at most $C_{\rm init}+C\eta\sum_{j\in V}t_j^2$.
In particular it is bounded when $V$ is empty.
On the unbounded event $V$ is therefore nonempty.
All other omitted norms are bounded, so (2) of that
note holds for the full complement of $V$.
Its §§2–4 need only that comparison and at most one
unbounded reversing row. They prove the stated result,
including the arbitrary relative scales of the
fixed-sign rows. Every unbounded fixed-sign row eventually
passes the [permanent tests](FINITE-ACTIVITY-TESTS.md).

The estimate does not handle a second reversing row
unless the required residual error summability can be
obtained independently.
