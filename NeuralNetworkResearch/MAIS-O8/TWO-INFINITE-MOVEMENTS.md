# O8 — two rows with divergent squared hidden movement are necessary

[The original squared-error comparison](SQUARE-SUMMABLE-RESIDUAL-ERRORS.md)
already supplies the perturbation estimate for small
residual errors. See [the scope comparison](README.md#relation-to-earlier-proofs)
for the changed hypotheses in the application.

In the original simultaneous iteration let
\[
             E_j=\sum_{k\ge0}\|u_{j,k+1}-u_{j,k}\|^2 .
\]
At positive diversity and any fixed finite width take a
sufficiently small fixed positive step depending only on
the data and width.

**Theorem.** Up to a null set of Gaussian initializations,
if at most one row both reverses its readout infinitely
often and has $E_j=\infty$, the following conclusions
hold.

1. On an unbounded trajectory there is an unbounded
   eventual-sign row. The strict probe verdict eventually
   equals positivity of the frozen sum together with absence
   of any negative permanent test. If a negative unbounded
   eventual-sign row exists, the probe tends to minus infinity.
2. On a bounded trajectory **every** $E_j$ is finite and
   all surviving parameters converge to balanced endpoints
   with zero readout. The probe tends to the frozen sum,
   without deciding its strict sign at a zero limit.

Thus failure of the indicated verdict on an unbounded
trajectory, or divergence of the sum of squared hidden
movements on a bounded trajectory, requires two distinct
infinitely reversing rows, each of infinite squared hidden
movement. There is no bound on the initial parameter
radius or on the number of errors in training.

This removes the linear active residual factor in
[condition (2) of the square-root estimate](SQUARE-ROOT-RESIDUAL-ERRORS.md#2-a-criterion-on-the-other-rows).
Indeed with $R_j$ the actual active residual mass,
projection on $v=(0,-1,1)$ gives
\[
       \eta^2 a_j^2 R_j^2/2\le\|\Delta u_j\|^2
                                  \le B^2\eta^2 a_j^2 R_j^2 .
                                                               \tag{1}
\]
Small residuals can occur on unbounded trajectories even
on gates of a bounded companion.

## 1. A quadratic perturbation estimate at bounded logit difference

Use the notation of the [summable perturbation proof](SUMMABLE-RESIDUAL-PERTURBATIONS.md)
and [the square-root estimate](SQUARE-ROOT-RESIDUAL-ERRORS.md).
Suppose the actual weights are logistic residuals with
training logits $l_i+b_i+a[z_i]_+$, the reference using
$l_i+a[z_i]_+$. Assume
\[
        \sup_{i,k}|b_{i,k}|<\infty,\qquad
                 \sum_k d_k^2<\infty,\qquad
        d_k=\sum_i|\beta_{i,k}-\beta_{i,k}^\circ| .
\]
Then Theorem 1 of the square-root estimate still holds.
In particular its constants $C,\eta_0$ can be fixed
without any bound on the first supremum.

Use $Z=Z^0+(1+X)d^2$. In the bounded-amplitude envelope
argument $e^2\le B^2 X d^2$ directly. Everywhere else
only $d\le\eta$ on a late tail is needed, except for
the signed rise at large amplitudes. We establish the
following late bound **uniform in the amplitude**:
for any matching active input with $w=A z_i>2|l_i|$,
\[
                               w\beta_i\le 2\omega_i .       \tag{2}
\]
In fact $w\beta_i^\circ\le\omega_i w e^{-w/2}\le
(2/e)\omega_i$. Also
$\beta_i\le e^{\sup |b|}\beta_i^\circ$ by log Lipschitz
continuity. For $w$ above a fixed path-dependent threshold,
the latter bound times $w$ is at most $\omega_i$ by
exponential decay. Below that threshold, $w d_k\to0$
uniformly, so (2) follows for all inputs. The path threshold
is used only to choose a reset. For $A\ge M/2$, summing
(2) over this class therefore costs at most $4/M$
per unit time, just as in the original large-segment
proof. The complementary class is controlled by
$\sum\beta_i|l_i|$ as before. This restores every
estimate with the new charge. The last absorption uses
$C\eta^2\sum^{\rm tail}d_k^2<1/2$. No summability of
the absolute logit differences was required.

## 2. Removing the finite-movement rows

An infinitely reversing row of finite $E_j$ is bounded
by the [excursion and imbalance argument](DIRECTIONAL-MOVEMENT.md#3-a-verdict-on-the-unbounded-part).
Explicitly the imbalance stays bounded above by its
initial value plus $E_j$ and bounded below by its initial
value or zero, whichever is smaller. Reversals therefore
have bounded post-step norm, and growth between them is
bounded by a fixed factor by the cone excursion bound.
A bounded row of eventual fixed sign also has finite
$E_j$ by absolute summability of its hidden movements.

Remove dead rows and let $V$ be all unbounded fixed-sign
rows, using "fixed" for eventual sign. The other rows
apart from the possible single exception have finite
$E_j$ and bounded parameters. When there is an exception,
take $l$ to be the logits of $V$ and $b$ to be the
combined training contribution of all the other bounded
companions. For their set $J$ we have
\[
 \begin{aligned}
    d_k &\le C_{\rm path}\sum_i\beta_{i,k}|b_{i,k}|
         \le C'_{\rm path}\sum_{j\in J}|a_{j,k}|R_{j,k},\\
   \sum_k d_k^2 &\le C''_{\rm path}\sum_{j\in J} E_j<\infty .
 \end{aligned}
\]
Use bounded $b$, log Lipschitz continuity, bounded
hidden vectors, Cauchy–Schwarz and (1). Here the
path constants may include the fixed step.

Apply §1 to the exceptional row. If $V$ is empty, then
$Z^0=0$ and the additional square sums from Theorem 1
give finite $E_j$ even for the exception by (1).
If $V$ is nonempty, the historical estimate
(1) of the summable perturbation proof gives precisely
the same rowwise charge as in
[Theorem 2 of the square-root estimate](SQUARE-ROOT-RESIDUAL-ERRORS.md#3-consequences-on-the-original-trajectories).
All other rows outside $V$ are bounded. Hence the same
growth comparison and both verdict cases there apply,
without ever using the stronger summability condition on
the companions. Without an exception all unbounded rows
are already of eventual fixed sign and the cited
bounded-companion conclusions apply directly.

For bounded trajectories each live row has $R_j$
bounded away from zero. Thus (1) gives square summable
live readouts. As in the preceding theorem the imbalance
identity and the endpoint argument prove convergence.

This does not exclude two reversing rows of infinite
movement, or oscillations of a probe converging to zero
on a bounded trajectory.
