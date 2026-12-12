# O8 — one recurring readout reversal with bounded companions

Fix any finite width and length $L\ge4$, $0<\varepsilon\le1$,
and a sufficiently small fixed positive step depending only on
these data. Use the original simultaneous iteration and an
absolutely continuous initial law. Discard frozen units on a tail.

**Theorem.** Almost surely on the event that the network is
unbounded and at most one surviving readout changes sign infinitely
often, the strict probe verdict eventually stabilizes. If all the
unbounded eventual-sign units have the same sign, the remaining
infinitely reversing unit, if any, is bounded. An unbounded
trajectory of this type must contain at least one unbounded
eventual-sign unit.

More generally, let $U$ be all unbounded eventual-sign units.
Allow a collection $D$ of bounded companions satisfying
\[
       \sum_k A_{j,k}^2 R_{j,k}<\infty \qquad (j\in D),        \tag{1}
\]
where $A_j=|a_j|$ and $R_j$ is the sum of the **actual**
residuals on active training gates of unit $j$. Allow at most one
other survivor. On unbounded trajectories in this class the
same conclusions hold, even if members of $D$ reverse infinitely
often. When $U$ has both signs the probe tends to minus infinity.
There is no prescribed bound on the norms of $D$.

Here and below a statement about an event holds off a null set
of the original law and does not assume that the event has
positive probability. The all-bounded case is not resolved by
this theorem.

## 1. A perturbation estimate

Use the notation of [the additive estimate](ADDITIVE-REVERSAL-CHARGE.md)
for a single unit with infinitely many readout reversals, no
finite-time readout zeros and arbitrary reference offsets $l_i$.
Let $\beta_i^0$ be its prescribed logistic residual at the state
including these offsets. The actual update uses arbitrary
$0<\beta_i\le\omega_i$, with
\[
 e=\sum_i|\beta_i-\beta_i^0|,\qquad
 Z=\eta^{-1}\|\Delta l\|_\infty+\sum_i\beta_i|l_i|,
 \qquad Z^*=Z+X e^2.
\]
The state in $\beta^0$ is the actual pre-step state, without an
auxiliary trajectory. In particular $g,h,R$ are calculated from
$\beta$. For sufficiently small uniform $e$ on a tail we claim
\[
 \max_{k\le n} X_k
       \le C_{\rm init}+C\eta^2\sum_{k<n} Z_k^* .             \tag{2}
\]
The constants outside the initial term are uniform in the step
and in the offsets. The following changes to the proof of the
additive estimate suffice.

### Large readouts

Take $Q=(\Delta a)^2+\eta Z^*$. The displacement estimate (2)
of that proof is algebraic in the actual residuals and is unchanged.
When the shifted wrong maximum exceeds $\rho M$, its witnessing
residual is at least $\ell/2$ for $e\le\ell/2$, with
$\ell=\min\omega_i/2$. In estimating the correct readout gain,
terms with $A z_i<2|l_i|$ cost at most $4 Z/M$ as before.
The remaining terms admit the logistic bound plus an error
\[
  B\sqrt X\,e\le \ell\rho M/8+C_{\ell,\rho} X e^2/M .
\]
Choose $M_0$ so that $4/(e_{\rm nat}M)\le\ell\rho M/8$,
where $e_{\rm nat}=\exp(1)$. This gives (3) of that proof with
$\ell\rho/4$ in place of $\ell\rho/2$. On a later stretch with
the same large wrong maximum, $D_b$ has residual at most
$\exp(-b M^2/4)+e$ per step. Require this to be at most
$\ell/(4C_1)$ by increasing $M_0$ and choosing the error threshold
small. This gives the same absorption $D_b\le D/(2C_1)$.
The lower bound (4) there uses actual residuals directly.
Thus both the band exclusion and the charged-interval estimates
continue to hold. Choose $\delta$ small after $\rho,b$ so the
new fixed multiple of $\delta M$ in the initial rise estimate
is less than $M/2$.

### Low readouts

Take the clipped envelope and hidden gain $J$ for the reference
loss. Put $g_0=\sum_i y_i\beta_i^0 z_i$ and
$E=|g-g_0|\le B\sqrt X\,e$. On a low step the old maximizer
satisfies
\[
 |\hat b-a|\le |g_0|/\lambda,\qquad
                 (\hat b-a)g_0\ge0.
\]
The scaled center term in the lower bound for $(V-V')/\eta^2$
is at least $-K|g_0| E-K\lambda\eta g^2/2$.
The scaled error in comparing hidden gains at $\hat b$ and $a$
is at most
\[
 \frac{K B^2(1+H/2)}{\sqrt\lambda} A R (|g|+E)
                     + K H^2 B^4\eta A^2 R^2/2 .
\]
This uses the actual bound $\|\Delta u\|\le B\eta A R$ and the
reference sigmoid for both scalar evaluations, exactly as in
[the fixed-penalty comparison](FORCED-REVERSAL-BUDGET.md#51-a-fixed-penalty-gives-a-stronger-forcing-coefficient).
For example charge $K|g_0| E$ to $g^2/16+C_K E^2$. Taking
$\lambda\ge16K^2B^2(1+H/2)^2$, the first hidden term costs at most
$g^2/16+B^2A^2 R^2/2+C E^2$ by Young's inequality. Decrease
the step so the other two terms cost at most
$g^2/8+B^2A^2R^2/2$. The imbalance identity is exact for the
actual update. Hence (5) there in the additive proof holds with
$C_K Z^*$, and $|J|\le\eta B^2 A^2R$ still holds.

Use $\ell_0=\omega_*/4$ and choose
$r=\omega_* /(2(1+\exp(2)))$ in the one-partner proof's
constant choices (12). Require $e\le\min(r,\ell_0)$.
If $R<\ell_0$, active wrong gates have $A z_i\le|l_i|$.
If $R<r$, all active inputs have reference margin greater than
two. The latter follows from $\beta_i^0\le R+e<2r$.
Thus the negative-part bound and the light-step payment in the
additive proof apply with the same actual $Z$ and these cutoffs.

To justify a uniform block estimate for small errors, negate the
existence of a fixed block threshold $T$, positive step bound
and positive error bound for (6) of the additive proof with
$Z^*$ in place of $Z$. Take violating blocks with $T\to\infty$,
$\eta T\to0$ and $\sup e\to0$. As there, with $M$ the maximum
pre-step magnitude and $S_b=\sum R\in[T,T+1]$, we have
\[
 \sum(g^2+|ag|+Z^*)=O(M^2 S_b),\qquad
 A/M\to1,\qquad \sum\|\Delta l\|_\infty=o(1).
\]
The same subsequence has constant sign on each block.
For inputs with finite limiting offsets, the reference residuals
freeze uniformly over each block, including on hidden segments.
So do the actual pre-step residuals by $\sup e\to0$. For inputs
with divergent offsets, let $d_k$ be the sum of their actual
residuals on step $k$. Then $\sum d_k=o(S_b)$ by the $Z$ bound.
The reference residual sum on a hidden segment for these inputs
is at most $d_k+e_k+C\eta M^2 R_k$. Its contribution to the
normalized integrated gain is bounded by
\[
         \frac C{S_b}\sum_k R_k(d_k+e_k+C\eta M^2R_k)=o(1).
\]
No estimate of the unweighted number of light steps is used.
The mask limits and projected velocity in
[the compactness argument](FORCED-REVERSAL-BUDGET.md#43-the-limiting-hidden-gain)
use actual residuals throughout, so the projected gain estimate
is unchanged. In the heavy alternative an always active wrong
input having $A z_i>2|l_i|$ somewhere has limiting lower residual
at least $\omega_*/2$ uniformly on that subsequence, hence at least
$\ell_0$ for late blocks. Otherwise the same wrong-gate payment
and the light margin bound above give
\[
 ag+3Z\ge R\,\mathbf1_{\{R<r\}}-B^2\eta M^2 S_b R .
\]
These are exactly the alternatives needed for the block
contradiction. The end-of-stretch costs, post-reversal estimates
and intervening excursion bound never use the residual formula
again. This proves (2).

## 2. Removing bounded companions

If $\sum e_k^2<\infty$, reset sufficiently late that the pointwise
threshold holds and $C\eta^2\sum e_k^2\le1/2$. The term with
$X_k e_k^2$ in (2) can now be absorbed into the historical maximum,
giving
\[
 \max_{k\le n}X_k\le C_{\rm init}+2C\eta^2\sum_{k<n}Z_k.       \tag{3}
\]
The finite discarded prefix changes only the initial constant.

In the network take $l$ to be just the logits of $U$, possibly
zero. Write $b_i$ for the logits of the bounded group $D$.
As $\log\beta_i$ is 1-Lipschitz in the logit and $b_i$ is
bounded, $|\beta_i-\beta_i^0|\le C_D\beta_i|b_i|$ with a
trajectory-dependent constant. By weighted Cauchy–Schwarz,
\[
 e^2\le C_D^2\sum_i\beta_i b_i^2
          \le C'_D\sum_{j\in D} A_j^2 R_j .
\]
The last inequality uses the bounded hidden vectors, zero
output off the active set and finite width. This is summable
by (1). In particular every bounded eventual-sign companion
qualifies. Its signed separator coordinate is bounded and has
increments at least $\eta A_j R_j$ on a tail, giving even
$\sum A_j R_j<\infty$.

If all unbounded units are already in $U$, the
[bounded-companion results](INTERACTING-BOUNDED-SURVIVORS.md)
and [tilted barrier](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md)
apply. Otherwise apply (3) to the remaining unbounded reversing
unit. With $U$ empty this gives a contradiction since $Z=0$.
With $U$ nonempty, the actual residuals also drive all members
of $U$, so $\eta Z\le C\Delta S$ for $S=\sum_{j\in U} t_j^2$.
It follows that the historical maximum of **all** squared norms
outside $U$, summed over those units, is bounded by
$C_{\rm init}+C'\eta S_n$, adding the bounded group into the
initial constant. The coefficient $C'$ is independent of $D$'s
norm bound. The [uniform historical comparison](ADDITIVE-REVERSAL-CHARGE.md#5-a-uniform-dominance-threshold)
now applies verbatim. With one locked sign the unbounded reverser
is impossible, and with two the probe tends to minus infinity.
This completes the proof.

A remaining obstruction on unbounded paths therefore requires
at least two infinitely reversing survivors, one unbounded and
another either unbounded or violating (1). The estimate does not
give a limit on that set or a probability for it.
