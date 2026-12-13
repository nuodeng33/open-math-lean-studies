# O8 — a reversing row can be charged to the outside logits alone

This is an alternative proof of the estimate in
[the earlier additive argument](ADDITIVE-REVERSAL-CHARGE.md),
using a time window for large outside gates.

Use the [forcing proof](FORCED-REVERSAL-BUDGET.md), denoted
by **F** below. Use its $L\ge4$, positive diversity,
fixed positive step, $B=2L+1$, $\omega_*=\min_j\omega_j$,
and one infinitely reversing live row $(a,u)$ with no
finite readout zeros. Let $l_{j,k}$ be any finite real
outside logits on the training inputs. They can depend
on the trajectory. Use the simultaneous updates of F §1
with $\beta_j=\omega_j/(1+\exp(y_j(l_j+a[z_j]_+)))$.
There is no equation assumed for $l$. Put
\[
     Z_k=\sum_j\beta_{j,k}|l_{j,k}|
                       +\frac{\|l_{k+1}-l_k\|_\infty}{\eta},
      \qquad Q_k=(\Delta a_k)^2+\eta Z_k .
\]

**Theorem.** There are data constants $\eta_0,C>0$ such
that for every fixed $0<\eta\le\eta_0$,
\[
     \max_{i\le n}\big(a_i^2+\|u_i\|^2\big)
                        \le C_{\rm init}+C\eta^2\sum_{k<n}Z_k . \tag{1}
\]
The initial constant can depend on the trajectory and step.
The forcing contains no factor of the controlled row's
own size. Even nonzero outside logits need not be charged
a whole active residual. The result will be used for
[multiple locked rows](ONE-REMAINING-ROW.md).

This is a proof by replacement of the offset estimates
in F §§1–5.1. We give the details since the old argument
charged all covered activations against
$(1+X+Y)\widetilde R$, which does not imply (1).
Keep the notation of F, in particular
$R=\sum_{z_j>0}\beta_j$, $h=\sum_{z_j>0} y_j\beta_j x_j$,
$g=u\cdot h$, $A=|a|$, $X=A^2+\|u\|^2$, $I=\|u\|^2-a^2$.
The last inequality of F (1) becomes
$\|\Delta l\|_\infty\le\eta Z$. The other identities
of that display are unchanged.

## 1. Large amplitudes, including short terminal segments

We prove the same segment assertion as F §2 with the new
$Q$. Assume $M\ge M_0$ large, $M/2\le A\le5M$ with
fixed sign $s$ at the pre-step states, and total
$Q\le\delta M^2$. Choose $\delta>0$ sufficiently small.
As before the terminal magnitude is at most $6M$,
with unchanged sign. Set $\epsilon=\sqrt\delta$ and
\[
          \mathcal D=\{j:|l_{j,\rm start}|\le2\epsilon M^2\}.
\]
On $\mathcal D$ the absolute offsets are at most
$3\epsilon M^2$. Outside it, $|l_j|\ge\epsilon M^2$
throughout. In particular
\[
             \sum_k\eta\sum_{j\notin\mathcal D}\beta_{j,k}
                   \le\epsilon,\qquad D_{\rm out}\le5\epsilon M,
                                                               \tag{2}
\]
where $D=\sum\eta A R$ and $D_{\rm out}$ is the part
from active outside indices. Both bounds hold on all
subsegments.

For **every** matching input, at an active gate either
$Az_j\le2|l_j|$ or its full margin is at least $Az_j/2$.
In the second case $\beta_j z_j\le4\omega_j/M$.
Consequently the increase in signed amplitude on any
subsegment of physical duration $t$ (step count times $\eta$)
is bounded above by
\[
                    4\delta M+4t/M .                         \tag{3}
\]
A segment of duration below one already has $D\le 5M$
and cannot rise from $M$ to $2M$. We can therefore
assume duration at least one.

We now bound **absolute** readout charges outside
$\mathcal D$, including arbitrarily high wrong gates.
For fixed $j\notin\mathcal D$ let $K_j=\max_k|l_{j,k}|$
over the vertices. At each vertex $K_j\le 2|l_j|$ by
the variation bound. At any pre-step state a wrong
gate on this index satisfies
\[
                       z_j\le 4K_j/M+10 B^2 M .               \tag{4}
\]
Otherwise use a consecutive window containing the state
of $\lceil1/(2\eta)\rceil$ steps inside the segment.
Its duration is between $1/2$ and one at small steps.
Each gate change is at most $5B^2\eta M$, so on this
window the gate is positive and $A z_j>|l_j|$.
The resulting $\beta_j\ge\omega_*/2$ contradicts (2)
when $\epsilon<\omega_*/4$.
Hence (4), the matching-input estimate before (3) and
(2) yield for the wrong outside terms
\[
             \sum_k\eta\sum_{\substack{j\notin\mathcal D\\y_j=-s}}
                    \beta_j[z_j]_+\le(8\delta+10B^2\epsilon)M .
\]
Matching outside terms will be bounded from above per
step by the argument of (3) during the initial stretch,
and discarded in subsequent lower bounds.

Here are explicit details of the remainder. Use F (3)
with the above $\mathcal D$, derived by telescoping
the squared displacement, which uses no offset assumptions.
Choose a small $\tau>0$, then $0<\rho\ll\tau$ and a
cutoff $0<b\ll\rho$ as in F (6), then sufficiently
small $\delta,\eta$ and large $M_0$. All terms formerly
of size $\delta$ in F (5)–(8) may now be taken of order
$C_B\sqrt\delta$. Write $W$ for the maximum wrong
rectified gate in $\mathcal D$. At $W>\rho M$,
$\beta_j\ge\omega_*/2$ at a maximizing input, since
$3\epsilon<\rho/2$. By (3)'s pointwise estimate
\[
                \Delta(sa)\le-\eta\omega_*\rho M/4
                                           +4\eta Z/M
\]
for large $M$. The initial stretch with $W>\rho M$
has bounded physical duration by summation, $D=O(M)$
and signed rise at most $4\delta M$ on every prefix.
On later stretches $W>\rho M$ entry has
$W\le(\rho+5B^2\eta)M$. On their pre-steps each
matching gate in $\mathcal D$ above $bM$ has margin
at least $bM^2/4$ for $3\epsilon<b/4$. Thus its
group's displacement charge $D_b$ is at most
$D/(2C_1)$ on every prefix of such a stretch, since
$R\ge\omega_*/2$ and $C_1$ is the constant of F (3).
That inequality yields
\[
                  D\le2C_1(\rho+5B^2\eta+b+\eta+5\epsilon)M .
\]
As all gate displacements are at most $B^2D$, this keeps
$W\le\tau M$ after the initial stretch, by the stated
order of choices.

On every subsegment of the remaining portion F (3)
with cutoff one gives
\[
 D\le C_1((\tau+1+\eta+5\epsilon)M+D_1).
\]
The signed readout change is at least
$D_1/5-2\tau D-(8\delta+10B^2\epsilon)M$, since outside
matching terms can be dropped. For small enough $\tau$
and then $\delta,\eta$ this is at least $D_1/10-M/8$.
Thus $D=O(M)$ and a rise from $M$ to $2M$ followed
by a decline of $M/2$ is impossible, even at the last
endpoint. This completes the segment estimate. The band
partition and charges (9)–(10) of F §3 follow verbatim:
they use only this assertion, $Q\ge(\Delta a)^2$,
the one-step bounds and nonnegativity of $Q$.

## 2. The bounded-readout blocks

Retain F §4's constants, increasing $C_*$ below.
The proof of the one-step envelope estimate (13)
requires only $\|\Delta l\|_\infty\le\eta Z$ for the
offset term. For (15) if any active wrong input has
$A z_j>|l_j|$, its residual is at least $\omega_*/2$.
Then Young's inequality gives (15) using this lower
bound on $R$. Otherwise the negative part of $ag$
is at most $\sum\beta_j |l_j|\le Z$ by summing wrong
inputs. This proves (15), and hence (16), for our
choice of $Z$.

For clarity we verify the complete-block estimate (17)
with $C_*=1+2K\mu C_4$ for a sufficiently large data
constant $C_4$. Assume violating blocks as in F §4.2,
so $S=\sum R\to\infty$, $\eta S\to0$, and $M=\max A$
is at most the fixed cap $H$. By (13) and (15), (18)–(20)
still hold using $C_4\ge B+1$. In particular
\[
  \sum Z=O(M^2 S),\quad A/M=1+o(1),\quad
  \sum\|\Delta u\|\le B\eta M S,\quad
  \sum\|\Delta l\|_\infty=O(\eta M^2S)
\]
and the sign is constant on each sufficiently late block.
In F §4.3 a divergent-offset input now satisfies
\[
    \sum_k\beta_{j,k}\le\frac{\sum_k Z_k}{\min_k|l_{j,k}|}
                                                  =o(S).
\]
This replaces (22) directly. Finite-offset convergence,
hidden gain and the projection bounds (21) and (23)–(24)
are identical, as their other inputs are precisely the
uniform variation and amplitude bounds above.

For F §4.4 use the following alternatives.

* Some wrong input has $A z_j>|l_j|$ at **every**
  pre-step. Then $R\ge\omega_*/2$ throughout and the
  first contradiction in F §4.4 applies. It needs only
  $R\ge\ell_0$, no light steps, and the limiting gain.
* For every wrong input there is a pre-step with
  $A[z_j]_+\le |l_j|$. At any other pre-step of the
  block the uniform estimates then give
  \[
             A[z_j]_+\le 2 |l_j|+O(\eta M^2 S).
  \]
  Indeed the amplitude ratio is at most two, the offset
  variation is $O(\eta M^2 S)$ and the height variation
  is at most $B^2\eta M S$. Thus wrong contributions
  cost at most $2Z+O(\eta M^2 S R)$ per step. At a
  light step $R<r=\omega_* /(1+\exp(2))$, every
  active input has signed margin greater than two.
  For a wrong input this requires $|l_j|>2$, and for
  a matching input either $A z_j>1$ or $|l_j|>1$.
  Therefore
  \[
               ag+C_4 Z\ge R\,\mathbf1_{\{R<r\}}
                                       -O(\eta M^2 S R)
  \]
  with $C_4\ge B+4$. The normalized summed error
  is $O(\eta S)=o(1)$. This is exactly the light-step
  estimate needed in the second contradiction of
  F §4.4. Indeed after division of (18) by $M^2 S$
  the lower bound is $K$ times the limiting hidden
  gain plus $2K\mu\int p/H^2$. Either the gain is at
  least $r^2/8$ or $\int p>p_0$ by (24), contradicting
  (12) in both cases.

Passing to a subsequence of blocks of one type suffices.
This proves (17) with a fixed block cutoff and sufficiently
small step, independently of all offsets.

## 3. Summation

The only further use of offsets in F §5 is their total
variation in the marked-interval envelope difference.
It is bounded by $\eta\sum Z$ on those intervals.
Use the fixed penalty of F §5.1, chosen after (12).
Thus for every horizon immediately after a reversal,
the same (26) gives
\[
        V_n\le C_{\rm init}
               -\tfrac14\sum_{k<n}(\Delta a_k)^2
                              +C\eta\sum_{k<n}Q_k .
\]
Absorb the readout squares for small step. The envelope
is bounded above by $BH\|u\|$ by the Lipschitz bound
in the logit argument, independently of $l$. As in
(27)–(28) the post-reversal inequality $X_n\le2I_n$
and Young's inequality give (1) first at such horizons.
Between successive reversals use the bounded excursion
estimate of F §5, which uses only the separator cone
and the impossibility of locking before another
reversal. This proves (1) for the entire historical
maximum.

The estimate gives no sublinear bound on its own if
the outside logits have large variation or persistent
large residual-weighted values.
