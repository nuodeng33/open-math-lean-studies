# O8 — a necessary wrong-gate height on two reversing rows

Use two surviving rows after the last death, both with
infinitely many readout sign changes, with the simultaneous
coin-line iteration, $L\ge4$, $0<\varepsilon\le1$. As in
[the large-readout argument](TWO-REVERSERS-LARGE-READOUTS.md)
exclude finite-time readout zeros. Put
\[
 N^2=\sum_{j=1}^2(a_j^2+\|u_j\|^2),\quad A=\|a\|,\qquad
 W_j=\max_{y_i a_j<0}[u_j\cdot x_i]_+ .
\]

**Theorem.** There is a fixed $\gamma>0$ depending on the
grid such that for each $\delta>0$ and at every sufficiently
small fixed step, on a tail every state obeys
\[
       N\ge M_\delta,\quad \|u_j\|\ge\delta N
                \quad\Longrightarrow\quad W_j>\gamma|a_j| .   \tag{1}
\]
The step bound and $M_\delta$ can depend on the data
and $\delta$, independently of the initialization.
Neither a prior readout cap nor comparability of the
two readouts is assumed. In particular one cannot justify
(1) just by applying a bounded-readout result to an
unbounded sequence of caps at the same step.

## 1. A one-row finite estimate

Fix arbitrary positive residuals of sum at most one,
with notation as in
[the correct-only proof](CORRECT-ONLY-LARGE-ROW.md).
There are grid constants $D,C,\gamma,\eta_*>0$ such
that, on a finite segment with $|a_i|\le H$ including
the endpoints, if the initial state satisfies
\[
    a_0\ne0,\quad \|u_0\|\ge D H,\quad W_0\le\gamma|a_0| ,
\]
then for $\eta<\eta_*$ the sign persists, $|a_i|\ge|a_0|/2$
and
\[
           \sum_i\big(|\Delta a_i|+\eta |a_i| R_i\big)
                                                     \le C H . \tag{2}
\]
Here $R_i$ denotes the residual mass active on this row
at time $i$. The total variation of the readout will be
important for the other row.

Use the earlier prefix argument through the pre-step
of the first wrong opening if no wrong gate was active
initially. The readout is monotone in its orientation
there, so its variation also costs at most $H$. If a
wrong input is active initially use that state immediately.
At this reset there is a wrong point $k$ with
$|U_{k,0}|\le(\gamma+B^2\eta)A_0$ and all wrong signed
heights are at most $\gamma A_0$, with $A_i=s a_i$,
$s$ the reset sign. The hidden norm still exceeds
$D_1 H$ for $D_1$ as large as needed by first increasing
$D$. Here and below indices on $U$ label training points
and times respectively.

Repeat the [stopping argument](CORRECT-ONLY-LARGE-ROW.md#2-initially-negative-correct-inputs)
with $V_n=\sum_{i<n}\eta A_i R_i$ and the same
$E_n,F_n$ defined by the sign of the **initial**
contribution. The aim is again
$F_n\le\nu(E_n+A_0^2+V_n^2)$ before the stop through
the last update. Wrong points initially active now
contribute at most $\gamma A_0 V_n$. For correct points
initially negative, take the same near set of width
$JH$, $J>5B^2+1$. This set is collinear by $D_1$
large enough and contains $k$. If $x$ is a near correct
point active at the reset, each near correct $z$ is
of the form $k+t(x-k)$ with $t>0$ bounded by the
finite grid. Thus
\[
              U_{z,0}=(1-t)U_{k,0}+t U_{x,0}
                             \ge -C(\gamma+\eta) A_0 .
\]
This works even when $k$ itself starts active. Otherwise,
before the first near correct activation all positive
increments of its gate come from correct inputs with
initial height greater than $JH$. The same first-use
bound and collinearity give the total estimate
\[
              F_n\le C\big((\gamma+\eta)A_0 V_n+E_n/J\big).
\]
Take $J$ sufficiently large, then $D_1$ sufficiently
large and $\gamma,\eta$ small. The
[paired square estimate](CORRECT-ONLY-LARGE-ROW.md#3-a-uniform-bound-on-the-stopped-prefix)
now gives
\[
                      A_n^2\ge A_0^2/2+V_n^2/4 .
\]
A negative final increment has magnitude at most
$\eta(\gamma A_0+B^2 V_n)$ by the initial wrong heights
and the displacement bound. Hence neither a sign exit
nor $V_n\ge4H$ can occur.

At each pre-step the wrong height is at most
$\gamma A_0+B^2 V_i\le C A_i$. Thus the total negative
variation of the oriented readout is bounded by
$C\sum\eta A_i R_i\le C'H$. Its total variation is
at most twice that plus $H$, proving (2).

## 2. The partner cannot take the pair far away

Reset the two-row trajectory at a state with $N=N_0\ge1$
and suppose for a finite interval that row one obeys (2)
and $A\le H\le N_0$, with $H$ at least one.
Write $l_i=a_1[u_1\cdot x_i]_+$ for the offset in
training row two, indexing by inputs at a given time.
The bound on motion gives $\|u_1\|\le C N_0$.
For the actual residuals $\beta_i$ set
\[
          F=\eta^{-1}\|\Delta l\|_\infty+\sum_i\beta_i |l_i| .
\]
Then
\[
                     \sum\eta F\le C N_0 H                   \tag{3}
\]
on the interval and all its prefixes. Indeed the
variation costs at most $C N_0\sum|\Delta a_1|+
BH\sum\|\Delta u_1\|$ by rectification and the offset
weighted term costs at most $C N_0\sum\eta|a_1|R_1$.
There is no factor $N_0/|a_{1,0}|$ in (3).

We claim $N\le C' N_0$ on this interval, with no
assumption on reversal times. To see this use the
[single reversing row estimate](ADDITIVE-REVERSAL-CHARGE.md#4-charging-the-high-intervals)
through the last reversal of row two in the interval,
if any. Here is the dependence on the initial state.
Write $I_2=\|u_2\|^2-a_2^2$. With that proof's fixed
clipping threshold, the clipped correction to $I_2$
has absolute size at most $C\eta(1+\|u_2\|)$ by the
Lipschitz loss in the scalar offset comparison. Its
estimate for the corrected potential through this
prefix gives
\[
 I_{2,n}\le I_{2,0}+ C\eta(1+\|u_{2,0}\|+\|u_{2,n}\|+a_{2,0}^2)
       -\tfrac14\sum(\Delta a_2)^2+
                    C\eta\sum((\Delta a_2)^2+\eta F).
\]
Indeed the only initial scale charged in the high-part
estimate is the first starting square if initially high,
and each leftover low block costs a data constant in
addition to the forcing cost. This is the
[finite-prefix accounting](TWO-REVERSERS-LARGE-READOUTS.md#12-a-finite-interval-with-one-large-readout)
before inserting its gate cap into the offset bounds.
Use (3), $|a_{2,n}|\le H$ and absorption for small step
to obtain $\|u_{2,n}\|\le C N_0$.

On the remaining same-sign part, or the whole interval
if no reversal took place, write $T=\sum\eta |a_2|R_2$.
By the squared imbalance identity
\[
    \|u_{2,\rm end}\|^2\le C N_0^2+B^2\eta H T,\qquad
    T\le\sqrt2(\|u_{2,\rm end}\|+C N_0)
\]
by the separator. This proves the claim on every prefix.
The constant $C'$ is independent of $H,N_0$ and the
initialization.

## 3. Removing the assumed cap

Assume $0<\delta\le1$ and increase $D$ if necessary so
$D\ge2$. Use the [instantaneous ratio bound](TWO-REVERSERS-LARGE-READOUTS.md#52-instantaneous-comparison-with-the-parameter-norm)
with $\epsilon<\delta/(8DC')$. For sufficiently small
step we have $A\le M_*+\epsilon N$ on a tail, with
$M_*$ a data constant for this choice. Reset at any
state of this tail with $\|u_1\|\ge\delta N_0$ and
$N_0$ so large that $H=\delta N_0/D\ge 8(M_*+1)$.

If $W_1\le\gamma|a_1|$ here, on every subsequent prefix
under the cap $A\le H$ we have (2), so §2 gives
$N\le C'N_0$ and therefore $A\le H/4$.
A first exit is impossible: from the last capped state
$\|\Delta a\|\le B\eta C'N_0<H/2$ by decreasing the
step bound depending on $\delta$. Thus (2) holds
forever, contradicting the required reversals. The
other row obeys the same implication. This proves (1).

## 4. Excluding activity of just one label

In fact under the hypotheses of (1), after adjusting
the cutoffs, **both labels are active on the row**. It
remains to treat activity of wrong inputs only.

On a finite prefix under the cap in §1 suppose all active
inputs are initially wrong. Until a first reversal, the
oriented readout decreases, and every signed gate
decreases, since all input inner products are positive.
No previously inactive gate can enter. Include the
reversal step if present. Put
$b_{ik}=\eta |a_k|\beta_{i,k}\mathbf1_{\{U_{i,k}>0\}}$
and $V=\sum_{i,k} b_{ik}$ on this segment.
At a pre-step where $b_{ik}>0$, all later contributions
from this input except possibly its last one fit in
the current gate height: between this time and that
last active pre-step, its own increments decrease the
gate by at least their magnitudes $b_{il}$. In particular
\[
               \sum_{l>k} b_{il}\le z_{i,k}+\eta H .
\]
Consequently
\[
 \sum_i\left(\sum_k b_{ik}\right)^2
    \le 2\sum_{i,k} b_{ik} z_{i,k}+3\eta H V
    \le 4H^2+3\eta H V .
\]
The second bound uses $|a_k|\le H$ and total readout
variation at most $2H$ by monotonicity. Thus $V\le C H$
by Cauchy–Schwarz. If a reversal occurs, the residual
active set now has only correct inputs. Starting with a
larger fixed $D$ in §1 keeps the hidden norm large enough
at that reversal by the bound on displacement. Apply the
correct-only case there. This gives (2) for the whole
capped prefix, with at most one reversal. Death also gives
(2) by continuation with zero increments.

The comparison of §2 uses (2) only for variation and
residual cost, without the sign conclusion. Hence §3
again prevents any exit, contradicting infinitely many
reversals. In particular, on the large states in (1)
the row always has a wrong activation of the stated
size **and** a correct activation.

## 5. Verification scope

Independent AI review checked the near-gate argument,
total variation and forcing costs, the first exit and
the extension to a wrong-only row. Run
`python -B verify_o8_macroscopic_wrong.py`. The exact
replay checks 864 prefixes with 2,463 wrong activations
and 3,276 decreasing columns, including 2,184 strict
overshoots. These are prescribed finite calculations.
They do not establish an unbounded trajectory or rule
out all repeated reversals.
