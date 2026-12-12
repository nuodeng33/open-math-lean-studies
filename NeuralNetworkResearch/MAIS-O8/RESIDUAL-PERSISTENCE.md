# O8 — residual persistence and correct gates that turn off

Use the simultaneous update and the notation of
[dyadic loss drift](DYADIC-LOSS-DRIFT.md), at any finite width
after the last death. Thus $x_i=(1,p_i,c_i)$, $\|x_i\|\le B=2L+1$,
$y_i=\operatorname{sgn}(c_i-p_i)$ and the separator $v=(0,-1,1)$
satisfies $1\le y_i v\cdot x_i\le L$. Write
\[
 U_{ji}=u_j\cdot x_i,\quad m_i=y_i\sum_j a_j[U_{ji}]_+,\quad
 \beta_i=\omega_i/(1+\exp m_i),\quad R_j=\sum_{U_{ji}>0}\beta_i,
 \quad f_j=|a_j|R_j.
\]
The weights have sum one. Put $g=\Delta a/\eta$ and
$d=(g,(\Delta u_j/\eta)_j)$. In particular
$\Delta u_j/\eta=a_j\sum_{U_{ji}>0} y_i\beta_i x_i$.
Reset time and fix a horizon $T$. Extend $d,f$ by zero
outside $[0,T)$. Write
\[
      D_2=\sum_{t,j}f_{j,t}^2,\qquad
      Q=\sum_t\|g_t\|^2,\qquad V=\sum_t\|d_t\|^2 .
\]
In contrast to the earlier average over the full readout
energy, $D_2$ is comparable to actual squared hidden movement
divided by $\eta^2$, with constants depending only on the data.

For an integer $M\ge2$ define at each pre-step $0\le t<T$
\[
 z_{j,t}=|a_{j,t}|
   \sum_{\substack{y_i a_{j,t}>0,\ U_{ji,t}\le0\\
             \exists k\in[\max(0,t-M),t):\ U_{ji,k}>0}}
                             \beta_{i,t},\qquad
 Z_2=\sum_{t,j}z_{j,t}^2 .
\]
Extend $z$ by zero too. Only inactive gates of the correct
label with recent activity count. The sign and residual
are those at the terminal time $t$. A permanent mask
requires at most a finite initial charge.

Let $A_N b(t)=(N+1)^{-1}\sum_{l=0}^N b(t-l)$ and
$\|\cdot\|_2$ be the joint Euclidean norm over all times
and rows. Take $M=2^J$, $J\ge1$, $\eta M\le1$ and
$\eta B<1$.

**Theorem.** There is a constant $C_L$ independent of the
step, width, initialization, $J$ and horizon, such that
\[
 \sum_{q=0}^{J}\|A_{2^q}f\|_2^2+
      \sum_{l=1}^{M/2}\frac{1}{l}\sum_{t,j} f_{j,t} f_{j,t+l}
     \ \le\ C_{\rm init}+C_L\left(D_2+\sqrt{D_2 Z_2}\right).
                                                               \tag{1}
\]
Here $C_{\rm init}$ may depend on the step, $M$ and the
initial trajectory, never on $T$. In particular
\[
       (J+1)\|A_M f\|_2^2
        \le C_{\rm init}+C_L\left(D_2+\sqrt{D_2 Z_2}\right).     \tag{2}
\]
Constants may increase between displays.
All terms in the lag sum are nonnegative. This estimates
persistence of the **rowwise** residuals, including when
$D_2/\sum_t\|a_t\|^2$ is arbitrarily small.

## 1. The sign of the gate error

Let $G$ be $\log 2$ minus the training loss and $\theta$
the full parameter vector. The terminal linearization error
\[
 [U_{ji,t}]_+-[U_{ji,s}]_+
       -\mathbf1_{\{U_{ji,t}>0\}}(U_{ji,t}-U_{ji,s})
       =-|U_{ji,s}|\,\mathbf1_{\{\text{different activity bits}\}}
\]
is always nonpositive, including at either zero. Thus in the
[two-time comparison](DYADIC-LOSS-DRIFT.md#1-at-one-lag)
for $s<t$, denoting time differences by $\Delta_{st}$,
\[
 \begin{split}
 G_t-G_s &\ge d_t\cdot(\theta_t-\theta_s)
      - B\|\Delta_{st}a\|\|\Delta_{st}u\| - E(s,t),\\
 E(s,t)&=\sum_{j,i}\beta_{i,t}[y_i a_{j,t}]_+
                   |U_{ji,s}|\,\mathbf1_{\{\text{different activity bits}\}}.
 \end{split}                                                   \tag{3}
\]
Here the terminal residual has been kept. The middle error
is the product correction when the terminal readout replaces
the earlier one in the gate changes. Use Cauchy–Schwarz and
$\sum_i\beta_{i,t}\le1$.

For $s<0$ extend the parameters constantly by their initial
values. Summing (3) on $0\le t<T$, $s=t-l$, $1\le l\le N$,
as in that comparison, gives
\[
 \tfrac12 X_N\le \mathcal L_0/\eta+
        \left(\tfrac1{2(N+1)}+B\eta N\right)V+E_N,\quad
 X_N=\|A_N d\|_2^2,\quad
 E_N=\frac{\sum_{t,l} E(t-l,t)}{\eta(N+1)^2}.                   \tag{4}
\]
The loss term telescopes at each lag and $\mathcal L_0$
is the initial loss. The initial negative-time terms in
$E_N$ use only a fixed prefix of at most $M$ steps, so
their sum over scales is absorbed in $C_{\rm init}$.

## 2. A square-summable charge for all later switches

For a nonnegative finitely supported sequence $b$ put
$P b(s)=\max_{1\le k\le M}k^{-1}\sum_{j=0}^{k-1}b(s+j)$.
Then
\[
                          \|P b\|_2^2\le8\|b\|_2^2.              \tag{5}
\]
Indeed at threshold $x>0$ take the earliest uncovered
start with $P b>x$ and a witnessing interval. Continue
to the right with disjoint intervals covering all such
starts. On each the sum of $b$ over entries above $x/2$
exceeds half $x$ times the length. The number of starts
is therefore at most $(2/x)\sum_{b>x/2}b$. Integrating
against $2x\,dx$ proves (5). Use $P$ separately on
each row.

For fixed $s\ge0,j,i$ let $k\le M$ be the first later
lag of a change of activity, before $T$. If none exists
the cost is zero. The motion before the change gives
\[
                 |U_{ji,s}|\le B^2\eta k\, P f_j(s).
\]
At every contributing terminal time in (3) with lag
$\le M$, the coefficient of this distance is at most
$f_{j,t}+z_{j,t}$. An active terminal gate uses $f$,
an inactive one uses $z$ because it was active at $s$.
For each dyadic $N\ge k$ the sum of these coefficients
over the later times through $s+N$ is at most
$N\,P(f_j+z_j)(s+1)$. Since
$\sum_{N\ge k,\ {\rm dyadic}}1/N\le2/k$, the contribution
over all scales is bounded by
\[
                  2B^2 P f_j(s)\,P(f_j+z_j)(s+1).
\]
Sum over the fixed finite set of inputs, then use (5)
and Cauchy–Schwarz over rows and starts. This yields
\[
            \sum_{q=0}^J E_{2^q}
          \le C_{\rm init}+C_L(D_2+\sqrt{D_2Z_2}).             \tag{6}
\]
The point is to use residuals at **both** ends of the
estimate. Bounding every terminal coefficient by
$\omega_i |a_{j,t}|$ would lose this feature.

## 3. From velocities to persistence

For $I_j=\|u_j\|^2-a_j^2$ the
[imbalance identity](AVERAGED-LOSS-WITHOUT-A-CAP.md#4-summing-with-an-unrestricted-starting-state)
gives $I_j(t)\ge\min(0,I_j(0))$. Summing that identity
and using $\|\Delta u_j/\eta\|\le B f_j$ gives
$Q\le C_{\rm init}+B^2D_2$, $V\le C_{\rm init}+2B^2D_2$.
Summing (4) now bounds $\sum_{q=0}^J X_{2^q}$ by the
right side of (1), since $\eta M\le1$.

In any window of $A_N$ use only its intersection with
$[0,T)$, retaining the divisor $N+1$. If nonempty,
fix for row $j$ the sign $\sigma$ of its first readout,
choosing either sign at zero. On that window
\[
 f_{j,k}\le\sigma v\cdot(\Delta u_{j,k}/\eta)
             +(L+1)\eta\sum_{i\ {\rm in\ window}}|g_{j,i}|.
\]
Indeed the projection dominates $f_{j,k}$ at a matching
sign. At a discrepant sign its deficit is at most
$(L+1)|a_{j,k}|$, bounded by the readout variation.
Average, square, and sum using $\|v\|^2=2$ and
$\|A_N|g|\|_2\le\|g\|_2$. Thus
\[
           \|A_N f\|_2^2\le4X_N+2(L+1)^2\eta^2(N+1)^2 Q .
\]
The squared coefficients sum to $O_L(1)$ across the
dyadic scales. This proves the moving-average part of (1).
For lag $1\le l\le M/2$ choose the smallest dyadic
$N\ge2l$. In the square expansion the coefficient
$2(N+1-l)/(N+1)^2$ is at least $1/(5l)$.
Use nonnegativity to obtain the lag part.
Finally partition a window of length $M+1$ into
$\lceil(M+1)/(N+1)\rceil$ windows of length at most
$N+1$. By nonnegativity, padding and the triangle
inequality $\|A_M f\|_2\le2\|A_N f\|_2$.
This proves (2).

## 4. What a nonconvergent reversing pair would require

For the two positive-diversity survivors of
[the large-readout theorem](TWO-REVERSERS-LARGE-READOUTS.md),
both readouts reversing infinitely often and nonzero at
finite times, take the step sufficiently small for that
theorem with $K_0=2B$. Then either the parameters converge
to a finite balanced zero-readout endpoint or $D_2\to\infty$.

Indeed finite $D_2$ gives finite $Q,V$. The imbalance
is then bounded above, so the full norm satisfies
$\|\theta\|^2\le 2\|a\|^2+C_{\rm init}$. At all sufficiently
large readout norms the largest gate is at most $2B\|a\|$.
The large-readout theorem forbids any new increasing record
there. Hence the parameters are bounded. Each survivor is
active on some training input at every step, so bounded
logits give a uniform positive lower bound on each $R_j$.
Thus $\sum_t\|a_t\|^2<\infty$ and the
[finite endpoint argument](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
applies.

On the divergent alternative (2) gives
\[
       (J+1)\frac{\|A_M f\|_2^2}{D_2}
                \le C_L(1+\sqrt{Z_2/D_2})+o(1)                \tag{7}
\]
as $T\to\infty$ at fixed step. For example, prescribe
$\lambda>0$ and $K<\infty$. For sufficiently small step
depending on the data and these constants, choose
$J=\lfloor\log_2(1/\eta)\rfloor$. If along an unbounded
sequence of horizons both $\|A_M f\|_2^2\ge\lambda D_2$
and $Z_2\le K D_2$, the pair must converge. On a tail
with fixed masks the second restriction with $K=1$ is
automatic in the divergent case. The first can still
fail when the residual is concentrated on isolated
steps. This gives no unconditional bound on the dropped
gates or those concentrations. It also does not settle
the sign of a limiting zero probe logit.

### A smaller closure term

In (1) and (2) one may replace $\sqrt{D_2 Z_2}$ by
$\sqrt{D_2^- Z_2}$, where
\[
 f^-_j=|a_j|\sum_{U_{ji}>0,\ y_i a_j<0}\beta_i,\qquad
 D_2^-=\sum_{j,t}(f^-_{j,t})^2 .
\]
Indeed separate (3) into changes from inactive to
active and from active to inactive. For the former
keep the proof using $P f_j$ at the start and $P f_j$
at the later end. For the latter the first switch
from the initial active state requires a downward
change of at least $U_{ji,s}$. Every inner product
$x_i\cdot x_l$ in this grid is positive. Thus only
a force of label opposite to the **current** readout
can decrease that preactivation. The upper bound on
its distance to zero uses $P f_j^-$ in place of $P f_j$,
irrespective of sign changes before the first switch.
Use $P z_j$ at the later end and apply (5) as before.
This proves the refinement. A [two-input example](CORRECT-GATE-CLOSURE.md)
explains why local absorption of closure errors is delicate.

## 5. Checks

Independent AI review checked the lag and window estimates
and supplied the refined closure term.
Run `python -B verify_o8_residual_persistence.py`. The replay
checked 729 exact maximal and lag cases, 1,392 first changes,
and 750 padded sign windows. It checked (3) in floating point
on 6,048 pairs of actual logistic states including 518 correct
gate entries and 426 exits. These are finite checks of the
inequalities. They do not test the infinite-time conclusion
by extrapolation.
