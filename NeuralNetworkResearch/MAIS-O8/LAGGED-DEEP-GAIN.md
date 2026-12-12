# O8 — a polynomial estimate for deep gates without a height cap

Consider the simultaneous coin-line iteration for $L\ge4$,
$0<\varepsilon\le1$, and any fixed finite width. Constants may
depend on these data and the width. For the training rows put
\[
 U_{ji}=u_j\cdot x_i,\quad z_{ji}=[U_{ji}]_+,\quad
 m_i=y_i a\cdot z_i,\quad
 \beta_i=\omega_i/(1+\exp m_i),\quad
 R_j=\sum_{z_{ji}>0}\beta_i .
\]
Here $B=2L+1$ bounds the input norms, the positive weights sum to
one, and $y_i(0,-1,1)\cdot x_i\ge1$. Use the exact updates
\[
 g=\sum_i y_i\beta_i z_i,\quad
 h_j=\sum_{z_{ji}>0}y_i\beta_i x_i,\qquad
 \Delta a=\eta g,\qquad \Delta u_j=\eta a_j h_j .
\]
Write $G=\log2$ minus the logistic loss. At a pre-step define
\[
 q=\|g\|^2,\qquad d=\sum_j a_j^2 R_j,\qquad
 r_j=\sum_{z_{ji}>0,\ z_{ji}\ge\gamma |a_j|}\beta_i,\qquad
 e=\sum_j a_j^2 r_j^2,\quad 0<\gamma\le1.
\]
An active gate in the sum for $r_j$ is called deep. Over $0\le k<n$
write $Q,D,D_d$ for the sums of $q,d,e$, respectively.

**Theorem.** Suppose $A=\|a\|\le H$, $H\ge1$, at all vertices.
For a sufficiently large integer $N$, with the lower bound
depending only on the data and width, suppose
\[
              \eta H^2 N^4\le c,\qquad \eta N\le c\gamma .
\]
Then
\[
 D_d\le C\left(\frac{\log 2-G_0}{\eta}
           +NH^2+\frac{Q+D}{N}\right).                         \tag{1}
\]
There is no cap on any hidden vector, positive height, curvature,
logit or initial gradient. The masks can change at every step.
The left side uses the **square** of the active residual mass
on deep gates. Convergence needs a further argument since $D$
itself occurs on the right.

## 1. Lagged loss comparisons

At a step $k$ put
\[
 W_{j,k}=a_{j,k}\sum_i y_i\beta_{i,k}\Delta z_{ji,k},
 \qquad W_k=\sum_j W_{j,k}.
\]
We have $\|\Delta z_i\|\le B^2\eta\sqrt d$ and
$|W_{j,k}|\le B^2\eta a_{j,k}^2R_{j,k}$, including gate crossings.
For consecutive states use primes for the second state. Write
$J=\sum_i(\beta_i-\beta_i')(m_i'-m_i)$. Since the derivative
of $\log\beta_i$ has magnitude at most one and
$(x-y)(\log x-\log y)\ge4(\sqrt x-\sqrt y)^2$ for positive $x,y$
(by Cauchy–Schwarz on the integral of $1/\sqrt x$), we have
\[
 4\sum_i(\sqrt{\beta_i'}-\sqrt{\beta_i})^2\le J .
\]
Expand the margin difference using $z_i$ against $\beta_i$ and
$z_i'$ against $\beta_i'$. This gives
\[
 J=\eta(g-g')\cdot g+
       \sum_i y_i(\beta_i a'-\beta_i'a)\cdot\Delta z_i .
\]
The second term is bounded in absolute value by
$C\eta\sqrt d(H\sqrt J+\eta\sqrt q)$, using the preceding
square-root bound. Young's inequality and $\eta H^2\le1$ give
\[
 \sum_i(\sqrt{\beta_i'}-\sqrt{\beta_i})^2
          \le C\eta(q+q'+d).                                  \tag{2}
\]

For $0\le s<t<n$, $t-s\le N$, use the terminal tangent in
[the two-time comparison](AVERAGED-LOSS-WITHOUT-A-CAP.md#1-a-two-time-comparison).
Expanding the hidden difference as a telescoping sum gives
\[
 G_t-G_s\ge
 \eta g_t\cdot\sum_{k=s}^{t-1}g_k+\sum_{k=s}^{t-1}W_k
    - C\eta\sqrt\eta H(t-s)\sum_{k=s}^t(q_k+d_k).              \tag{3}
\]
Indeed the coefficient $\beta_{i,t}a_s-\beta_{i,k}a_k$ has norm
at most $C\sqrt\eta H\sum_{l=s}^t(\sqrt{q_l}+\sqrt{d_l})$
by (2). Multiply by the sum of absolute gate increments and
apply Cauchy–Schwarz.

Sum (3) over $t=0,\ldots,n-1$ and $h=1,\ldots,N$, putting
$s=\max(0,t-h)$ and allowing a trivial equality for $s=t$.
The left side is at most $P(\log2-G_0)$ where $P=N(N+1)/2$,
by telescoping separately for each lag. Extend $g$ by zero
outside the horizon. The readout terms divided by $\eta$ sum to
\[
 \sum_{l=1}^N (N+1-l)\sum_t g_t\cdot g_{t-l}
   =\frac12\sum_{t\in\mathbb Z}\left\|\sum_{l=0}^N g_{t-l}\right\|^2
          -\frac{N+1}{2}Q\ \ge -\frac{N+1}{2}Q .             \tag{4}
\]
No gradient beyond time $n-1$ is used. Every $W_k$ appears $P$
times except on the last $N$ steps. After division by $\eta P$
the endpoint error is at most $CNH^2$, and the error of (3)
is at most $C\sqrt\eta H N(Q+D)$. Thus
\[
 \sum_{k<n}W_k/\eta
     \le(\log2-G_0)/\eta+C NH^2+C(Q+D)/N .                    \tag{5}
\]

## 2. Lower estimate using the hidden paths

We show
\[
 \sum_{k<n}W_k/\eta\ge c' D_d-C'(NH^2+(Q+D)/N).               \tag{6}
\]
Use the [median cuts](RESIDUAL-SCALE-DRIFT.md#2-choosing-the-endpoints-by-a-repeated-mask)
per row on bins of $N$ pre-steps. Consecutive cuts give an
interval $[a,b)$ of length $T\asymp N$ with both endpoint
masks occurring at least $c' T$ times among its pre-steps.
Here $b<n$. The uncovered $O(N)$ steps cost $O(NH^2)$.
On each interval put
\[
       M=\max_{a\le k<b}|a_{j,k}|,\qquad Q_I=\sum_{k=a}^b q_k .
\]
The right endpoint is included in this last sum, so each
gradient is used at most twice per row.

Omit zero $M$. Discard intervals with $Q_I>T^2 H^2$, paying
for both the possible negative gain divided by $\eta$ and the
desired deep cost by $CTH^2\le C Q_I/T$. If two pre-step
readouts on the row differ by more than $\epsilon M$, the
cost is at most $CT M^2\le C_\epsilon\eta^2 T^2 Q_I\le C'Q_I/T$.
Here $\epsilon$ is a small fixed constant.

On all remaining intervals the row sign $s$ is fixed and
$|a_j|\ge M/2$. The total variation of each $\sqrt{\beta_i}$
is at most
\[
 C\sqrt{\eta T(Q_I+TH^2)}\le C\sqrt\eta H T^{3/2}
                          \le\kappa/\sqrt T                  \tag{7}
\]
by (2). Here $\kappa$ can be made arbitrarily small. As in
[the perturbed arc argument](WEIGHTED-HEIGHT-DRIFT.md#4-allowing-a-small-additive-error-in-the-arc-argument),
take $b_i$ to be the mean of the residual on the row's active
pre-steps for this input, or its initial residual if never
active. Put $S=\sum_{k=a}^{b-1}R_{j,k}$. The same sum using $b_i$
instead of the varying residuals is exactly $S$. The endpoint
masses for these weights are at most $C S/T$ by the mask counts.
Using (7), for every fixed $\epsilon>0$ we have
\[
       |\beta_{i,k}-b_i|\le\epsilon b_i+C_\epsilon\kappa^2/T .
\]
Thus for $w_k=u_{j,k}/(\eta M)$ the increments have the form of
the cited lemma, with relative error at most $3\epsilon$ and
total additive error at most $C_\epsilon\kappa^2$. Choose
$\epsilon$ small, then $\kappa$ small. For
$F(w)=\sum_i s y_i b_i[x_i\cdot w]_+$ the lemma gives
$F(w_b)-F(w_a)\ge S^2/(4T)$ when $S\ge S_0$ for a data
constant $S_0\ge1$.

For clarity the comparison with actual gain is
\[
 \left|\frac{\sum_{k=a}^{b-1}W_{j,k}}{\eta M^2}
   -\frac{|a_{j,a}|}{M}(F(w_b)-F(w_a))\right|
 \le \mu(S^2+S)/T+C_\mu\eta^2T^2 Q_I/M^2 .                   \tag{8}
\]
To verify it put $Z_i(w)=[x_i\cdot w]_+$ and sum by parts with
coefficients $|a_{j,k}|\beta_{i,k}/M$. Differences of the
coefficients at $k-1,k$ multiply $Z_i(w_b)-Z_i(w_k)$ of size
at most $C S$, zero unless the input is active at $b$ or $k$.
Replacing the initial residuals by $b_i$ costs at most
$CS(\kappa\sqrt S+\kappa^2)/T$ since only the endpoint masks
enter that term. On the indicated unions the sum over $i,k$
of $(\sqrt{b_i}+\kappa/\sqrt T)^2$ is at most $C(S+\kappa^2)$.
The sum of the squared consecutive changes of the square roots
is at most $C\eta(Q_I+TH^2)$ by (2). Thus the residual differences
cost at most
\[
 C S\sqrt{S+\kappa^2}\sqrt\eta HT\le C\kappa S\sqrt{S+\kappa^2}/T
\]
after decreasing $c$ in the step condition. The readout changes
cost $C\eta S\sqrt{TQ_I}/M$ by Cauchy–Schwarz. Apply Young's
inequality and take $\kappa$ small for any fixed $\mu>0$.

Every input deep at any pre-step stays active on the interval
by $B^2\eta T M<\gamma M/2$. Hence the union of such inputs
has total reference mass at most $S/T$ and actual mass at
most $C(S+1)/T$ at each pre-step by (7). Their total contribution
to $D_d$ on this row is at most $C M^2(S^2+S)/T$.
For $S\ge S_0$ use the arc gain and (8) with sufficiently
small $\mu$. For $S<S_0$ the endpoint masks give
$|F(w_b)-F(w_a)|\le C S^2/T$, so both the deep charge and
possible negative gain in scaled units cost at most
$CM^2 S/T$ apart from the $Q_I$ error. This fits
$C\sum_{k=a}^{b-1}a_{j,k}^2 R_{j,k}/N$. Sum, using
$\eta^2 T^2\le C/N$, to get (6), and combine with (5).

## 3. Consequence and check

For $I=\sum_j\|u_j\|^2-A^2$, the exact square identity gives
$\Delta I\le\eta^2(B^2d-q)$ and $I\ge-H^2$.
Thus if $D$ diverges on such a tail then
$\limsup D_d/D\le C'/N$. This is a test at a fixed step
with admissible $N$, without taking $N$ to infinity at
that step. In particular divergence cannot be carried
mainly by deep active gates of residual bounded below
independently of $N$ when $N$ is sufficiently large.

Run `python -B verify_o8_lagged_gain.py` for the finite
identities, including truncated horizons and switched gates.
The uniform constants and the compactness lemma are analytic.
