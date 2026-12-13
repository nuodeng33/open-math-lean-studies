# O8 — total movement during passages of full readout rank

Use [the divergent scale setting](DIVERGENT-SCALE-LOGITS.md),
in particular $P\to\infty$, $PA\le C$ on a tail,
positive diversity and any fixed step. Put $D_n=\|a_{n+1}-a_n\|$
and $Q_n=Z_n^\top Z_n$.

**Theorem 2.** At any fixed finite width, deterministically,
\[
                    \lambda_{\min}(Q_n)/P_n^2\longrightarrow0.
                                                               \tag{1}
\]
In fact there is $K$ depending on the data, width, step
and $C$ such that on any late interval $[p,q]$ with
$\lambda_{\min}(Q_t)\ge K$ and $S/2\le P_t\le 2S$ throughout,
\[
                    \sum_{p\le t<q} A_t=o(S) .                \tag{2}
\]
Here the little-oh is uniform as $p\to\infty$ along the
given trajectory, with no bound on the interval length.
In particular (2) controls the total variation of the
hidden parameters. The threshold in (2) is for the
**unnormalized** matrix.

## 1. A fixed block of steps

Bounded $PA$ gives uniformly bounded logits and hence
a fixed lower bound $\beta_*>0$ for all residuals.
We first work on late intervals with both scale bounds
and with every row having at least one active input at
each vertex. There exist a fixed integer $N\ge2$ and
$c>0,C_1<\infty$ such that if $e=n+N$ is in the interval,
with $n$ also in it, then
\[
 G(f_e)-G(f_n)\ \ge\
          c\sum_{t=n}^{e-1}A_t^2-C_1\sum_{t=n}^e D_t^2.       \tag{3}
\]
By concavity at the final logit vector the left side
is at least
\[
 g_e\cdot(a_e-a_n)+
       \sum_{ij}y_i\beta_{i,e}a_{j,n}(Z_{ij,e}-Z_{ij,n}).
                                                               \tag{4}
\]
The first term costs at most $C_{\eta,N}\sum_n^e D_t^2$
since $g_e=(a_{e+1}-a_e)/\eta$. Put $M=\max_{n\le t<e} A_t$.
The second term costs at most $C_{\eta,N}M^2$ in absolute
value by Lipschitz continuity and the hidden update.
This suffices if $\sum_n^e D_t^2\ge\delta^2 M^2$ for any
fixed $\delta>0$, increasing $C_1$ as needed.

In the other case $M>0$, all readouts throughout the block
differ from $a_n$ by at most $\sqrt N\delta M$. Hence
some coordinate has one sign and magnitude at least
$M/(2\sqrt m)$ throughout, for sufficiently small
$\delta$ after $N$ is fixed. Moreover
\[
       |\beta_{i,t}-\beta_{i,e}|
              \le C_{\eta,N,C}(\delta+S^{-2})
                   \quad (n\le t\le e)
\]
since the readout change times the maximum activation
costs $O_N(\delta MS)$, and the hidden movement times
the readout costs $O_{\eta,N}(M^2)$, with $MS\le2C$.

Use [the finite rank-three estimate (2)](LOGARITHMIC-MARGIN-ENTRY.md#1-a-finite-estimate-for-time-averaged-hidden-motion)
on each row's $w_{j,t}=u_{j,t}/(\eta M)$ with fixed
coefficients $y_i\beta_{i,e}a_{j,n}/M$ of total absolute
sum at most one. The step errors are at most
$C_{\eta,N,C}(\delta+S^{-2})$. For the fixed-sign
coordinate above the mean step has norm at least
$\beta_* /(2\sqrt{2m})$ by projection on the signed
separator $v=(0,-1,1)$. Choose the tolerance $\epsilon$
in that estimate sufficiently small, then $N$ sufficiently
large that the sum over rows of the defects
$C_2(\epsilon N+\epsilon^{-5})$ is less than half the
resulting positive squared-mean contribution times $N$.
Finally choose $\delta$ small and $S$ large enough for
all the step errors to fit. The total gain supplied by
the estimate, multiplied by $\eta M^2$, is exactly a
lower bound for the second term of (4). It is at least
$c N M^2$ for some $c>0$. This proves (3).
All constants in (3) were chosen before $K$.

## 2. The full-rank estimates

On the interval of (2) every row is active. At fixed
$Z_t$, the readout gradient changes between $a_t$ and
$a_{t+1}$ by a negative definite matrix times their
difference, whose negative is at least $c_0 Q_t$ in
quadratic form. Indeed all intermediate logits are
bounded using $P_t A_{t+1}\le4C$, and the scalar logistic
curvatures have a positive lower bound there. At fixed
$a_{t+1}$ the remaining gradient change due to
$Z_{t+1}-Z_t$ has norm at most
$C_3(1+P_t A_{t+1})\|Z_{t+1}-Z_t\|\le C_4 A_t$,
by the residual Lipschitz bound. Consequently, for
$p\le t<q$,
\[
             c_0 K D_t\le(D_t+D_{t+1})/\eta+C_4 A_t.
\]
For any small $\gamma>0$ take $K$ so large that
$D_t^2\le\gamma(A_t^2+D_{t+1}^2)$. Thus for $p<r\le q$
\[
       \sum_{t=p}^r D_t^2\le
               2\gamma\sum_{t=p}^{r-1}A_t^2+2D_r^2 .
\]
Sum (3) over consecutive blocks of length $N$, choosing
$\gamma$ small enough to absorb the first term including
the double count at block boundaries. For $r=p+iN\le q$,
\[
       c_5 F_r\le G(f_r)-G(f_p)+C_5D_r^2,\qquad
                  F_r=\sum_{t=p}^{r-1}A_t^2.                  \tag{5}
\]
In particular $F_r=o(1)$ uniformly by
[logit convergence](DIVERGENT-SCALE-LOGITS.md) and
$D_r\to0$.

## 3. Summing the lengths

At any vertex of the interval Taylor expansion from
$f_t$ to zero, using $G(0)=0$, gives
\[
 c_6\|f_t\|^2 \le G(f_t)-a_t\cdot g_t
                            \le C_6\|f_t\|^2.
\]
With $\sqrt K A_t\le\|f_t\|\le C_7 S A_t$ this yields
\[
       -C_8D_t^2/K\le G(f_t)
             \le C_8(S^2 A_t^2+D_t^2/S^2)
\]
with constants independent of $K\ge1$. In (5) absorb
the possible initial loss by enlarging $K$, since
$D_p^2\le2(A_p^2+A_{p+1}^2)\le2F_r$ for $i\ge1$.
At every interior grid point $r$ for which $r+N\le q$
this gives
\[
          F_r\le C_9 S^2(A_r^2+A_{r+1}^2)
                 \le C_9 S^2(F_{r+N}-F_r).                  \tag{6}
\]
This step keeps the estimate useful even at limiting
logit zero.

Starting at the last grid point, group complete blocks
backwards in batches of $\lceil C_9 S^2\rceil$ blocks
with a possibly shorter initial batch. Each full batch
at least halves $F$ backwards by (6) and Bernoulli's
inequality. By Cauchy–Schwarz the sum of $A_t$ in the
batch with right endpoint $r$ is at most $C_{10} S\sqrt{F_r}$.
Sum this geometric bound and use (5) at the last grid
point. At most $N-1$ extra steps cost $O(N/S)$. This
proves (2).

Finally if (1) fails, start at arbitrarily late $p$
with least singular value of $Z_p$ at least $\alpha S$,
where $S=P_p$ and $\alpha>0$ is fixed. Stop on leaving
$[S/2,2S]$ or on dropping below $\alpha S/2$ in least
singular value. A stop exists since $P\to\infty$.
Apply (2) through the preceding vertex, adding one last
step of size $O(1/S)$. The total change of $Z$ is $o(S)$,
contradicting the stop by the norm Lipschitz bound for
singular values and the maximum. This proves (1).
