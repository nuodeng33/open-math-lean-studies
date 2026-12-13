# O8 — finitely many escape levels and the training-margin scale

Use [positive-margin escape](POSITIVE-MARGIN-ESCAPE.md) with
$L\ge4$, positive diversity, any fixed finite width $m$ and
any fixed positive step. Write $\Theta_k=N_k\theta_k$,
$N_k=\|\Theta_k\|$, $F_i$ for the signed training logits and
$\psi(\theta)=\min_i F_i(\theta)$ on the unit sphere. Assume
entry as in that theorem. Equivalently, for the proof below
it suffices that $N_k\to\infty$ and $\liminf\psi(\theta_k)>0$.
Write $\beta_i=\omega_i/(1+\exp F_i(\Theta))$,
$R=\sum_i\beta_i$, $B=2L+1$. All logarithms are natural.

**Theorem.** There is a positive level $\psi_\infty$ in a
finite data-dependent list such that
\[
\begin{split}
 \psi(\theta_k)&\longrightarrow\psi_\infty,\qquad
             N_k^2/\log k\longrightarrow1/\psi_\infty,\\
 \min_i F_i(\Theta_k)&=\log k+\log\log k+O(1),\qquad
            R_k\asymp 1/(k\log k).                            \tag{1}
\end{split}
\]
Every normalized cluster point is stationary in the sense
of §1. Along a subsequence with $\theta_k\to\theta_*$,
simultaneously for every input,
\[
      F_i(\Theta_k)/\log k\longrightarrow
                         F_i(\theta_*)/\psi_\infty\ge1 .       \tag{2}
\]
Thus all signed training logits are of order $\log k$ and the
lower envelope in (1) has the indicated second term. This
does not assert convergence to a unique normalized vector.

## 1. Stationarity and a finite list

At a normalized vector $\theta=(a,u)$ let $\lambda_i\ge0$
sum to one, supported on the minimizing inputs for $\psi$.
Allow $0\le\lambda_{ji}\le\lambda_i$, requiring equality
with $\lambda_i$ on strict active gates and zero on strict
inactive gates. Write
\[
 h_j=\sum_i y_i\lambda_{ji}x_i,\qquad
 g_j=u_j\cdot h_j=\sum_i y_i\lambda_i[u_j\cdot x_i]_+,\qquad
 G=((g_j)_j,(a_j h_j)_j).
\]
Call $\theta$ stationary if some such weights give
$G=2\psi\theta$. These are precisely the zero velocities
in the inclusion used in
[the normalized path argument](POSITIVE-MARGIN-ESCAPE.md#2-positive-subcritical-intervals).
In particular the conditions on the weights have closed
graph, including where several gates tie. At positive
stationarity,
\[
      a_j h_j=2\psi u_j,\qquad u_j\cdot h_j=2\psi a_j .
\]
Pairing the first identity with $u_j$ gives
$\|u_j\|^2=a_j^2$, also for zero rows. Hence
$\sum_j a_j^2=1/2$.

Fix the set $I$ of minimizing inputs, the indices $J$
of nonzero rows and, on these rows, the strict activation
sets $M_j$ and tie sets $T_j$. For a probability vector
$\mu$ on $I$ put
\[
 L_j(\mu)=\operatorname{proj}_{\operatorname{span}\{x_i:i\in T_j\}^\perp}
                         \sum_{i\in M_j}\mu_i y_i x_i .
\]
Here $\mu_i=0$ outside $I$. Since $h_j$ is proportional
to $u_j$ on $J$, projecting the stationarity expression
for $h_j$ gives $L_j(\lambda)=h_j$ and
$\|h_j\|=2\psi$. For every $\mu$ on this simplex,
\[
 \psi=\sum_{i\in I}\mu_i F_i(\theta)
     =\frac{1}{2\psi}\sum_{j\in J} a_j^2 h_j\cdot L_j(\mu)
     \le \tfrac12\max_{j\in J}\|L_j(\mu)\| .
\]
Thus
\[
                 2\psi=\min_{\mu}\max_{j\in J}\|L_j(\mu)\| .   \tag{3}
\]
There are only finitely many choices of $I,J,M_j,T_j$.
The positive numbers given by (3) form a sufficient list
of possible levels, even if choices not actually realized
are included. For a realized type, every minimizing $\mu$
must satisfy $L_j(\mu)=h_j$ for every $j\in J$, by
equality in the displayed inequality and $a_j^2>0$.
Consequently the possible ratios $u_j/a_j$ for nonzero
rows of stationary positive-margin vectors also form
a finite set.

## 2. Convergence of the normalized margin

On any closed positive margin interval containing no
listed level, the allowed velocities $G-2\psi\theta$
have norm bounded below by a strictly positive constant.
Indeed the unit sphere and allowed weights form a compact
set by the closed-graph observation, and a zero would
give a listed level. If this set is empty the corresponding
interval cannot be visited.

The proof of the finite-interval gain estimate in
[positive-margin escape, §2](POSITIVE-MARGIN-ESCAPE.md#2-positive-subcritical-intervals)
applies to any such interval, replacing the explicit
subcritical speed bound by this minimum. In detail, on
the clock with increments $\tau=\eta R$, vanishing mesh
and bounded durations give limiting paths satisfying
\[
           \dot\theta=G-2\psi\theta,\qquad
             \frac{d}{dt}\psi=\|\dot\theta\|^2
                    \quad\text{almost everywhere}.           \tag{4}
\]
The support comparison needs only a fixed positive
lower margin. Thus for any fixed duration at most two
the gain is bounded below by a positive constant times
that duration minus an arbitrarily small fixed error
at sufficiently large norm. As in §3 there, on a
strictly interior closed subinterval, sufficiently late
downward passages are impossible by subdividing into
unit-duration pieces and a last remainder.

If the lower and upper limiting margins differed, their
open gap would contain a closed interval of positive
length avoiding the finite list, with arbitrarily late
downward passages through its interior. This proves
convergence. The limit belongs to the list since otherwise
a whole tail lies in such an interval, and the clock has
infinite duration. The latter follows from $N_k\to\infty$
and $N_{k+1}\le(1+B\tau_k)N_k$.

From any subsequence approaching a cluster point take
forward clock windows ending at the first passage of
duration one. By (4) a limiting path on such windows
has constant $\psi$, hence is constant. At almost every
time its weights supply stationarity of this cluster
point, proving the assertion for all of them.

## 3. Logarithmic size

Write $x_k=N_k^2$, $m_k=\min_i F_i(\Theta_k)$ and
take $0<\alpha<\psi_\infty$. On a late tail $m_k\ge\alpha x_k$.
By the radial identity of the escape proof, for fixed
positive constants,
\[
 c x_k e^{-m_k}\le x_{k+1}-x_k\le C x_k e^{-m_k}.             \tag{5}
\]
Indeed $\min_i\omega_i\,e^{-m_k}/2\le R_k\le e^{-m_k}$
and all normalized margins lie in $[\alpha,B/2]$.
For each $0<\epsilon<\psi_\infty$ the increments in
(5) are eventually between
$e^{-(\psi_\infty+\epsilon)x_k}$ and
$e^{-(\psi_\infty-\epsilon)x_k}$, by using half this
slack for convergence of $m_k/x_k$. They tend to zero.
Thus the increments of $e^{(\psi_\infty+\epsilon)x_k}$
are bounded below by a positive constant, and those
of $e^{(\psi_\infty-\epsilon)x_k}$ are bounded above.
This gives $x_k/\log k\to1/\psi_\infty$, and (2)
follows by homogeneity.

## 4. The second logarithm

Use the raw smooth minimum
\[
               P_k=-\log\sum_i\omega_i e^{-F_i(\Theta_k)} .
\]
It satisfies $m_k\le P_k\le m_k+\log(1/\min_i\omega_i)$.
We claim that for one fixed sufficiently large integer $T$
and all sufficiently late $k$,
\[
            c_T x_k R_k\le P_{k+T}-P_k\le C_T x_k R_k .       \tag{6}
\]
This step must account for changes in the ReLU gates.

Use local indices $0,\ldots,T$ and put $N=N_0$,
$\tau=\eta R_0$, $\pi_i=\beta_{i,0}/R_0$ and
$\theta_0=(a,u)$. Here $a,u$ denote **normalized**
initial coordinates, and use $a^t,u^t$ for the actual
coordinates at time $t$ divided by the same $N$.
For any fixed $T$, uniformly over these times as the
starting vertex goes to infinity,
\[
\begin{gathered}
 \|(a^t,u^t)-(a,u)\|=O_T(\tau),\qquad
 F_i(\Theta_t)-F_i(\Theta_0)=O_T(N^2\tau)=o(1),\\
                     \beta_{i,t}/\beta_{i,0}=1+o(1).
\end{gathered}
\]
These estimates follow by finite induction using the
bounded gradient on the unit ball, homogeneity and
$|(\log\beta_i)'|\le1$ in the raw margin. Since
$\tau\le\eta e^{-\alpha N^2}$, the induction errors
vanish. In particular $\|(u_j^{t+1}-u_j^t)/\tau\|\le
2B|a_j^t|$ eventually.

Set $g_j=\sum_i y_i\pi_i[u_j\cdot x_i]_+$.
The readout steps satisfy
$(a^{t+1}-a^t)/\tau=g+o(1)$ by continuity of the
heights. Also $a\cdot g\ge\alpha$ and $\|a\|\le1$,
so $\|g\|\ge\alpha$. The derivative weights of the
smooth minimum in the raw margins are $(1+o(1))\pi_i$
throughout the segment joining the endpoint logits,
by the preceding estimates and $m_0\to\infty$.
Expanding the product difference at the two ends gives
\[
 \frac{P_T-P_0}{N^2\tau}=T\|g\|^2+
       \sum_j \frac{a_j}{\tau}\sum_i y_i\pi_i
              \big([u_j^T\cdot x_i]_+-[u_j\cdot x_i]_+\big)+o(1).
                                                                  \tag{7}
\]
The product of two coordinate differences costs $O_T(\tau)$
here, and no derivative of a rectifier at a switch was used.

We bound the sum over rows in (7) below by
$-\alpha^2T/2$ after choosing $T$. Fix a small
$\epsilon>0$. If $|a_j|\le\epsilon$, that row costs at
most $C B^2\epsilon^2 T$ in absolute value by its step
bound. If $|a_j|>\epsilon$ put $w_t=u_j^t/(\tau |a_j|)$,
$s=\operatorname{sgn}a_j$ and
$r_t=\sum_{w_t\cdot x_i>0}\pi_i$. Its contribution equals
$a_j^2(F(w_T)-F(w_0))$ with
$F(w)=\sum_i s y_i\pi_i[w\cdot x_i]_+$. The steps of $w_t$
have relative coefficient errors $o(1)$ from the corresponding
masked frozen gradient, since
$a_j^t/a_j=1+o(1)$ and $\beta_{i,t}/\beta_{i,0}=1+o(1)$.
If $\sum_{t<T}r_t<\epsilon T$, the gain costs at most
$2B^2\epsilon T$ in absolute value by the path length.
Otherwise the two endpoint masses are at most one and
therefore at most $\epsilon^{-1}$ times the mean mass.
The [long-path lemma](RESIDUAL-SCALE-DRIFT.md#1-a-long-path-lemma-with-bounded-endpoint-masses)
gives nonnegative gain after taking $T$ large enough
that $\epsilon T$ exceeds its fixed threshold and then
starting sufficiently late. Choose $\epsilon$ first
so the other costs over all rows total at most
$\alpha^2 T/2$. This proves the lower bound of (6)
by (7). The upper bound follows from the margin
variation estimate.

Finally $P_k\asymp x_k$ and $R_k\asymp e^{-P_k}$.
On a progression of stride $T$ the positive increments
in (6) are therefore between fixed multiples of
$P_k e^{-P_k}$, tending to zero. The mean value theorem
shows that $e^{P_k}/P_k$ has increments bounded above
and below by positive constants on each such progression.
Consequently $e^{P_k}/P_k\asymp k$ over all times,
and $P_k=\log k+\log\log k+O(1)$ since $P_k\asymp\log k$.
This proves the remaining claims of (1).

## 5. Finite checks

Run `python -B verify_o8_positive_margin_levels.py`.
The replay checks invariance of the projection to changes
in the tied coefficients in 240 rational examples, and the
radial identity and smooth-minimum bounds through 1,440
simultaneous updates. These checks are separate from the
proofs of stationarity and the infinite-time asymptotics.
