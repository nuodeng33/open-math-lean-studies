# O8 — entry at six times the logarithm of the norm

Use the original positive-diversity data at any fixed
$L\ge4$, finite width $m$, and fixed positive step $\eta$.
Write $N=\|\Theta\|$ for the full parameter norm and
$\mu$ for the least signed training logit. The test of
[logarithmic entry](LOGARITHMIC-MARGIN-ENTRY.md) can be
reduced to
\[
                         \mu\ge6\log N                         \tag{1}
\]
at a single sufficiently large $N$. The norm threshold
may depend on the data, step and width. We make no claim
that the coefficient is optimal or that every unbounded
trajectory must meet it.

Under (1) at such a state, the [whole direction](DIRECTION-CONVERGENCE.md)
converges, the normalized minimum margin tends to a level
at least $\sqrt3/8$, and the probe logit tends to minus
infinity. In fact
\[
 \lim_{k\to\infty}\frac{f_{\Theta_k}(X_*)}{\log k}
       \le-\frac{\lceil L/2\rceil}{1+\lceil L/2\rceil}.
\]
These follow from [the levels theorem](POSITIVE-MARGIN-LEVELS.md)
and [the diagonal cover](DIAGONAL-COVER-MARGIN.md) once
the escape criterion holds.

## 1. Short blocks with relative errors

As in the previous logarithmic test let
$P=-\log\sum_i\omega_i e^{-F_i(\Theta)}$,
$W=P/N^2$, $\psi=\mu/N^2$ and $B=2L+1$.
Use $\omega_*=\min_i\omega_i$, $C_*=\log(1/\omega_*)$.
At a block start assume
\[
  \mu\ge6\log N-C_*,\qquad
                 \psi\le\psi_0=\omega_* /(16\sqrt2).         \tag{2}
\]
When the second condition fails, apply positive-margin
escape directly at large $N$. Put
\[
 T=\lfloor c_0 N^4\rfloor,\quad
 R=\sum_i\beta_i,\quad \tau=\eta R,\quad
             \rho=T\tau,\quad \Delta=N^2\rho .
\]
Here $c_0>0$ can be taken sufficiently small after the
data, step and the constant loss allowances below have
been fixed. Indeed $\Delta\le c_0\eta e^{C_*}$. Constants
in $O(\cdot)$ are independent of $c_0$ for sufficiently
small $c_0$ unless indicated.

Write $\theta^t=\Theta_t/N=(a^t,u^t)$ with the **initial**
norm throughout this block. Define
\[
 V_t=(\theta^{t+1}-\theta^t)/\tau,\qquad
 v=(\theta^T-\theta^0)/\rho,\qquad
 S=T^{-1}\sum_{t<T}\|V_t\|,\qquad A=\|v\|.
\]
As before all block states have norm at most two in these
coordinates, and all margins differ from their initial
values by at most one, by first exit with $\Delta$ small.
Hence $S\le C$. Using the actual path length improves
the coefficient errors:
\[
 \|\theta^t-\theta^0\|\le\rho S,\qquad
 |F_i(\Theta_t)-F_i(\Theta_0)|\le 2B\Delta S,\qquad
       \beta_{i,t}/\beta_i=1+O(\Delta S).                     \tag{3}
\]
Set $\pi_i=\beta_i/R$ at the start and
\[
  g_j=\sum_i\pi_i y_i [u_j^0\cdot x_i]_+,\qquad
  h_{j,t}=\sum_{i:u_j^t\cdot x_i>0}\pi_i y_i x_i,\qquad
  G=(g,(a_j^0\bar h_j)_j)
\]
where a bar denotes the mean over the pre-steps.
The readout velocities differ from $g$ by $O(\Delta S)$.
The hidden velocities in each row differ from $a_j^0 h_{j,t}$
by the same order. Hence $v-G=O(\Delta S)$.

In fact $S\le C A$. The mean norm of the readout
velocities is at most $\|v_a\|+O(\Delta S)$. For each
row,
\[
  T^{-1}\sum_{t<T}\|h_{j,t}\|
     \le B (0,-1,1)\cdot\bar h_j\le\sqrt2 B\|\bar h_j\|.
\]
Multiply by $|a_j^0|$ and use the hidden approximation.
Summing and absorbing $O(\Delta S)$ proves the claim,
so also $v-G=O(\Delta A)$.

## 2. A multiplicative lower bound

Write $\bar\psi=\sum_i\pi_i F_i(\theta^0)$.
Both $\bar\psi$ and $W$ lie in $[\psi,\psi+C/N^2]$.
For a row with a mask change the changed gate has initial
absolute height at most $B\rho S$. Thus
\[
  g_j=u_j^0\cdot\bar h_j+O(\rho A),\qquad
  \theta^0\cdot G=2\bar\psi+O(\rho A).
\]
For a minimizing training input its initial probability
$\pi_i$ is at least $\omega_*/2$. Some row contributes
at least $\psi/m$ to this normalized signed output.
Both its readout magnitude and the positive gate height
are therefore at least $\psi/(mB)$. Since
$\rho A=O(N^{-2})=o(\psi)$ this gate stays on throughout
the block. Thus $\|\bar h_j\|\ge\omega_* /(2\sqrt2)$
by projection on the separator. Also
$\bar\psi\le\omega_* /(8\sqrt2)$ for large $N$. The
same dot product as in the
[transverse estimate](LOGARITHMIC-MARGIN-ENTRY.md#a-lower-bound-for-the-transverse-part)
shows
\[
             \|G-2\bar\psi\theta^0\|\ge c\psi .
\]
Indeed the row pairing with $(2\bar\psi,\bar h_j)$
is $a_j^0(\|\bar h_j\|^2-4\bar\psi^2)+O(\rho A)$.
Expanding the square now gives
$\|G\|^2\ge4\bar\psi^2+c^2\psi^2-O(\bar\psi\rho A)$,
with the last error $o(\psi^2)$. By (3) and $S\le C A$,
taking $c_0$ small enough there exists a fixed $\nu>0$
such that
\[
                              A\ge(2+\nu)\psi .               \tag{4}
\]

## 3. The gain and iteration

Fix a small $\xi>0$ after $\nu$ is chosen. Use the
[relative hidden gain](RELATIVE-HIDDEN-GAIN.md)
with this loss, and let $\delta$ be its error allowance.
Take $c_0$ still smaller if needed. We have
\[
 \frac{P_T-P}{N^2\rho}\ \ge\
                 (1-\xi) A^2-O((\Delta+N^{-4})A^2)-C_\xi/T. \tag{5}
\]
Here are details of the error accounting.

The derivative weights of $P$ in the raw logits on the
line segment joining the endpoint logits are
$(1+O(\Delta A+N^{-6}))\pi_i$, using (2)–(3).
The endpoint logits in normalized coordinates differ by
$O(\rho A)$, so replacing the weights by $\pi$ costs
$O(\Delta A^2+N^{-6}A)=O((\Delta+N^{-4})A^2)$
after division, by (4). The readout part gives
$g\cdot v_a=\|v_a\|^2+O(\Delta A^2)$ and the cross
product of changes costs $O(\rho A^2)$.

For $|a_j^0|>K\rho A$ with $K$ sufficiently large
depending on $\delta$, apply the relative gain to
$w_t=u_j^t/(\tau |a_j^0|)$ with weights $\pi_i$
and sign of $a_j^0$. The step has coefficient ratios
$(a_j^t/a_j^0)(\beta_{i,t}/\beta_i)$ within $\delta$
of one by (3) and the choices of $K,c_0$.
Multiplying the gain by $(a_j^0)^2/T$ shows
\[
 \frac{a_j^0}{\rho}\sum_i \pi_i y_i
       \left([u_j^T\cdot x_i]_+-[u_j^0\cdot x_i]_+\right)
             \ge(1-\xi)\|v_{u_j}\|^2-C_\xi(a_j^0)^2/T .
\]
For $|a_j^0|\le K\rho A$ all pre-step readouts in that
row are $O_\xi(\rho A)$, so $\|v_{u_j}\|=O_\xi(\rho A)$
and both the left and the desired square cost
$O_\xi(\rho^2 A^2)$ by Lipschitz continuity. This error
fits the last allowance in (5). This proves (5).

The exact norm increment factor gives
\[
 \frac{N_T^2}{N^2}\frac{W_T-W}{\rho}
       =\frac{P_T-P}{N^2\rho}
           -W(2\theta^0\cdot v+\rho A^2).
\]
By (4) we have $2W/A\le(2+o(1))/(2+\nu)$, while
$1/T=o(A^2)$ since $N^4\psi^2\to\infty$ in (2).
Choose $\xi$ small and then $c_0$ sufficiently small.
The right side is strictly positive for large $N$.

At the original input of (1), $P\ge6\log N$. Since $W$
increases between block starts and $\log N/N^2$ decreases
at large $N$, each new block start retains $P\ge6\log N$
and hence (2) unless it is already in the fixed positive
margin regime. All intermediate margins are positive and
the norm increases. If blocks continue indefinitely, the
norm must diverge by the exact radial increment, and
$\liminf W$ along block starts is at least the original
positive value. Thus $\psi$ has a positive lower bound
on this subsequence, giving escape in this case as well.

## 4. Checks

Run `python -B verify_o8_six_log_entry.py`. The finite
replay uses exact fractions to check the peeling and
energy calculations, including 299 middle blocks, 120
high ends and 320 normalized energy differences.
An independent AI audit checked both proofs. The replays
test inequalities on synthetic data. They do not certify
a threshold norm or the infinite sequence of blocks.
