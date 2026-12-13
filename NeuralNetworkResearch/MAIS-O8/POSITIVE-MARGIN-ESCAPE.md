# O8 — escape from one state of positive normalized margin

Use the original simultaneous update, $L\ge4$, positive
diversity, **any fixed finite width** $m$ and **any fixed
step** $\eta>0$. Write $\Theta=(a,(u_j)_{j=1}^m)$,
$N=\|\Theta\|$, and, for $N>0$, let $\theta=\Theta/N$.
Use the training inputs $x_i=(1,p_i,c_i)$, labels
$y_i=\operatorname{sgn}(c_i-p_i)$, weights $\omega_i>0$
of sum one, and $B=2L+1$. Define
\[
 \begin{split}
 F_i(\Theta)&=y_i\sum_j a_j[u_j\cdot x_i]_+,\qquad
 \psi(\theta)=\min_i F_i(\theta)
                   =\frac{\min_i F_i(\Theta)}{N^2},\\
 \beta_i&=\omega_i/(1+\exp F_i(\Theta)),\qquad
 R=\sum_i\beta_i,\qquad \psi_*=\frac{1}{2\sqrt2\,m}.
 \end{split}
\]
Use the full norm, including any training-dead units still
in the model. Alternatively remove them at a finite reset
and use the remaining width and norm in the test. They give
only a constant probe offset.

**Theorem.** For any $\delta>0$ there exists a finite
$N_0$ depending only on the data, width, step and $\delta$
such that a single vertex with
\[
                  N\ge N_0,\qquad \psi(\theta)\ge\delta       \tag{1}
\]
implies all of the following for its future.

* The normalized minimum training margin stays above or
  equal to $\min(\delta/2,\psi_*/2)$, and
  $\liminf_{k\to\infty}\psi(\theta_k)\ge\psi_*$.
* $N_k\to\infty$, every signed training margin tends to
  positive infinity, and $\sum_k\|\Delta\Theta_k\|^2<\infty$.
* All unbounded units have eventual strict readout signs.
  Both signs occur among them. The total logit at
  $X=(1,\lceil L/2\rceil,0)$ tends to minus infinity,
  so the strict verdict is eventually zero.

These are deterministic conclusions, including trajectories
with gate changes, finite ties and readout zeros. Entry for
some $\delta>0$ is equivalent to the existence of a
sequence $N_{k_j}\to\infty$ with $\liminf_j\psi(\theta_{k_j})>0$.
Indeed it gives entry for some $\delta$, and the conclusions
give such a sequence. No quantitative value for $N_0$ is
obtained here.

For $m\ge2$ the entry set contains a nonempty open subset
of positive Gaussian probability at every scale. Take $v=(0,-1,1)$ and put the
first two normalized rows at
$(1/2,v/(2\sqrt2))$, $(-1/2,-v/(2\sqrt2))$, with any
other rows zero. The joint norm is one and every normalized
margin is at least $1/(4\sqrt2)$. Choose $\delta$ strictly
smaller, scale the parameters to any norm above $N_0$, and
use continuity. This example does not require the additional
rows of a perturbed initialization to stay dead.

## 1. The update on the unit sphere

At a unit vector $\theta=(a,u)$ use the masked derivative
\[
     G_i(\theta)=\big((y_i[u_j\cdot x_i]_+)_j,\,
            (y_i a_j\mathbf1_{\{u_j\cdot x_i>0\}}x_i)_j\big).
\]
Here and in the limit argument $a,u$ in unit-vector
expressions denote the normalized coordinates. This is
the specified derivative including the zero-gate convention.
It satisfies
\[
 \|G_i(\theta)\|\le B,\qquad \theta\cdot G_i(\theta)=2F_i(\theta).
\]
Each $F_i$ is $B$-Lipschitz on the closed unit ball, by
integration on line segments or the product difference
bound. The minimum has the same Lipschitz bound.

At the actual step set
\[
             \lambda_i=\beta_i/R,\qquad
 G=\sum_i\lambda_i G_i(\theta),\qquad \tau=\eta R .
\]
The exact simultaneous update gives
\[
\begin{split}
 \Theta' &= N(\theta+\tau G),\\
 (N')^2/N^2 &=1+4\tau\sum_i\lambda_i F_i(\theta)
                                                   +\tau^2\|G\|^2,\\
 \theta'-\theta&=\tau (I-\theta\theta^\top)G+O_B(\tau^2)
                                 \qquad (B\tau\le1/4).        \tag{2}
\end{split}
\]
The last line is the uniform Taylor estimate for normalization
away from the origin, even if a training gate changes in
this step. Whenever $\psi\ge l>0$ we have
$0<\tau\le\eta e^{-l N^2}$ and $N'\ge N$.

## 2. Positive subcritical intervals

Fix $0<l<h<\psi_*$. There exists $c(l,h)>0$ such that
for any $\epsilon>0$ the following holds for all sufficiently
large initial norms on a finite interval $[s,t]$. If
$l\le\psi(\theta_k)\le h$ at its vertices and
$T=\sum_{s\le k<t}\tau_k\le2$, then
\[
             \psi(\theta_t)-\psi(\theta_s)
                                 \ge c(l,h)T-\epsilon .       \tag{3}
\]
There is no lower bound on any of the time increments.
We prove (3) by limits of intervals on actual trajectories
at the stated fixed step.

Take any sequence of these intervals with $N_s\to\infty$.
The mesh tends uniformly to zero by (2). After taking a
subsequence their durations converge to $T_0\in[0,2]$.
If $T_0=0$, the gate-independent speed bound in (2)
implies a vanishing change of $\psi$. Otherwise interpolate
the unit vectors linearly, with cells of length $\tau_k$.
The curves are uniformly Lipschitz and converge uniformly
on a subsequence to a unit-vector path $\theta(t)$ of
duration $T_0$. One can extend the curves constantly
beyond the endpoints before taking limits.

On the cells take the piecewise constant probabilities
$\lambda_i$ and masked probabilities
$\lambda_{ji}=\lambda_i\mathbf1_{\{u_j\cdot x_i>0\}}$
using the left endpoints. Pass to bounded weak limits
of these arrays by uniform convergence of their primitives
and differentiation, extending them by zero after the
last cell. We use the same letters for the limits. Almost
everywhere on the open limiting interval,
\[
 \sum_i\lambda_i=1,\quad 0\le\lambda_{ji}\le\lambda_i,\qquad
\begin{cases}
 \lambda_{ji}=\lambda_i&u_j\cdot x_i>0,\\
 \lambda_{ji}=0&u_j\cdot x_i<0,
\end{cases}
\qquad
 \lambda_i=0\quad\text{if }F_i(\theta)>\psi(\theta).          \tag{4}
\]
Indeed on compact subsets of a strict gate region the
signs stabilize. On a compact interval where $F_i-\psi$
has a positive lower bound, the actual probabilities
satisfy
\[
       \lambda_i\le (2/\min_k\omega_k)
                              \exp(-N^2(F_i-\psi))
\]
at the nearby pre-steps by comparison with a minimizing
input of positive margin. This proves the last assertion.
Use a countable exhaustion of the strict regions.

Define on the limiting path
\[
   h_j=\sum_i y_i\lambda_{ji}x_i,\qquad
   g_j=\sum_i y_i\lambda_i [u_j\cdot x_i]_+=u_j\cdot h_j,\qquad
   G=((g_j)_j,(a_j h_j)_j).
\]
Passing to the integral form of (2) gives
\[
          \dot\theta=(I-\theta\theta^\top)G
                        =G-2\psi(\theta)\theta\quad\text{a.e.} \tag{5}
\]
Indeed left-endpoint factors converge uniformly, weak
convergence of the bounded arrays suffices against
continuous test factors, and the summed Taylor error
is bounded by a constant times the mesh. The second
identity uses (4).

For almost every time where $u_j\cdot x_i=0$ we have
$\dot u_j\cdot x_i=0$, by absolute continuity. Likewise
$F_i(\theta)$ and $\psi(\theta)$ have equal derivatives
almost everywhere on their equality set. Since there
are finitely many rows and inputs, at almost every time
we can differentiate all the active products, use (4)
on strict gates, and give tying gates their actual weak
weights without affecting the derivative. This gives
\[
             \frac{d}{dt}\psi(\theta(t))
               =G\cdot\dot\theta=\|\dot\theta\|^2 .           \tag{6}
\]
In particular (6) does not require a fixed activation
pattern or a unique minimizing training example.

### A uniform lower bound for the speed

At such a time put
$J=\{j: |a_j|\ge l/(mB)\}$. For every input with
$\lambda_i>0$ at least one active row lies in $J$.
Otherwise its margin would be strictly smaller than
$l$, since each height is at most $B$. Consequently
$\sum_{j\in J,i}\lambda_{ji}\ge1$. Choose a row there
with $\sum_i\lambda_{ji}\ge1/m$. With the separator
$v=(0,-1,1)$ this implies
\[
     \|h_j\|\ge (v\cdot h_j)/\sqrt2\ge1/(\sqrt2\,m).
\]
From (5) the row components satisfy
\[
 \dot u_j\cdot h_j+2\psi\,\dot a_j
                  =a_j(\|h_j\|^2-4\psi^2).
\]
Cauchy–Schwarz therefore gives the lower bound
\[
       \|\dot\theta\|\ge
       \frac{l}{mB}\frac{1/(2m^2)-4h^2}{\sqrt{B^2+4h^2}}>0 .
\]
Use the square of this bound for $c(l,h)$. Integrating
(6) over the limiting interval excludes any sequence
violating (3), including a sequence with durations
tending to zero. This proves (3).

## 3. From the interval estimate to permanent escape

Fix any $0<\alpha<\beta<\psi_*$. At all sufficiently
large norms, passage from $\psi\ge\beta$ to $\psi\le\alpha$
is impossible. For a proposed first passage use the
last state at or above $\beta$ and the first at or below
$\alpha$. All pre-steps have $\psi\ge\alpha$ and
nondecreasing norm. By (2) and Lipschitz continuity
the change of $\psi$ per step is at most
$C_B\eta e^{-\alpha N_{\rm start}^2}$. Thus the entire
passage, including its endpoints, lies in
\[
                     [l,h]=[\alpha/2,(\beta+\psi_*)/2]
\]
for large starting norm, and all clock increments are
less than one. Apply (3) with
$\epsilon<\min(c(l,h)/2,(\beta-\alpha)/2)$.
Divide the passage into consecutive intervals stopped
upon first reaching duration one, plus a last remainder
of duration less than one. Each complete interval has
duration at most two and gains at least $c(l,h)/2$.
The remainder can lose at most $\epsilon$. This
contradicts the required drop.

Choose $\alpha=\min(\delta/2,\psi_*/2)$ and any
$\alpha<\beta<\min(\delta,\psi_*)$. This proves the
first persistence claim for (1). On this whole future
the clock has infinite duration. Otherwise (2) and
$N'\le N(1+B\tau)$ would bound the parameters, forcing
the positive residual sum to be bounded below. Moreover
\[
                    (N')^2-N^2\ge4\alpha\tau N^2
\]
implies $N\to\infty$. For every $\beta'\in(\alpha,\psi_*)$
there are arbitrarily late visits to $\psi\ge\beta'$.
Otherwise the whole tail would stay in $[\alpha,\beta']$
and (3) would force unbounded gain on successive
unit-duration intervals. For each $\alpha'\in(\alpha,\psi_*)$
choose $\alpha'<\beta'<\psi_*$ and apply the no-passage
result after a sufficiently late such visit. This proves
the claimed lower limit.

Increase $N_0$ so that $(N')^2\le2N^2$ on the future
after (1). With $x=N^2$ the exact formula (2) gives
\[
\begin{split}
 \sum_k\|\Delta\Theta_k\|^2
 &\le B^2\sum_k\tau_k^2 x_k
 \le \frac{B^2\eta}{4\alpha}\sum_k e^{-\alpha x_k}
                                                     (x_{k+1}-x_k)\\
 &\le \frac{B^2\eta}{4\alpha}\int_{x_0}^\infty
                                          e^{-\alpha x/2}\,dx<\infty .
\end{split}
\]
Here time zero is the entry vertex, and adding back
any finite initial segment is harmless. Apply
[the finite-movement verdict](DIRECTIONAL-MOVEMENT.md#3-a-verdict-on-the-unbounded-part)
to conclude eventual signs for the unbounded rows, the
presence of both signs and divergence of the probe to
minus infinity. That argument holds at arbitrary fixed
step once squared motion is summable.

The proof leaves open trajectories for which the normalized
minimum training margin never reaches a positive fixed
level at sufficiently large norm. The test includes all
training inputs, so a permanently uncovered input also
prevents entry.

## 4. Finite checks

Run `python -B verify_o8_positive_margin_escape.py`.
The independent replay checked 160 exact rational instances
of the projected speed inequality, including fractional
weights at tied gates, and 384 simultaneous logistic
updates of which 349 changed at least one gate. The
latter tests check the radial identity and normalization
error in floating point. Neither test is an assertion
of permanent escape from a simulated input.
