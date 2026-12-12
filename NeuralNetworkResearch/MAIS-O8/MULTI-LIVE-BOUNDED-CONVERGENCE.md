# O8 — geometric convergence of a bounded interacting subnetwork

This concerns the actual simultaneous ReLU logistic update of
[MAIS-O8](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md).
We do not assume a fixed mask, eventual sign stability of any
surviving readout, or eventual nonnegative training margins.

**Theorem.** Fix a finite width $m$, $L\ge4$, $0<\varepsilon\le1$
and $R>0$. There is a positive step bound depending only on these
data such that the following holds. Remove each unit when it becomes
train-dead, leaving its constant probe contribution aside. If the
remaining parameters have joint Euclidean norm at most $R$ on a
tail, then either all units freeze in finite time, or the surviving
subnetwork converges geometrically to a finite point with all
surviving readouts zero. Each surviving hidden limit $u$ satisfies
\[
                   H(u)=\tfrac12\sum_i\omega_i y_i[u\cdot x_i]_+=0.
\]
In the latter case the training loss tends to $\log 2$ geometrically,
and on a sufficiently late tail it is strictly larger than $\log 2$
unless the surviving subnetwork is stationary. The total probe
logit converges geometrically to the sum of the frozen contributions.

The step restriction is relative to an a priori radius. For a fixed
step this does not cover arbitrarily large bounded trajectories.
In particular, convergence of a logit to zero alone is insufficient
for the strict sign problem.

## 1. A finite estimate for a polyhedral function along a discrete path

Use a continuous, positively homogeneous, piecewise-linear function
$F$ on Euclidean space, with pieces cut out by $N$ linear forms
of norm at most $B$. For each mask $S$ write $F(z)=h_S\cdot z$
on its piece with $\|h_S\|\le B$. Assume that changing entries
of the mask changes the gradient only by a linear combination of
the corresponding normals. This holds for a linear function plus
a sum of ReLUs with arbitrary real coefficients.

On a finite path $z_0,\ldots,z_T$ suppose $w_i=z_{i+1}-z_i$ has
norm at most $B$, projection at least $d$ on one common unit vector,
and distance at most $d/8$ to $h_{S_i}$ at each pre-step vertex.
Take $B\ge1$, $0<d\le1$. Choose $K\ge1$ so for every nonempty
subset of the normals the distance to their common kernel is at
most $K$ times the maximum absolute value of the corresponding
forms. A finite choice follows by taking the maximum of the
square root of the number of rows divided by the smallest nonzero
singular value over the finitely many submatrices of positive rank.
Zero rows can be dropped.

We have
\[
 F(z_T)-F(z_0)\ge c_N T-C_N,\qquad c_N=d^2/4
                                                               \tag{1}
\]
for $N\ge1$. To give constants set
\[
 \xi=d^2/(64B),\quad \alpha=\min(1/4,\xi/(KB^2)),\quad
 \Delta=d^2/(4N),\quad c_j=d^2/2-j\Delta,\quad C_0=0,
\]
\[
 D_j=\max(4/\alpha,\,2 C_{j-1}/(\alpha\Delta)),\qquad
 C_j=(B^2+c_j)D_j,\qquad 1\le j\le N.
\]
Induct on the number $j$ of gates allowed to vary, and within that
on the number of steps. If both endpoints are within $\xi T$ of
the common kernel for those gates, let $P$ be its orthogonal
projection. The projected gradients of all visited masks are the
same. The projected mean velocity $v=P(z_T-z_0)/T$ has norm at
least $d-2\xi$ and lies within $d/8$ of that common vector. The
two projection errors cost at most $2B\xi T$ in the endpoint
values. Therefore the gain per step is at least
$(d-2\xi)(d-2\xi-d/8)-2B\xi\ge d^2/2$. This includes the fixed
mask case with $P=I$. Empty paths are immediate.

For $j>0$ and $T\le D_j$ use the Lipschitz bound $B^2 T$ for the
absolute change. Otherwise take end pieces of length between
$\alpha T/2$ and $\alpha T$. If each allowed gate changes on both
end pieces, its initial and final absolute values are at most
$B^2\alpha T$ by the step bound, giving the preceding kernel case.
If one gate stays fixed on an end piece, the $j-1$ estimate there
gives at least $c_j$ times its length, since $\Delta\alpha T/2$
absorbs $C_{j-1}$. Use the shorter-path estimate with $j$ on
the remainder. This proves (1). This version of
[the earlier finite drift estimate](REVERSAL-CURVATURE-WINDOW.md)
applies to simultaneous variations of multiple masks.

## 2. A common direction for the coupled network on a short block

A dead training unit never moves again. There are at most $m$ death
times, so reset after the last one and after the radius hypothesis
holds. Suppose $s\ge1$ units survive. Put $\theta=(a,u_1,\ldots,u_s)$,
$a\in\mathbb R^s$, $B_0=2L+1$, $v_0=(0,-1,1)$ and
\[
 f_i=\sum_{j=1}^s a_j[u_j\cdot x_i]_+,\quad
 \beta_i=\omega_i/(1+\exp(y_i f_i)),\quad
 G=\log 2-\sum_i\omega_i\log(1+\exp(-y_i f_i)).
\]
Here $x_i=(1,p_i,c_i)$, $y_i=\operatorname{sgn}(c_i-p_i)$, and
$\omega_i=(1-\varepsilon){\bf1}_{c_i=L}/L+\varepsilon/L^2$.
The actual ascent direction for $G$ is
\[
 D(\theta)=(b(\theta),(a_j h_j(\theta,S))_j),\quad
 b_j(\theta)=\sum_i\beta_i y_i [u_j\cdot x_i]_+,\qquad
 h_j(\theta,S)=\sum_{i\in S_j}\beta_i y_i x_i ,
\]
where $S_j$ is the strictly active set of unit $j$.
The step is $\theta'=\theta+\eta D(\theta)$. Write
$M(\theta)=(\|b(\theta)\|^2+\|a\|^2)^{1/2}$. We have
$\|D(\theta)\|\le B_0 M(\theta)$ and
\[
 \beta_i\ge b_*=\frac{\min_i\omega_i}{1+\exp(B_0 R^2/2)}>0
\]
since $|f_i|\le B_0\|a\|\|u\|\le B_0R^2/2$.

For a prescribed mask $S$ use
$D_S(\theta)=(b(\theta),(a_j h_j(\theta,S))_j)$, with $b$ always
using the true ReLUs. All these functions and $M$ are Lipschitz
on the ball with a common constant
$C=4B_0+2B_0^2 R^2$. In fact the logit changes by at most
$2B_0 R\|\Delta\theta\|$, giving
$\sum_i|\Delta\beta_i|\le (B_0 R/2)\|\Delta\theta\|$.
For each of the readout and hidden blocks the direct change with
fixed residuals costs at most $B_0\|\Delta\theta\|$, and the change
induced by residuals costs at most $B_0 R\sum_i|\Delta\beta_i|$.
These estimates also bound the change of $(b,a)$ and hence of $M$.

Take $N=mL^2$, $B=2B_0$, $d=b_*/2$, and the constants from (1)
with gate forms $u_j\cdot x_i$. Take a common $K$ over survival
counts $1\le s\le m$ and allow unused gate slots. Choose
\[
 T\ge\max(1,4C_N/c_N)\ \text{an integer},\qquad
 \nu=\min(d/8,c_N/(4B)),\qquad
                 0<\eta\le\nu/(4CBT).                   \tag{2}
\]
For a block of $T$ steps starting at $\theta_0$ write $M_0=M(\theta_0)$.
If $M_0=0$ the update is stationary. Otherwise
$M_i\le(1+\eta CB_0)^i M_0\le2M_0$ through the block. Every
vertex and segment point is within $2\eta B_0 T M_0$ of the start.
The ball is convex, so the same Lipschitz estimates hold there.

Use the unshifted scaled path $z_i=\theta_i/(\eta M_0)$ so the
linear gate forms retain their signs. Freeze the piecewise-linear
function at the start of the block as
\[
 F(z)=\frac{1}{M_0}
  \left(b(\theta_0)\cdot z_a+
  \sum_j a_{0,j}\sum_i\beta_i(\theta_0)y_i [z_{u_j}\cdot x_i]_+\right).
\]
Its gradients are $D_S(\theta_0)/M_0$, of norm at most $B_0$.
Along every segment the actual directions divided by $M_0$ differ
from the corresponding frozen gradients by at most $\nu$, using
(2). At pre-step vertices all units are live. The vector
\[
                   e_0=(b(\theta_0),(a_{0,j}v_0)_j)
\]
has norm at most $\sqrt2 M_0$, and its product with the unscaled
frozen direction at any such mask is at least
$\|b(\theta_0)\|^2+b_*\|a_0\|^2\ge b_*M_0^2$, by
$y_i v_0\cdot x_i\ge1$. Hence the normalized velocities have
projection at least $b_*/\sqrt2-\nu\ge d$ on $e_0/\|e_0\|$.
This argument permits different signs across neurons and arbitrary
changes of those signs.

Applying (1) gives frozen gain at least $3c_N T/4$. To transfer
to $G$ integrate along each actual step, splitting at its finitely
many gate crossings. A gate identically zero on a segment has
zero directional contribution. After division by $\eta M_0^2$
the total difference from the frozen gain is at most $\nu B T$.
We conclude
\[
           G(\theta_T)-G(\theta_0)\ge
                         \eta c_N T M_0^2/2 .            \tag{3}
\]
The hypotheses permit the same calculation starting at every
sufficiently late time. It is not necessary for $G$ to increase
at each individual step.

## 3. Geometric convergence and the probe

Sum (3) separately in each residue class modulo $T$. As $G\le\log2$,
we get $\sum_k M_k^2<\infty$ over the tail. In particular
$a_k\to0$. Boundedness of the hidden vectors implies every training
logit tends to zero, so $G_k\to0$. Equation (3) now implies $G_k\le0$
and the inequality is strict if $M_k>0$.

At fixed hidden weights, $G$ is concave differentiable in $a$ with
gradient $b$ and value zero at $a=0$. Its supporting plane gives
\[
        0\le -G_k\le -a_k\cdot b_k\le M_k^2/2.
\]
For $E_k=-G_k$ it follows that
\[
 E_{k+T}\le(1-\eta c_N T) E_k,\qquad
 M_k^2\le 2E_k/(\eta c_N T).
\]
The factor lies strictly between zero and one by (2). These estimates
show geometric decay of $M_k$ and summability of the increments
$\|\theta_{k+1}-\theta_k\|\le\eta B_0 M_k$. Summing their tail
proves geometric convergence of the parameters. Passing to the
limit in $b_j$ yields $H(u_{j,*})=0$. The probe assertion for
the logit follows by Lipschitz continuity on the ball.

A further consequence is a **strict escape test**. If all currently
live units remain live and within the ball from now on, a nonstationary
state with training loss at most $\log2$ is impossible. Such a state
inside the ball must subsequently see a death or an exit. This
conditional test does not choose which alternative will occur.

Under the original Gaussian law, on the event in the theorem where
some frozen unit is active at the probe, the frozen contributions
almost surely have nonzero sum. Indeed fix a finite common freeze
time and a subset of units, then on each nonempty probe mask for
that subset its summed logit is a nonzero polynomial in the
parameters at that time. Use [finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md)
and the countable union over times. Thus the strict indicator
converges on that event even when many other units remain live.
If no frozen unit is active at the probe and several survive,
cancellation and sign changes of vanishing contributions still
require analysis.

For a bounded nonstationary surviving subnetwork an eventual fixed
nonempty training mask is a null event by the same fixed-mask proof
applied to the full network after the last death. Hence, almost
surely in the nonfreezing bounded regime considered here, at least
one surviving unit has a training tie at its limit. This conclusion
alone does not classify the interacting tied units.

## 4. Checking the finite constants

For the input normals one may use $K=6m B_0^2$. Within each unit
select up to three linearly independent rows spanning the specified
subset. Their positive singular values have product at least one
by the nonzero integer Gram determinant. Their largest singular
value is at most $\sqrt3 B_0$, so the distance bound using these
rows is at most $3\sqrt3 B_0^2$ times the maximum absolute form.
Combine over at most $m$ orthogonal coordinate blocks.

Run `python -B verify_o8_multi_live.py`. The replay checks the constants
using a rational lower bound on $b_*$ at three sets of parameters
and the frozen-direction inequalities on 400 rational tests with
1,500 live unit masks. They are checks of the inequalities only.
For example, at $L=4,m=2,\varepsilon=1/50,R=1$, the conservative
block chosen in that replay has 3,809 binary digits. Its role is
to exhibit finiteness. The infinite-time proof was independently
reviewed in a separate AI context.
