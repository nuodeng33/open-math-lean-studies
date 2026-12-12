# O8 — a necessary curvature window for an oscillating limit

Take width one, $L\ge4$, fixed $0<\varepsilon\le1$ and the
[original logistic updates](ZERO-DIVERSITY-FINITE-DECISION.md).
Put $B=2L+1$, $v=(0,-1,1)$, $x_i=(1,p_i,c_i)$, $y_i=\operatorname{sgn}(c_i-p_i)$,
$\omega_i=(1-\varepsilon){\bf1}_{c_i=L}/L+\varepsilon/L^2$.
Write
\[
 H(u)=\tfrac12\sum_i\omega_i y_i [u\cdot x_i]_+,\qquad
 Q_\infty=\frac{\eta}{4}\sum_i\omega_i [u_\infty\cdot x_i]_+^2.
\]

**Theorem.** For all sufficiently small fixed positive steps depending
only on the data, if a trajectory with no finite-time zero readouts
converges to $(0,u_\infty)$ while the readout changes sign infinitely
often, then
\[
 1-\eta^2B^2\ \le Q_\infty\le\ 2+8\eta^2 B^2.                \tag{1}
\]
This result conditions on convergence. In particular it makes no
compactness or uniform boundedness assumption about all initializations.
The explicit construction below gives a sufficient small-step threshold
for this implication. These constants are conservative.

## 1. Finite drift estimate along a sign excursion

On a late tail the unit is always live (death is absorbing) and
\[
 g_i^{\rm step}=\sum_{j:u_i\cdot x_j>0}
 \frac{\omega_j y_j x_j}{1+\exp(y_j a_i[u_i\cdot x_j]_+)}
\]
is uniformly close to the corresponding masked vector with residual
factors $\omega_j/2$. Here $i$ indexes time. For an interval of steps
with sign $s=\operatorname{sgn} a_i$ fixed, use clock weights
$\tau_i=\eta|a_i|$. Then $u_{i+1}=u_i+\tau_i w_i$ with
$w_i=s g_i^{\rm step}$. Put $d=\min_j\omega_j/4$ and $e=sv/\sqrt2$.
For any mask $M$, set $h_M=(s/2)\sum_{j\in M}\omega_j y_j x_j$.
On a sufficiently late tail
\[
 \|w_i\|\le B,\quad e\cdot w_i\ge d,\qquad
 \|w_i-h_{M_i}\|\le d/8.
\]
Indeed $e\cdot h_M\ge\min_j\omega_j/(2\sqrt2)$ for every nonempty
mask. At every vertex $sH(u_i)=h_{M_i}\cdot u_i$.

We prove for each finite interval, including its final vertex
(which need not have readout sign $s$), with $T=\sum\tau_i$ and
$m=\max\tau_i$,
\[
 s(H(u_{\rm end})-H(u_{\rm start}))\ge cT-Cm.              \tag{2}
\]
Use zero for both clock quantities on an empty interval.

For each nonempty input subset $J$ let $P_J$ project orthogonally
onto the common kernel of the input functionals in $J$. Choose a
single $K\ge1$ with
$\|(I-P_J)u\|\le K\max_{j\in J}|x_j\cdot u|$.
For example take the maximum of one and $\sqrt{|J|}$ divided by
the smallest positive singular value of the matrix with those rows,
over all such $J$. Put $\kappa=d^2/(64B)$ and
$\alpha=\min(1/4,\kappa/(KB^2))$.

We induct on the number $r$ of gates allowed to vary among the
vertices, the others being fixed. For $r=0$ take $c_0=d^2/2,C_0=0$.
Indeed the average velocity has norm at least $d$ and differs by
at most $d/8$ from the common vector $h_M$, which computes the
increment of $sH$ by inner product. Recursively take
\[
 c_r=c_{r-1}/2,\quad
 D_r=\max\{4/\alpha,4C_{r-1}/(\alpha c_{r-1})\},\quad
 C_r=(B^2+c_r)D_r.
\]
For fixed $r\ge1$ use strong induction on the number of steps.
If $T\le D_r m$, the Lipschitz bound $|\Delta H|\le B^2T$
proves the estimate. Otherwise cut a prefix and a suffix at vertex
times of clock lengths between $\alpha T/2$ and $\alpha T$. Such
cuts exist since $m<\alpha T/4$. If some allowed gate has constant
status throughout either end piece, apply the $r-1$ estimate there.
It yields at least $c_r$ times the piece length, since the term
$C_{r-1}m$ is absorbed. Use the shorter-interval induction with
$r$ on the remainder and add the two bounds.

In the remaining case every allowed gate in $J$ changes status in
both end pieces. Each of its two full-interval endpoint values has
absolute value at most $B^2\alpha T$ by the velocity bound. Thus
both endpoints are within $\kappa T$ of the common kernel. Write
$P=P_J$ and $z=P(u_{\rm end}-u_{\rm start})/T$.
Then $\|z\|\ge d-2\kappa$ and $\|z-Ph_{M_i}\|\le d/8$, since
$Ph_{M_i}$ is the same at every vertex. The endpoint formula for
$sH$, including both endpoint projection errors, now gives a gain
per unit clock of at least
\[
 (d-2\kappa)(d-2\kappa-d/8)-2B\kappa\ge d^2/2.
\]
This proves the induction. Use $c=c_{L^2}$ and $C=C_{L^2}$ in (2).
No restriction on the number or frequency of changes was used.

## 2. The readout recurrence and both exclusions

By the scalar mean value formula for the logistic derivative,
\[
 a_{i+1}=(1-Q_i)a_i+\eta H(u_i),\qquad Q_i\ge0,\quad Q_i\to Q_\infty.
\]
Explicitly $Q_i$ sums $\eta\omega_j [u_i\cdot x_j]_+^2$ times the
average of $\exp(t)/(1+\exp(t))^2$ on the segment from zero to the
signed logit. Also $|H(u_{i+1})-H(u_i)|\le\eta B^2 |a_i|$.
Take $\eta$ so small that $\eta^2 B^2<1/2$, $C\eta^2<1/4$ and
$C^2\eta^4+2C^2\eta^2/c+2C\eta^2<1$.

**Lower exclusion.** Suppose $Q_\infty<1-\eta^2B^2$. Eventually
$1-Q_i\ge\eta^2B^2$. Take a complete late excursion with indices
$l,\ldots,t$ of the same sign $s$ and opposite signs just before
and after. Write $A_i=|a_i|$, $M=\max_{l\le i\le t} A_i$.
The entering reversal and the Lipschitz estimate give
\[
 \eta sH(u_l)\ge A_l+(1-Q_{l-1}-\eta^2 B^2)A_{l-1}\ge A_l.
\]
At the leaving reversal $sH(u_t)<0$. This already excludes $l=t$.
Apply (2) from each vertex $i$ through vertex $t$ to obtain
$\eta sH(u_i)\le C\eta^2 M$ and
$\sum_{i=l}^{t-1} A_i\le (C/c)M$. Hence $A_l\le C\eta^2M$ and
every positive increment of $A$ before the peak is at most
$C\eta^2M$. If the first peak occurs at $j$, then
\[
 M^2\le A_l^2+2 C\eta^2 M\sum_{i=l}^{j-1} A_{i+1}
 \le (C^2\eta^4+2C^2\eta^2/c) M^2+2 C\eta^2 M^2.
\]
The chosen step makes the whole coefficient less than one, a contradiction.

**Upper exclusion.** Let $Q=Q_\infty>2+8\eta^2B^2$. Choose a tail on
which $|Q_i-Q|\le(Q-2)/8$, and let $M>0$ be its largest $|a_i|$,
attained since $a_i\to0$. The defect $D_i=a_i-\eta H(u_i)/Q$
satisfies
\[
 D_{i+1}=-(Q-1)D_i+(Q-Q_i)a_i-\eta(H(u_{i+1})-H(u_i))/Q.
\]
Iterating backwards is contractive since $Q-1>1$ and $D_i$ is
bounded. Summing the geometric series yields
\[
 \sup_i |D_i|\le \frac{(Q-2)/8+\eta^2B^2/Q}{Q-2}M<M/4.
\]
At a maximizing time $j$ with sign $s$ we have
$s\eta H(u_j)/Q\ge3M/4$. Let $t+1$ be the next time with opposite
readout sign. Apply (2) to the steps $j,\ldots,t$, including the
reversal step. It gives
$s\eta H(u_{t+1})/Q\ge(3/4-C\eta^2/Q)M>M/2$.
The defect estimate contradicts the opposite sign. This proves (1).

In particular a convergent infinitely reversing trajectory requires
$\|u_\infty\|^2\ge 4(1-\eta^2B^2)/(\eta B^2)$.
This does not by itself give a probability bound in terms of the
initial norm. Nor does the necessary window imply that such
trajectories occur with positive probability.

## 3. Sharpening and alternation

Set $D=\eta^2B^2/4$. In fact
\[
                  1-D\le Q_\infty\le 2+D/2.
\]
For the lower bound use that $H$ is $B/2$-Lipschitz and
$\|g_i^{\rm step}\|\le B/2+o(1)$ on this tail. Thus
$\delta_i=\eta(H(u_{i+1})-H(u_i))/a_i$ satisfies
$\limsup|\delta_i|\le D$. If $Q_\infty<1-D$, then
$1-Q_{l-1}\ge|\delta_{l-1}|$ eventually, exactly the entering
estimate needed in the lower exclusion.

Eliminating $H$ gives the identity
\[
 a_{i+2}=(2-Q_{i+1})a_{i+1}+(Q_i-1+\delta_i)a_i.
\]
If $Q_\infty>2+D/2$, write $b_i=(-1)^i a_i$. The coefficients
for $b_{i+1},b_i$ in the recurrence for $b_{i+2}$ are eventually
positive with sum strictly greater than one. A late reversal would
give two successive $b_i$ of the same sign. Their sliding two-term
minimum magnitude would then never decrease, contradicting convergence
to zero. In the remaining range $Q_\infty>2$ the positivity alone
forces eventual strict alternation after the first sufficiently late
reversal. For $1+D<Q_\infty<2$ the coefficients for $a_i$ itself
are eventually positive, so a single late same-sign pair would
preclude all future reversals. Thus infinite reversals also force
eventual strict alternation in this open range. The borderline
$Q_\infty=2$ is excluded from both alternation arguments.
