# O8 — a null basin for the middle-curvature reversals

We work at width one with the assumptions and notation of
[the alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md).
Use the actual logistic updates, and condition in the argument on
an infinitely reversing trajectory after removing the null sets
there. The masks are training masks. Define
\[
 r=Q_\infty-1,\qquad \kappa=1-r,\qquad D=\eta^2 B^2/4,\qquad
 A_i=|a_i|,\qquad h_M=\tfrac12\sum_{j\in M}\omega_j y_j x_j .
\]

**Result.** For $L=4$ and $0<\varepsilon<4/7$ excluding
\[
 4/27,\ 2/11,\ 6/29,\ 8/35,\ 16/45,\ 4/11,\ 12/29,\ 24/53,\ 9/19,\ 6/11,
\]
almost surely every infinitely reversing trajectory must have
\[
 2-4\eta B<Q_\infty\le 2-\eta^2\omega_{\min}^2/16.             \tag{1}
\]
The exclusion of each isolated parameter here only records the
nonpersistent multiple-tie rays left outside the argument. The
proof applies in particular at $1/50$ and $1/5$. It does not settle
the remaining thin interval.

## 1. Consecutive magnitudes in the middle range

Assume $\kappa\ge4\eta B$. By the alternation theorem
$r>1/(256L^2)$ and the signs alternate on a tail. The exact
two-step recurrence there implies
\[
 A_{i+2}=(r_i+\delta_i) A_i-(1-r_{i+1}) A_{i+1}
          \le(r+2D)A_i
\]
eventually, with $r_i=Q_i-1$. Thus $r+2D<1$ and
$\sum_{j\ge i}A_j\le (A_i+A_{i+1})/(\kappa-2D)$.
Since the hidden increments are bounded by $\eta B A_i$,
$H(u_*)=0$ and $H$ is $B/2$-Lipschitz,
\[
 |A_{i+1}-r_i A_i|\le\eta |H(u_i)|
 \le E(A_i+A_{i+1}),\qquad E=\frac{2D}{\kappa-2D}.
\]
Here $E\le \eta B/4$ by $\kappa\ge4\eta B$ and $\eta B<1$.
As $\eta B\le1/(512B^2)$ we have $E<r/4$ and $2E<\kappa$.
Therefore there are constants $0<d<\rho<1$ such that
\[
                 d A_i\le A_{i+1}\le\rho A_i              \tag{2}
\]
on a late tail. In particular $\sum_{j\ge i}A_j^2=O(A_i^2)$.
All the dynamical arguments below use only strict sign alternation,
convergence and (2).

## 2. One limiting tie

Suppose exactly one training input $x$ ties at $u_*$, with label
$y$. All other gates have stabilized. Let $z_i=x\cdot u_i$,
$b_i=y a_i$, and let the tied status $m=0,1$ correspond to off
and on. Put $\gamma_m=y x\cdot h_{M_m}$, where $M_m$ is the
corresponding mask. Then $\gamma_1>\gamma_0$ and exactly
\[
 z_{i+1}-z_i=\eta\gamma_m b_i-\eta c_i A_i^2
\]
with $c_i$ positive and bounded above and away from zero eventually.
Indeed the mean-value integral for each active sigmoid gives the
correction coefficient as the sum of
$\omega_j (x\cdot x_j)[u_i\cdot x_j]_+$ times the average logistic
derivative magnitude. At least one training gate has positive limit
by $Q_\infty>0$.

If at any late step $b_i\gamma_m$ points strictly away from the
tie on the current side, it pushes further onto that side, retaining
the mask for the next step. Over the pair the displacement has the
same strict outward sign by (2), which dominates the quadratic errors.
Repeating from the same parity contradicts convergence to zero.

When both slopes are nonzero and opposite, every positive $b_i$
would point outward, which is impossible. When they have the same
strict sign, the side is forced by the sign of $b_i$ at each late
step. Thus the mask is eventually two-periodic. If $\gamma_0=0$,
the off gate can never return to on, so the mask stabilizes.
If $\gamma_1=0$, then $\gamma_0<0$ and an off gate at positive
$b_i$ is excluded by the outward test. Every late off gate must
therefore be at negative $b_i$, preceded by an on gate, and so
$|z_i|=O(A_{i-1}^2)=O(A_i^2)$. It returns to on by a displacement
of positive order $A_i$. All further on-gate decreases together
are at most $O(\sum_{j>i} A_j^2)=O(A_i^2)$, precluding another exit.

Thus convergence requires a fixed or two-periodic mask on this tail.
For the latter we will use linear independence of $h_{M_0},h_{M_1}$.

## 3. Two ties on the persistent length-four ray

For $L=4$ the [finite ray enumeration](BOUNDED-OFFSETS-AND-DIAGONAL.md)
leaves just the ray $(16,-1,-4)$ as a balanced multiple tie with
a strict active set in the stated range after removing the listed
exceptions. The tied inputs are $P=(1,0,4)$ and $Z=(1,4,3)$.
Write $p,z$ for their binary statuses. The limiting gradient in
units of $\varepsilon/32$ is
\[
 g_{pz}=(1,-12,7)+\alpha pP-zZ,\qquad
 \alpha=(4-3\varepsilon)/\varepsilon>4.
\]
Consequently its two projections are
\[
 P\cdot g_{pz}=29+17\alpha p-13z,\qquad
 Z\cdot g_{pz}=-26+13\alpha p-26z .
\]
At a step with positive readout, a positive $P$ gate cannot occur
late. It would move strictly up, and the $Z$ gate would increase
as well. The next step would still have $p=1$ and a weakly larger
$z$, so its downward $P$ slope in magnitude would be no larger.
Together with (2) this makes the two-step motion of $P$ strictly
positive. Iteration contradicts its limit zero.

Thus on all late positive-readout steps $p=0$. At such a step
$Z$ moves down with slope $-26-26z$, so its status at the following
negative-readout step is no larger. Its upward slope at that second
step is therefore at most $26+26z$, regardless of the new $P$ status.
By (2) the net displacement of $Z$ over this pair is strictly
negative. It tends to zero, so $z=1$ at every late positive step.

At a negative-readout step with $p=0$ the downward slope of $P$
has magnitude at least 16. The next positive step has $(p,z)=(0,1)$,
so its upward slope is exactly 16. Again this forces a two-step
strict decrease from a negative gate and contradicts convergence.
Hence $p=1$ at all late negative steps. Here $Z$ strictly decreases
owing to $\alpha>4$ and ends positive at the next positive step.
It must already have been positive. Thus the mask alternates exactly
between $(0,1)$ and $(1,1)$. All strict displacements in this
argument are of order at least $(1-\rho)A_i$ times a fixed positive
constant including $\eta\varepsilon/32$, so the $O(A_i^2)$ errors
do not change their signs. The two limiting gradients are linearly
independent since $g_{01}=(0,-16,4)$ is not parallel to $P$.

## 4. Null basin for two alternating masks

For either one of two masks occurring on the converging tail, the
analytic extension fixes $(0,u_*)$ since $h_M\cdot u_*=0$. Its
derivative there is
\[
 J_i=\begin{pmatrix}-r&\eta h_i^\top\\\eta h_i&I\end{pmatrix}
\]
where $h_i$ denotes one of the two limiting gradients. For linearly
independent $h_0,h_1$, on the invariant three-dimensional space
formed by the readout and the span of the two gradients, direct
expansion gives
\[
 \det(J_1J_0-I)
   =\eta^4\big(\|h_0\|^2\|h_1\|^2-(h_0\cdot h_1)^2\big)>0 .
\]
Since $\det(J_1J_0-tI)$ tends to $-\infty$ there as $t$ increases
to infinity, the product has a real eigenvalue strictly above one.

For clarity, apply the local trapping argument to the composition
of analytic extensions, without assuming its derivative symmetric.
Split the real generalized eigenspaces at an intermediate modulus
$\lambda>1$ strictly below the largest modulus and distinct from
all moduli. On the lower summand choose a norm with operator norm
less than $\lambda$, and on the upper summand one with inverse norm
less than $1/\lambda$. These norms follow by rescaling the chains
in real Jordan form; use the maximum norm on the direct sum. On a
small convex ball, differences with upper component at least the
lower component in norm remain in that cone and their upper component
expands by a factor larger than one. Indeed the derivative perturbation
in this norm can be taken smaller than both strict gaps to $\lambda$.
Two distinct points trapped forever cannot differ initially only
in the upper component. Fubini on linear fibers shows the trapped
set has zero volume. Use a countable cover for each ordered mask
pair, a countable union over tail starts, and finite-time absolute
continuity to conclude. A fixed nonempty mask is already excluded
by [the fixed-mask theorem](ZERO-DIVERSITY-FINITE-DECISION.md).

For $L=4$, in every single-tie sector with nonempty strict set $J$
the vector $h_J$ is not parallel to the tied input $x$ at any
$0<\varepsilon\le1$. This finite assertion is checked in
`verify_o8_period_two.py`. In the plane $u\cdot x=0$ the other ties
give finitely many lines through zero. Enumerate the sectors between
successive rays. Within each the strict set is fixed and the two
coordinates $h_{J,p}-x_p h_{J,0},h_{J,c}-x_c h_{J,0}$ are affine in
$\varepsilon$. Intersect both zero conditions with $(0,1]$. The
check uses all sectors without imposing any fixed-readout slope test.
The independence in Section 2 follows because turning on the tied
input adds a nonzero multiple of $x$. Combining the three cases
(no tie, one tie, multiple ties) proves (1).

The thin remaining curvature interval still has nonzero width at a
fixed step. This proof gives no probability estimate obtained by
multiplying that width by a presumed density of limiting curvatures.
