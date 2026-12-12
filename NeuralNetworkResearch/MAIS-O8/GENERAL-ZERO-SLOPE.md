# O8 — a zero slope at one recurrent tie, in arbitrary length

Fix the one-live setting and sufficiently small positive step of the
[alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md). Outside
its null sets, suppose there are infinitely many readout reversals.
The parameters converge to $(0,u_*)$, with $H(u_*)=0$ and
$1<Q_\infty<2$. We study tails on which exactly one training gate
$z=X\cdot u$ changes status infinitely often. Other tied gates may
be fixed on either side. Put $b=ya$ for the label $y$ of $X$, and
use the two oriented zero-logit gradients
\[
 k_j=\tfrac12\sum_{i\in M_j}\omega_i y y_i x_i,\qquad
 k_1=k_0+\tau X,\qquad \tau=\omega_X/2>0 ,
\]
for $j=0,1$ according as $z<0$ or $z>0$.
Here $M_j$ includes every other gate fixed active on this tail.
For the oriented correlation $H_b=yH$ we have
$H_b(u)=k_j\cdot u$ on that side. Both $k_j$ are nonzero since
the strict active set is nonempty and the separator gives a
nonzero projection on either mask.

**Theorem.** The basin of such trajectories with either
$X\cdot k_0=0$ or $X\cdot k_1=0$ is null under absolutely continuous
initialization. The statement is valid for any $L\ge4$.

The hidden step can be written
\[
 u'=u+\eta b k_j-\eta b^2 V_i
\]
where $V_i$ is a positive combination of the active inputs and
is bounded on the converging tail. This follows by integrating
the derivative of the sigmoid from zero logit. In particular
$X\cdot V_i>0$. If $X\cdot k_0=0$ the inactive side is absorbing.
In the remaining case write $\gamma=-X\cdot k_0>0$,
$X\cdot k_1=0$, and
\[
 \kappa=2-Q_\infty,\quad r=1-\kappa,\quad
 c_i=\eta^2\|k_i\|^2,\quad \lambda_i=c_i-2\kappa.
\]
Here $k_0\cdot k_1=\|k_1\|^2$ and $c_0>c_1>0$.

## 1. Control of the scalar amplitudes

Use $A_i=|b_i|$, $r_i=Q_i-1$ and
$\delta_i=\eta(H_b(u_{i+1})-H_b(u_i))/b_i$. The
[alternating recurrence](REVERSAL-CURVATURE-WINDOW.md) is
\[
 A_{i+2}=(r_i+\delta_i)A_i-(1-r_{i+1})A_{i+1}.
\]
Both coefficients before subtraction are bounded below by positive
constants on a tail. This bounds successive amplitude ratios above
and away from zero by applying the recurrence at two successive
indices. Along each step $H_b$ has average gradient a convex
combination of $k_0,k_1$ because all other preactivations have the
same signs at its ends. Hence $\delta_i\ge c_1-o(1)$, with
$\delta_i=c_j+o(1)$ when both ends have status $j$.
Define $W_i=A_{i+1}+(1+\kappa)A_i$. Then
\[
 W_{i+1}-W_i=(\delta_i-2\kappa)A_i+o(A_i).                \tag{1}
\]
In particular $\lambda_1>0$ is impossible since $W_i\to0$.

Pair a positive $b=A$ with the next negative $b'=-C$. Write
$d=A-C$ and use a plus subscript for the next pair. The only
possible two pre-step statuses in a pair are $00,11,10$ since
a positive step strictly decreases $z$ on either side.
On $10$, the middle value is negative of size $O(A^2)$ and the
next start has $z_+\ge\eta\gamma C/2$ eventually. Each subsequent
on step can decrease $z$ by only $O(A_i^2)$. Since ratios are
bounded, for any fixed integer $K$ all of the next $K$ steps
after such a return remain on, provided the pair occurs sufficiently
late. Thus $10$ has zero upper density.

If $\lambda_1=0$, (1) and the ratio bounds give
$\liminf W_{i+1}/W_i\ge1$ with a fixed gap above one at each
$00$ pair start. Taking logarithms shows that $00$ pairs also
have zero upper density. Both analytic extensions at the limit
have absolute determinant $r+c_i\ge1+\kappa>1$. A common bounded
ball gives injectivity and a uniform volume expansion $\beta>1$
for each extension. The number of length-$n$ pair words with
at most $\delta n$ pairs different from $11$ is at most
$\exp(n[-\delta\log\delta-(1-\delta)\log(1-\delta)+\delta\log 2])$
for $0<\delta<1/2$. Choose its base below $\beta^2$.
The trapped volume per word is $O(\beta^{-2n})$ by change of
variables. Use a countable localization in balls, tail starts
and density thresholds, as in
[the neutral-volume argument](LENGTH-FOUR-NEAR-CRITICAL.md).
This excludes $\lambda_1=0$ almost surely.

## 2. Contracting runs on side one

Suppose $\lambda_1<0$. On consecutive on states (1) contracts
$W_i$ by a fixed factor below one. In particular an on interval
starting at amplitude $A_l$ has sum of squared pre-step amplitudes
at most $K A_l^2$ for a constant $K$ uniformly on a late tail.
The final pre-step is included, by bounding $W$ up to its index.
The possible downward motion of $z$ through the entire interval
is therefore at most $O(A_l^2)$. This rules out late $10$ pairs:
the return of size at least $\eta\gamma C/2$ could never be lost
or tend to zero. Hence the two pre-step statuses of every late pair
coincide. An on run can only begin with $z=O(A^2)$ because it
must subsequently exit.

For a pair of either type $jj$ the pair identities from
[the near-critical calculation](LENGTH-FOUR-NEAR-CRITICAL.md) give
\[
 \begin{split}
 A_+ &=(1+\lambda_j)A+\kappa d+o(A),\\
 d_+ &=(1+\kappa^2+c')d+\kappa\lambda_j A+o(A),
 \end{split}                                                 \tag{2}
\]
where $c'$ lies between $c_1$ and $c_j$. It is $c_j$ when the next
pair starts on the same side and is always $c_1$ for $j=1$.
On an off pair,
$z_+-z=-\eta\gamma d+O(A^2)$ with strictly negative correction.
Thus every transition from $00$ to $11$ has $d<0$.

If $\lambda_0\le0$, an exit from $00$ puts $d_+/A_+\le o(1)$
at the first $11$ pair. By $\lambda_1<0$ the following ratio is
then bounded above by a strictly negative constant. For a fixed
$\delta>0$ sufficiently late $d\le-\delta A$ forces
$d_+\le(1+c_1/2)d$ and $A_+\le A$ by (2), on both sides.
This contradicts convergence. We are left with
$\lambda_1<0<\lambda_0$.

## 3. Isolated off pairs and return lengths

Let $x=d/A$. On a late $00$ pair a ratio $x\ge\delta>0$
keeps the side unchanged. Equation (2) then gives
\[
 d_+-x A_+=\kappa[(2+\kappa)x-x^2+\lambda_0]A+o(A).
\]
Since $x<1$ and $A_+/A$ is bounded, the ratio increases by a
fixed amount, perpetually, an impossibility. Thus $\limsup x\le0$
on off pairs.

At the first off pair after an on run we have $z=O(A^2)$
because an on gate changes by only a quadratic amount. A ratio
$x\le-\delta$ there would force an immediate return to side one
at positive depth of order $A$, contrary to Section 2.
Consequently $x\to0$ at entries to $00$. On the following pair
(2) now gives
\[
 x_+\longrightarrow t_0=\frac{\kappa\lambda_0}{1+\lambda_0}>0.
\]
This precludes a second off pair. Every sufficiently late off run
therefore consists of one pair.

On any on pair the ratio evolves by
\[
 x_+=\psi(x)+o(1),\qquad
 \psi(t)=\frac{(1+\kappa^2+c_1)t+\kappa\lambda_1}
                    {1+\lambda_1+\kappa t}.                 \tag{3}
\]
The denominator is bounded below on the tail by the amplitude
ratio bound. Also $1+\lambda_1>0$: indeed
$1+\lambda_1=2r-1+c_1$ and $\lambda_0>0$ implies
$2\kappa<c_0\le\eta^2 B^2/4$. The derivative of $\psi$ has
positive numerator $(1+\lambda_1)(1+c_1)+\kappa^2$.
Thus on the interval of positive denominators it is strictly
increasing.

Let $n_j$ count the $11$ pairs between successive late $00$
pairs. If a fixed integer $n$ occurs infinitely often, taking
limits through such runs gives $\psi^n(t_0)=0$. The iterates
starting at $t_0>0$ must decrease strictly to that first zero,
by strict increase of $\psi$ as a map. No other finite length can
recur, since $\psi(0)<0$ and every further defined iterate in
the same domain decreases strictly. Nor can unbounded lengths
coexist with this $n$: on arbitrarily long runs the ratio after
$n+1$ on pairs tends to $\psi(0)<0$. It stays bounded away from
zero on the negative side through the next off entry by (2) with
$\lambda_1<0$, contradicting the entry limit. Hence either the
word is eventually periodic or $n_j\to\infty$.

## 4. Both possibilities have null basins

For a periodic tail sample just before its isolated off pair.
The derivative of one period is $J_1^{2n}J_0^2$, with
\[
 J_j=\begin{pmatrix}-r&\eta k_j^\top\\ \eta k_j&I\end{pmatrix}.
\]
On the readout and gradient plane $J_j$ has one eigenvalue
strictly above one and one negative. The latter is below $-1$
for $j=0$ because $c_0>2\kappa$. The orthogonal complement is
fixed. Consequently $J_0^2\succeq I$ and $J_1$ is invertible.
The period derivative is similar to $J_1^n J_0^2 J_1^n$, which
dominates $J_1^{2n}$ and has an eigenvalue greater than one.
The [expanding cone argument](PERIOD-TWO-EXCLUSION.md#4-null-basin-for-two-alternating-masks)
applied to the smooth periodic extension excludes convergence almost
surely, taking the countable union over periods and phases.

Finally if $n_j\to\infty$ the off steps have zero upper density.
Let $\xi>0$ solve
$\xi(\xi+\kappa)=r+c_1$. Then $\xi<1$ by $\lambda_1<0$.
The scalar $V_i=A_{i+1}+(\xi+\kappa)A_i$ satisfies
$V_{i+1}/V_i=\xi+o(1)$ whenever both consecutive statuses are
on, by the exact recurrence. All other ratios are bounded, so
logarithmic summation gives $\limsup A_i^{1/i}\le\xi$.
Since $r+c_1=\xi(\xi+\kappa)>\xi^2$, choose rational
$\xi<\rho<1$ and $\rho^2<b<r+c_1$. Both branches have absolute
determinant greater than $b$ and are injective in a small common
ball. Localize to a tail on which $A_i\le C\rho^i$ with a common
bound. The hidden displacement from the limit is at most
$C'\rho^i$ by summation, so both the readout and the gate $z$
have magnitude $O(\rho^i)$. The other two coordinates stay bounded.
The terminal volume after $i$ steps is $O(\rho^{2i})$ and the
inverse volume factor per word at most $b^{-i}$. Since the
off-step density tends to zero, for each sufficiently small
$\delta>0$ we need at most
$\exp(i[-\delta\log\delta-(1-\delta)\log(1-\delta)])$ words
on a tail with off frequency at most $\delta$. Choose the base
below $b/\rho^2$. The same countable localization proves nullity.
This completes the proof without any arithmetic restriction on the
limiting curvature or a prior assumption of periodic switching.
