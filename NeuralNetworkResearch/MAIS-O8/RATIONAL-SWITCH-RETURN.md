# O8 — rational single-gate switching at low curvature

This note removes the lower bound on limiting curvature in a class
of bounded trajectories. The mechanism is a return map over a
number of iterations tending to infinity as the step and curvature
decrease. The conclusion is for each sufficiently small **fixed**
step.

## 1. Statement

Use the setting of [the bounded switching theorem](WEAK-RETURNS-AND-CURVATURE.md#2-bounded-switching-with-an-eventual-readout-sign).
A bounded one-live trajectory with eventual strict readout sign $s$
converges to $(0,u_*)$. There is a strictly active training input,
and just one gate $X$ changes status infinitely often, of label
$-s$. Other ties with fixed status are allowed. Its two oriented
zero-logit half-gradients satisfy
\[
 k_1=k_0-\omega_X X/2,\quad
 w=\operatorname{proj}_{X^\perp} k_0\ne0,\quad
 \alpha=\frac{X\cdot k_0}{X\cdot(k_0-k_1)}\in(0,1).
\]
The bit 0 means off. The gradient is oriented by multiplying the
usual one by $s$.

**Theorem.** Suppose $\alpha=p/r$ in lowest terms and
$|2p-r|>1$. For sufficiently small positive steps, with data fixed,
the indicated basin is null for any absolutely continuous
initialization, without any restriction on the limiting curvature
$Q=\frac{\eta}{4}\sum_i\omega_i[u_*\cdot x_i]_+^2$.
The step bound need not be uniform in $r$.

Finite-time ties and zero readouts can be discarded by
[absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md).
Reverse the orientation of the normal coordinate if necessary
to have $2p>r+1$. This swaps the two side names below and sends
$\alpha$ to $1-\alpha$. Write $e$ for the chosen unit normal
and $s a=A>0$. On the tail the oriented gradient is
$w+(k/\eta)c e$, where
\[
 h=\eta\|w\|,\quad k=\eta\omega_X\|X\|/2,\quad
 c=\alpha-\mathbf1_{\{Z>0\}},\quad Z=e\cdot u .
\]
Thus $h,k$ are positive fixed multiples of $\eta$.
Put $D=-w\cdot u/\|w\|$. Both $D,Z$ tend to zero by balance and
the tie, so the hidden limits are on one fixed line.

The previous bounded switching theorem handles $Q$ bounded below
by any fixed positive constant, at a step depending on that bound.
It suffices to prove nullity when $Q+\eta$ is sufficiently small.
Throughout, estimates with fixed data constants hold after a
trajectory-dependent tail reset. We only shrink the step and
curvature range to obtain **uniform** constants, never vary a
step on one trajectory.

## 2. A second-order normalization

Put $R=A'/A$, $x=Z/(kA)$ and $y=D/A$. The exact update gives
\[
 R=1-Q-hy+k^2 c x+o_i(1),\quad
 R y'=y-h+o_i(1),\qquad R x'=x+c+o_i(1).                 \tag{1}
\]
Here $i$ is actual time. The errors tend to zero for fixed parameters
by the sigmoid mean-value formula. They can be made smaller than
any fixed positive power of the small parameters by taking the
tail sufficiently late.

We first bound the normalized coordinates. The quantity $D$
decreases to zero with $(D-D')/A\to h$ and $cx\le0$.
In the first equation the actual curvature $Q_i$ replacing $Q$
is nonnegative. Thus $A-A'\ge hD$. Eventually
$D^2-D'^2\le 3hDA\le3(A^2-A'^2)$ and summation gives
$0<y\le\sqrt3$. By the previous theorem $Q<1$ and
$R\le1-Q$ eventually, giving $|x|=O(1/Q)$ for each trajectory
by summing the hidden steps. We need a bound independent of $Q$.
Immediately after a sign crossing of $Z$, (1) gives
\[
 |x'|\le (1+o_i(1))/R .
\]
At consecutive crossings one must first control $R$ even if
$|x|$ could be large. At a crossing $|x|\le1+o_i(1)$ by the last
equation of (1), so $R=1-O(Q+\eta)$ there. Once $|x|\le2$, (1)
keeps it there for small $Q+\eta$, because when the sign does
not change, $R|x'|\le |x|-\min(\alpha,1-\alpha)+o_i(1)$
by multiplying the exact relation by the old sign.
Infinitely many crossings supply entry. More precisely, on a tail
\[
       \alpha-1-O(Q+\eta)\le x\le\alpha+O(Q+\eta)            \tag{2}
\]
by considering the most recent crossing and the strict descent
of magnitude on noncrossing steps in this bounded region.

Define
\[
 d_0=\tfrac12(Q+\sqrt{Q^2+4h^2}),\qquad y_0=h/d_0.
\]
Then $Q+h y_0=d_0$, $0<y_0\le1$ and $d_0$ is comparable to
$Q+\eta$. From (1),
\[
 (1+h y_0)(y-y_0)=R(y'-y_0)+y_0 k^2 c x+o_i(1).
\]
The backward factor $R/(1+h y_0)$ is at most
$1-d_0/(1+h y_0)$ eventually. Iteration gives
$y-y_0=O(k^2/d_0)$ and $R=1-d_0+O(k^2)$, choosing the
time errors smaller than $\min(k^2,d_0^5)$. To gain one more order put
\[
 F(x)=\tfrac12(x^2-(2\alpha-1)x),\qquad b=\alpha(1-\alpha)/2.
\]
Since $c^2=(2\alpha-1)c+\alpha(1-\alpha)$,
\[
 c x=F(x')-F(x)-b+O(d_0)
\]
on the bounded interval, using $x'=x+c+O(d_0)$.
Set
\[
 y_* = y_0-\frac{y_0 k^2 b}{d_0+h y_0},\qquad
 d=Q+h y_* .
\]
Then
\[
 (1+h y_0)(y-y_*)=R(y'-y_*)+
         y_0 k^2(F(x')-F(x))+O(d_0^3).
\]
Indeed replacing $R$ by $1-d_0$ in the coefficient of $y_*-y_0$
costs $O(k^4/d_0)$. In the backward sum the products of the
positive factors $R/(1+h y_0)$ decrease from one to zero.
The weighted sum of the differences of bounded $F$ is therefore
bounded by twice its supremum. The remaining errors sum to
$O(d_0^2)$. Consequently $y-y_*=O(d_0^2)$, $d=d_0+O(d_0^2)$,
$Q\le d$ for small parameters by $y_*>0$, and
\[
 R=1-d+k^2cx+O(d^3),\qquad
 x'=f_c(x)+O(d^3),\qquad f_c(z)=\frac{z+c}{1-d+k^2cz}.     \tag{3}
\]
Uniformly on fixed bounded sets, $f_c(z)=z+c+d(z+c)+O(d^2)$
and $f'_c(z)=1+d+O(d^2)$. The third-order error in (3) matters:
the next section accumulates order $1/d$ steps, then divides
positions by order $d$.

## 3. A return section near a rational rotation

Set
\[
      g=p-(r+1)/2>0,\qquad M=(g+1)/g>1,\qquad
      N_0=\left\lfloor\frac{\log M}{rd}\right\rfloor .
\]
Here $M$ is a fixed rational number. At $d=0$ the map is rotation
by $p/r$ modulo one, represented on $[\alpha-1,\alpha]$.
Call a small positive value reached from a negative value $r$
steps earlier an entry. Use entries near zero, with no integer
wrap between those two values in the following calculation.

Such an entry exists arbitrarily late. Indeed modulo one
\[
 x_{i+r}-x_i\equiv d\sum_{j=1}^r x_{i+j}+O(d^2).
\]
This follows by summing (1) and (3), since the $r$ translations
sum to an integer. The $r$ points in the sum are spaced as a
translated $1/r$ grid modulo one up to $O(d)$, by (3). They lie
in (2), so the sum lies in $[g-O(d),g+1+O(d)]$. To see this,
in increasing order the spacings are $1/r+O(d)$, since the
circular order is preserved and the cut is in the complementary
gap between the largest and smallest representatives. Summing
from either extreme of (2) gives the two bounds. Thus along any
fixed residue class of times modulo $r$ the lifted positions
increase by increments between $gd/2$ and $(g+1)d+O(d^2)$.
They cross integers indefinitely. Near an integer the representatives
in (2) are uniquely near zero because $0<\alpha<1$. Hence at the
chosen crossing
\[
                    0<x_i\le (g+1)d+O(d^2).                 \tag{4}
\]

For initial $z\in(0,1/r)$ the unperturbed rotation has the same
word of $r$ signs everywhere in this open interval. The points
at times $1,\ldots,r$ are exactly the set
$z+\{(p-r)/r,\ldots,(p-1)/r\}$, in some order.
Only time zero can meet zero at the left endpoint among the
pre-step times $0,\ldots,r-1$. At the right endpoint only the
index $j_*$ with $1\le j_*<r$ and $j_*p\equiv-1\bmod r$ meets
zero. The corresponding unperturbed value is $z-1/r$.

Let $T$ be the composition of the $r$ rational functions in (3)
for that one word, and $H$ the initial $j_*$ steps, both continued
without their sign guards. Uniformly on a fixed neighborhood of
the closed interval,
\[
 \begin{split}
 T(z)&=z+d(rz+g)+O(d^2),&T'(z)&=1+rd+O(d^2),\\
 H(z)&=z-1/r+O(d),&H'(z)&=1+O(d).
 \end{split}                                                 \tag{5}
\]
The first correction sums the unperturbed post-step positions.
Until the first changed sign these formulas track each block
and its specified prefix up to $O(d^3)$ local error by (3).

Starting at an entry, the full-block starts stay positive and
increase by at least $gd/2$ until they reach $1/r+O(d)$.
The first departure from the prescribed word must occur at
$j_*$ with positive sign. More explicitly all indices except
$0,j_*$ have a strict uniform sign margin on the closed interval.
The start remains positive by (5). When the start is below
$1/r-Cd$ for a large fixed $C$, $H$ gives a negative sign at
$j_*$. Above $1/r+Cd$ it gives a positive sign, so the start
cannot exceed that threshold by more than one $O(d)$ increment
before departure. Thus there are $N=O(1/d)$ complete blocks
then $j_*$ further steps to the next entry. For small $d$ there
is at least one complete block. The previous $j_*$ gate was
negative, and its change over the last block is
$(g+1)d+O(d^2)$ by (5) near $1/r$, verifying (4) at the new
entry. All signs are specified by $N$ alone between entries.

Write $x$ for the first entry and $\widehat x$ for the next.
Summation of (5) gives block starts
\[
 z_j=e^{rdj}(x+g/r)-g/r+O(d),\quad 0\le j\le N.
\]
This follows by iterating the affine leading part, whose
multipliers remain bounded on this time scale. Since
$z_N=1/r+O(d)$, $N=N_0+O(1)$.
The finer local error in (3), with the bounded derivative products
in (5), gives $\widehat x=H(T^N(x))+O(d^2)$. The same prescribed
maps applied to $0$ stay within $O(d)$ of the corresponding
steps from $x$ by (4) and (5). Along that short interval the
derivative of $H\circ T^N$ is $M+O(d)$. Changing $N$ by one
near $N_0$ changes $H(T^N(0))$ by $(g+1)d+O(d^2)$.
Therefore in coordinates $u=x/((g+1)d)$ the return law is
\[
  \widehat u=M u+\theta+(N-N_0)+O(d),\qquad
  \theta=\frac{H(T^{N_0}(0))}{(g+1)d}=O(1),\qquad
  0\le u,\widehat u\le1+O(d).                              \tag{6}
\]
The phase $\theta$ is the same at every return of a given
trajectory. No distributional assumption is made on it.

## 4. Weak words in the induced map

For fixed real $\theta$ count words of integer choices $a$ under
\[
             u'=Mu+\theta+a,\qquad 0\le u,u'\le1,             \tag{7}
\]
allowing both endpoints whenever possible. If $W_j$ is the count
at length $j$, then
\[
                  \limsup_j W_j^{1/j}\le M .                 \tag{8}
\]
Indeed the interior choices are unique until a cut is met. Words
avoiding the cuts have count $O(M^j)$ by the same interval argument
as in [the scalar proof](WEAK-RETURNS-AND-CURVATURE.md#1-a-scalar-bound-without-an-arithmetic-test).
For clarity take $k$ with $M^k>2$. The finite set of cut preimages
in $k$ steps has fixed positive spacing between distinct points.
A strict cylinder with image length $t$ has at most $2+Ct$
continuations. Image lengths at time $j$ sum to at most $M^j$,
proving the claim by iteration.

At a cut the next value is 0 or 1. For integer $M\ge2$ the crude
$2^j$ bound from either endpoint suffices. For nonintegral rational
$M$ at most one of the two endpoints can ever encounter a cut.
Otherwise take paths from 0 back to 0 and 1 back to 1 by choosing
the original endpoint at the first cut, of positive lengths $l,r'$
respectively. With $S_i=1+M+\cdots+M^{i-1}$ the two equations read
\[
 \theta S_l+P_l(M)=0,\qquad
 (M^{r'}-1)+\theta S_{r'}+P_{r'}(M)=0
\]
for integer polynomials of degrees at most $l-1,r'-1$.
Eliminating $\theta$ gives a monic integer polynomial of degree
$l+r'-1$ vanishing at $M$, impossible by the rational root
theorem. Hence after a first cut at most one continuation can
lead to another cut, giving at most linear growth from a cut.
Summing over the first cut and adding the strict words proves (8).

## 5. Pullback volume at the actual fixed step

Fix a possible limiting phase $\theta_0$ of (6) as $d\to0$.
By (8) choose $j$ so that $W_j(\theta_0)<M^{2j}$. For all
sufficiently small $d$ and phases sufficiently close to $\theta_0$,
every block of $j$ returns in (6) belongs to that weak list.
Otherwise use compactness of the normalized positions, boundedness
and integrality of the labels $N-N_0$, and the vanishing error
to extract a forbidden word satisfying (7) at $\theta_0$.
A finite cover of a closed bounded interval containing the phase range gives finitely many such
block bounds. The count includes repeated exact hits of the cuts.

At a fixed step and endpoint the absolute derivative determinant
on each analytic mask extension is
\[
                 |1-Q-\eta^2\|k_j\|^2|\ge 1-d-O(d^2)
\]
using the actual gate bit as subscript. All late readout ratios
are at most $1-d+O(d^2)$ by (3). Choose rational bounds $a_*,b_*$
with
\[
 R<a_*<1,\qquad 0<b_*<|\det|,\qquad
 \log(a_*^3/b_*)\le -2d+O(d^2).
\]
For example use strict slack of order $d^2$ in both comparisons.
For fixed $N_0$ each return takes at least
$D_*=r(N_0-C)+j_*=(\log M)/d+O(1)$ actual steps for a common
integer $C$ dominating the bounded difference in §3. Hence for
all sufficiently small $d$ every chosen block bound satisfies
\[
              W_j(\theta_0)(a_*^3/b_*)^{jD_*}<1 .            \tag{9}
\]
Indeed the second factor has limsup at most $M^{-2j}$ and the cover is finite.

Localize to a common bounded open ball of injectivity for both
mask extensions with determinant magnitude above $b_*$, by the
inverse function theorem. Use countably many such balls, rational
bounds, integer tail entry times, $N_0$, sign and mask choices
and one of the finite block lists. After $n$ actual steps the
readout is $O(a_*^n)$, and distance to the fixed limiting line
is $O(a_*^n)$ by summing future hidden increments. The bounded
terminal tube has volume $O(a_*^{3n})$. A prescribed word of
$n$ actual steps costs at most $b_*^{-n}$ in inverse volume.
For $m$ blocks each of $j$ returns there are at most
$W_j(\theta_0)^m$ such words, **including their lengths**,
because each list entry fixes the complete sign word by §3.
The lengths may differ but are at least $mjD_*$. Thus (9)
gives zero initial volume on each localization. Finite-time
absolute continuity and the countable union prove nullity.

This proves the low-curvature claim uniformly for $Q+\eta$ below
some positive data constant. Apply the earlier curvature theorem
with half such a constant (or a smaller fixed positive number)
and take the smaller of the two step bounds. This finishes the
proof at all curvatures. This argument does not handle the central
rational cases $|2p-r|\le1$, irrational ratios or zero slopes.

The [symmetric case](SYMMETRIC-SWITCH-RETURN.md) uses a separate
dyadic argument. Both proofs received independent AI review.
Run `python -B verify_o8_switch_returns.py` for finite checks of
the grid and correction identities, perturbed scalar returns,
dyadic products and candidate slopes. The perturbation trials are
floating-point tests of the normalized recurrence, not simulations
of the four-dimensional update. The grid and matrix checks are exact.
