# O8 — spectral estimates for unequal mixed scales

Keep the [mixed-pair assumptions](MIXED-GROWING-SCALES.md):
length five, $0<\varepsilon<110/239$, exactly two survivors
at any fixed finite width, finite convergence to the two
specified mixed rays, both readouts eventually negative
and both ties recurring. Let $\sigma\le\theta$ be the two
eigenvalues of $Q=\eta C$. Here $\sigma$ is a curvature,
not the initialization scale.

**Theorem.** For large fixed $K$ and small fixed $\delta>0$,
the mixed event on
\[
       K\eta\le\theta\le\delta,\qquad
                   \theta^3\le\delta(\eta+\sigma)              \tag{1}
\]
has probability zero at all sufficiently small fixed positive
steps, for any absolutely continuous initialization.
Thus this exclusion works through the cube-root scale
even with arbitrarily small $\sigma$. It also works at
fixed small $\theta$ when $\sigma$ is at least a sufficiently
large multiple of $\theta^3$. The result uses neither a
lower bound on the ray heights nor periodicity.

The improvement comes from distinguishing forcing of the
readouts and the transverse hidden coordinates in a
two-trajectory calculation. The minimum expansion by itself
is too small in this range.

## 1. Setup

Use [the fast direction](MIXED-GROWING-SCALES.md#1-selection-of-the-fast-direction)
and [the linear correction](MIXED-GROWING-SCALES.md#2-signs-and-the-signed-correction).
Those two sections need only $K\eta\le\theta\le\delta$.
Indeed the absorbable ratio error there costs $O((\eta/\theta)^2)$,
the scalar word estimate requires its small error compared
to $\theta^2$, and the future series uses
$2d-O(\theta^2)>d+O(\theta^2)$ with
$\theta\le d\le\theta+C'\eta^2/\theta$.
In particular we have on the individual trajectory
\[
        A'_j/A_j=1-d+O(\eta^2),\qquad
        -C'(\eta/\theta)P_1\le v_{Z_1}\le-k(\eta/\theta)P_1    \tag{2}
\]
at aligned opposite-pair starts for the correction, and at
every step for the ratios. Here $A_j=-a_j$, $P_1=A_1(h_1A_1+h_2A_2)$
and the exact linear trajectory is the actual displacement
plus $v$. The exponent bound for the second mask is
$\lambda<2d-d/(4\log(1/d))$ as there.
We use $C',k>0$ for upper and lower constants depending
only on the fixed data, changing between estimates.

We prove that on a set of positive upper density of aligned
pair starts, almost surely,
\[
                            |Z_1|\le M\eta P_1 .               \tag{3}
\]
Choose $M$ sufficiently large and then $\delta$ sufficiently
small. The margin in (2) will exclude this event by the
[density lemma](MIXED-LINEAR-TRAJECTORY.md#1-a-density-lemma-for-products-of-matrices).

## 2. The local comparison in blocks

Localize as in [the earlier comparison](MIXED-GROWING-SCALES.md#3-a-comparison-with-a-small-expanding-rate)
about one reference endpoint obeying (1). Use its $Q$,
$\theta,\sigma$ for all matrix estimates. Take $\theta$
within a factor two of the value on each actual path.
Shrink the ball to make derivative errors for the
prescribed two-step maps at most $\eta^2$. Compare two
paths on one initial $D$-plane, fixing $A,Z_1,Z_2,T$.
Over $N$ pairs require the same second word, and the
same encoding recording the first sign at (3), blank
otherwise. Endpoints of the paths may differ.

Use the previous variables $V_l$, formed from differences
of $(A,D,Z_2,T)$ by the change $I-\eta x_{2,2l}J_2$
using just the first path. Decompose
$V_l=(a_l,b_l,z_l,t_l)$ by these four types of coordinates.
Lowercase $a_l,b_l$ are the changed readout and transverse
differences here. Put
\[
 r_l=\big||Z_{1,2l}|-|\widetilde Z_{1,2l}|\big|,\quad
 S_l=\|V_l\|+r_l,\quad H_l=\max(P_{1,2l},\widetilde P_{1,2l}),
 \qquad j_l=\eta I_l H_l ,
\]
with $I_l$ the indicator of different incoming first signs.
The comparison starts with $V_0=(0,b_0,0,0)$, $r_0=0$.
Put $B=\operatorname{diag}(b_1^*,b_2^*)$ using the two
fixed transverse gradient sizes and
\[
         G=\begin{pmatrix}-Q&-\eta B\\-\eta B&0\end{pmatrix},
          \qquad P=(I+G)^2,\qquad Y_l=(a_l,b_l).
\]

The refined inequalities, with norms Euclidean, are
\[
 \begin{split}
      Y_{l+1}&=P Y_l+f_l+g_l,\qquad \|g_l\|\le C' j_l,\\
      \|(f_l)_a\|&\le C'\eta\theta S_l,\quad
      \|(f_l)_b\|\le C'\eta^2 S_l,\\
 |z_{l+1}-z_l|+\|t_{l+1}-t_l\|
            &\le C'\eta\theta\|a_l\|+C'\eta^2 S_l+C'j_l,\\
       r_{l+1}-r_l&\le C'\eta\|Q a_l\|+C'\eta^2 S_l+C'j_l .
 \end{split}                                                    \tag{4}
\]
Until the first disagreement, the last inequality applies
to the absolute difference of the two **signed** normals
too. For (4), the same-input differences of opposed extensions
cost $C'j_l$ by the previous proof. It remains to inspect
the linear product for a common orientation.

Extend $G$ by zero on all remaining coordinates. With
$J_1,J_2$ the fixed readout-to-normal symmetric couplings,
one step is $I+G+\eta(c_1 J_1+c_2J_2)$. The next step has
$-c_1$ and a new $c_2'$. Beyond the square $(I+G)^2$,
the order-$\eta$ sum is $\eta(c_2+c_2')J_2$.
The products containing two $J$ factors or a $J$ and
an off-diagonal block of $G$ cost $O(\eta^2)$. For the
first normal the remaining row is $\eta c_1$ times the
negative of the normal row of $J_1 G$, with size on
the input bounded by
$C'\eta(\|Q a_l\|+\eta S_l)$. Its feedback into the
readout costs at most $C'\eta\theta S_l$. Taking absolute
values in the oriented first normal only decreases the
bound. The $x_2$ change removes the order-$\eta$ sum
up to $O(\eta\theta)J_2$ since
$x_{2,2l+2}-x_{2,2l}=c_2+c_2'+O(\theta)$.
Products of that change with $Q$ or $Q^2$ have only
readout-normal blocks of size $O(\eta\theta)$. They
contribute nothing larger than $O(\eta^2)$ to the $b$
or $t$ rows. Replacing the original readout difference
by $a_l$ costs an additional $O(\eta^2 S_l)$ in these
estimates. This proves (4).

## 3. Four scalar equations

For a unit eigenvector $(u,v)$ of $G$ with eigenvalue
$\mu$ put $m=|\mu|$. The two positive and two negative
eigenvalues satisfy
\[
 k\eta^2/\theta\le m\le C'\theta,\quad
 \|u\|\le C'\min(1,m/\eta),\quad \|Q u\|\le C'(\eta+m).
                                                               \tag{5}
\]
The middle estimate is $\mu v=-\eta Bu$, and the last
is the other block equation. For $\mu>0$ use
$\mu^2+\sigma\mu\le\eta^2\max_j(b_j^*)^2$ and
$\mu^2+\theta\mu\ge\eta^2\min_j(b_j^*)^2$ by elimination.
For $\mu<0$ we have $m\ge\max(\sigma,\eta\min_j b_j^*)$,
since $m$ is a Rayleigh quotient of $Q+\eta^2B^2/m$.
In particular for both signs
\[
 \frac{\|u\|}{m}\le C'/\eta,\qquad
 \frac{\|u\|^2}{m}\le C'/(\eta+\sigma),\qquad
 \frac{\|Qu\|\|u\|}{m}\le C',\quad
 \frac{\|Qu\|}{m}\le C'\theta/\eta .                          \tag{6}
\]
For the second inequality at positive $\mu$ use
$m\le C'\eta^2/(\eta+\sigma)$.

Take $\gamma=k_0\eta^2/\theta$ for a sufficiently small
fixed $k_0>0$, $q=1+\gamma$. Write
\[
 U=\max_{0\le l\le N} q^{-l} S_l,\quad
 E=q^{-N}\|\Pi Y_N\|,\quad J=\sum_{l<N}q^{-l} j_l ,
\]
where $\Pi$ is positive spectral projection on $G$.
Use the norms $\|w\|_\infty^q=\max_l q^{-l}\|w_l\|$,
$\|w\|_1^q=\sum_l q^{-l}\|w_l\|$ over this window.

Solve the scalar recursions in (4) forwards for negative
$\mu$, backwards for positive $\mu$. After weighting, their
geometric kernels have maximal size at most a fixed constant
and absolute sum at most $C'/m$. This follows from the
ratios $(1+\mu)^2/q$ in the first case and
$q/(1+\mu)^2$ in the second by (5). Split the solution
as $Y^f+Y^o$, putting only the contributions of $f$ into
the first summand and all other terms, including boundary
data, into the second.

For each eigenvector the forcing projection in $Y^f$
has weighted supremum at most
$C'(\eta\theta\|u\|+\eta^2)U$. Using (5)–(6) and summing
four components gives
\[
 \begin{split}
  \|Y^f\|_\infty^q&\le C'\theta U,\\
  \|a^f\|_\infty^q&\le C'\big(\eta\theta/(\eta+\sigma)+\eta\big) U,\\
  \|Q a^f\|_\infty^q&\le C'\eta\theta U .
 \end{split}                                                    \tag{7}
\]
For instance the second line multiplies each forcing bound
by $\|u\|/m$, gaining a second readout projection on its
first term.

The initial $b$-plane projects injectively with least
singular value at least $1/\sqrt2$ onto $\Pi$, by the
[flow argument](MIXED-GROWING-SCALES.md#3-a-comparison-with-a-small-expanding-rate).
Thus $S_0\le\sqrt2\|\Pi Y_0\|\le C'(E+J+\theta U)$,
using the positive recursions and (7). For $Y^o$ the
weighted input sum, including its two boundary values,
is bounded by $C'W$ with $W=E+J+\theta U$. The kernel
maximum bounds the full output supremum and the kernel
sum controls each **sum** of projected outputs:
\[
 \|Y^o\|_\infty^q\le C'W,\qquad
 \|a^o\|_1^q\le C'W/\eta,\qquad
 \|Q a^o\|_1^q\le C'\theta W/\eta .                            \tag{8}
\]
These follow by triangle inequality for the finite geometric
series and (6). No factor proportional to the time horizon
is present.

## 4. Closing the comparison

For $r$ sum (4) forwards using the supremum in (7) with
geometric cost $1/\gamma$ and the sum in (8) directly.
This gives
\[
    \|r\|_\infty^q\le C'(\theta U+\theta W+J).
\]
At a first disagreement $l_*$ the upper bound on the
weighted signed normal distance is $C'\theta(U+W)$ since
no past $j_l$ contributed yet. This estimate still uses
$W$ from the entire comparison window. Both marks are
blank, so
\[
   M\eta q^{-l_*}H_{l_*}\le C'\theta(U+W).
\]
Afterwards $H_l\le C'e^{-k\theta(l-l_*)}H_{l_*}$ by (2),
hence $J\le C'(\eta/\theta)q^{-l_*}H_{l_*}
\le C'(U+W)/M$. If there is no disagreement $J=0$.
This argument does not require specifying which later
first signs disagree.

Repeat the sum for $z,t$. The contribution of $a^o$ is
at most $C'\theta W$, while that of $a^f$ is bounded by
\[
    C'\frac{\eta\theta}{\gamma}
       \left(\frac{\eta\theta}{\eta+\sigma}+\eta\right)U
        \le C'\left(\frac{\theta^3}{\eta+\sigma}+\theta^2\right)U .
\]
The remaining terms cost $C'(\theta U+J)$. Including
(7)–(8) and the bound for $r$, first absorb the $J/M$
term in its own estimate. It follows that
\[
                U\le C'E+
          C'\big(1/M+\theta+\theta^3/(\eta+\sigma)\big)U .
\]
Take $M$ sufficiently large and then $\delta$ small
in (1). Thus $U\le C'E$.

The same [area count](MIXED-GROWING-SCALES.md#3-a-comparison-with-a-small-expanding-rate)
now applies. Indeed $E\le C'q^{-N}\rho^{2N}$ on the
localization with rational upper ratio $\rho=1-d+O(\eta^2)$
by (2), since $Y$ at the terminal time omits the tangent
ray coordinates. For the second words the rate bound is
$2d-d/(4\log(1/d))$ per physical step, against the area
rate $2\log\rho$ from this diameter. There is enough
strict slack for a sufficiently small positive fraction
of encoded pair starts. The same countable choices of
balls, rate bounds, word lists and alignments give (3).
But by (2), $M\eta P_1$ is smaller than half the normal
correction for small enough $\delta$. The linear
trajectory cannot have positive upper density of these
marks. This proves (1).

In the remaining small-curvature sector above a fixed
multiple of $\eta$, the unresolved range is thus confined
to $\sigma+\eta<\theta^3/\delta$. The small-second-height
problem at bounded unscaled Gram is separate.

## 5. When the second height is at least the first

**Further exclusion.** If $h_2\ge h_1$, (1) can be replaced
by just $K\eta\le\theta\le\delta$. In particular such pairs
are covered for arbitrarily small $\sigma$ at any fixed
sufficiently small upper curvature cutoff.

The input-output estimate for the second normal improves
because both its input and output use mostly the strongly
damped readout direction. Indeed on this sector
\[
             \|Q u\|+\theta |u_2|
                  \le C'\sqrt{\theta}\sqrt{u^\top Q u} .       \tag{9}
\]
The first term follows from $Q^2\preceq\theta Q$.
For the second, use the fixed correlation
$\chi=8546/\sqrt{2368\cdot39606}<1$ from
[the two activation vectors](MIXED-WEAK-RETURN.md#1-realizing-the-coefficients).
Thus $u^\top Q u\ge(1-\chi)Q_{22}u_2^2$ and
$Q_{22}\ge k\theta$ in this sector.

For the unit eigenvectors of §3,
$u^\top Q u=\mu(\|v\|^2-\|u\|^2)\le m$ by the two
block equations. Write $L(u)=\|Q u\|+\theta |u_2|$.
Inspecting the expansion for (4) gives two sharper estimates:
\[
 \begin{split}
  |\langle(u,v), f_l\rangle|
        &\le C'(\eta L(u)+\eta^2) S_l,\\
  |z_{l+1}-z_l|+\|t_{l+1}-t_l\|
        &\le C'\eta L(a_l)+C'\eta^2 S_l+C'j_l .
 \end{split}
\]
To see the first, the readout part of every term at order
$\eta$ outside the reference square is either in the
second readout with coefficient $O(\theta)$ from the
change in $x_2$, or in the range of $Q$ acting on a
bounded map. Indeed the first-sign sum cancels and all
remaining linear couplings involve $Q$ or $Q^2$.
The second-normal row at this order similarly contains
only $O(\theta)$ times the second readout and bounded
multiples of rows of $Q,Q^2$. All derivative variation
was already bounded by $\eta^2$ in the ball.

It suffices to improve the estimate for $a^f$ feeding
the second normal. Its weighted supremum in $L$ is at
most
\[
 C' U\sum_{\rm modes} \frac{L(u)(\eta L(u)+\eta^2)}{m}
      \le C'\eta\theta U .
\]
Indeed $L(u)^2\le C'\theta m$ and
$L(u)/m\le C'\theta/\eta$ by (5) and (9).
The cost in the forward sum is therefore at most
$C'\eta^2\theta U/\gamma\le C'\theta^2 U$. The contributions
from $Y^o$ and to the first normal are unchanged. Thus
$U\le C'E+C'(1/M+\theta)U$, and the rest of §4 applies.

Combining these results, above $K\eta$ at small scaled
curvature the only mixed sector still to consider is
\[
            h_2<h_1,\qquad \eta+\sigma<\theta^3/\delta .
\]
The inequality $\sigma\ge k\eta h_2^2$ there follows
from the same fixed correlation bound. Since
$\theta\asymp\eta h_1^2$, the second height must in fact
satisfy $h_2/h_1\le C_\delta\theta$. This is a restriction
on a remaining case, not an assertion of positive measure.

## 6. Verification

Independent AI review checked the comparison, projections,
weighted sums, strict word rate and the second-height sector.
Run `python -B verify_o8_mixed_spectral.py`. The replay
checks the first-order terms symbolically, 432 numerical
eigenmodes and the further quadratic form bound on 240
of them. The numerical scan includes samples outside (1)
for the spectral inequalities, with no inference of
stabilization from such samples.
