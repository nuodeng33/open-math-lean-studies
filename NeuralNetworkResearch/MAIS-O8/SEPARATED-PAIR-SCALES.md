# O8 — separated slow and fast activation scales

Fix the width and one of the three low-diversity ranges of
[the uniform pair theorem](UNIFORM-TWO-BOUNDED-ROWS.md). Assume
exactly two units survive and converge to a finite endpoint.
Let $Q$ be the step-scaled limiting activation Gram matrix of
[the curvature proof](CONVERGENT-PAIR-CURVATURE.md),
with eigenvalues $\sigma=q_-\le\theta=q_+$ and $Q_{12}>0$.
Here $\sigma$ is an eigenvalue, not the initialization scale.

**Theorem.** There exist fixed constants $K$ large and
$\theta_0>0$ small such that for all sufficiently small steps
the event
\[
               K\eta\le \sigma\le\theta/4,\qquad
                              \theta\le\theta_0                \tag{1}
\]
under these assumptions has a definite strict probe verdict
outside a null set for absolutely continuous initializations.
At lengths four and six the event is null. At length five
the verdict is positivity of the frozen offset. There is no
lower bound on $\sigma/\theta$ or on the positive overlap.

The proof uses inverse curvature coordinates for the readout
increments, a scalar equation for the late ratios and a dyadic
estimate for which $N\theta$ can be arbitrarily large.

## 1. Uniform drift in inverse curvature coordinates

Use the notation $a,A=\|a\|$, $d=a'-a$, $h=\eta H(u)$ and
$P=I-Q$ of §§1–2 of the curvature proof. We have
\[
  d=-Qa+h+e,\quad \|e\|=o_i(A),\quad
  \|\Delta h\|\le C\eta^2 A,\quad
  d'=P d+O(\eta^2(A+\|d\|)).
\]
A time error $o_i$ can be made arbitrarily small at fixed
positive step and fixed endpoint. Constants $C,k>0$ in
estimates are uniform for small $\theta_0$ and large $K$.
Take $e$ smaller than $\eta^2 A$ on the tail. On blocks of
fixed length $T$ the [drift estimate](CONVERGENT-PAIR-CURVATURE.md#2-a-drift-estimate-forces-fast-decay)
gives $\sum a_i^\top\Delta h_i\ge\eta^2\sum(k A_i^2-C\|d_i\|^2)$
by the nonempty masks and vanishing logits.

Put $y=Q^{-1}d$, $E=h^\top Q^{-1}h$. From $Q^{-1}h=a+y-Q^{-1}e$,
Young's inequality and positivity of the quadratic term,
\[
 \Delta_{\rm block} E\ge \eta^2\sum (k A_i^2-C\|y_i\|^2),
 \qquad y'=P y+O\left(\frac{\eta^2}{\sigma}(A+\|y\|)\right).
\]
Here $\|d\|\le\theta\|y\|$ and $\|Q^{-1}e\|\le\eta^2 A/\sigma$.
On any finite interval $[n,m)$ convolution with $(1-\sigma)^l$ gives
\[
 \sum\|y_i\|^2\le C\|y_n\|^2/\sigma+
              C(\eta/\sigma)^4\sum(A_i^2+\|y_i\|^2).
\]
The initial term uses the geometric squared sum, and the
convolution uses the square of the geometric sum.
Sum the drift through complete blocks, absorb the small
multiples and let the last time tend to infinity using $h_i\to0$.
Then
\[
 E_n+k\eta^2\sum_{i\ge n} A_i^2\le C\eta^2\|y_n\|^2/\sigma,
 \qquad \|Q^{-1}h_n\|\le C(\eta/\sigma)\|y_n\|.
\]
The second estimate uses $\|Q^{-1}h\|^2\le E/\sigma$.
Consequently $\|y\|\asymp A$ and the recurrence contracts
$\|y\|$ by a factor at most $1-\sigma/2$. Summing future hidden
increments and using balance gives, row by row,
\[
     A_{n+l}\le C(1-\sigma/2)^l A_n,\qquad
     |h_{j,n}|\le C\eta^2\sum_{i\ge n}|a_{j,i}|.               \tag{2}
\]
In particular $a'=P a+O(\eta^2 A/\sigma)$.

## 2. The selected eigenline and the smaller coordinate

Let $c=Q_{12}/\theta>0$. Use the separation
$\theta-\sigma\ge3\theta/4$ of the two positive multipliers
of $P$. The ratio comparison puts $a$ within relative
error $O(\eta^2/(\sigma\theta))$ of one eigenline on a tail.
Indeed in the eigenbasis, for the ratio $r$ of the larger
multiplier component magnitude to the other one the lower
comparison is
\[
  \frac{(1-\sigma)r-C\eta^2(1+r)/\sigma}
       {1-\theta+C\eta^2(1+r)/\sigma}.
\]
It is increasing. In the range $[b,1/b]$ with
$b=C'\eta^2/(\sigma\theta)$ and large $C'$ it exceeds
$r(1+k\theta)$, and the upper exit persists. Discard
finite readout zeros by absolute continuity.

Write $a=xv+zv^\perp$ on this tail with $v$ the chosen unit
eigenvector, of multiplier $1-\lambda$ for
$\lambda\in\{\sigma,\theta\}$. Put $U_n=\sup_{i\ge n}|z_i/x_i|$.
Choose $\|e\|\le c\eta^2 A$.
As $|v_1v_2|=Q_{12}/(\theta-\sigma)\asymp c$, (2) gives
\[
 |z_{i+1}-(1-\lambda_{\rm other})z_i|
                   \le C(\eta^2/\sigma)(c+U_i)|x_i|,\qquad
 x_{i+1}/x_i=1-\lambda+O(\eta^2/\sigma).
\]
For the first bound project the rowwise future sums in (2)
on $v^\perp$, using $\sum_j|v_jv^\perp_j|=2|v_1v_2|$.
Take upper limits in the forward ratio if $\lambda=\sigma$,
or its rearrangement bounding $|z_i|$ by $|z_{i+1}|$ and
the error otherwise. This gives
$(\theta-\sigma)U_\infty\le C(\eta^2/\sigma)(c+U_\infty)$.
Absorb for large $K$ and reset the tail. Thus
\[
 |z/x|\le C c\eta^2/(\sigma\theta),\qquad
 A_j:=|a_j|\asymp |v_j|A,\qquad
         A'_j/A_j=1-\lambda+O(\eta^2/\sigma).                 \tag{3}
\]
The last assertion uses the factor $\theta-\sigma$ multiplying
$z$ in the difference from $(1-\lambda)a$ and the projected
error bound. Both coordinates have fixed signs since $x$ keeps
its sign and $|v_j|\ge c$. Also
$A_{j,n+l}\le C e^{-k\lambda l}A_{j,n}$.

## 3. The common ratio to error of order step squared

By the [sign geometry](UNIFORM-TWO-BOUNDED-ROWS.md#3-two-individual-scales)
each row now has a fixed mask or one changing tie of the listed
fractions. Indeed balance and fixed signs suffice for the
classification before removing the zero slope. At that slope a
crossing out of the neutral side has overshoot $o_i(\eta A_j)$,
the next step restores distance at least $k\eta A_j$ and the
future adverse motion is $o_i(\eta A_j)$ at the fixed $\lambda$
by (3). This excludes recurrence. Retain $b_j,D_j,\tau_j,Z_j$
in the notation of that proof. Put $B=\operatorname{diag}(b_j)$,
$\chi=\operatorname{sgn}(a_1a_2)$ and let $G$ be $Q$ after
conjugation by the two readout signs. Write $U=(A_1,A_2)^\top$.
For a changing row $Z_j/(\eta\tau_j A_j)$ is eventually bounded
by two and in the representative interval with $O(\lambda)$
slack by (3) and repeated crossings. Thus
\[
 D'_j=D_j-\eta(b_j+o_i(1))A_j,\qquad
 U'_j=((I-G)U)_j-\eta b_jD_j+O(\eta^2 A_j).                   \tag{4}
\]
All time errors may be made arbitrarily small relative to
each $A_j$ at fixed positive $c,\eta$ by (3).

There is a number $d_*$ in
$[\lambda,\lambda+C\eta^2/\lambda]$ such that
\[
               d_*\text{ is the selected eigenvalue of }
                            G+\eta^2 B^2/d_* .                 \tag{5}
\]
Use the smaller eigenvalue when $\lambda=\sigma$ and the
larger otherwise. The corresponding eigenvalue as a function
of the denominator is continuous and nonincreasing, between
$\lambda$ and $\lambda+\eta^2\|B\|^2/\lambda$ on this interval.
Its eigenvector has agreeing signs: the off-diagonal sign is
negative on the smaller-mode choice and positive on the larger,
by the original positive overlap and (3).

Let $E_*$ be the largest of the two upper limits of
$|A'_j/A_j-(1-d_*)|$. The future sum of (4) gives
\[
 \limsup_i |D_j/A_j-\eta b_j/d_*|
                         \le C\eta E_*/\lambda^2 .
\]
Indeed the product of $l$ successive ratios differs from
$(1-d_*)^l$ by at most $l(1-k\lambda)^{l-1}(E_*+\epsilon)$
on sufficiently late tails by (3), for every $\epsilon>0$.
Consequently the two ratios are the coordinate ratios for the
constant matrix $I-G-\eta^2 B^2/d_*$ up to errors of upper
limit at most $C(\eta^2+\eta^2 E_*/\lambda^2)$.

Apply the [monotone ratio comparison](UNIFORM-TWO-BOUNDED-ROWS.md#4-a-componentwise-mode-estimate-without-a-gap-between-decay-rates)
to these two coordinates. In detail with $z=A_2/A_1$
the unperturbed ratios are $p_1-\chi Q_{12}z$ and
$p_2-\chi Q_{12}/z$, for constant diagonal entries $p_j$.
They lie within $O(\theta)$ of one throughout the permitted
range $kc\le z\le C/c$. The fractional linear comparison
maps with opposite additive errors of size $e_0$ on the
diagonal entries are increasing by positivity of their
determinants and denominators. When the unperturbed ratios
differ by more than $4e_0$, the actual ratio of these ratios
has drift away from one by at least $k e_0$ if the errors
are bounded by $e_0$. The exterior either persists or leads
into a trapping band as in the cited proof. Since $z$ is
bounded above and below at fixed $c$, eventually the two
unperturbed ratios differ by at most $4e_0$. Their opposite
monotonicities put both within $4e_0$ of the common value
$1-d_*$ at the positive eigenvector. Take $e_0$ arbitrarily
close from above to the preceding error bound. It follows that
$E_*\le C(\eta^2+\eta^2 E_*/\lambda^2)$. Absorb at large $K$
and reset. This proves
\[
            A'_j/A_j=1-d_*+O(\eta^2),\qquad
              0<D_j\le C(\eta/\lambda)A_j .                  \tag{6}
\]
In particular there is no $\theta/\sigma$ loss in the error.

## 4. Nonsymmetric returns

With $\alpha_j$ the normal fraction put
$x_j=Z_j/(\eta\tau_j A_j)$ and
$c_j=\alpha_j-\mathbf1_{\{x_j>0\}}$. We have
\[
     x_j'=(x_j+c_j)/(1-d_*)+O(\eta^2) .                       \tag{7}
\]
This follows at a sufficiently late time by (6) and the
normal increment, taking its time error smaller than $\eta^2$
in normalized coordinates. Reverse the orientation of the
normal and the side names if needed as in the rational proof.

We explain why (7) suffices at all the nonsymmetric fractions
in this theorem. The estimates are uniform with $K$ sufficiently
large and $\theta_0$ sufficiently small. Equivalently, for
the finite-block choices argue by contradiction along
$K\to\infty$, $\theta_0\to0$. Then $d=d_*\to0$ and every
local error in (7) is $o(d^2)$ uniformly since
$\eta/d\le1/K$. This is a limit in the choices of constants,
not a change of step during an orbit.

For the [noncentral calculation](RATIONAL-SWITCH-RETURN.md#3-a-return-section-near-a-rational-rotation)
use the affine prescribed maps $(x+c_j)/(1-d)$, with zero
quadratic coefficient. The first-order block expansions,
strict departures and $N=N_0+O(1)$ there need only $O(d^2)$
local error. The finer use of the error is to approximate
$H(T^N(x))$ over $O(1/d)$ iterates before dividing by the
entry width of order $d$. Products of the affine derivatives
are bounded there. Thus $o(d^2)$ local error gives $o(d)$
before division and $o(1)$ after it. This is sufficient in
the [closed word argument](COUPLED-RATIONAL-RETURNS.md#3-from-returns-to-physical-word-counts):
the bounded phase is fixed for each path, and the finite cover
of phases with strict word-count slack tolerates sufficiently
small uniform error. Hence the logarithmic word rate per
physical step is at most $(1+\xi)d$ for any prescribed
$\xi>0$ after the choices above.

For the [central odd calculation](ODD-SWITCH-RETURN.md#2-the-two-words-at-zero)
the only denominator here is $3$. Its positive block has
second-order constant $(3^2-1)/(24\cdot3)=1/9$ at zero,
using the same affine maps. Thus
\[
       T_+(z)=z+3dz-d^2/3+O(d^2|z|)+o(d^2).
\]
Both departures and the backward reset to $d+O(d^2)$
are unchanged. From this reset the forward increment is
bounded below by a positive multiple of $d^2$ until departure
for sufficiently small errors. From any reset the upper
estimate $(1+3d+C d^2)z+C d^2$ requires at least
$(\log(1/d)-O(1))/(3d+O(d^2))$ blocks before a forward exit.
Thus the same grouped word count gives rate at most
$(2+\xi)d$. Only a single such row with a fixed companion
needs exclusion. Two changing rows at length five already
give the asserted verdict.

## 5. One symmetric row without a common time scale

Number the switching row first. Write $Y=(U,D)$, $Z=Z_1$
and $q=(1,0,0,0)^\top$. Use the
[dyadic sign products](COUPLED-SYMMETRIC-RETURN.md#3-dyadic-translations-in-the-selected-mode)
\[
 \begin{pmatrix}P_N&s a_N\\s b_N^\top&d_N\end{pmatrix},
 \quad P_1=I-\begin{pmatrix}G&\eta B\\\eta B&0\end{pmatrix},
 \quad a_1=b_1=-\eta\tau_1 q/2,\quad d_1=1,
\]
with $s$ the sign of $Z$ at the beginning of the block.
Here $a_N,b_N$ are product columns. Use $N=2^j$ through the
largest such $N$ with $N\lambda\le t_0$ for a small fixed
$t_0$, taking $\theta_0<t_0/2$. The product identities give
\[
 P_{2N}=P_N^2-a_N b_N^\top,\quad d_{2N}=d_N^2-b_N^\top a_N,
 \quad b_{2N}^\top=b_N^\top(d_N I-P_N),\quad a_N=\pm b_N .
\]
In particular $P_N$ is symmetric. We cannot assume $N\theta$
small when the slow mode is selected.

### A column bound independent of $N\theta$

Put $p=N\lambda$, $F_N=\|b_N\|$. Each full matrix at one
step has norm at most $1+C\eta$, since the diagonal comparison
$\operatorname{diag}(I-G,I,1)$ has norm one. Comparing the
product to $\operatorname{diag}(P_1,1)^N$ by telescoping costs
$O(N\eta)$ for these $N$, since $N\eta\le t_0/K$.
The spectrum of $P_1$ is positive and bounded above by
$1+C\eta$. In particular
$\|d_N I-P_N\|\le1+C N\eta$. Thus
$F_{2N}\le(1+C N\eta)F_N$ and $F_N\le C\eta$ because the
sum of the dyadic durations is bounded. The squared-product
recurrences now improve the comparison to
\[
         \|P_N-P_1^N\|+|d_N-1|\le C N\eta^2 .                 \tag{8}
\]
Indeed the maximum error at $2N$ is at most
$2e^{C N\eta}$ times the preceding maximum error plus
$C\eta^2$. Divide by $2N$ and sum over dyadic levels.

By (5), $1-d_*$ is an eigenvalue of $P_1$. The other
contracting eigenvalue comes by the same construction with
the other eigenvalue of $G$, and the remaining two exceed
one by the inertia of the symmetric block matrix (eliminate
$G>0$ by a Schur complement). Therefore $(1-d_*)^N$ in
$P_1^N$ has gap at least $k p$ from **every** other
eigenvalue. The distance to one has that order, and the
other contraction exponent is either less than half the
selected exponent or at least twice as large for large $K$.
For example in the latter case the difference is at least
$(1-d_*)^N(1-(1-d_*)^N)$. No upper bound on the faster
exponent times $N$ is needed here. By (8) there is a
corresponding eigenvalue $l_N=(1-d_*)^N+O(N\eta^2)$
of $P_N$ with gap at least $k p$. It satisfies
$d_N-l_N\ge k p$. Take a unit vector $v_N$ on that line.

### A bound relative to the actual translation

Assume a tail composed of the length-$N$ words. At each
block start (6) gives
\[
      A_+/A=(1-d_*)^N+O(N\eta^2),\qquad \|Y\|\asymp A .
\]
The exact step equations through each such block give
\[
      Y_+=P_NY+s a_N Z+o_i(A),\qquad
      Z_+=d_N Z+s b_N^\top Y+o_i(A).                          \tag{9}
\]
All time errors tend to zero in these units at fixed step
and endpoint, since only finitely many levels are used.
In particular the following upper limits along block starts
are finite:
\[
        z_*=\limsup |Z|/A,\qquad t_N=|b_N^\top v_N|.
\]
For any other unit eigenvector $w$ in an orthonormal eigenbasis
of $P_N$ with eigenvalue $\mu$ put $g_w=|\mu-l_N|\ge k p$.
We claim
\[
      \limsup |w^\top Y|/A\le C F_N z_*/g_w.                  \tag{10}
\]
If $\mu<l_N$, then $|\mu|\le l_N-g_w/2$ since all
eigenvalues are at least $-C N\eta^2$ by (8) and $l_N$
is close to one. Project (9), divide by the actual $A_+$,
and take upper limits using $A_+/A=l_N+O(N\eta^2)$.
This proves (10) by absorption. If $\mu>l_N$ rearrange the
same projection to bound $\mu |w^\top Y|/A$ by
$(A_+/A)|w^\top Y_+|/A_++F_N |Z|/A+o_i(1)$.
This gives (10) as well. The estimate keeps the **actual**
gap, which can be much larger than $p$.

The last equation of (9), rearranged backwards and divided
by $A$, gives
\[
        k p z_*\le C(t_N+F_N^2 z_*/p).
\]
Here the component on $v_N$ costs at most $Ct_N$, and
(10) controls the others. Since $F_N/p\le C/K$, absorb
the last term to get $z_*\le C t_N/p$. Thus if $t_N>0$,
on a tail
\[
\begin{split}
 T_N(i)&=-b_N^\top Y_i,\qquad |T_N(i)|\asymp t_N A_i,\\
 |b_N^\top(P_N-l_N I)Y_i|&\le C F_N^2 t_N A_i/p.             \tag{11}
\end{split}
\]
Indeed $t_N\le F_N$ and the off-line part of $Y/A$ is
$O(F_N t_N/p^2)$ by (10), so the projection on $v_N$ is
bounded away from zero in absolute value. Its contribution
to $|T_N|/A$ dominates the error for large $K$. In the
second bound multiply each term in (10) by its own gap.
If $t_N=0$, the same upper limits imply $T_N/A\to0$.

At level one $T_1=\eta\tau_1 A_1/2$ is positive and has
positive lower ratio to $A$ by (3) at this fixed positive
overlap. Thus $t_1>0$. On passing to any attained doubled
level, take late starts in the shared alignment. The recursion
and (11) give
\[
       T_{2N}(i)=(d_N-l_N)T_N(i)+O(F_N^2 t_N A_i/p).
\]
The error relative to the leading positive term is at most
$C F_N^2/p^2\le C/K^2$. Thus positivity persists and
$T_{2N}/A$ has positive lower limit at this fixed step and
endpoint. It follows that $t_{2N}>0$ by the zero case
just considered. This induction does not require a uniform
lower bound on $t_N$.

### Pairing

Using (9), (11) and $z_*\le C t_N/p$ gives
\[
     T_N(i+N)/T_N(i)=l_N+O(F_N^2/p)+o_i(1)
                         =(1-d_*)^N+O(p/K^2)+o_i(1).
\]
The jump in $Z/T_N$ is exactly $-s$ before this rescaling.
Consequently for $x=Z/T_N(i)$ and $\beta=(1-d_*)^{-N}$,
\[
  x_+=\frac{d_Nx-\operatorname{sgn}x+o_i(1)}
                {\beta^{-1}+O(p/K^2)+o_i(1)},\qquad
  x_+=\beta(x-\operatorname{sgn}x)+O(p/K^2)+o_i(1)
                                  \quad(|x|\le3).             \tag{12}
\]
The first formula is unrestricted. The errors at a fixed
step can be made small relative to $p$ at every attained
level. Choose $t_0$ small so $0<\beta-1\le0.02$ and take
$K$ large. Since $\beta-1\asymp p$, (12) meets the
[opposite pairing conditions](COUPLED-SYMMETRIC-RETURN.md#5-producing-opposite-pairs-of-blocks).
There is either an eventual periodic word or the iteration
attains the largest dyadic $N$ with $N\lambda\le t_0$.
Take $\theta_0<t_0/2$. At that level $p>t_0/2$, the
multiplier lies in a compact subinterval of $(1,\infty)$,
and (12) has arbitrarily small uniform error for large
$K$ and a late reset. The same finite-cover weak-word count
as in the paired proof therefore gives logarithmic word rate
at most $(1+\xi)d_*$ per physical step. Indeed
$\log(\beta)/N=d_*+O(d_*^2)$.

## 6. Volume and quantifiers

The [retained hidden slice](CONVERGENT-PAIR-CURVATURE.md#4-volume-and-the-required-mask-count)
with both readouts initially fixed has logarithmic inverse
volume cost $O(\eta)$ per physical step. Its cone comparison
uses the readout contraction gap $\sigma\ge K\eta$
and the off-diagonal norm at most $(2L+1)\eta$.
The derivative balls can depend on the endpoint and step.
Each fixed row contributes one hidden hyperplane by balance.
Each recurring row contributes an additional independent
equation by its gate tie. The projected half-gradient is
nonzero. By (3) and (6), or summation of future increments,
the terminal tube widths shrink at an upper ratio
$1-d_*+O(d_*^2)$, with a rational upper bound allowed.
Use bounded localizations and the countable choices of tail
times, tube constants, strict and tied sets and word lists
of [the coupled volume argument](COUPLED-RATIONAL-RETURNS.md#4-hidden-volume-conclusion).
At lengths four and six the word cost for $b$ recurring
rows is at most $b(1+\xi)d_*$ against $2+b$ constraints.
At length five the one recurring row costs at most
$(2+\xi)d_*$ against three constraints. The volume rate
is negative since $\eta/d_*\le1/K$, for sufficiently small
fixed $\xi$, large $K$ and small $\theta_0$. Fixed masks
give zero word cost. Fubini and finite-time absolute
continuity give nullity in these cases.

The remaining length-five case with two changing rows gives
two negative readouts with strictly positive limiting probe
gates. The live logit tends to zero from below, proving the
stated verdict. First choose the slack and the dyadic cutoff,
then sufficiently large $K$ and sufficiently small $\theta_0$.
All arguments taking later times are at the actual fixed step.
The proof does not treat the regime $\sigma=O(\eta)$ with
unbounded $\theta/\eta$, or arbitrary large $\theta$.

## 7. From small curvature to the full stable range

Fix $0<\delta<1/4$. The same separated result holds, allowing
the step bound and $K$ to depend on $\delta$, for
\[
       Q_{12}>0,\qquad K\eta\le\sigma\le\theta/4,\qquad
       \theta\le 2-\delta,\qquad
                          |2-\theta-\sigma|\ge\delta .         \tag{13}
\]
For $\theta\le\theta_0$ use the preceding proof. In the
remaining interval $\theta\ge\theta_0$, if $\sigma$ is
bounded below by a chosen small constant, use
[the curvature exclusion](CONVERGENT-PAIR-CURVATURE.md).
We give the modifications for $K\eta\le\sigma<\sigma_0$,
where $\sigma_0<\min(\delta,\theta_0)/4$ is sufficiently
small. Thus $|1-\theta|\le1-4\sigma_0$ and
$\|P\|=1-\sigma$. The argument of §1 is unchanged with
$\|d\|\le2\|y\|$. In §2 compare **absolute** multipliers
$1-\sigma$ and $|1-\theta|$, with a fixed positive gap.
In the ratio map replace the two multipliers by their
absolute values. The lower bound remains valid even at
$1-\theta=0$. It is increasing for small steps, with the
same trapping conclusions for sufficiently small errors.
The component estimate also uses just the absolute gap,
with $|v_1v_2|=Q_{12}/(\theta-\sigma)$ as before.

If the fast eigenline is selected, let $\zeta>0$ be a
small constant as in §4 of the curvature proof. When
$|1-\theta|<\zeta$, $A'\le2\zeta A$ on a tail by the
unrefined eigenline bound. Use the full finite mask count
there. Otherwise the refined coordinate comparison gives
$a'_j/a_j=1-\theta+O_\delta(\eta^2/\sigma)$ for both signed
readouts using (2). The geometric decay and word estimates
of §§4–5 there apply on the compact multiplier range
$[\zeta,1-4\sigma_0]$. The error $O_\delta(\eta^2/\sigma)$
tends to zero uniformly, sufficient for the strict gaps and
finite weak-word lists there. For volume take both readouts
fixed initially and use gap $\sigma\ge K\eta$ as in §6 above.
The word-rate slack for these fast modes is bounded away
from zero even with this smaller cone gap.

For the slow eigenline $\lambda=\sigma$, the readouts have
fixed opposite signs and (3) holds. In §3 the second multiplier
can now be negative, so replace the monotone comparison after
(5) by the following projection argument. The corrected matrix
$P_*=I-G-\eta^2 B^2/d_*$ has eigenvalues $1-d_*$ and $\mu$
with $|\mu|\le 1-3\sigma_0$ for small enough step. Its unit
positive eigenvector $v_*$ has both coordinates comparable to
those of the original oriented slow eigenvector. Indeed their
coordinate products are the same off-diagonal magnitude divided
by the respective eigenvalue gaps, both gaps bounded above
and away from zero. The larger coordinate is on the same
axis for sufficiently small perturbations if the original
smaller coordinate is below $1/4$, by the diagonal entries.
Otherwise both stay away from zero. Thus by (3)
$A_j\asymp (v_*)_j A$.

For every $e_0$ strictly above $C(\eta^2+\eta^2 E_*/\sigma^2)$
the equation in §3 gives $|U'_j-(P_* U)_j|\le e_0 A_j$
on a tail. Its projection on $v_*^\perp$ costs at most
$C c e_0 A$. By (3), $A'/A\ge1-2\sigma_0$ for large $K$.
Dividing the projected recurrence by $A'$ and taking upper
limits gives
$\limsup |(v_*^\perp)^\top U|/A\le C c e_0$ by the absolute
gap. Projecting back onto each coordinate yields $E_*\le C e_0$
since $(v_*)_j\ge k c$. As before decrease $e_0$ to the bound
and absorb. This proves (6) also here. The constants may depend
on the chosen cutoffs. The gap and the lower bound for $A'/A$
can equally be separated using $\min(\delta,\theta_0)/2$
throughout, independently of the subsequent small choice of
$\sigma_0$.

Section 4 applies directly. In §5 the spectrum of $P_1$
is still within $[-1+k,1+C\eta]$ for a fixed $k>0$,
and the fast eigenvalue has absolute value at most
$1-3\sigma_0$ by the block-diagonal comparison.
The other two eigenvalues exceed one as before. The selected
one is $1-d_*$ by (5). In the column estimate use
$\|I-P_1\|\le2$ at $N=1$, paying a fixed extra factor once.
For every $N\ge2$ the power $P_1^N$ is positive semidefinite
and the rest of the argument for (8) is unchanged.
The selected power has gap at least $kp$ as before since the
fast absolute multiplier is bounded away from one by at
least three times $\sigma_0$ and $d_*\le(1+O(K^{-2}))\sigma$.
In (10) at $N=1$ use the absolute gap for a negative fast
eigenvalue, which is at least a fixed positive multiple of
its ordinary gap from the selected eigenvalue. The other
bounds in §§5–6 now hold with the same order of errors.
One can choose the small-curvature cutoffs first, then
the fixed positive lower bound on $\theta$ for this part,
then $\sigma_0$ small, $K$ larger and the final step bound.
This proves (13)'s assertion.

## 8. Review and replay

Independent AI review checked the inverse-curvature drift,
the individual-coordinate ratio argument, the product estimates
even for $N\theta>1$ and the extension past a zero fast
multiplier. Run `python -B verify_o8_separated_scales.py`
with mpmath. The high-precision replay covers 36 spectral
examples and 356 product levels, including 200 with
$N\theta>1$. These are finite matrix tests, not the
nonlinear asymptotic or volume proof.
