# O8 — two simultaneous denominator-three gates

Use the original simultaneous iteration, $L=5$,
$0<\varepsilon<110/239$, and any fixed finite width.
Exclude the finite-time readout zeros and gate ties, null
under an absolutely continuous initialization. Suppose that
exactly two units survive and converge to finite parameters.
Use the scaled Gram
\[
       Q=\frac{\eta}{4}\sum_i\omega_i z_{\cdot i,*}z_{\cdot i,*}^\top,
       \qquad \theta=\|Q\|,
\]
where $z_{ji,*}$ is the limiting rectified activation.

**Theorem.** At sufficiently small fixed positive steps, the
event with both readouts eventually negative and both rows
having the recurring single tie of fraction $2/3$ in the
[fixed-sign table](TWO-BOUNDED-OVERLAP.md#1-classification-before-volume-estimates)
is null if $\theta$ is sufficiently small. The cutoffs are
independent of the activation heights and of the positive
overlap. In fact this exclusion holds for
$\theta\le 2-\delta$ for any fixed $0<\delta<1/4$, taking
the step small depending also on $\delta$.

The proof first derives a **strict** per-row saving below
twice the decay exponent. The saving tends to zero relative
to the exponent, so a comparison costing an arbitrary fixed
multiple of $\eta$ in inverse volume would not suffice.
We use the hidden-slice bound with cost $O(\eta^2)$.

## 1. Geometry and ratios

The [length-five enumeration](verify_o8_positive_decision.py)
gives the ray $u_*=\lambda(118,-9,-25)$ with $\lambda>0$
for the single tie $(1,2,4)$. Thus both activation vectors
are positive multiples of the same nonzero vector. In
particular $Q_{12}>0$ and $q_-=0$. The oriented gradients
in units $\varepsilon/50$ have off vector $(0,25,-9)$
and jump vector $X=(1,2,4)$. Put $e=X/\|X\|$,
$\tau=\varepsilon\|X\|/50$, and let $w$ be the component
of the off gradient perpendicular to $e$, with $b=\|w\|$.
Then $\alpha=2/3$ and
\[
          b^2/\tau^2=(706-21(2/3)^2)/21=2090/63>4 .
\]
Write $A_j=-a_j>0$, $D_j=-w\cdot(u_j-u_{j,*})/b$,
$Z_j=e\cdot(u_j-u_{j,*})$, $x_j=Z_j/(\eta\tau A_j)$
and $c_j=2/3-\mathbf1_{\{x_j>0\}}$. The tail equations are
\[
 \begin{split}
 D'_j&=D_j-\eta(b+o_i(1))A_j,\\
 A'_j&=A_j-(Q A)_j-\eta bD_j+\eta\tau c_jZ_j+o_i(A_j),\\
       (A'_j/A_j)x'_j&=x_j+c_j+o_i(1).                         \tag{1}
 \end{split}
\]
Here $A$ in the matrix product is the positive column.
Time errors are at the actual step and endpoint, with no
uniform lower bound on the smaller row. We detail the two
inputs to these equations and their precision.

**Bounded scale.** Fix a large constant $K$. When
$\theta\le K\eta$, all limiting activations are bounded by
$2\sqrt{K/\omega_*}$, where $\omega_*=\min_i\omega_i$.
Use this cap with one unit of slack. The estimates in
[the bounded-row proof, §§3–5](UNIFORM-TWO-BOUNDED-ROWS.md#5-nonsymmetric-rational-switching)
give (1), bounded $x_j$ and a common $d\asymp\eta$ such that
\[
 A'_j/A_j=1-d+\eta^2\tau^2(\nu+c_j x_j)+O(\eta^3),\qquad
          \nu=1/9 .                                         \tag{2}
\]
For overlap bounded away from zero these are exactly the
estimates of [the diagonal change](COUPLED-RATIONAL-RETURNS.md#2-a-common-decay-exponent-with-third-order-errors).
To justify the latter use of endpoint compactness, on the
specified ray each norm is bounded by a data multiple of
its maximum activation. The section deriving (2) uses only
the local gate fractions and the gap in the reduced
matrix, before the word counts. In particular there is no
restriction to at most one odd row in the ratio derivation.

We have $d\ge\eta b-O(\eta^2)$. Indeed by summing the
$D_j$ equation forward into its zero limit, (2) gives
$D_j/A_j\ge\eta(b-\eta)/(d+C\eta^2)$ on a late tail.
Since $(Q A)_j\ge0$ and $c_jZ_j\le0$, the first two
equations of (1) give
$d+C'\eta^2\ge\eta^2 b(b-\eta)/(d+C\eta^2)$.
This proves the bound. Put $p=d-\eta^2\tau^2\nu$. Then
$\eta\tau/p<0.51$ for sufficiently small step. The scalar
recursion is
\[
             x'_j=\frac{x_j+c_j}{1-p+\eta^2\tau^2 c_jx_j}
                           +O(p^3).                          \tag{3}
\]

**Larger scale.** Suppose $K\eta<\theta\le\theta_0$,
where $\theta_0$ is a sufficiently small fixed cutoff and
$K$ sufficiently large. By
[the rank-one drift and cones](NEARLY-SINGULAR-PAIR.md#2-fast-and-slow-cones)
the slow cone is impossible because its readouts have
opposite signs. Apply the fast-cone estimates there, in
particular (1) and
[the selected ratio estimate](SEPARATED-PAIR-SCALES.md#3-the-common-ratio-to-error-of-order-step-squared)
with selected eigenvalue $\theta$ and the other eigenvalue
zero. There is a common $d\in[\theta,\theta+C\eta^2/\theta]$
with $A'_j/A_j=1-d+O(\eta^2)$ and bounded $x_j$. Set $p=d$.
Then
\[
                   x'_j=(x_j+c_j)/(1-p)+O(\eta^2).             \tag{4}
\]
The constants here are uniform as $K$ increases: the cone
proof uses the fixed small-eigenvalue cutoff $q_-=0$ and
the fast estimate only requires $\eta/\theta$ sufficiently
small. In particular the scalar error is at most
$C p^2/K^2$ after a late reset. Choose this $K$ first
and use the bounded-scale result with that fixed cap.

In both cases the magnitudes have ratios $1-p+O(p^2)$
with $p\ge k\eta$ and the representatives are eventually
in $[-1/3-O(p),2/3+O(p)]$, by the crossing estimates of
the respective proofs. All uniform constants can be taken
separately in the two ranges.

## 2. A strict word estimate at actual step lengths

For either row follow the
[denominator-three section](ODD-SWITCH-RETURN.md#3-which-words-can-occur)
at starts near zero, with positive word $(+,-,+)$.
For completeness, the three-step positive map has the bounds
\[
     z+3p z-\tfrac12p^2-Cp^2 z
       \ \le\ T_+(z)\ \le\
           z+3p z-\tfrac15 p^2+Cp^2 z                         \tag{5}
\]
on complete positive blocks in the representative range.
In (3) the coefficient subtracted at zero, in units $p^2$,
is $(1-2(\eta\tau/p)^2/9)/3$ by the three-step expansion.
It is between $0.31$ and $1/3$. The remaining error is
$O(p^2 z+p^3)$. For (4) the unperturbed coefficient is $1/3$
and the additional error over three prescribed steps is at
most $C'p^2/K^2$, which fits the slack. The negative word
$(-,+,+)$ has first-order update $z+p(1+3z)+O(p^2)$.
Errors may depend on both rows and on time.

In particular the same block rules hold, as can be seen
directly. The rotation grid gives a start within
$1/6+O(p)$ of zero. From the negative side advance by full
negative words until a positive start. From the positive
side the only possible failures of the prescribed positive
word are at index one near $1/3$ or at the next start near
zero. The prefix through index one is
$(z-1/3)(1+p)+O(p^2)$. Thus a forward departure occurs
at $z=1/3+O(p)$ and restarts at a value in $(0,p+O(p^2)]$,
by comparing the first positive prefix with the preceding
negative one using (5). The first block after entry cannot
depart there. A backward departure ends in $[-Cp^2,0)$
by (5) and one negative block restores $p+O(p^2)$.
The next departure must be forward: the lower bound in
(5) is strictly increasing from that reset by at least
a constant times $p^2$ per complete block. Finite initial
prefixes and tails without further departures can be
localized separately. A segment of $n$ complete positive
blocks therefore has physical length $3n+1$ if forward and
$3n+3$ if backward. Its type and count prescribe its word.

After the first reset, any forward count is at least
\[
            n_0=\left\lfloor
                \frac{\log(1/(3p))-C p}{3p+C p^2}
                   \right\rfloor .
\]
This uses the upper bound $T_+(z)\le(1+3p+C p^2)z$,
which is why the sign of the second coefficient matters.
Write $L_p=\log(1/p)$ and choose a rational $\lambda$ with
\[
       2p-\frac{p}{2L_p}<\lambda<2p-\frac{p}{4L_p}.
\]
Set $w_*=e^{-\lambda}$. The summed weights $w_*^{\rm length}$
of forward and backward segments are bounded respectively by
\[
    S_F\le\frac{w_*^{3n_0}}{1-w_*^3}
         \le(1+o(1))\,e^{1/2}\frac{3p}{2},
    \qquad S_B\le\frac1{1-w_*^3}=(1+o(1))/(6p) .
\]
Indeed $3\lambda n_0\ge2\log(1/(3p))-1/2-o(1)$.
The errors vanish uniformly as $p\downarrow0$ in the
specified ranges. A group up to its first forward departure
weighs at most $(1+S_B)S_F\le e^{1/2}/4+o(1)<1$.
The sum over all sequences of complete groups is finite.
An unfinished group has only polynomially many prefixes
of length at most $n$ since at most two runs of the fixed
positive word and one negative word are involved.
Thus a countable choice of first reset, initial word,
$n_0$ and $\lambda$ gives at most
\[
                           C(n+1)^C e^{\lambda n}              \tag{6}
\]
words of physical length $n$. A periodic tail is listed
by prefix and period instead. In particular both counts
can use the same $\lambda$ without synchronizing their
return times.

## 3. Pullback and application

On the slice with both readouts fixed initially, each
changing row has two independent terminal equations,
one from balance against $w$ and one from its tie.
Both rows use (1) and a rational upper ratio
$r_*=1-p+O(p^2)$ strictly above the late magnitude ratios.
Summing the future increments gives tube widths at most
$C r_*^n$. The [scaled hidden comparison](NEARLY-SINGULAR-PAIR.md#5-the-slice-estimate-with-a-step-scaled-cap)
applies for every sufficiently small $\theta_0$ independently
of the unscaled activation heights, since $b>2\tau$.
It costs $O(\eta^2)$ per step in logarithmic inverse volume.
After multiplying the two bounds (6) the total upper rate
in these units is at most
\[
 2\lambda+4\log r_*+O(\eta^2)
          \ \le\ -\frac{p}{2\log(1/p)}+O(p^2)<0 .             \tag{7}
\]
In particular an $O(\eta)$ inverse cost has not been used.
Choose the cutoffs to give strict slack first for the
larger-scale proof, then the step sufficiently small at
the fixed bounded-scale cutoff. Use countably many balls
in the derivative neighborhoods, initial times and words,
tube constants, ratios and group data as in
[the coupled volume proof](COUPLED-RATIONAL-RETURNS.md#4-hidden-volume-conclusion).
For each such localization (7) bounds its whole list by
using any trajectory supplying the specified data.
The polynomial factors in (6) do not affect (7). Fubini
and finite-time absolute continuity give nullity. Finally
for $\theta$ between the fixed small cutoff and $2-\delta$,
use [the finite fast theorem](FINITE-FAST-CURVATURE.md)
with $q_-=0$. This proves the theorem.

The single-row counting argument in §2 also applies when
the other gate has fraction $1/2$, provided (3) or (4)
holds for the odd row. By itself it gives no count for
the symmetric gate. No conclusion about trajectories
without a finite endpoint follows from this theorem.

## 4. Checks

An independent AI review checked the two scale ranges,
the sign of the second coefficient and the summed group
weights. Run `python -B verify_o8_double_odd.py` for the
symbolic three-step terms, 672 exact block perturbations and
18 high-precision comparisons of the word and volume bounds.
These finite checks do not establish asymptotic nullity.
