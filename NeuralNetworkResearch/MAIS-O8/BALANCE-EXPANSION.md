# O8 — expansion and the probability of a long balance interval

Use the fixed-step simultaneous update with $L\ge4$ and
positive diversity. We give two different conclusions.
At the remaining high states near a readout axis, a
tangent cone expands under a quantitative separation
condition. For the specific family of
[long balance intervals](LONG-BALANCE-INTERVALS.md)
the expansion holds between actual trajectories, giving
the logarithmic rate of the allowed initial weak
readout probability when the other parameters are fixed.

## 1. Curvature from the exclusive mistake

Use the [exclusive height test](EXCLUSIVE-HEIGHT-TEST.md).
Take any sequence of states satisfying its pointwise
conditions with fixed $\delta,D_g>0$, $A\to\infty$
and $V\to0$. Write $j$ for the dominant and $l$
for the weak readout row, $b=|a_l|$, and $z^-$ for
the maximum weak height at a negative margin.
We assume no zero preactivations, as the derivative
here is within a fixed mask. Let
\[
       H_i=\omega_i\frac{\exp(m_i)}{(1+\exp(m_i))^2},
        \qquad \Lambda=\sum_i H_i z_{li}^2 .
\]
The squared-norm convention is Euclidean on all
parameters. The following claims are for any fixed
$\eta>0$ and sufficiently late members of the sequence:
\[
 \Lambda\ge \omega_*^2(z^-)^2/32,\qquad
 |d a_l|\ge\|d\theta_{\rm rest}\|
  \ \Longrightarrow\
 \begin{cases}
   d a_l'=-(1+o(1))\eta\Lambda\,d a_l,\\
   \|d\theta_{\rm rest}'\|=o(\eta\Lambda)|d a_l|.
 \end{cases}                                                  \tag{1}
\]
The differentials are those of **one** update. The
error estimates are uniform on this cone. The claim
is unchanged if the data constants and the gradient
test are given directly without invoking the sufficient
step for the earlier convergence theorem.

Indeed $b/A\le\sqrt V$ since $R_1+R_2\ge R$. At these
states all inputs active in $j$ have strictly positive
margin. All negative margins are weak-exclusive, with
$\mathcal E\le b z^-$. Thus
$|g_l|\le\sqrt{D_g b z^-}=o(z^-)$ by $z^->\delta A$.
The input realizing $z^-$ contributes against the weak
sign at least $\omega_* z^-/2$ in magnitude. Consequently
\[
              \sum_{i:\,y_i a_l>0}\beta_i z_{li}
                                          \ge\omega_* z^-/4.
\]
Every term with positive height here has positive margin,
by the strong-row test on shared inputs and directly
on exclusive ones. Hence $H_i\ge\beta_i/2$ there.
Cauchy–Schwarz with $\sum_i\beta_i\le1$ proves the first
claim in (1).

Write $G=\sum_i H_i\nabla m_i\nabla m_i^\top$.
The $(l,l)$ readout entry is $\Lambda$. The block on
the remaining coordinates has trace at most
\[
       C\left((b/A)^2\Lambda+A^{-2}+A^2 R_j+b^2 R_l\right)
                                                        =o(\Lambda).
\]
For the other readout use $|a_j|z_{ji}\le|m_i|+b z_{li}$
and $\sum H_i m_i^2\le C$ by the exponential tail.
For hidden coordinates use $H_i\le\beta_i$ and the
input norm bound, then $R_j\le 2 V R$. The cross
block has norm $o(\Lambda)$ by positivity. The derivative
of the update is
\[
             I-\eta G+\eta\sum_i\beta_i\nabla^2 m_i .
\]
The last sum before its multiplier has bounded norm
since the margins are bilinear on the given mask.
It has zero pure readout block. Since
$\Lambda\ge c\delta^2 A^2$ diverges, these estimates
prove (1). Consecutive steps on which the same weak
coordinate and the required uniform estimates persist
therefore expand that tangent cone. The estimates do
not permit multiplying volume factors through arbitrary
changes of mask or switches of the weak coordinate.

## 2. A probability calculation for the tilted family

Fix the initial hidden vectors (3) of the
[tilted construction](LONG-BALANCE-INTERVALS.md#1-a-tilted-pair-of-gates),
and fix $a_{1,0}=M$. Recall
\[
 h=e^{-r},\quad \nu=h^2,\quad M=r^{1/5},\quad C=10L,\qquad
 a_1=M(1+d/r),\quad a_2=-\nu a_1+\nu M v/r.
\]
Vary just the scalar $a_{2,0}$. Write $B_n$ for the
set of its initial values with $|Cv_k|\le 1/4$ for
every $0\le k\le n$. Put
\[
          J=\frac{r^2}{M^2h^3},\qquad D_r=\frac{M\nu}{2Cr}.
\]
For every sufficiently large $r$ and $1\le n\le n_r+2$,
\[
    D_r(C_1\eta J)^{-n}
         \le \operatorname{Leb}(B_n)
         \le \operatorname{diam}(B_n)
         \le D_r(C_2\eta J)^{-n},                             \tag{2}
\]
with fixed $C_1>C_2>0$ independent of $r,n$. Thus if
$a_{2,0}$ is sampled from any centered Gaussian of fixed
positive scale, independently of the fixed parameters,
\[
           \log \Pr(B_n)=-3rn-2r+O(n\log r+\log r).           \tag{3}
\]
In particular for $n=n_r+2$ the ratio to $-3rn$ tends
to one. This is the conditional law with those other
initial values fixed, or equivalently the corresponding
one-dimensional factor of the product initialization.
It does not assign a positive Gaussian mass to the
prescribed values of the other coordinates.

## 3. Comparing trajectories on the same strip

By the [strip induction](LONG-BALANCE-INTERVALS.md#2-estimates-through-a-finite-choice-of-weak-readouts)
all surviving states have strict original masks,
$|d|\le1$, and the two hidden displacements in its
bound (4). At any particular time the line segment
between two surviving states obeys all these same
bounds. The mask inequalities are affine, the $d,v$
constraints are affine inequalities in the readouts,
and the hidden bounds are balls. It is not necessary
that every point on this segment be a surviving iterate.

On the whole segment the two nearest shared margins
are $r+O(1)$ and their second heights are comparable
to $r/(M\nu)$. The other shared margins are at least
$2r-O(1)$, and the weak-exclusive input has height
$O(rh/(M\nu))$. These follow from the inequalities
in the preceding paragraph by the same logit expansion
as in the strip proof. Thus
\[
             c J\le\Lambda\le C' J .
\]
The nearest pair supplies the lower bound since
$H_i$ there is comparable to $h$. The exclusive
contribution is at most $O(r^2 h^2/(M^2\nu^2))$.
The rest-block trace estimate from §1 is $o(J)$
uniformly since $R_1=O(h)$, the weak readout is
$O(M\nu)$ and all weights sum to one. No assumption
about small gradients at interpolated points is made.

Let $y$ denote the difference in the second readout
and $z$ the difference in all other coordinates at
a given time. When $\|z\|\le |y|$, integrate the
derivative on the segment. The leading second-coordinate
term has constant sign and magnitude at least
$c\eta J|y|$. The other terms together are
$o(\eta J)|y|$ in the output of that coordinate and
in all remaining coordinates. Consequently
\[
     c'\eta J|y|\le |y'|\le C''\eta J|y|,\qquad
                        \|z'\|=o(\eta J)|y|\le |y'| .
\]
The nonzero second-coordinate difference changes sign.
Initially $z=0$. Induction proves this estimate through
$n$ for any two survivors. At time $n$ their difference
in $a_2+\nu a_1$ lies between $(1-\nu)|y_n|$ and
$(1+\nu)|y_n|$ in magnitude and is at most $D_r$.
This proves the upper bound of (2) after adjustment of
its fixed constant. Conversely the
[interval selection](LONG-BALANCE-INTERVALS.md#3-choosing-just-the-initial-value)
gives a whole closed interval of survivors whose two
endpoints have difference exactly $D_r$ in that
quantity at time $n$. Using the upper expansion bound
on this pair proves the lower bound of (2).
The sets are measurable by the finite update rule.
The density of the initial scalar is bounded above and
below by positive constants on the initial strip for
large $r$. Take logarithms in (2), using
$\log J=3r+(8/5)\log r$, to get (3).

## 4. A full Gaussian probability for prescribed neighborhoods

Let all eight initial coordinates be independent centered
Gaussians of scale $\sigma>0$. Let $U_1,U_2$ denote the
two reference initial hidden vectors from (3) of
the tilted construction. Define the event $\mathcal A_n$
by the original strict masks and $|d_k|\le1$,
$|Cv_k|\le1/4$ at every state $0\le k\le n$, and the
distance bounds
\[
 \|u_{1,k}-U_1\|\le h^2+D\eta M h k,\qquad
 \|u_{2,k}-U_2\|\le h^2+D\eta M\nu k .
\]
Here $D$ is a sufficiently large fixed constant as in
the strip induction. Uniformly for $1\le n\le n_r+2$,
\[
 \log\Pr(\mathcal A_n)\sim-\frac{\|U_2\|^2}{2\sigma^2},
              \qquad \|U_2\|^2=\Theta(r^{8/5} e^{4r}).         \tag{4}
\]
In fact the second vector has coordinates given by
the affine coefficients of $(M U_{1i}-\phi_i)/(M\nu)$
in the notation of that construction. They are all
$O(r/(M\nu))$ and the coefficient of $c$ is
$((C-2)r-s)/(M\nu)$. The first vector has norm
$O(r/M)$.

For the upper bound the initial ball at $U_2$ alone
suffices by bounding the density there. Independently,
conditioning on the other seven coordinates gives the
upper bound $C_\sigma D_r(C_2\eta J)^{-n}$ from §3.
Indeed the proof on line segments still holds with
the given enlarged balls, which add at most $O(M h^2)$
to the shared margin errors and $O(M\nu h^2)$ on the
weak-exclusive input.

For a lower bound let the two initial hidden vectors
range in the balls of radii $h^2/2$ about their centers
and take $|d_0|\le1/4$. For each such fixed choice the
same interval argument applies to the weak readout.
To check uniformity, the initial height error is at
most a data constant times $h^2$, much smaller than
the delicate first-row gap $4rh/M$ at $x_0$.
All other initial strict heights also persist. The
extra logit errors just given are $o(1)$ on shared
inputs and $o(rh)$ at $x_0$. Thus all strict inward
and outward bounds of the strip induction still apply,
and its displacement bounds measured from the perturbed
initial point imply the displayed bounds. The
initial $a_2$ interval is centered at $-\nu a_{1,0}$
and has the same length $D_r$. The interval of
survivors has length at least $D_r(C_1\eta J)^{-n}$
by §3, uniformly. The Gaussian density in that
interval is bounded below by a fixed positive constant.

Integrate over the two balls and the $a_1$ interval,
using the minimum density on each. The negative log
probability is at most
\[
        \frac{(\|U_2\|+h^2)^2}{2\sigma^2}
                   +O_\sigma(r^{8/5}+r+nr+n\log r).
\]
The logarithms of the ball volumes cost $O(r)$,
the $a_1$ interval has length $M/(2r)$ and the
scalar selection costs $O(nr+r)$ by (2).
All additional terms are $o(\|U_2\|^2)$ even for the
longest horizon here. This proves (4).

These are probabilities of a prescribed finite-trajectory
event near these two particular hidden vectors. They
do not bound the union of all possible cancellation
intervals, control the density after arbitrary prior
training, or give the desired limiting probability at
the out-of-distribution probe.

## 5. Checks

Independent AI review checked the curvature and
cone estimates and the conditioning argument, and
contributed the extension to (4). Run
`python -B verify_o8_balance_expansion.py` with
`mpmath`. The [finite replay](verify_o8_balance_expansion.py)
checks the curvature trace, sign reversal of the
difference and cone preservation on 162 prescribed
one-step pairs at $r=18,30,45$. The tested step is
$10^{-3}$. It is a high-precision local calculation,
not a probability simulation or a proof by sampling.
