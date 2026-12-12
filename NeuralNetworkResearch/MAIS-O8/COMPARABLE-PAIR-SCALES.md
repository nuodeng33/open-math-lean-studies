# O8 — comparable positive curvature eigenvalues across all small scales

Use the notation of [the convergent-pair spectral proof](CONVERGENT-PAIR-CURVATURE.md).
There are exactly two surviving units after the last death.
Assume convergence to a finite endpoint and define
\[
 Q=\frac{\eta}{4}\sum_i\omega_i z_{\cdot i,*}z_{\cdot i,*}^\top,
       \qquad 0\le q_-\le q_+,\qquad \theta=q_+ .
\]
The entries of $z_{\cdot i,*}$ are the two limiting rectified
activations of example $i$. Use the same three ranges
$L=4,5,6$ and respectively $0<\varepsilon<28/55,110/239,16/37$,
with the upper endpoint chosen for that length.

**Theorem.** Fix $0<\kappa<1$ and $0<\delta<1/4$. For sufficiently
small fixed positive steps the following is true under any
absolutely continuous initialization. On the convergent pair event
with
\[
 Q_{12}>0,\qquad q_-\ge\kappa q_+,\qquad
 |q_--2|,\ |q_+-2|\ge\delta,\qquad |q_-+q_+-2|\ge\delta ,
                                                               \tag{1}
\]
the strict verdict almost surely stabilizes. At lengths four and
six the event is null. At length five, off a null set, both live
readouts are eventually negative, and the eventual verdict is
positivity of the total frozen probe offset. There is no prescribed
initial, terminal or trajectory radius, absolute lower bound on
positive overlap, or absolute lower bound on a positive eigenvalue.

This fills the small-curvature part of the previous spectral
exclusion under a relative eigenvalue assumption. We must treat
$\eta\ll\theta\ll1$ uniformly, including coefficients tending
to zero as the step decreases. All constants below can depend
on the training data and $\kappa$. We use $C,k>0$ in estimates
with values that may change, independently of the overlap and
chosen step. Tail starts may depend on the actual path and step.

## 1. Reduction and fast drift with scaled constants

Choose a small upper cutoff $\theta_0$ and a large fixed $K$.
For $\theta\ge\theta_0$ use the spectral exclusion with separation
$\min(\delta,\kappa\theta_0/2)$. For $\theta\le K\eta$ each
limiting activation is at most $2\sqrt{K/\omega_*}$, where
$\omega_*=\min_i\omega_i>0$. Use the
[uniform activation-cap result](UNIFORM-TWO-BOUNDED-ROWS.md)
at that cap plus one. The remaining interval is
\[
                K\eta<\theta<\theta_0,\qquad \nu=\eta/\theta .
\]
We take $\nu$ and $\theta_0$ sufficiently small depending only
on the indicated data. Thus the two fixed cutoffs can be chosen
before the final step bound.

Retain $a,A=\|a\|,h=\eta H,d=a'-a,e$ and $P=I-Q$ from
[§§1–2 of the spectral proof](CONVERGENT-PAIR-CURVATURE.md#2-a-drift-estimate-forces-fast-decay).
In particular $d=-Q a+h+e$, with $\|e\|=o_i(A)$, where
$i$ denotes time at fixed step. On late tails take
$\|e\|\le\eta^2 A$. The finite drift estimate there is independent
of the limiting matrix and gives, on blocks of a fixed length $T$,
\[
 \sum a_i^\top\Delta h_i\ge\eta^2\sum(k A_i^2-C\|d_i\|^2).
\]
For $E=h^\top Q^{-1}h$ use $Q^{-1}h=a+Q^{-1}(d-e)$,
$\|Q^{-1}\|\le1/(\kappa\theta)$ and
$\|\Delta h\|\le C\eta^2 A$. Young's inequality gives
\[
       \Delta_{\rm block}E\ge
               \eta^2\sum(k A_i^2-C\theta^{-2}\|d_i\|^2).
\]
Indeed the $e$ error divided by $\eta^2$ is at most
$C\eta^2 A^2/\theta$. Also
$d'=P d+O(\eta^2(A+\|d\|))$. Since $\|P\|\le1-\kappa\theta$,
on $[n,m)$ the geometric initial term and convolution bound give
\[
 \sum\|d_i\|^2\le C\theta^{-1}\|d_n\|^2
                 +C\eta^4\theta^{-2}\sum(A_i^2+\|d_i\|^2).
\]
Absorb the last sum of squares of $d_i$ and insert the result
into the energy inequality summed through complete blocks.
The cost against the sum of $A_i^2$ inside that inequality
is $C\eta^4/\theta^4=C\nu^4$. Absorb it, then let the endpoint
tend to infinity. This gives
\[
       E_n+k\eta^2\sum_{i\ge n}A_i^2
                       \le C\eta^2\theta^{-3}\|d_n\|^2 .
\]
In particular $\|h_n\|\le C\nu\|d_n\|$. The equation for $d$
gives $\|d_i\|\asymp\theta A_i$. Its recurrence now contracts
its norm by a factor at most $1-\kappa\theta/2$ since
$\eta^2/\theta=\nu^2\theta$. We have
\[
                A_{n+l}\le C (1-\kappa\theta/2)^l A_n .
                                                               \tag{2}
\]

## 2. Signs and the two individual scales

Put $p_j=Q_{jj}/\theta$, $c=Q_{12}/\theta\in(0,1]$, and
$A_j=|a_j|$. Thus $p_j\in[\kappa,1]$. At the fixed positive
overlap take the tail still later so $\|e\|\le\theta\nu^2 c A$.
By balance and summation of the future hidden steps,
\[
             |h_{j,i}|\le C\eta^2\sum_{k\ge i} A_{j,k}.
\]
Use $r=1-\kappa\theta/4$ and $V_j=\sup_{l\ge0}r^{-l} A_{j,n+l}$,
finite by (2). The scalar recurrence with diagonal multiplier
$1-p_j\theta$ gives
\[
               V_j\le A_{j,n}+C c A_n+C\nu^2 V_j .
\]
Indeed the off-diagonal and $e$ terms at $n+l$ together are
at most $C\theta c A_n r^l$, and the term $h_j$ at most
$C\eta^2 V_j r^l/\theta$. Sum forward with kernel
$(1-p_j\theta)^l$ and divide by the final power of $r$.
This costs at most $1/(r-1+p_j\theta)\le C/\theta$.
Consequently, writing $\ell$ for the other row,
\[
  V_j\le C(A_{j,n}+c A_{\ell,n}),\qquad
  |a'_j-(Pa)_j|\le C\theta\nu^2 (A_j+c A_\ell).               \tag{3}
\]

Reflect the second readout coordinate. In these coordinates
the actual step is multiplication by a matrix with diagonal
$1-\theta p_j+O(\theta\nu^2)$ and off-diagonal
$\theta c(1+O(\nu^2))$, by splitting (3) between its two
arguments. The coefficients can depend on the step and state.
All entries and the determinant are positive. Agreeing signs
are preserved and opposite signs cannot interchange. Thus both
original readout signs stabilize outside the finite-time null
sets.

We need $c A_\ell\le C A_j$ with no loss of $1/\theta$.
For agreeing transformed signs, on $\lceil1/\theta\rceil$
successive steps the magnitude update is a product of these
positive matrices. For opposite transformed signs use the
backward update on magnitudes: invert the matrices with negative
off-diagonal terms in the forward magnitude update. The backward
matrices are positive with diagonal $1+O(\theta)$ and
off-diagonal between $k\theta c$ and $C\theta c$. In either
direction the product has diagonal bounded above and away
from zero and off-diagonal between $kc$ and $Cc$. For the
lower bound sum the terms making exactly one cross transition.
For the upper bound use the row-sum norm after conjugating
by scaling one coordinate by $1/c$, then the other in a
separate estimate. The one-step norms are at most $1+C\theta$.
Applying these products to positive magnitudes gives the
desired comparison at every late time. Thus (3) gives
\[
 c A_\ell\le C A_j,\qquad A'_j/A_j=1+O(\theta),\qquad
 A_{j,n+l}\le C e^{-k\theta l}A_{j,n}.                        \tag{4}
\]

### Fixed-sign geometry

Use the [two-row classification](UNIFORM-TWO-BOUNDED-ROWS.md#3-two-individual-scales).
The geometry requires balance, joint logits tending to zero and
fixed signs, all proved here. For a fixed row use its oriented
half-gradient $w_j$. On a changing row with one recurring gate
$X_j$ write the oriented half-gradients as
$w_j+\tau_j c_j e_j$ where
\[
 e_j=X_j/\|X_j\|,\qquad \tau_j=\omega_{X_j}\|X_j\|/2,\qquad
 c_j=\alpha_j-\mathbf1_{\{Z_j>0\}},\qquad
 Z_j=e_j\cdot(u_j-u_{j,*}),\qquad w_j\perp e_j.
\]
The orientation multiplies by the eventual readout sign.
The only possibilities for $\alpha_j$ are $1/10$ at length
four, $1/2,2/3$ at length five, $9/10,1/18$ at length six
and the extra case $1$ at length five. For the last, on a
step with $Z_j>0$ the increment has size $o_i(\eta A_j)$.
At an exit the next off step restores at least $k\eta A_j$
by (4), and the remaining adverse motion is
$o_i(\eta A_{j,i})$ by (4) at the fixed positive $\theta$.
Hence this fraction cannot recur. All recurring rows have
negative sign and strictly positive limiting probe gate.

Put $b_j=\|w_j\|>0$, $D_j=-w_j\cdot(u_j-u_{j,*})/b_j$,
$\chi=\operatorname{sgn}(a_1a_2)$ and
\[
             G=\begin{pmatrix}p_1&\chi c\\ \chi c&p_2\end{pmatrix}.
\]
The eigenvalues of $G$ are in $[\kappa,1]$. With $A^{\rm vec}$
the vector of magnitudes and $D=(D_1,D_2)$ the updates are
\[
 \begin{split}
 D'_j&=D_j-\eta A_j (b_j+o_i(1)),\\
 Z'_j&=Z_j+\eta A_j (\tau_j c_j+o_i(1)),\\
 A'_j&=A_j-\theta(G A^{\rm vec})_j-\eta b_j D_j
                  +\eta\tau_j c_j Z_j+o_i(A_j).
 \end{split}                                                  \tag{5}
\]
Omit the normal terms on a fixed row. Indeed the first two
formulas use convergence of the residuals, and the last uses
(3) of the spectral proof and (4) here at fixed $c>0$.
All time errors may be made arbitrarily small at fixed step.
By (4) and summation, $0<D_j\le C\nu A_j$ and
$\|u_j-u_{j,*}\|\le C\nu A_j$. At a recurring gate the
normalized coordinate $x_j=Z_j/(\eta\tau_j A_j)$ eventually
belongs to $[\alpha_j-1-O(\theta),\alpha_j+O(\theta)]$.
At a crossing the translated position enters $[-2,2]$ by
(4)–(5), and absolute value decreases by a fixed amount on
noncrossing steps within this interval, by the two strict
translation signs.

## 3. A reduced matrix estimate

Here a hidden direction can have a multiplier arbitrarily
close to one even after rescaling time by $\theta$. We give
a version of [the uniform mode estimate](UNIFORM-TWO-BOUNDED-ROWS.md#4-a-componentwise-mode-estimate-without-a-gap-between-decay-rates)
using the known forward decay (4).

Write $O_c(b)$ for a two by two matrix with diagonals $O(b)$
and off-diagonals $O(cb)$. The norm
$\max_j (|M_{jj}|+|M_{j\ell}|/c)$ is submultiplicative since
$c\le1$. In particular $O_c(b)$ matrices send vectors of
component sizes $O(A_j)$ to vectors of sizes $O(b A_j)$
by (4).

Use $Y=(A^{\rm vec},D)$ at block times, or with its first
two coordinates multiplied by factors $1+O(\theta^2)$.
Assume (4) at these times, with block time spacing $\vartheta$
in the exponential, and
\[
 Y_+=P_b Y+e_b,\qquad
 P_b=I+\vartheta\begin{pmatrix}S&H\\H^\top&U\end{pmatrix},
 \qquad |(e_b)_{A_j}|+|(e_b)_{D_j}|\le C\vartheta\epsilon A_j .
\]
Assume constant matrices, $S=-G+O_c(\vartheta)$ and
$H,U=O_c(\nu+\vartheta)$, with $\nu,\vartheta,\epsilon$ small.
Then for a common $l$ with $1-l\asymp\vartheta$,
\[
     (P_bY-lY)_{A_j,D_j},\quad (Y_+-lY)_{A_j,D_j}
                              = O(\vartheta\epsilon A_j)      \tag{6}
\]
on a tail. The notation denotes bounds on each of the two entries.

Indeed the invariant graph $D=T A^{\rm vec}$ for the linear
matrix has $T=O_c(\nu+\vartheta)$. The inverse of $S$ is
$O_c(1)$ by its two by two formula and the eigenvalue bound
on $G$. The equation
\[
              T=(H^\top+U T-T H T)S^{-1}
\]
is a contraction on a ball of sufficiently large constant
times $\nu+\vartheta$ in the weighted norm.
For $W=D-T A^{\rm vec}$ use
\[
 W_+=(I+\vartheta(U-TH))W+O(\vartheta\epsilon A_j)
\]
componentwise. The inverse powers of the displayed matrix have
weighted norm at most $\exp(C(\nu+\vartheta)\vartheta n)$ at
power $n$, by the geometric series. Take $\nu$ and the upper
cutoff on $\vartheta$ small relative to the exponent $k$ of (4).
The terminal term of the backward sum then tends to zero,
and that sum gives $|W_j|\le C\epsilon A_j$. Here the weighted
off-diagonal bounds together with (4) compare every summand
to the scale of its own row.

The reduced generator is $S+HT=-G+O_c(\vartheta+(\nu+\vartheta)^2)$.
For $z=A_2/A_1$ the two magnitude ratios are consequently
$1-\vartheta h_j+O(\vartheta\epsilon)$ with
\[
    h_1=d_1+\chi k_1 z,\qquad h_2=d_2+\chi k_2/z,
    \qquad k_j\asymp c>0 .
\]
The $d_j,k_j$ are taken from the exact negative reduced generator.
These expressions use the modified first coordinates if present.
Both $h_j$ are bounded. The argument of §4 of the uniform mode
estimate now gives $|h_1-h_2|\le C\epsilon$ eventually. In detail
$z$ stays in $[kc,C/c]$ and $h_1-h_2$ is strictly monotone.
Outside the indicated band the ratio has geometric drift of
factor separated from one by at least $k\vartheta\epsilon$.
The two comparison maps
\[
 z\mapsto\frac{(1-\vartheta d_2\pm C\vartheta\epsilon)z
                       -\chi\vartheta k_2}
                   {1-\vartheta d_1\mp C\vartheta\epsilon
                       -\chi\vartheta k_1 z}
\]
are increasing there and throughout the allowed interval by
positive determinants and denominators. For increasing difference
the exterior regions persist, contradicting boundedness. For
decreasing difference the band traps and the drift forces entry.
Both $h_j$ are then within $C\epsilon$ of their common value at
the positive root, since they move oppositely. This common
value is an eigenvalue of $-(S+HT)$ and lies in $[\kappa/2,2]$
by the bound on $G$ and the small norm perturbation, applied
to a unit eigenvector. This yields (6) on the first coordinates.
On the others use $D=T A^{\rm vec}+W$ and
$W_+-l W=\vartheta O_c(1) W+O(\vartheta\epsilon A_j)$,
completing the proof.

## 4. Return scales and volume

We detail the changes of scale needed in
[the uniform two-row proof, §§5–6](UNIFORM-TWO-BOUNDED-ROWS.md#5-nonsymmetric-rational-switching).
The case of two changing rows at length five needs no exclusion
because their signs already give the stated strict verdict.

### Nonsymmetric fractions

For each recurring row use $F_j(x)=(x^2-(2\alpha_j-1)x)/2$,
$\sigma_j=\alpha_j(1-\alpha_j)/2$ and replace $A_j$ by
$(1-\eta^2\tau_j^2 F_j(x_j))A_j$. The one-step transformed
equations of (5) have the form of §3 with
\[
 \begin{split}
 \vartheta&=\theta,\qquad \epsilon=\theta^2,\qquad U=0,\\
 H&=-\nu\operatorname{diag}(b_j),\qquad
 S=-G-(\eta^2/\theta)\operatorname{diag}(\tau_j^2\sigma_j).
 \end{split}
\]
Use zero correction on fixed rows. Indeed
$c_j x_j=F_j(x_j')-F_j(x_j)-\sigma_j+O(\theta)$.
All products of the coordinate correction with a linear
increment cost $O(\eta^2\theta A_j)$ by (4), at most
$O(\theta^3 A_j)$. Choose the late time errors small enough,
including $O(\theta^3)$ after dividing the normal error by
$\eta\tau_j A_j$. Undoing the correction in (6) gives
\[
 \begin{split}
 A'_j/A_j &=1-\Delta+\eta^2\tau_j^2(c_j x_j+\sigma_j)+O(\theta^3),
                         \qquad \Delta=1-l\asymp\theta ,\\
 x_j'&=\frac{x_j+c_j}{1-d_j+\eta^2\tau_j^2 c_j x_j}
                  +O(d_j^3),\qquad d_j=\Delta-\eta^2\tau_j^2\sigma_j .
 \end{split}                                                  \tag{7}
\]
The first formula applies to fixed rows with zero correction.

The [physical word counts](COUPLED-RATIONAL-RETURNS.md#3-from-returns-to-physical-word-counts)
require only this bounded scalar recurrence and the representative
interval, with $d_j\to0$ and $\eta\tau_j/d_j$ bounded. In particular
the noncentral return comparison uses a bounded second coefficient,
and for the central odd fraction $2/3$ the coefficient in (2) of
[the odd proof](ODD-SWITCH-RETURN.md#2-the-two-words-at-zero)
has a fixed upper bound below one and a finite lower bound.
There is no division by $\eta\tau_j/d_j$ in the scalar arguments.
For sufficiently small $\theta_0$, the logarithmic rates per
original step on the countable word lists are at most
$(1+\xi)\Delta$ for each noncentral row, or $(2+\xi)\Delta$
for one central odd row with a fixed companion. Here one may
take $\xi=1/8$. The bounded ratio in the second coefficient is
essential for uniformity. The finite phase covers for noncentral
returns and the length cutoffs for central odd returns can be
taken as in that proof since $d_j/\Delta=1+O(\theta)$.

### One symmetric gate and a fixed companion

Take the first row to switch. Use the dyadic words and matrices
of [the moving-translation proof](UNIFORM-TWO-BOUNDED-ROWS.md#6-one-symmetric-gate-with-fixed-companion),
in the coordinate order $(A^{\rm vec},D;Z_1)$. To avoid
confusion with the row gradients denote its product columns
by $f_N,g_N$. At level one the diagonal blocks are
\[
 P_1=I+\theta
 \begin{pmatrix}-G&-\nu\operatorname{diag}(b_j)\\
         -\nu\operatorname{diag}(b_j)&0\end{pmatrix},
 \qquad d_1=1,\qquad f_1=g_1=-\eta\tau_1 q/2
\]
where $q$ selects $A_1$. The off-diagonal columns in the
full matrix carry the sign of $Z_1$ as in that proof.
Use dyadic $N$ with $\vartheta_N=N\theta\le t_0$ for a small
fixed $t_0$, choosing $\theta_0<t_0/2$. The recursion gives
$P_N$ symmetric, $f_N=\pm g_N$ and
\[
       g_{2N}^\top=g_N^\top(d_N I-P_N).
\]
Take $F_1=\eta\tau_1/2$ and $F_{2N}=K_1\vartheta_N F_N$.
For a fixed $K_1$ and sufficiently small $t_0$,
\[
 \|(g_N)_{A_1,D_1}\|\le F_N,\quad
 \|(g_N)_{A_2,D_2}\|\le c F_N,\quad
                  |d_N-1|\le C N\eta^2 .
\]
Indeed conjugate by scaling both coordinates of row 2 by $1/c$.
The one-step matrices are still $I+O(\theta)$. In the product,
terms beyond linear order are $O(\vartheta_N^2)$ in this norm.
Symmetry of $P_N$ supplies the other cross bound. Thus its
entries between different rows are $O(c\vartheta_N)$, and
the column recursion gives the bounds on $g_N$. For $d_N$ sum
the errors from $d_{2N}=d_N^2-g_N^\top f_N$ after dividing by
$2N$, using $K_1t_0<1/2$ and $|d_N|\le e^{C\vartheta_N}$.
The same first-order expansion gives exactly the generator
hypotheses of §3 with $\vartheta=\vartheta_N$.

Suppose the gate signs form dyadic words of level $N$ on a tail.
For $N=1$ use $|Z_1|\le C F_1 A_1$ by the crossing bound.
For $N\ge2$ the normal equation at block starts is
\[
 Z_{1,+}=d_N Z_1+\operatorname{sgn}(Z_1)g_N^\top Y+o_i(A_1).
\]
Solving backwards with (4) gives
$|Z_1|\le C F_N A_1/\vartheta_N$ since
$d_N^{-1}\le e^{C\theta\vartheta_N}$ and
$|g_N^\top Y|\le C F_N A_1$.
The terminal term vanishes by $|Z_1|\le C\nu A_1$.
Consequently (6) applies with errors
\[
      \epsilon_1=\theta,\qquad
      \epsilon_N=F_N^2/\vartheta_N^2 \quad(N\ge2).
\]
The second row uses $c A_1\le C A_2$. All time errors can
be taken smaller than the indicated scales at the actual fixed
step and endpoint. Only finitely many levels occur.

For clarity let $l_N$ be the common multiplier in (6) and
$T_N=-g_N^\top Y$. The first translation is $F_1 A_1$.
On aligned starts the estimates give
\[
 T_{2N}=(d_N-l_N)T_N+O(F_N\vartheta_N\epsilon_N A_1),
                  \qquad d_N-l_N\ge k\vartheta_N .
\]
Fix $H\ge\max(2,2K_1/k)$ and take $H(K_1t_0)^2<1/2$.
For $N=2^j\ge2$,
$F_N\le C\eta\theta(K_1t_0)^{j-1}$, so
$H^j\epsilon_N=O(\theta^2)$ uniformly. Induction on the levels
already paired gives $T_N>0$ and $F_N A_1/T_N\le H^j$.
The relative error is $O(H^j\epsilon_N)$, small also for
the first doubling. As in the cited proof,
\[
 T_N(i+N)/T_N(i)=l_N+O(H^j\vartheta_N\epsilon_N)
                        = l_1^N+O(\theta\vartheta_N)
\]
using (6) for the translation and the product of the base
readout ratios for the last equality. For $x=Z_1/T_N(i)$ put
$\beta_N=l_1^{-N}$. The normalized update is
\[
 x_+=\frac{d_N x-\operatorname{sgn}x+O(\theta^2)}
                  {\beta_N^{-1}+O(\theta\vartheta_N)},\qquad
 x_+=\beta_N(x-\operatorname{sgn}x)+O(\theta\vartheta_N)
                                             \quad(|x|\le3).
\]
The first formula is unrestricted in $x$, taking the late
error at most $\theta^2 T_N(i)$. As
$\beta_N-1\asymp\vartheta_N$, the
[opposite-pair induction](COUPLED-SYMMETRIC-RETURN.md#5-producing-opposite-pairs-of-blocks)
applies after taking $t_0$ small enough that $\beta_N-1\le0.02$.
It gives either a periodic tail or the largest dyadic level,
where $\vartheta_N>t_0/2$ and the multiplier ranges in a compact
subinterval of $(1,\infty)$. The same weak-word count gives
rate at most $(1+\xi)\Delta$ with $\Delta=1-l_1\asymp\theta$.
These choices are uniform even when $\eta/\theta$ tends to zero.

### Volume and conclusion

For the two uniformly stable readout coordinates use the
[retained hidden slice](CONVERGENT-PAIR-CURVATURE.md#4-volume-and-the-required-mask-count)
with both readouts fixed initially. The contraction gap of the
readout block is now $\kappa\theta$, while the off-diagonal
norms in the derivative are at most $B\eta$. Thus the cone
comparison there applies for small enough $\nu$, and the
logarithmic inverse volume cost is $O(\eta)$ per step. This
can be made arbitrarily small compared to $\theta$ by the
choice of $K$. The neighborhoods may depend on the endpoint.

If there are $b$ recurring gates, the two balance hyperplanes
and the $b$ independent extra gate equations give terminal
hidden volume $O(d^{(2+b)n})$ on each bounded localization,
where $d=1-\Delta+O(\theta^2)$ is a rational bound above
the late magnitude ratios. This uses (4)–(7) or the symmetric
base estimate and the summed future hidden displacements. The
rate of all possible words is at most $b(1+\xi)\Delta$ for
noncentral rows, $(2+\xi)\Delta$ for one central odd row with
a fixed companion, and $(1+\xi)\Delta$ for one symmetric row
with a fixed companion. In each case the volume rate including
the inverse cost is strictly negative for small enough $\theta_0$
and $\nu$. Use the countable localizations of the cited arguments,
including rational decay bounds, bounded derivative balls, mask
and sign choices, integer tube constants, tail times and finite
or countable word-list choices. When all masks stabilize the
[fixed-mask null theorem](ZERO-DIVERSITY-FINITE-DECISION.md)
suffices. The remaining length-five case has two changing rows
and hence the stated verdict by §2.

All bounds needed within the intermediate range were obtained
for sufficiently small upper bounds on $\theta,\nu$ independent
of one another. Choose the dyadic cutoff, those upper bounds,
and hence $K$ first. For the two outer ranges then impose the
activation-cap and spectral step restrictions at the resulting
fixed constants. This proves (1)'s conclusion. It leaves open
highly unequal eigenvalue scales, the spectral boundaries of
the first note and the issue of convergence itself.

## 5. Disjoint supports below curvature one

There is an additional exclusion with **exactly zero** limiting
overlap. In the same data ranges and for fixed $\kappa,\delta$
as above, the convergent pair event
\[
                  Q_{12}=0,\quad
     \kappa q_+\le q_-,\qquad q_+\le 1-\delta
\]
is null for all sufficiently small fixed steps. Here the result
is nullity even at length five. We explain the differences, since
simply setting $c=0$ in the ratio argument would invalidate it.

The range $\theta\le K\eta$ follows from
[the zero-overlap theorem](ZERO-OVERLAP-BOUNDED-PAIR.md).
Otherwise take $K$ sufficiently large. The scaled drift estimate
in §1 through (2) holds up to $\theta=1-\delta$: its proof
only needs $\|P\|\le1-\kappa\theta$, $\theta\le1$ and small
$\nu$. Thus $A_{n+l}\le C(1-\kappa\theta/2)^l A_n$ and
$\|u_j-u_{j,*}\|\le C\nu A$ on a tail. The constants in this
section may depend on $\delta$. Both strict sets are nonempty
and disjoint since $q_->0$ and $Q_{12}=0$.

### The offset at a smaller row

For row 1 let $B_n$ denote the exact nonnegative forcing of
[the zero-overlap proof, (4)](ZERO-OVERLAP-BOUNDED-PAIR.md#a-row-at-a-reversal),
\[
 B_n=\tfrac12\sum_i\omega_i z_{1i,*}
                     \tanh(A_{2,n}z_{2i,n}/2).
\]
For either order of the rows $B_n\le C_{\rm path}\nu A_n^2$.
At a late start $n$ put $r=1-\kappa\theta/4$,
\[
  V=\sup_{l\ge0} r^{-l} A_{1,n+l},\qquad
  U=\sup_{l\ge0} r^{-l} B_{n+l}.
\]
In the scalar readout equation keep this forcing separate.
At step $i=n+l$ it gives
\[
 a_{1,i+1}=(1-Q_{11})a_{1,i}-
          \operatorname{sgn}(a_{2,i})\eta B_i+E_i,\qquad
                      |E_i|\le C\theta\nu^2 r^l V .           \tag{8}
\]
Indeed the half-gradient term is at most
$C\eta\|u_{1,i}-u_{1,*}\|\le C\eta\nu r^l V$ by summation.
The scalar derivative coefficient tends to $Q_{11}$ after
multiplying by $\eta$. The additional error from using limiting
gates in $B$ is bounded by $\eta o_i(1)\|u_{1,i}-u_{1,*}\|$
because the other row's logits tend to zero. Take the scalar
coefficient error smaller than $\theta\nu^2$ at fixed parameters.
The same convolution as in §2 gives
\[
                      V\le C(A_{1,n}+\nu U).                 \tag{9}
\]

We improve (9) by replacing $U$ by $B_n$. Say row 2 dominates
when $A_2\ge A_1$. A contact is a limiting training tie of row 2
at a strict activation of row 1. At every late dominant time $n$,
each contact has preactivation of absolute value at least
$k\nu A_n$, opposite in sign to its increment. To verify this
uniformly, first note from (2) and the individual Lipschitz bound
on $h$ that, for fixed $T$,
\[
 a_{2,n+l}=(1-Q_{22})^l a_{2,n}+O_T(\nu^2 A_n),
                       \quad 0\le l\le\lceil T/\theta\rceil .
\]
Use $h=O(\theta\nu^2 A)$, the second error in (3) of the spectral
proof made smaller than this on a late tail, and sum over the
displayed window. Since $1-Q_{22}\ge1-\theta\ge\delta$,
the leading power has a uniform positive lower bound depending
only on $T,\delta$. By taking $\nu$ small, row 2 keeps its sign
on this window whenever $A_{2,n}\ge k_0 A_n$ for any prescribed
$k_0>0$. On its first $\lceil1/\theta\rceil$ steps the readout
is at least $k' A_n$ in magnitude for $k'$ depending on
$k_0,\delta$.

For a contact whose projected gradients have a common strict
sign across masks, sum its increments on that window. Their
total magnitude is at least $k''\nu A_n$ with $k''$ independent
of $T\ge1$ by the first portion of the window. All remaining
motion is at most $C\nu A_n e^{-\kappa T/2}$ by (2).
Choose $T$ large, then $\nu$ small. The zero gate limit gives
the claimed sign and gap, including for any fixed dominance
threshold $k_0$. The geometry of
[§2 of the zero-overlap proof](ZERO-OVERLAP-BOUNDED-PAIR.md#2-which-limiting-ties-can-see-the-other-strict-set)
shows this applies to every contact except possibly the
length-four persistent tie $(4,3)$. There the other tie $(0,4)$
has uniformly positive projection whether shared or not.
On the first window chosen for $(4,3)$, the ratio $A_2/A$
is bounded below by a fixed positive constant by the preceding
power estimate. Apply the common-sign argument at that threshold
to $(0,4)$, with its own longer window if needed. Its bit is
therefore fixed throughout the first window, by the constant
readout sign there and the sign of its displacement. With that
bit fixed the projections for $(4,3)$ have a common strict sign,
as required. All these choices are finite and use only the data.

Consequently while row 2 dominates, contacts keep their bits
through the next step and active contact heights decrease.
Use the same sign argument
at the next state: $A_{2,n+1}\ge k A_{n+1}$ by the positive
power bound, with unchanged sign, so the predicted preactivation
sign is unchanged. For $(4,3)$ this uses the same top bit at both
states. There is also a direct size comparison on a whole
interval of dominance. Each currently active contact height
is at least $k\nu A_n$ at its start and at most $C\nu A_{n+l}$
at subsequent times. The same comparison holds for the
readout with scale $A_n$. Using small logits in $\tanh$,
$B_{n+l}\le C r^{2l} B_n$ throughout the interval, with the
constant independent of the possibly tiny positive limiting
activations multiplying its terms.

Let $t\ge n$ be the first time row 2 fails to dominate, allowing
$t=n$ or infinity. For $i\ge t$ when $t$ is finite,
\[
 B_i\le C_{\rm path}\nu A_i^2
 \le C_{\rm path}\nu A_n A_t r^{i-n}
 \le C_{\rm path}\nu A_n V r^{i-n}
\]
by (2) twice and $A_t\le\sqrt2 A_{1,t}$. Hence
$U\le C B_n+C_{\rm path}\nu A_n V$. In (9) the last term
is absorbed by a late reset. In particular (8) at $n$ gives
\[
 a_1'=(1-Q_{11}+O(\theta\nu^2))a_1
       -\operatorname{sgn}(a_2)\eta(1+O(\nu^2))B_n,\qquad
                   V\le C(A_{1,n}+\nu B_n).                 \tag{10}
\]
Here the error in (8) was split according to the two terms
in the bound for $V$. All constants in (10) are uniform. Interchanging the
rows gives the analogous equation. The first coefficient is
positive. Thus disagreeing signs persist. On a step starting
with agreeing signs the larger readout keeps its sign by the
power estimate. Hence both signs stabilize.

### Different scales after sign stabilization

As in §4 of the zero-overlap proof, both rows cannot switch.
If the masks are fixed we are done by fixed-mask nullity.
Let row 1 switch. The same classification, initially retaining
$\alpha=1$, shows that the forcing into row 2 vanishes and row
2 has a fixed mask with half-gradient $w_2$ in its orientation.
By (10) and summation $\|u_2-u_{2,*}\|\le C\nu A_2$.
The linear equations for $A_2,D_2$ have matrix
\[
           \begin{pmatrix}1-Q_{22}&-\eta b_2\\
                          -\eta b_2&1\end{pmatrix}.
\]
For the fixed step the relative errors tend to zero. Its positive
contracting eigenvalue $d_2$ satisfies $1-d_2\asymp\theta$,
$d_2\ge\delta/2$, and the other eigenvalue exceeds one.
As in (11) of the zero-overlap proof,
$A_2'/A_2\to d_2$ and
$(u_2-u_{2,*})/A_2\to-\eta w_2/(1-d_2)$.
Each active contact has nonzero projection on $w_2$ by §2
there. Thus $B=0$ on a tail or $B=(b_*+o_i(1))A_2^2$ with
$b_*>0$. For $B=0$ put $b_*=0$. Define $J=\nu b_* A_2^2$.
Then $J'=(d_2^2+o_i(1))J$.

In all cases $A_1\ge k\nu B$ on a tail. For agreeing signs
sum (10) over the next $\lceil1/\theta\rceil$ steps, using
that $B$ remains at least a fixed multiple of its initial
value there and that the diagonal coefficient is at most one.
For disagreeing signs iterate the lower bound in (10) over the
preceding $\lceil1/\theta\rceil$ steps. The products of diagonal
coefficients are bounded below over these lengths, since the
coefficients are at least $\delta/2$ and differ from one by
$O(\theta)$. The same bounds for $B$ follow from its limiting
ratio $d_2^2$. This proves the claim and gives $J\le C A_1$,
$V\le C A_{1,n}$, $D_1\le C\nu A_1$. Also $A_1'/A_1$ is
uniformly bounded below. For opposite signs this follows
directly, and for agreeing signs an arbitrarily small ratio
would require $\eta B\ge k A_1$ and so
$A'_1\ge k\nu B'\ge k'\eta B$, impossible. The same
zero-slope restoration argument as in §2 now eliminates
$\alpha=1$.

It remains to count a single switching row. First suppose
$\theta\ge\theta_0$ for a fixed small cutoff. By (10),
\[
 \frac{A_1'}{A_1}=1-Q_{11}-\chi\theta\,J/A_1+
                                        O(\nu^2)+o_i(1).
\]
Here $\nu\le\eta/\theta_0$. With $p=J/A_1$, the next ratio
is $p(d_2^2+o_i(1))/(A_1'/A_1)$. The comparison in
[the triangular estimate](ZERO-OVERLAP-BOUNDED-PAIR.md#5-a-triangular-mode-estimate-including-resonance)
gives $p=p_0+O(\nu^2)$ on a tail for $p_0=0$ or
$p_0=(1-Q_{11}-d_2^2)/(\chi\theta)$. Indeed the denominator
is bounded below as just shown, and the two comparison maps
with errors $\pm C\nu^2$ are increasing on the interval of
allowed $p$ by $1-Q_{11}\ge\delta$. Outside a band of width
$C'\nu^2$ about the second root there is strict geometric drift;
for a repelling band departure entails decay to zero or
unboundedness, and an attracting band traps by monotonicity.
Thus the actual multiplier is within $O(\nu^2)$ of
$1-Q_{11}$ or $d_2^2$, in a compact subinterval of $(0,1)$.
Apply the single-step scalar count and stable hidden slice
of [the spectral proof, §4](CONVERGENT-PAIR-CURVATURE.md#4-volume-and-the-required-mask-count)
to row 1. Its two independent hidden equations give exponent
$2\log(1/r')$ against at most $1.5\log(1/r')$ for words at
this multiplier $r'$. The fixed row contributes no words
and one may ignore its shrinking constraint. This gives nullity.

Finally take $\theta<\theta_0$. The triangular dyadic and
rational arguments of §§5–8 of the zero-overlap proof apply
with the following scales. Use $(A_1,D_1,J)$, block spacing
$\vartheta_N=N\theta$, and the scalar multiplier $d_2^2$
of $J$ on the base step. The forcing column at level one
in the first two coordinates is $-\chi\theta(1,0)^\top$.
The generator on the first two coordinates at spacing $\theta$
has diagonal $-p_1,0$ and off-diagonal $-\nu b_1$.
In the rational correction include the same extra term
$-\eta^2\tau_1^2\sigma_1$ in the first diagonal of the
step matrix as in §4. All omitted time errors can be made
arbitrarily small relative to the individual positive scales.

To check the triangular estimate with these substitutions,
the smaller eigenvalue of the first two coordinates is below
one by order $\vartheta_N$, with unit eigenvector near the
first coordinate vector. Its product with $(A_1,D_1)$ is
comparable to $A_1$ by $D_1\le C\nu A_1$. Its product with
the forcing column has magnitude at least $k\vartheta_N$.
The other eigenvalue is at least
$1-O((\nu+\vartheta_N)\vartheta_N)$, so its ratio to either
contracting multiplier is at least $1+k\vartheta_N$ after
shrinking the cutoffs. For the dyadic levels these claims follow
by expansion to first order of the product of $N$ matrices
$I+O(\theta)$ with remainder $O(\vartheta_N^2)$, as in §4.
These bounds are exactly what the proof of the triangular
estimate uses for the two eigenvalues and eigenvectors.
It approximates the next augmented vector by a common
multiplier times the current vector, with an **additive**
error $O(\vartheta_N\epsilon_N A_1)$. The individual ratio
of $J$ when nonzero can still tend to $d_2^2$. The estimate
gives ratio error $O(\vartheta_N\epsilon_N)$
on the first coordinate and directional error $O(\epsilon_N)$
after dividing by $A_1$, exactly as in the triangular argument.
The induction for the projected translation in §7 of that
proof now uses $F_1=\eta\tau_1/2$,
$F_{2N}\le K_1\vartheta_N F_N$ and
$\epsilon_1=\theta$, $\epsilon_N=F_N^2/\vartheta_N^2$
at higher levels. The base scalar entry in the normal position
is one and its error at level $N$ is $O(N\eta^2)$, so backward
summation is justified by (10)'s individual future bound.
The same estimates of §4 above on $H^j\epsilon_N$ hold.
Thus the paired scalar maps have error $O(\theta\vartheta_N)$
and the corrected rational maps have error $O(\theta^3)$.

With $\Delta\asymp\theta$ the switching decay parameter,
the logarithmic word rate is at most $(2+\xi)\Delta$,
with $\xi>0$ arbitrarily small by decreasing the cutoffs.
The switching row supplies two terminal constraints at rate
$\Delta+O(\theta^2)$ and the fixed row supplies one at rate
$-\log d_2\ge k\theta$. The hidden slice costs $O(\eta)$
in logarithmic rate, uniformly. Choose $\xi$ small, then
$\theta_0,\nu$ small enough that the total volume exponent is
strictly negative. Use the same countable list and rational
rate localizations as in §4. This finishes the disjoint case.

Independent AI review covered both the positive-overlap and
disjoint arguments. Run `python -B verify_o8_comparable_scales.py`
for 168 exact scaled dyadic products, including the triangular
forcing coordinates. The finite checks illustrate the algebra,
without testing the limiting volume estimates.
