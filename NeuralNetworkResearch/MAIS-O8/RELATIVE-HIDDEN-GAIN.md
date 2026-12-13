# O8 — a relative gain estimate without endpoint assumptions

Use the finite training set $x_i=(1,p_i,c_i)$, labels $y_i$,
$B=2L+1$ and sign $s=\pm1$. Take fixed positive weights
$b_i$ summing to at most one and a rectified sum
\[
                 F(w)=\sum_i s y_i b_i [w\cdot x_i]_+.
\]
Suppose on an interval of $T\ge1$ steps that
\[
 w_{k+1}-w_k=\sum_{i:w_k\cdot x_i>0}
                   (1+e_{ik})s y_i b_i x_i,\qquad
 r_k=\sum_{i:w_k\cdot x_i>0} b_i .
\]
**Theorem.** For every $0<\xi<1$ there are $\delta>0$ and
$C<\infty$ depending only on the inputs and $\xi$ such that
whenever $|e_{ik}|\le\delta$,
\[
    F(w_T)-F(w_0)\ \ge\
              (1-\xi)\frac{\|w_T-w_0\|^2}{T}-C.               \tag{1}
\]
In particular the additive defect is **constant**, independent
of $T$, without requiring nonvanishing average activity or
control of either endpoint mask. The errors are relative to
each contributing coefficient.

## 1. Comparable endpoint masses

Put $S=\sum_{k<T}r_k$ and $h=S/T$. With errors at most
$1/2$ the separator gives
\[
             S/(2\sqrt2)\le\|w_T-w_0\|\le 2BS .              \tag{2}
\]
For any fixed $K$, under $r_0,r_T\le Kh$ one can take zero
defect in (1) for sufficiently large $S$ and sufficiently
small errors, with bounds also depending on $K$.

Indeed suppose there were counterexamples with $S\to\infty$
and errors tending uniformly to zero. Apply the
[long-path proof](RESIDUAL-SCALE-DRIFT.md#1-a-long-path-lemma-with-bounded-endpoint-masses)
through its mean-scale identity, using interpolation of
displacements divided by $S$ on cells of length $r_k/S$.
The endpoint bound is precisely its hypothesis. In its
notation, along a subsequence the limiting displacement
curve $z$ starts at zero, and
\[
 \frac{F(w_T)-F(w_0)}{hS}\to\Phi(1),\qquad
 \|z'\|^2=\nu\Phi'\ {\rm a.e.},\qquad \Phi(0)=0,\quad
                     \nu>0\ {\rm a.e.},\quad \int_0^1\nu\le1 .
\]
In that argument the mean-scale density is the local weak
limit of $h/r_k$ on regions of positive activity at that
scale. Keeping the displacement rather than just its
separator bound in the final Cauchy–Schwarz estimate gives
\[
    \Phi(1)=\int_0^1\|z'\|^2/\nu
                    \ge\left\|\int_0^1 z'\right\|^2
                    =\|z(1)\|^2 .
\]
This contradicts the counterexamples by (2). For smaller
$S$ take a constant defect by the Lipschitz bound and
$S\le T$. This proves (1) with the endpoint assumption.

## 2. Peeling high-mass ends

Induct on the number of distinct values of $r_k$ at the
**pre-steps**. There are at most $2^{L^2}$, regardless
of the weights. Empty intervals need no estimate. For
one value, remove the final step (constant defect) and
use §1 on the remaining interval. In combining pieces
use convexity: the sum of their squared displacements
divided by their respective lengths dominates the same
charge for the whole. The same direct bound handles
$T\le4$, and $S=0$ is stationary.

Let $f,l$ be the first and last pre-steps with $r_k\le4h$.
Fewer than $T/4$ pre-steps can lie above that threshold.
Thus for $T>4$ the middle interval $[f,l]$ has length
$n=l-f\ge T/2$. The prefix ending at $f$ and the suffix
starting at $l+1$ use strictly fewer distinct pre-step
values, so apply the induction hypothesis with loss
$\xi/2$. Charge step $l$ separately with the same loss
and a constant defect since its length is bounded.

Write $S_m=\sum_{f\le k<l}r_k$. Choose a small fixed
$\rho>0$ depending only on $B,\xi$. If $S_m\ge\rho S$,
the two endpoint masses are at most $(4/\rho) S_m/n$.
Section 1 handles the middle with loss $\xi/2$ and a
constant defect. Otherwise the change in $F$ there has
absolute value at most
\[
    B(r_f+r_l)\|w_l-w_f\|\le16 B^2 \rho S^2/T .
\]
Indeed only inputs active at an endpoint can contribute
to the change. Also its squared displacement divided by
$n$ is at most $8B^2\rho^2 S^2/T$. Thus even charging
the full middle term, the total extra defect is at most
$(16\rho+8\rho^2)B^2 S^2/T$. Choose this coefficient
below $\xi/16$. By (2) this is paid by the remaining
$\xi/2$ allowance after combining pieces by convexity.

There are finitely many induction levels and the constants
may increase at each one. Taking the required minima of
the positive error thresholds proves (1). This proof does
not furnish efficient quantitative constants.
