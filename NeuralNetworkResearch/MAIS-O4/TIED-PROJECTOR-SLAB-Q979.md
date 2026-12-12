# Tied equilateral plateau on activation [0.979,0.98]

Throughout \(979/1000\le q\le49/50\), the common-length all-negative equilateral model is the unique tied planar three-feature optimum, up to an orthogonal transformation and permutation. Its biases are equal and its coherence is \(1/2\), so it attains the same value for every cap \(1/2\le c\le1\). The proof couples the rows to the Gram projector in the near-equilateral region and uses tied stationary equations outside that region. [Tied point comparison and compact reduction](TIED-ACTIVATION-Q98.md)

## Compact set and exterior comparison

The rational trial and the affine row premiums use the formulas from the point comparison. The slab replay checks 38 premium bins and retains 323 competitive efficiency triples. This gives the uniform budget \(D=2-\sum p_i<1/1600\). The 33 chamber checks give the positive centered intercept, the reflected clipping threshold below \(0.42\), and the bias residual bound used in the stationary contraction. In the ratio-cap quartic, subtracting the variance of the same equilateral trial leaves a nonpositive variance coefficient. The maximum slab variance therefore gives a valid uniform bound.

Write \(w_i=z_i^2\), where \(z\) is a unit Gram null vector, and put \(P=I-zz^\top\). For \(\max_i w_i\ge0.35\), the stationary comparison uses the parameterized moment and PSD-center bounds. For each center of a test box, compare its loss and the rational trial at the same central activation. Bound the change of this difference using a common activation derivative enclosure. This keeps the large variation of the trial and the center from being charged separately. The exterior comparison closed 22,793 cells. The derivative shell and the projected Hessian comparison closed in 25 and 326,935 cells, respectively. [Dense center inequality](DENSE-OUTSIDE-BALANCED.md#3-a-quadratic-loss-bound-at-a-positive-semidefinite-center)

## Near-equilateral projector comparison

Suppose \(\max_i w_i\le0.35\), so \(0.30\le w_i\le0.35\). Set \(s_i=1-w_i\), \(\delta_i=s_i-p_i\), and \(D=\sum_i\delta_i\). In each row let \(d_i\) be the absolute difference of its normalized off magnitudes, and let \(d_i^*\) be that difference in the normalized projector row. The two normalized rows have own coordinate one and their squared distance is \(\delta_i/(s_ip_i)\). Taking coefficient magnitudes and then their difference gives

\[
|d_i-d_i^*|\le\sqrt{\frac{2\delta_i}{s_ip_i}},\qquad
(d_i^*)^2=\frac{w_i(w_j-w_k)^2}{s_i^2(\sqrt{w_j}+\sqrt{w_k})^2}.
\]

The relaxed gain of an all-negative row after optimizing its positive centered intercept and its independent amplitude is denoted by \(\Phi(p,d)\). For \(D\le0.003\), the path from \((p_i,d_i)\) to \((s_i,d_i)\) and then to \((s_i,d_i^*)\) lies in \(0.647\le p\le0.70\) and \(0\le d\le0.162\). The given competitive budget is strictly below this chosen bound on \(D\). In this shell, the interval comparison locates the unique intercept root and establishes

\[
\partial_p\Phi\ge k=0.07,\qquad |\partial_d\Phi|\le C d,\qquad C=0.0025.
\]

For the radial comparison, keep the centered intercept fixed when differentiating the row expression. At the profiled root the intercept derivative vanishes. The affine second moment contains \(v/p\), so its contribution to the radial derivative of \(C_{\rm row}^2/H_{\rm row}\) at fixed centered intercept is \(v(C_{\rm row}/H_{\rm row})^2/p^2\). The radial certificate includes this factor explicitly. For the imbalance comparison the derivative of the clipped moment has a factor \(d\). In the chamber used at the root, writing \(y=u+v_1\), \(\ell=(1-\mu)y-\beta_{\rm cen}\), and \(J_m=q^2\ell^{m+2}/((m+1)(m+2)uv_1)\), one has

\[
\frac{\partial_d J_m}{d}=J_m\left[-\frac{(m+2)(1-\mu)}{\ell y}+\frac{1}{uv_1}\right].
\]

The tail and the mixed moment determine \(F=C_{\rm row}^2/H_{\rm row}\). Differentiating this quotient gives the shell inequalities. The shell verifier also checks that competing offsets outside the isolated root bracket cannot maximize the row gain. The affine bias optimum gives the upper endpoint for the bracket.

Use the row path and the derivative bounds to get

\[
\Phi(p_i,d_i)-\Phi(s_i,d_i^*)
\le -k\delta_i+C d_i^*\sqrt{\frac{2\delta_i}{s_ip_i}}+\frac{C\delta_i}{s_ip_i}.
\]

With \(s_-=0.65\), \(p_-=0.647\), and \(\eta=k-C/(s_-p_-)>0\), completing the square in \(\sqrt{\delta_i}\) bounds the summed right side by

\[
\frac{C^2}{2\eta s_-p_-}\sum_i (d_i^*)^2
\le0.000240247\sum_i(w_i-1/3)^2.
\]

Here \(\sum_{j<k}(w_j-w_k)^2=3\sum_i(w_i-1/3)^2\). The replay checks the strict rational comparison with \(0.00026\).

The summed projector profile is symmetric in \(w\). Its first derivative along the null simplex vanishes at the equilateral point. The near-projector verifier checks its negative Hessian in the two sorted null coordinates. The third coordinate is \(1-w_1-w_3\). After profiling each row bias by its unique root, the reduced Hessian is given by the Schur complement of the bias derivative. The checker verifies a loss of gain of at least \(0.00026\sum_i(w_i-1/3)^2\) from the equilateral gain. This is the quadratic integral of the Hessian bound along the straight segment in the null simplex. The Young comparison therefore excludes every other null shape. At the equilateral null vector, the same row inequality gives a strict loss of gain for \(D>0\). For \(D=0\) the normalized rows equal the projector rows, and symmetry of the Gram makes their scales equal. The common bias root and scale give the stated optimum. The sign comparison is strict at its shallow clipping thresholds. [Centered sign comparison](SIGN-COMPARISON.md)

## Replay and parameter interface

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_tied_three_feature_anchor.py --activation 0.979-0.98
```

The point driver and the slab driver share the row interval kernel and the tied stationary exterior verifier. With `projector` omitted, `main` uses the eight-dimensional Hessian in Gram diagonals, biases, and null ratios for the near region. With `projector` supplied, the near verifier uses the shell derivative estimates and the two-dimensional projector Hessian in this note. The exterior stationary verifier stops at the same null-square ceiling in either route.

The callable `main` accepts exact rational `center`, `radius`, and `ratio_cap`, the `premiums` table and compact `bounds`. The projector route additionally takes a certified defect cap, shell imbalance cap, radial slope, imbalance slope, and curvature target. A new activation slab needs its uniform row envelopes and compact bounds checked. The replay recalculates the shell, curvature and Young inequality on that slab. [Parameterized driver](verify_tied_three_feature_anchor.py) · [Projector verifier](verify_tied_three_feature_projection.cjs)
