# Tied global equilateral optimum at activation \(49/50\)

At \(q=49/50\), every globally minimizing tied planar three-feature model is the common-length triangle with negative Gram off-diagonal entries and equal biases, up to rotation, reflection and permutation. Thus \(c^*(3,2,1/50)=1/2\) and \(P_{3,2,1/50}(c)\) is constant for \(1/2\le c\le1\). Compactness and the strict local Hessian give an open neighborhood of this activation with the same conclusion. The replay establishes the stated rational anchor and the qualitative continuation. [Attainment](ATTAINMENT-AND-PLANAR-JUMPS.md) · [Equilateral profile](EQUILATERAL-ALL-SPARSITIES.md)

## Equilateral benchmark and competitive efficiencies

Set \(S=1-q\), \(\mu=q/2\), and \(v=q/3-\mu^2\). Use the rational equilateral trial with common diagonal \(a\) and own-normalized raw bias \(b\) given by

\[
a=\frac{6751247}{10^7}+S\left(\frac{12506}{10^5}+\frac{555S}{1000}\right),\qquad
b=\frac{73867536}{10^8}-S\left(\frac{910679}{10^6}+\frac{612139S}{10^6}\right).
\]

Its centered physical residual is \(e=ab-\mu\). Put \(t=1-b\). The improvement over the rank-two affine loss \(v\) is

\[
\Gamma=3\left[\frac{q^3a(a+1)t^5}{15}+\frac{Sq^2a^2t^4}{3}-e^2\right]-2v(3a/2-1)^2>0.
\]

Since \(0<t<1/2\), clipping requires both partners to be uniform after reflection. The own zero atom gives the term of degree four in \(t\). A dropped feature alone costs \(v\), so every competitor with loss at most the trial has three nonzero columns.

Write \(p_i=G_{ii}^2/(G^2)_{ii}\) for row efficiency and \(F_i=C_i^2/H_i\) for independently profiled gain at the actual normalized intercept. The row moments here are \(C_i=\mathbb E[X_i(R_i)_+]\) and \(H_i=\mathbb E[(R_i)_+^2]\) for the normalized score \(R_i\). A competitive tied model satisfies

\[
\sum_{i=1}^3(F_i-\mu^2-vp_i)\ge \Gamma+vD,\qquad D=2-\sum_{i=1}^3p_i\ge0.
\]

The row verifier checks strict upper bounds \(E(p)\) for \(F-\mu^2-vp\) on 38 efficiency bins. The existing two-row own-input inequality limits each normalized coefficient of a competitive Gram to 24. Negative raw offsets are bounded by their gain at offset zero. Raw offsets above the sum of the partner magnitudes are handled by affine gain. The remaining checks use exact signed sparse moments and outward Taylor bounds. [Row-efficiency comparison](ROW-EFFICIENCY-FRONTIER.md) · [Negative-offset monotonicity](SIGN-COMPARISON.md#a-nonnegative-offset-for-the-profiled-row)

For each unordered triple of bins, retain the triples for which the efficiencies can sum to a value in \([2-(\sum_iE_i-\Gamma)/v,2]\). There are 297 retained triples. Their enclosing bounds give \(p_i>0.219\), \(p_i\le0.92\), and \(D<0.000456\). A rank-one Gram would give \(D\ge1\), so all competitors have rank two. For a unit Gram null vector \(z\), put \(P=I-zz^\top\), \(s_i=P_{ii}\), and \(w_i=z_i^2\). Then \(p_i\le s_i\le p_i+D\), which gives \(0.079<w_i<0.781\). After choosing column signs to give \(z_i>0\), the relative error in each normalized off-diagonal entry from the corresponding row of \(P\) is below \(0.28\). Indeed the difference of the normalized rows has norm \(\sqrt{(s_i-p_i)/(s_ip_i)}\), while the ideal off-diagonal magnitude is \(\sqrt{w_iw_j}/s_i\). In particular this orientation realizes the all-negative Gram. [Projected row distance](ROW-EFFICIENCY-Q91-Q935.md#projected-donor-geometry)

## Bias localization and signs

Each retained triple gives the necessary lower bound \(F_i\ge\mu^2+vp_i+\Gamma-\sum_{j\ne i}E_j\). Use the weakest bound for each of the 33 participating bins. For each sign pattern, let \(u,v_1\) be the normalized off magnitudes and consider the hypothetical all-negative row at the same centered intercept. The verifier excludes row boxes with the necessary gain unless this row has positive normalized centered intercept, reflected clipping threshold \(B<0.42\), and

\[
qJ_2/2+SJ_1<0.004,\qquad
J_m=\mathbb E[(B-uY-v_1Z)_+^m],\qquad Y,Z\sim q\,\mathrm{Unif}[0,1]+S\delta_1
\]

with independent partners. For an actual raw offset above the sum of the magnitudes, the hypothetical clipping threshold is at most \(S(u+v_1)<0.054\), and the centered intercept is positive. These bounds imply the moment inequality directly. For an actual raw offset below zero, raising it to zero increases the profiled gain and leaves the hypothetical centered intercept negative. This permits the finite row search over raw offsets between zero and the sum of the magnitudes.

The centered sign comparison applies because the hypothetical all-negative clipping threshold is less than one. Therefore an optimum can be oriented in the all-negative form by changing the raw biases to preserve centered intercepts. At the equilateral solution the reflected clipping thresholds are all strictly between zero and one, so the strict sign comparison excludes the other sign orbit. [Centered sign comparison](SIGN-COMPARISON.md)

## Tied stationary contraction

In row \(i\) use own coefficient \(a=G_{ii}\) and physical bias residual \(e\), the preactivation mean minus \(\mu\). After reflecting the partners, its score is \(a(X_i-B+uY+v_1Z)\) with

\[
B=(1-\mu)(u+v_1)+\mu-(\mu+e)/a.
\]

The loss is \(v\|G-I\|_F^2+\sum e_i^2\) minus the sum of the clipping savings. For \(B<1\) the row saving is \(qa(a+1)J_3/3+Sa^2J_2\). Bias stationarity gives \(e=-q(a+1)J_2/2-SaJ_1\), hence \(|e|/(a+1)<0.004\). To tighten the bias box, solve

\[
\Theta(B)=a[B-(1-\mu)(u+v_1)-\mu]+\mu-q(a+1)J_2/2-SaJ_1=0.
\]

Whenever \(J_1<a/(a+1)\) throughout the box, \(\Theta'\ge q[a-(a+1)J_1]>0\). The contraction then encloses the affine term and each moment term separately. If this sufficient derivative inequality is unresolved, it keeps the threshold interval intact.

Let \(T\) contain the derivatives of the row savings in their signed Gram coefficients, at fixed centered biases, and put \(K=(T+T^\top)/2\). Direct own-coordinate integration gives

\[
T_{ii}=q\left[\mu(a+1)J_2-\frac{a+2}{3}J_3\right]+2Sa\mu J_1.
\]

This integrand is nonnegative and nondecreasing in the clipping threshold and in \(a\), since \(B<0.42<\mu\). For a partner with normalized magnitude \(u\), put \(\kappa(y)=(1-\mu)y-y^2/2\). Integration by parts against that partner gives

\[
-T_{ij}=2qu\int_0^1\kappa(y)\,\mathbb E_Z\left[q(a+1)(B-u y-v_1Z)_++Sa\mathbf 1_{B-u y-v_1Z>0}\right],dy.
\]

The endpoint term in the uniform component cancels the contribution of the reflected atom. The expression after removing the factor \(u\) has monotone corners, with the weighted moments evaluated by a binomial antiderivative.

Write \(H=G-P\). The rank-two Gram stationarity equation gives \(Kz=\omega z\) and \(H=PKP/(2v)\). In the all-negative orientation \(K_{ij}\le0\) for \(i\ne j\), so the positive null vector selects a lowest eigenvalue of \(K\) by the square-sum argument in `MAIS.O4RowEfficiency.rayleigh_ge_of_positive_eigenvector`. The hollow matrix with off-diagonal entries \(-K_{ij}\) has trace zero and nonnegative determinant, hence at most one positive eigenvalue. The diagonal of \(K\) is nonnegative, so \(PKP\succeq0\). Using \(|T_{ij}|\le2(1-\mu)|e_i|\) and \(\|Pe_i^{\mathrm{std}}\|_1\le(1+\sqrt3)/2<1.37\) yields \(a_i<1.011\), \(H_{ii}<0.09\), \(\|H\|_{\mathrm{op}}<0.143\), and \(\mathrm{tr}\,H<0.203\). The rational replay checks these deductions. [Lean Rayleigh bound](../Formal/MAISO4RowEfficiency.lean)

Sort \(w_1\ge w_2\ge w_3\). For \(w_1\ge0.3335\) the verifier contracts the row magnitudes, bias roots, projector perturbation and the scalar \(\omega\) from the stationary equations. An empty enclosure rules out the null box. For the remaining boxes it lower-bounds the candidate loss with a direct moment calculation or a projected PSD center. The clipping saving is convex in each affine preactivation, and the affine loss is quadratic. The candidate gradient in the Gram is \(-(2v+\omega)zz^\top\) and its bias gradient vanishes. The compact bounds imply \(2v+\omega>0\), so the center's loss is at most the candidate loss plus \(v\) times the squared Gram displacement and the squared bias displacement. This is the same quadratic bound as in the dense proof with the sparse variance in place of \(1/12\). [Dense PSD-center comparison](DENSE-OUTSIDE-BALANCED.md#3-a-quadratic-loss-bound-at-a-positive-semidefinite-center)

## Local uniqueness and replay

For \(w_1\le0.3335\), stationary contraction gives all projector perturbation diagonals in \([0.011020,0.011340]\) and all physical bias residuals in \([-0.001821,-0.001785]\). The null ratios \(z_1/z_3,z_2/z_3\) lie in \([1,1.000752]\), since \(w_3\ge0.333\). Take these eight parameters as coordinates. With \(c=(z_1/z_3,z_2/z_3,1)\), the off-diagonal perturbation is

\[
H_{ij}=\frac{c_k^2H_{kk}-c_i^2H_{ii}-c_j^2H_{jj}}{2c_ic_j},\qquad k\ne i,j.
\]

In this rectangle the physical clipping threshold \(d=aB\) lies strictly between zero and \(\min(a,g_1,g_2)\), where \(g_1,g_2\) are the off magnitudes of \(G\). The exact row saving in this chamber is

\[
\frac{q^3(a+1)d^5}{60a^2g_1g_2}+\frac{Sq^2d^4}{12g_1g_2}.
\]

The replay bounds the complete tied Hessian using interval differentiation and LDL factorization throughout the rectangle. The exact equilateral root lies in this rectangle, and symmetry and its optimized common scale and bias give stationarity in the free parameters. Strict convexity of the loss on the rectangle gives uniqueness.

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_tied_three_feature_anchor.py
```

The driver checks the rational trial and ratio cap, the 38 premium and 33 chamber bins, the 297 competitive efficiency triples, and the exact equilateral root. The final replay covers 24,343 exterior null cells with zero open and verifies the local Hessian on 255 cells.

The stationary moment and local Hessian modules accept an activation enclosure. For a quantitative activation interval, the driver must also provide uniform row envelopes, a uniform feasible benchmark comparison, and a verified interval for the equilateral root inside the local rectangle. [Replay driver](verify_tied_three_feature_anchor.py)

## A second tied anchor at \(q=0.99\)

The same stationary and local comparisons establish the global equilateral optimum at \(q=99/100\), together with a qualitative open activation neighborhood. The sharper row caps give 352 competitive efficiency triples, with deficit \(D<0.000612\) and relative normalized off-row error below \(0.33\). The stationary frame bounds use \(\|H\|_{\rm op}<0.146\) and \({\rm tr}\,H<0.207\).

The verified common-bias root has \(a-2/3\) in \([0.009540,0.009990]\) and \(e\) in \([-0.001565,-0.001512]\). The exterior cover closes 28,049 null-direction cells with no open cells. The local Hessian check closes 5,675 cells.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_tied_three_feature_anchor.py --activation 0.99
~~~

## An explicit interval around \(q=0.99\)

The same global optimum and all-cap frontier hold for \(q\in[0.989999,0.990001]\). The row bounds and the equilateral bias root now use an activation interval. The competitive deficit remains below \(1/1600\), and the normalized off-row error remains below \(0.34\).

In the exterior cover, fix the projected center Gram and centered biases while varying the activation. Write \(J_n=q^2U_n+q(1-q)O_n+(1-q)^2 A_n\) for the clipped moment at threshold \(B(q)\), where the three terms correspond to zero, one or two partner atoms. The centered bias parametrization makes \(B(q)\) affine. Differentiating the three weights and the common threshold gives
\[
\partial_qJ_n=2qU_n+(1-2q)O_n-2(1-q)A_n+nB'(q)J_{n-1}.
\]

Apply the mean value bound to the difference between the extended center loss and the feasible trial at the same \(q\). Its constant term uses the exact rational trial at \(q=99/100\). The derivative uses the same trial polynomial differentiated over the activation interval. The quadratic correction for the center displacement still bounds the gap between the stationary candidate and the center. The local Hessian and the exact symmetric root are certified uniformly on this interval. [Interval replay](verify_tied_three_feature_anchor.py)

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_tied_three_feature_anchor.py --activation 0.99 --radius 1/1000000
~~~
