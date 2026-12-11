# A noncollinear optimum at activation \(14/25\) for one excess feature

Let \(q=14/25\), \(S=11/25\), and \(m=n+1\) with \(n\ge2\). Then every unconstrained optimizer has coherence strictly below one. In particular,
\[
1/n\ \le c^*(n+1,n,11/25)<1 .
\]
The proof identifies the exact minimum on the collinear sector and then decreases its loss by a small angular perturbation. It applies unchanged after adding orthogonal singletons.

## Exact minimum of the collinear models

Let \(F_2(S)\) be the tied one-axis two-feature minimum. The [conditional reduction](DENSE-CRITICAL-CAP.md#4-extension-to-every-width-with-one-excess-feature) proves that the minimum over models of coherence equal to one is \(F_2(S)\). A collinear pair sees all other features only as independent shifts in its two biases. Conversely, an optimal pair and \(n-1\) orthogonal unit singletons attain this restricted value.

Here the exact \(F_2(S)\) is the optimum of a balanced antipodal pair. For a row normalized to own slope one, use the score \(X-uY+B\) and independent amplitude, with \(H=\mathbb E(X-uY+B)_+^2\), \(C=\mathbb E[X(X-uY+B)_+]\), and gain \(F=C^2/H\). A positive off entry is covered by reflecting \(Y\), so the partner atom is then at one. When \(H=0\) the gain is zero. The [nonnegative offset comparison](SIGN-COMPARISON.md#a-nonnegative-offset-for-the-profiled-row) permits \(B\ge0\).

Let \(\beta_*\) be the root of \(2C_BH-CH_B=0\) in the exact bracket \((0.18896793555,0.18896793557)\) at \(u=1\) with the negative sign. Set \(A=F(1,\beta_*)\) and \(K=-2F_u(1,\beta_*)\). The row tangent is
\[
T=A+K\left(p-\tfrac12\right),\qquad p=\frac1{1+u^2}.
\]
If the ratio of the shorter to the longer column is \(r\in(0,1]\), the two efficiencies are \(1/(1+r^2)\) and \(r^2/(1+r^2)\). Their sum is exactly one, also a consequence of the [Lean identity for one-axis Grams](../Formal/MAISO4RowEfficiency.lean). On \(r\ge19/20\) the exact verifier establishes \(F\le T\) for both rows. For the negative sign near \((1,\beta_*)\), the Hessian of \(u^2(1+u^2)(TH-C^2)\) is positive definite throughout a convex neighborhood. The margin and gradient vanish at the reference. Every other bias or sign obeys a strictly smaller tangent with rational coefficients.

On \(0<r\le19/20\), the certificate permits opposite constant transfers between the two tangent bounds, using 14 rational ratio intervals. The two bounds sum strictly below \(2A\). For the larger column use score \(X-rY+B\), and for the smaller use the equivalent score \(rX-Y+B'\). The latter keeps the own and off coefficients bounded as \(r\downarrow0\). For each sign and score the proof computes square and cross moments by integrating the positive-part powers on the chambers of \(B,B'\). It clears positive denominators, removes powers of \(r\), and verifies the resulting polynomials by rational Bernstein subdivision. Where the score is affine, the gain is at most \((q/2)^2+vp\), with \(v=q/3-q^2/4\). A zero column instead has loss at least \(v\), which exceeds \(2(q/3-A)\).

It follows that every tied pair has loss at least \(2(q/3-A)\). At \((u,B)=(1,\beta_*)\) both rows have the same independently optimal amplitude \(a=C/H\), and this amplitude is also a feasible pair of tied squared lengths. Thus
\[
F_2(11/25)=2(q/3-A).
\]

## Decreasing the loss by opening the antipodal pair

Put \(z=a\beta_*\). Write \(R(a,k,z)\) for the two-feature risk of a single pair row at own slope \(a\), off entry \(-k\), and bias \(z\). The [exact pair-risk formula](EXACT-NEAR-ONE.md#explicit-risk-at-the-minimizing-geometry) applies near \(k=a\). Keep the squared pair lengths at \(a\) and turn both directions toward the negative singleton axis by angle \(\theta>0\). Their entry is now \(-a\cos(2\theta)\). If the singleton squared length is \(e\), its entry in each pair row is \(-h\), where \(h=\sqrt{ae}\sin\theta\). Give both pair rows physical bias \(z+hq/2\) to keep the added interference centered.

Write \(d=3/10\). Take the singleton bias to be \(dh\) and the squared length to be \(e=1-\tfrac32\sqrt a\sin\theta(d-q)\). Then \(e-1=-\tfrac32 h(d-q)+O(\theta^2)\). The singleton's intercept is \(h(d-X_1-X_2)\). The own-active squared error at second order is \(q h^2[2v+(d-q)^2/4]\). The factor \(1/4\) results from minimizing the affine own-slope error, and clipping changes the own-active contribution only at order \(O(\theta^3)\). The own-inactive term is exactly \(S h^2\mathbb E(d-X_1-X_2)_+^2\), with
\[
\mathbb E(d-X_1-X_2)_+^2=S^2d^2+\frac{2Sq\,d^3}{3}+\frac{q^2d^4}{12}.
\]
Expanding the two pair rows in their centered nuisance and in \(k\) gives
\[
\lim_{\theta\downarrow0}\frac{L(\theta)-F_2(11/25)}{2a\theta^2}
=v\left(q+\frac{R_{zz}(a,a,z)}{2}\right)-2R_k(a,a,z)
+\frac q8(d-q)^2+\frac S2\mathbb E(d-X_1-X_2)_+^2 .
\]
The exact interval calculation encloses this coefficient strictly below \(-1/250\). Hence the perturbed model beats all collinear models. The other \(n-2\) singleton columns retain zero risk and zero correlations with this three-column block. An unrestricted optimum exists by [compact attainment](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain). It cannot contain a zero column or a collinear pair. The simplex packing lower bound provides the other inequality for \(c^*\).

## Replay

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_one_excess_angular_instability.py
~~~

The replay checks the bias bracket, local Hessian, 258 exterior Bernstein boxes, and 10 boxes outside the equal-ratio local neighborhood. It also checks the strict upper bound on the angular coefficient. The matrix efficiency identity is formalized separately; the proof using moments and the angular comparison is classical.

## Quantitative exclusion from activation \(0.52495\) through \(0.615\)

For every \(n\ge2\) and \(q\in[0.52495,0.615]\), every unrestricted optimizer with \(n+1\) features has coherence strictly less than \(1-1/100000\). The balanced antipodal model remains a strict local minimum through \(q=0.53\). [Local stability](THREE-FEATURE-SPARSE-FIRST-CAP-SEPARATION.md#a-separated-first-departure-from-the-balanced-pair)

At \(q_0=21/40\) use the equilateral trial with normalized bias \(5q_0/4-11/24\) and its optimal common amplitude. Its loss is below \(0.082416937\). We bound the loss of the entire two-feature one-axis sector below by
\[
F_2(1-q_0)\ \ge\ 2q_0/3-5349/20000\ =\ 0.08255.
\]
Write the squared lengths as \(\sigma,\sigma r^2\) with \(0\le r\le1\). If \(\sigma\ge6\), the own-active loss of the bigger row is at least \((q_0/3)((\sigma-1)/(\sigma+1))^2>0.08255\), by the optimal one-uniform-input loss at fixed slope. For any physical own slope \(a\le1\), the row risk is at least \(v(1-a)^2\). Indeed, conditional on the other input, the residual \(x-(ax+b)_+\) increases by at least \((1-a)(x-y)\) from \(y\) to \(x\ge y\). The independent-copy variance formula applied to this residual gives the lower bound. Applying it to both rows excludes \(\sigma\le1/4\); applying it to the smaller row excludes \(r\le1/10\) when \(\sigma\le6\).

On the remaining rectangle the strong and weak normalized scores have \((\mathrm{own},\mathrm{off})=(1,r)\) and \((r,1)\), with amplitudes \(\sigma\) and \(\sigma r\). A positive cross entry is represented by reflecting the normalized partner, which moves its atom from zero to one and shifts the normalized bias. For a normalized row \(uX-wY+b\) the clipped affine score is dead for \(b\le-u\) and affine for \(b\ge w\). In the affine chamber its gain is bounded above by the gain after optimizing the affine intercept without a constraint. The intermediate chambers have endpoints \(-u,0,w-u,w\) in sorted order. Successive one-variable positive-part integration expresses each actual row gain \(2sC-s^2H\), at its tied amplitude \(s\), as a polynomial in the scaled bias coordinate on that chamber with rational coefficients in \((r,\sigma)\). The generator independently checks rational samples against the support integral formula.

The interval verifier covers the full \((r,\sigma)\) rectangle for both signs and evaluates Bernstein upper bounds on every bias chamber. Each accepted rectangle gives a sum of the two row gain bounds below the stated gain ceiling. The extension uses the same proof at four further anchors. Their smaller ratio cutoff \(1/20\) also passes the single-row loss test. Both gains retain the same tied amplitude throughout.

| Activation | Lower bound on \(F_2(1-q)\) | Negative-entry leaves | Positive-entry leaves |
| --- | --- | --- | --- |
| \(0.525\) | \(0.08255\) | 103,673 | 3,655 |
| \(0.535\) | \(0.08472\) | 44,611 | 5,895 |
| \(0.555\) | \(0.08909\) | 41,909 | 6,648 |
| \(0.580\) | \(0.09405\) | 44,465 | 7,913 |
| \(0.615\) | \(0.10022\) | 64,424 | 10,632 |

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_early_collinear_exclusion.py
~~~

Write \(u_0=|q-q_0|/\min(q_0,1-q_0)\). At activation \(q\) each two-coordinate support weight is at least \((1-u_0)^2\) times its weight at \(q_0\), while each three-coordinate support weight is at most \((1+u_0)^3\) times its old weight. This transfers the strict comparison to \([0.52495,0.525]\) using the same fixed equilateral trial. [Lean product-law transfer](../Formal/MAISSparseUniform.lean)

For adjacent anchors \(l<r\), let \(B(q)\) interpolate their certified pair-loss lower bounds. A two-feature model's loss is a nonnegative combination of the weights \((1-q)^2,\ q(1-q),\ q^2\). At \(l\le q\le r\), the linear interpolants of the first and third weights exceed the actual weights by \((q-l)(r-q)\). The interpolant of the middle weight lies below its actual weight by the same amount. Hence the actual loss is at least \((1-\eta)B(q)\) with
\[
\eta=\frac{(r-l)^2}{4\min(l,1-r)^2}.
\]
Let \(E(q)\) be the equilateral trial loss with normalized bias \(5q/4-11/24\) and optimized amplitude. A rational Bernstein comparison gives \(|E''|\le1\) on each anchor interval. Thus its linear interpolant differs by at most \((r-l)^2/8\). Since \(B\le1/8\), the node gaps minus \(\eta/8+(r-l)^2/8\) give a lower bound for \(F_2(1-q)-E(q)\). The checked loss gap exceeds \(8\cdot10^{-5}\) throughout \([0.52495,0.615]\). Pad the equilateral trial with exact singletons for larger widths.

Every column of an unrestricted optimizer has squared length below \(6\) by the own-active row bound. For any pair correlation \(\rho\), condition on the other inputs and replace its entry by the signed collinear entry while keeping both squared lengths and shifted biases. As in the [uniform middle-plateau bound](DENSE-CRITICAL-CAP.md#uniform-explicit-subunit-cap-on-the-middle-plateau), the new two-row prediction differs by norm at most \(9(1-\rho)\) in the product \(L^2\) space. With optimizer loss \(L\le1/9\), this gives
\[
F_2(1-q)\le L+6(1-\rho)+81(1-\rho)^2 .
\]
For \(1-\rho\le1/100000\) the last two terms sum to less than the certified loss gap, giving the strict coherence bound.

## Exact loss of local stability of the antipodal branch

For every one-excess width there is an algebraic \(q_{\rm loc}\in(0.5511,0.5512)\). The balanced antipodal pair padded by orthogonal unit singletons is a strict local minimum modulo rotations for \(0<q<q_{\rm loc}\). It admits a decreasing perturbation at \(q_{\rm loc}\) and throughout \(q_{\rm loc}<q\le14/25\). Its [first global departure](THREE-FEATURE-SPARSE-FIRST-CAP-SEPARATION.md#extension-to-arbitrary-width-with-one-excess-feature) is earlier, at or below \(q_{\rm pair}<0.5219\).

Keep the notation for the one-row pair derivatives \(R_{zz},R_k\). To find the smallest angular cost, fix the first-order negative Gram magnitudes \(h_1,h_2\) between the pair and one singleton, allowing signed values. Holding their sum fixed fixes the cost of the strong entry, \(-R_k(h_1+h_2)^2\). The two old rows and the own-active part of the singleton contribute \(v(q+R_{zz}/2)(h_1^2+h_2^2)\), with positive prefactor on \([.53,.56]\). After optimizing the first-order change in singleton slope, its remaining loss contribution as a function of bias \(b\) is
\[
\frac{q}{4}\bigl(b-\mu(h_1+h_2)\bigr)^2+
S\,\mathbb E[(b-h_1X_1-h_2X_2)_+^2],
\qquad \mu=q/2.
\]
This is convex and symmetric in the two magnitudes. Thus averaging them at fixed sum decreases the cost, with a strict quadratic penalty for their difference from the positive prefactor. At a fixed absolute sum, centering the bias and applying the [squared-tail comparison](SIGN-COMPARISON.md#a-squared-tail-comparison) to each partner shows that the two suppressive entries are optimal. In larger width, condition on the other singleton inputs and use convexity to drop their centered fluctuations in the inactive loss. Their mutual squared entries add nonnegative variance to the own-active loss. This gives independent angular quadratic lower bounds for each singleton, and perturbing a single one attains the resulting bound.

Take \(h_1=h_2=h>0\) and \(b=hd\). The minimizing \(d\) lies in \((0,q)\), since the scalar strictly convex cost has derivative negative at zero and positive at \(q\). In that interval the minimum of the angular quadratic is \(2h^2 J(q)\), where
\[
J(q)=v(q+R_{zz}/2)-2R_k+\frac q8(d-q)^2+
\frac S2\left(S^2d^2+\frac{2Sq}{3}d^3+\frac{q^2}{12}d^4\right).
\]
The verifier brackets the stationary pair bias and the scalar minimizer \(d\), and checks \(J'(q)<-3/10\) on 256 exact slabs. The derivative uses the pair bias equation and the stationarity in \(d\). It also checks the positive tied collinear Hessian on those slabs. Opposite signs at \(0.5511,0.5512\) give the stated unique algebraic root there. Positive quadratic growth below \(q=0.53\) was verified separately, so the result joins that range.

At the root the symmetric quadratic vanishes. Keep the pair lengths fixed at their optimal value \(a\), take the singleton slope \(1+\alpha h\) with \(\alpha=3(q-d)/2\), and choose its raw bias \(hd\). Give each pair row the mean-preserving bias shift \(\mu h\). The exact new magnitude of the strong entry is \(a-2h^2/(1+\alpha h)\). The coefficient of \(h^3\) in the total loss change is
\[
4\alpha R_k-\frac{R_{zzz}}3\,\mathbb E[(X-\mu)^3]
-\frac{2q}{3}\,\mathbb E[(X_1+X_2-d)_+^3].
\]
The first two terms come from the strong-entry change and the centered nuisance Taylor expansion. The last term is the shallow lower-end clipping correction in the singleton's own-active integral. Its own-inactive loss is homogeneous of degree two along this direction. The replay bounds the cubic coefficient strictly below \(-1/200\) throughout the root bracket. Thus the perturbation already decreases the loss at \(q=q_{\rm loc}\).

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_balanced_pair_angular_threshold.py
~~~
