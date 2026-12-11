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
