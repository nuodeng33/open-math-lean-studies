# An aggregate anisotropy bound for three tied rows

Let \(G\) be a rank-at-most-two Gram matrix of three nonzero columns. For row \(i\), let \(u_i,v_i\) be its two off-diagonal magnitudes divided by \(G_{ii}\), and set
\[
p_i=\frac1{1+u_i^2+v_i^2},\qquad
d_i=p_i(u_i-v_i),\qquad
m_i=p_i(u_i+v_i-1),\qquad \mathcal D=2-\sum_i p_i.
\]
Then for every \(\kappa>1/2\),
\[
\sum_i(d_i^2-\kappa m_i^2)
\ \le\ \frac{7\kappa}{2\kappa-1}\mathcal D .
\tag{1}
\]
In particular the factor is \(7\) for \(\kappa=1\). This inequality includes every off-diagonal sign pattern. If \(\mathcal D=0\), then \(\sum d_i^2\le\frac12\sum m_i^2\), with sharp factor \(1/2\). This is an aggregate estimate supplementing the [efficiency inequality](ROW-EFFICIENCY-FRONTIER.md#summing-the-row-inequalities).

## Projection identity and the sharp case

Take any two-dimensional plane containing the image of \(G\), with projector \(\Pi=I-zz^\top\) and unit normal \(z\). Set \(s_i=\Pi_{ii}\). Since \(G\Pi=G\), each normalized row \(r_i=G_{i:}/G_{ii}\) satisfies \(\langle r_i,\Pi_{i:}\rangle=1\) and \(\|r_i\|^2=1/p_i\). Thus
\[
\|p_i r_i-\Pi_{i:}\|^2=s_i-p_i .
\tag{2}
\]
In particular \(\mathcal D=\sum_i(s_i-p_i)\ge0\). For matching sign conventions take absolute values of both off-diagonal components on each side of (2) and keep the diagonal component. This can only reduce the distance.

Put \(x=|z|\) entrywise and \(X=\sum_i x_i\). The projector reference for the two weighted quantities in row \(i\) is
\[
d_i^*=x_i(x_j-x_k),\qquad m_i^*=x_i X-1
\quad(\{i,j,k\}=\{1,2,3\}).
\]
The vector of differences \(w=(x_2-x_3,x_3-x_1,x_1-x_2)\) is orthogonal to \(x\) and has \(\|w\|^2=3-X^2=\sum (m_i^*)^2\). For any perpendicular vectors \(x,w\), the signed products \(b_i=x_i w_i\) sum to zero, so their separate positive and negative sums both equal \(\frac12\sum|b_i|\). Consequently
\[
\sum b_i^2\le \frac12\left(\sum|b_i|\right)^2
\le\frac12\|x\|^2\|w\|^2 .
\]
This proves \(\sum (d_i^*)^2\le\tfrac12\sum(m_i^*)^2\). Equality holds, for example, at \(x=(1,1,0)/\sqrt2\) and \(G=\Pi\), which still has three positive diagonal entries.

Let \(\delta_i=s_i-p_i\) and write \(w_{i,1},w_{i,2}\) for the off-diagonal differences after taking absolute values in (2). Then \(d_i-d_i^*=w_{i,1}-w_{i,2}\), and \(m_i-m_i^*-\delta_i=w_{i,1}+w_{i,2}\). Hence
\[
\|d-d^*\|^2+\|m-m^*-\delta\|^2+2\|\delta\|^2\le 2\mathcal D.
\]
Combine the projector estimate with the triangle inequality for \(\|m^*\|\), then apply Cauchy–Schwarz to the three error terms:
\[
\|d\|\le\frac1{\sqrt2}\|m\|+\|d-d^*\|+
       \frac1{\sqrt2}\|m-m^*-\delta\|+\frac1{\sqrt2}\|\delta\|
\le \frac1{\sqrt2}\|m\|+\sqrt{7\mathcal D/2}.
\]
Maximizing the square of this bound minus \(\kappa\|m\|^2\) over \(\|m\|\) gives (1).

## A sufficient row certificate

Write \(F(q;u,v,b;\varsigma)\) for the optimized-amplitude row gain at normalized off magnitudes \(u,v\), offset \(b\), and off-sign pattern \(\varsigma\). Let \(A(q)\) be the equilateral row gain and \(K(q)\) its efficiency tangent slope. It suffices to verify, for every row in the competitive length sublevel,
\[
F(q;u,v,b;\varsigma)
\le A(q)+K(q)(p-2/3)-
            B\,p^2(2u-1)(2v-1),
\qquad p=(1+u^2+v^2)^{-1},
\tag{3}
\]
with \(0<B<K(q)/7\). Indeed \(-(2u-1)(2v-1)=(u-v)^2-(u+v-1)^2\), and summing the right side of (3) gives at most \(3A(q)-(K(q)-7B)\mathcal D\). At \(\mathcal D=0\), the stronger sharp projector estimate forces \(m_i=0\) in an equality case. Then all \(|z_i|\) are equal and (2) forces each row's normalized off magnitudes to be \(1/2\). Thus a verification of (3) proves the full equilateral plateau above \(c=1/2\) at that activation. The zero-column case is excluded whenever the equilateral trial has loss strictly below the one-coordinate variance.

Unlike an unweighted indefinite quadratic in \(u,v\), the correction in (3) is bounded over all ratios. For nonnegative \(u,v\),
\[
p^2|(2u-1)(2v-1)|\le p^2(1+u^2)(1+v^2)\le1 .
\]
In particular an existing strict affine-regression margin exceeding \(B\) also covers the corrected target on the affine-bias region. The row inequality (3) is a separate scalar comparison; the aggregate proof requires no assumptions about its equality cases or off-sign optimization.

A tighter affine condition follows from \(|(2u-1)(2v-1)|\le 2(1+u^2+v^2)\), by bounding the product by half the sum of squares. Thus the absolute correction is at most \(B\min(1,2p)\). Set \(\mu=q/2,\ \nu=q/3-q^2/4\), and \(J=A-2K/3-\mu^2\). If \(J>0\), \(K\ge\nu\), and \(B<J+(K-\nu)/2\), then \(J+(K-\nu)p>B\min(1,2p)\) for \(0\le p\le1\). These inequalities certify (3) in the everywhere-affine region by affine regression.

## Exact coefficient checks

At \(q=7/10\) the [equilateral bias root](EQUILATERAL-ALL-SPARSITIES.md) lies between \(0.4167195\) and \(0.4167197\), with \(0.11326719<K<0.11326729\). The affine intercept gap is \(J>1/800\) and \(K-\nu>3/1250\). In particular \(B=1/1024\) leaves a strict affine margin for every ratio and a strict positive penalty on \(\mathcal D\) in the aggregate.

The same \(B\) makes the local row comparison strict. Define \(f=C_q^2/H_q\) for the general all-negative row near equilateral, and take all derivatives at \(u=v=1/2,b=\beta_*(q)\). The quadratic coefficients of the profiled residual \(f-A-K(p-2/3)\) in \(M=u+v-1\), \(D'=u-v\) are
\[
r_M=\frac{f_{uu}+f_{uv}-2 f_{ub}^2/f_{bb}-K(p_{uu}+p_{uv})}{4},
\qquad
r_{D'}=\frac{f_{uu}-f_{uv}-K(p_{uu}-p_{uv})}{4}.
\]
The mean coefficient uses the bias Schur complement. Symmetry makes the antisymmetric direction independent of the bias. At \(q=7/10\) the exact bounds are
\[
f_{bb}<-1/10,\qquad
-481/100000<r_M<-48/10000,\qquad
59/10^6<r_{D'}<62/10^6 .
\]
The right side of (3) adds \(4B/9\) to the antisymmetric coefficient and subtracts \(4B/9\) from the mean coefficient. Thus any \(7/50000\le B\le1/100\) repairs the local Hessian at \(q=7/10\). Because the two relevant hinge locations are separated from \(\beta_*\), all these derivatives are analytic near the reference.

There are two additional necessary constraints if (3) is to hold on its full scalar row domain at \(q=7/10\). Inserting the all-negative row \((u,v,b)=(0,13/20,99/400)\) gives \(B>3/10000\) by exact sparse moment evaluation. Inserting the perfect row \((0,0,0)\) gives \(B\le A+K/3-q/3<369/100000\).

The same one-parameter correction cannot work on the full scalar row domain at \(q=13/20\). The bias root lies in \((0.3551248,0.3551250)\), and the antisymmetric coefficient satisfies \(9r_{D'}/4>1/200\), while the perfect-row upper bound satisfies \(A+K/3-q/3<9/2000\). This obstruction also applies to \(B p^2[(u-v)^2-\kappa(u+v-1)^2]\) for every \(\kappa\ge1\), since the perfect-row penalty only grows.

Taking \(\kappa=3/4\) and \(B=21/4000\) at \(q=13/20\) satisfies the exact local Hessian, perfect-row and aggregate conditions. This choice also satisfies the affine bounds. In general for \(\kappa\le1\) the negative part of its correction is at most \(\kappa B p^2[(2u-1)(2v-1)]_+\). If both off magnitudes are at most \(1/2\), the affine margin is at least \(J+2(K-\nu)/3\), since \(p\ge2/3\). If both are at least \(1/2\), the product is at most \(u^2v^2\) and \(p^2u^2v^2\le1/4\). With one ratio on each side of \(1/2\), the correction is nonnegative. At the stated \(q,\kappa,B\), the exact bracket gives \(J+2(K-\nu)/3>\kappa B,\ J>\kappa B/4,\ K>\nu\), so all affine cases are covered.

The rational checks use the lower-hinge row moments from [the row verifier](verify_equilateral_tangent_slab.py) and the sparse two-variable row evaluation from [the support integrator](exact_support_loss.py). At the two stated bias brackets the exact stationary numerator \(2C_b H-C H_b\) has opposite signs. To check a rational comparison \(E(b)>0\) on a bracket \((l,h)\), clear its denominator separately and replace each numerator and denominator polynomial \(J_0(b)\) by \((1+x)^{\deg J_0}J_0((l+hx)/(1+x))\). After choosing a positive denominator at \(l\), the comparisons above have nonnegative coefficients and positive endpoint coefficients. This verifies the local and affine conditions and the exterior necessary bounds. The nonlinear exterior sufficiency of (3) requires a separate verification.

## Certified interval at activation seven tenths

The local Hessian and nonlinear exterior row comparison (3) are certified on \([0.69999,0.70001]\) with \(B=1/1024\). Here the equilateral row gain is attained by the tied symmetric model, so the aggregate bound proves \(c^*(3,2,1-q)=1/2\) throughout the interval. The cap optimum is the same equilateral value for every \(c\ge1/2\). Run from the repository root:

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.69999 0.70001 --row-efficiency --nonnegative-offset --anisotropy-compensation 1/1024 --local-bias-slope 63/50 --tilted-local --tilted-local-box 1/250 1/2000
```

The adjacent intervals \([0.70001,0.70101]\) and \([0.70101,0.70201]\) are each certified in eight adaptive rational slabs with the larger correction \(B=1/512\) and the tighter affine bound. Together these establish the plateau for \(q\in[0.69999,0.70201]\).

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.70001 0.70101 --row-efficiency --nonnegative-offset --anisotropy-compensation 1/512 --local-bias-slope 63/50 --tilted-local --tilted-local-box 3/200 1/1000 --width 1/1000
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.70101 0.70201 --row-efficiency --nonnegative-offset --anisotropy-compensation 1/512 --local-bias-slope 63/50 --tilted-local --tilted-local-box 1/100 3/1000 --width 1/1000
```

The general correction \(B p^2[(u-v)^2-\kappa(u+v-1)^2]\), with \(B=1/400\), \(\kappa=11/20\), gives the adjoining \([0.70201,0.70401]\) in four exact slabs. Its allowance in (1) is \(77/800\), below the tangent slope on the certified range. The resulting contiguous interval is \([0.69999,0.70401]\).

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.70201 0.70401 --row-efficiency --nonnegative-offset --anisotropy-compensation 1/400 --anisotropy-penalty 11/20 --local-bias-slope 63/50 --tilted-local --tilted-local-box 7/500 3/1000 --activation-polynomial --width 1/500
```

The same correction gives thirty exact adjacent slabs from \(0.70401\) through \(575193/800000=0.71899125\). The last edge through \(0.71999\) is certified in two slabs, split at \(230237/320000\), using the additional tied ratio bound seven. This joins the previously certified [row-efficiency frontier](ROW-EFFICIENCY-FRONTIER.md) at its exact left endpoint, with no gap.

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.70401 0.71999 --prefix-end 575193/800000 --row-efficiency --nonnegative-offset --anisotropy-compensation 1/400 --anisotropy-penalty 11/20 --local-bias-slope 63/50 --tilted-local --tilted-local-box 7/500 3/1000 --activation-polynomial --width 1/1000 --jobs 4
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 575193/800000 0.71999 --row-efficiency --nonnegative-offset --anisotropy-compensation 1/400 --anisotropy-penalty 11/20 --local-bias-slope 63/50 --tilted-local --tilted-local-box 7/500 3/1000 --activation-polynomial --tied-ratio-cap 7 --width 1/2000 --jobs 2
```

## Certified interval at activation thirteen twentieths

For \(\kappa=3/4\), replace the correction in (3) by \(B(d^2-\kappa m^2)\). This keeps the same first derivatives at the equilateral row. Summing the certified row inequalities now bounds the total gain by
\[
3A(q)-\left(K(q)-\frac{7\kappa B}{2\kappa-1}\right)\mathcal D.
\]
At zero deficit the sharper projector estimate again yields equality only when \(m_i=0\) for every row. The [completed-square lemma](../Formal/MAISO4RowEfficiency.lean) verifies algebraically the optimization in \(\|m\|\) used in (1).

On \([0.64999,0.65]\), the verifier uses \(B=11/2000\). It centers the bias box in tilted coordinates, checks the corrected row Hessian after clearing the efficiency denominator squared, and uses the bounded correction in the exterior and affine comparisons. This proves the unrestricted equilateral optimum throughout the interval and hence the entire frontier at every cap, with \(c^*=1/2\).

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.64999 0.65 --row-efficiency --nonnegative-offset --anisotropy-compensation 11/2000 --anisotropy-penalty 3/4 --local-bias-slope 6/5 --tilted-local --tilted-local-box 1/250 1/2000
~~~

This command accepts one rational slab. It joins the two moving-reference bands below.

## Activation-dependent coefficients

The argument is pointwise in \(q\), so \(B\) can vary affinely with activation. The local polynomial uses the exact affine formula, and the outer comparisons retain intervals for \(B(q)\). In the all-negative row near equilateral, the exterior Taylor bound can also differentiate the correction in \(q,u,v\), with the linear coefficient \(B'(q)\) included in the activation derivative.

The following command establishes the entire frontier on \([0.67499,0.67624]\) in eight accepted rational slabs.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.67499 0.67624 --row-efficiency --nonnegative-offset --anisotropy-compensation 13/4000 --anisotropy-slope=-9/100 --anisotropy-penalty 3/4 --local-bias-slope 61/50 --tilted-local --tilted-local-box 3/250 1/500 --activation-polynomial --width 1/1600 --jobs 2
~~~

## Weighting the imbalance by row efficiency

Define \(e_i=(3/2)p_i d_i\) and \(e_i^*=(3/2)s_i d_i^*\), with \(s_i=1-x_i^2\) as above. For a unit projector normal with nonnegative coordinates \(x_i\),
\[
\|e^*\|^2\le \tfrac13\|m^*\|^2.
\tag{4}
\]
Here \(\|m^*\|^2=3-X^2=\sum_{\rm cyc}(x_j-x_k)^2\). To prove (4), write \(h=\sum_i x_i^2\) and clear the homogeneous polynomial inequality to
\[
4h^3\sum_{\rm cyc}(x_j-x_k)^2-
27\sum_{\rm cyc}x_i^2(x_j^2+x_k^2)^2(x_j-x_k)^2\ge0.
\]
It is symmetric. Substitute the sorted coordinates \(a,a+b,a+b+c\) with \(a,b,c\ge0\). All 35 power coefficients are nonnegative. The verifier checks this expansion, and [Lean](../Formal/MAISO4RowEfficiency.lean) checks the normalized inequality using the same sorted coordinates. The factor \(1/3\) is sharp in the limit near \(x_1=x_2=x_3=1/\sqrt3\). Indeed, on \(\sum \dot x_i=0\), the leading quadratic terms of \(\|e^*\|^2\) and \(\|m^*\|^2\) are \(\|\dot x\|^2\) and \(3\|\dot x\|^2\), respectively.

For the defect bound, set \(\alpha=1/\sqrt3\). With the notation of (2), the perturbation of \(e_i\) is \((3/2)[p_i(w_{i,1}-w_{i,2})-\delta_i d_i^*]\), and the perturbation of \(m_i\) is \(w_{i,1}+w_{i,2}+\delta_i\). Apply Cauchy–Schwarz to these two perturbations tested against unit vectors \(\xi,\eta\), using
\[
\sum_i (w_{i,1}-w_{i,2})^2+(w_{i,1}+w_{i,2})^2+2\delta_i^2\le2\mathcal D.
\]
The squared dual coefficient for row \(i\) is
\[
\tfrac94p_i^2\xi_i^2+\alpha^2\eta_i^2
+\tfrac12(-\tfrac32 d_i^*\xi_i+\alpha\eta_i)^2 .
\]
It is at most \((9/4)\xi_i^2+(5/9)\eta_i^2\). Indeed \(p_i\le s_i\) and \((d_i^*)^2\le s_i(1-s_i)\). The diagonal coefficient of \(\xi_i^2\) is at most \(9(s_i^2+s_i)/8\), and the cross term is bounded by
\[
\tfrac{3\alpha}{2}|d_i^*\xi_i\eta_i|
\le \tfrac98(1-s_i)(2+s_i)\xi_i^2+\tfrac1{18}\eta_i^2 .
\]
The latter is Young's inequality, since \((3/4)s_i(1-s_i)\le(1-s_i)(2+s_i)/4\). Summing the dual bound proves
\[
\|e-e^*\|+\alpha\|m-m^*\|\le\sqrt{\tfrac{101}{18}\mathcal D}.
\]
Combining this estimate with (4) and completing the square yields, for \(\kappa>1/3\),
\[
\sum_i(e_i^2-\kappa m_i^2)\le
\frac{101\kappa}{18(\kappa-1/3)}\mathcal D .
\tag{5}
\]
The corresponding row correction is \(B[(9/4)p^4(u-v)^2-\kappa p^2(u+v-1)^2]\). Its negative part is bounded by \(B\min(1,2p)\) for \(\kappa\le1\), since \(|u+v-1|\le1+u^2+v^2\) and \((u+v-1)^2\le2(1+u^2+v^2)\). Thus the same affine precheck applies. The local test clears the fourth power of the efficiency denominator. If the row comparison passes and the deficit charge in (5) times \(B\) is below \(K\), the unrestricted optimum is equilateral.

On \([0.63499,0.635]\) the weighted bound certifies the full equilateral plateau with \(B=3/400\) and \(\kappa=3/5\), accepting one exact slab.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.63499 0.635 --row-efficiency --nonnegative-offset --weighted-anisotropy --anisotropy-compensation 3/400 --anisotropy-penalty 3/5 --local-bias-slope 6/5 --tilted-local --tilted-local-box 1/250 1/2000 --activation-polynomial
~~~

### Integrated local certificate at \(q=0.625\)

On \([0.62499,0.62501]\), the same weighted comparison gives the full equilateral plateau with \(B=33/4000\) and \(\kappa=29/50\). The local certificate clears the score denominators and the squared reference moment. In coordinates \(u=1/2+x+y,\ v=1/2-x+y,\ b=\beta_*(q)+y+t\), the margin polynomial has zero value and linear part at the stationary root. The checker verifies the latter by exact polynomial division by the root equation. For each homogeneous shape term \(P_d\) of degree \(d\ge2\), Euler's identity gives
\[
P_d(\xi)=\frac{\xi^\top\nabla^2P_d(\xi)\xi}{d(d-1)}.
\]
A single interval LDLᵀ check of the resulting summed quadratic matrix covers
\[
 |x|\le3/250,\qquad -3/200\le y\le1/50,\qquad |t|\le1/500.
\]
The exterior replay skips only boxes enclosed by this certified local region after enclosing the moving bias root. It accepts the entire activation interval in one exact slab.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.62499 0.62501 --row-efficiency --nonnegative-offset --weighted-anisotropy --anisotropy-compensation 33/4000 --anisotropy-penalty 29/50 --integrated-weighted-local --activation-polynomial --tied-ratio-cap 7 --width 1/50000
~~~

### Continuous extension through activation 0.635

On \([0.62501,0.63499]\) keep \(\kappa=29/50\) and let \(B(q)=33/4000-(3/40)(q-5/8)\). Its endpoints join the integrated anchor at \(0.625\) and the weighted slab ending at \(0.635\), so the exact equilateral plateau holds on \([0.62499,0.635]\).

Let \(w=q-5/8\). The stationary bias is within \(10^{-6}\) of
\[
\widehat\beta(w)=1616659/5000000+(25651/20000)w-(2/5)w^2 .
\]
Rational Bernstein coefficients certify the root tube, uniqueness in the lower chamber, \(|\partial_b K|<1\), and the affine and aggregate comparisons. The integrated Hessian covers \(|x|\le9/500\), \(-3/200\le y\le1/50\), \(|t|\le3/1000\) in the same coordinates as above. On this shape box the polynomial determining the sign of the row-gain derivative in the bias is decreasing out to \(|t|\le1/25\). Its signs at the core bias edges extend the local row inequality by monotonicity through the larger bias interval.

The exterior check bounds \(A\) from below by its value at \(\widehat\beta\), and the value of \(K\) there differs from the stationary value by at most \(10^{-6}\). The correlated activation check bounds the high-degree tail by the sum of the absolute coefficients in the rescaled activation coordinate for each slab. The outward-interval replay accepts ten slabs and checks all three reflected-atom cases up to symmetry.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py .62501 .63499 --row-efficiency --nonnegative-offset --weighted-anisotropy --anisotropy-compensation 32997/4000000 --anisotropy-slope=-3/40 --anisotropy-penalty 29/50 --integrated-weighted-local --activation-polynomial --tied-ratio-cap 7 --width 1/1000 --jobs 2
~~~

### Continuous extension through activation 0.67624

Two further bands use the same moving-root method. On \([.635,.64999]\), use the weighted imbalance with \(B(q)=3/400-2(q-.635)/15\), \(\kappa=3/5\), and the bias coordinate \(b=\beta_*+11y/10+t\). On \([.65,.67499]\), use the ordinary imbalance from (3), with \(B(q)=11/2000-3(q-.65)/50\), \(\kappa=5/8\) and \(b=\beta_*+6y/5+t\). The rational quartic bias proxies in the replay enclose the stationary root within \(10^{-6}\). The checker verifies the affine and aggregate inequalities, the local margin and the bias clamp. The two exterior comparisons accept 15 and 25 exact slabs, respectively, with all adjacent endpoints checked. This joins the certified slabs at \(.635,.65,.67499\) to give the equilateral plateau on \([.62499,.67624]\).

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_middle_activation_bridges.py weighted --jobs 2
python -B NeuralNetworkResearch/MAIS-O4/verify_middle_activation_bridges.py efficiency --jobs 2
~~~

The upper band \([.67624,.69999]\) uses the same ordinary imbalance coefficient \(B(q)=11/2000-3(q-.65)/50\), \(\kappa=5/8\), and \(b=\beta_*+5y/4+t\). Its quartic proxy and checks certify the local shape and the full exterior in 24 adjacent rational slabs. This joins the middle interval to the [higher-activation plateau](ROW-EFFICIENCY-FRONTIER.md).

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_middle_activation_bridges.py efficiency-upper --jobs 2
~~~

### A partitioned projector bound with a positive row correction

For the weighted imbalance \(e_i=(3/2)p_i d_i\), put \(\phi(p)=(3p-2)_+^8/81\). For \(\kappa>1/3\) and \(0\le\tau\le5/2\), the improved aggregate bound is
\[
\sum_i\bigl(e_i^2-\kappa m_i^2+\tau\phi(p_i)\bigr)\le
\kappa \max\left\{\frac{259/50}{\kappa-1/3},\frac{167/30}{\kappa-8/25}\right\}\mathcal D .
\]
The gain comparison uses this expression times \(B(q)\) as its correction. At the equilateral row the bonus vanishes through second order. At the perfect row it raises the target by \(\tau B(q)/81\).

To verify the aggregate bound, order the null-vector coordinates. Before normalization write them as \(x\le y\le z\) with \(x\ge0\), and let
\[
h=x^2+y^2+z^2,\quad M=(x-y)^2+(y-z)^2+(z-x)^2,\quad
W=\sum_{\rm cyc}[x(h-x^2)(y-z)]^2.
\]
The two regions are \(x\ge3(z-x)/2\) and \(x<3(z-x)/2\). Use \(\gamma=1/3\) on the first region and \(\gamma=8/25\) on the second. The needed projector inequality is \(\sum_i((e_i^*)^2+\tau\phi(s_i))\le\gamma\|m^*\|^2\). After multiplication by \(4h^8\), a sufficient polynomial bound is
\[
4\gamma h^7M-9h^4W-\frac{4\tau}{81}\big[(h-3x^2)^8+(z^2-y^2)^8\big]\ge0 .
\]
The largest coordinate has no bonus, and the middle one uses \((h-3y^2)_+\le z^2-y^2\). It suffices to test \(\tau=5/2\). The first region substitutes \(x=a+3(b+c)/2,\ y=x+b,\ z=y+c\) with \(a,b,c\ge0\). Its expanded coefficients are nonnegative, which is also checked by [the Lean near-region theorem](../Formal/MAISO4RowEfficiency.lean). In the second region normalize \(z-x=1\), and substitute \(x=3u/2,\ y=x+v,\ z=x+1\) with \(u,v\in[0,1]\). The [exact projector checker](verify_partitioned_weighted_projector.py) checks the positive Bernstein coefficients of this polynomial.

For the perturbation of the two weighted quantities, use the dual-vector estimate leading to (5) with \(\alpha^2=\gamma\). The two diagonal coefficients are bounded by \(9(s_i^2+s_i)/8\) and \(3\gamma/2\), and the squared off-diagonal coefficient by \((9\gamma/16)s_i(1-s_i)\). In the first region normalization gives \(s_i\le50/59\), so the quadratic is at most \((39/20)\xi_i^2+(16/25)\nu_i^2\). The determinant of the difference is bounded below by \(.273-.345s_i+.03s_i^2>0\). In the second region the quadratic is at most \((9/4)\xi_i^2+(5\gamma/3)\nu_i^2\), with determinant of the difference at least \((3\gamma/8)(1-s_i)^2\). The resulting norm errors are bounded by \(\sqrt{C\mathcal D}\) with \(C=259/50\) and \(167/30\), respectively. The bonus introduces no new projector error because \(p_i\le s_i\) and \(\phi\) is nondecreasing. Apply the triangle inequality to the augmented imbalance vector, then complete the square as in (5). This gives the claimed maximum of the two charges.

For the affine comparison write \(J=A-2K/3-\mu^2\), \(\sigma=K-v\), and \(G_0=J+\sigma-B(\kappa-\tau/81)\). Sufficient conditions are \(\sigma\ge0\), \(J>\kappa B/4\), \(G_0>0\), and \((3\kappa-8\tau/27)B\ge\sigma\). For \(u+v\ge1\), use \(p^2(u+v-1)^2\le1/4\). For \(u+v<1\), put \(w=\sqrt{u^2+v^2}\). The same upper bound on the squared mean holds if \(w\ge1/2\). For \(w\le1/2\), use \(1-p\le w^2\) and \((3p-2)_+^8\ge1-24(1-p)\). The affine margin is then at least
\[
G_0+2\kappa B w-\big[\kappa B+\sigma+(8\tau/27)B\big]w^2\ge G_0.
\]

### Certified continuation down to activation 0.615

On \([.616,.619]\), use \(\kappa=73/125\), \(B(q)=.00898-.12(q-.616)\), and \(\tau=5/2\). On \([.619,.62499]\), use \(\kappa=57/100\), \(B(q)=.00862-.06(q-.619)\), and \(\tau=0\). Both weighted checks use the partitioned projector estimate. The local certificates use the same integrated expansion around the moving bias as above and may discard the nonnegative bonus. The exterior check retains an outward lower bound of the bonus on each row box. Its affine comparison uses the explicit margin above.

Each production replay accepts seven exact activation slabs. The closed endpoints join the existing comparison starting at \(.62499\).

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_middle_activation_bridges.py sparse-bonus --jobs 2
python -B NeuralNetworkResearch/MAIS-O4/verify_middle_activation_bridges.py sparse-weighted --jobs 2
~~~

On \([.615,.616]\), keep the same weighted projector charges with \(\kappa=47/80\) and \(B(q)=.009045-.065(q-.615)\). Replace the eighth-power bonus by \(B(q)\tau[1-400(1-p)]_+^2/81\), where \(\tau=3\). It is zero near the equilateral row and increases the target at \(p=1\). Since it is nondecreasing, it incurs no new perturbation error when \(p_i\le s_i\).

For the sorted projector coordinates \(x\le y\le z\) above, the desired projector inequality is equivalent, after multiplication by \(4h^4\), to
\[
4\gamma h^3M-9W-\frac{4\tau}{81}h^2
\big[(h-400x^2)_+^2+(h-400y^2)_+^2\big]\ge0.
\]
The largest coordinate has no bonus. All bonuses vanish when \(x/(z-x)\ge2/25\), since \(h\le x^2+2z^2\le400x^2\) there. The case \(x=y=z\) also has zero bonus. Thus the existing near and far constants apply on these regions. On the remaining far region normalize \(z-x=1\) and substitute \(x=2u/25,\ y=x+v,\ z=x+1\). The exact checker covers \(u,v\in[0,1]\) with 38 Bernstein rectangles, using each known nonpositive hinge to omit its square. [Projector checker](verify_cutoff_weighted_projector.py)

For the affine comparison on \(0\le w\le3/80\), use \([1-400(1-p)]_+^2\ge1-800(1-p)\). The margin is at least \(G_0+2\kappa Bw-(\kappa B+\sigma+800\tau B/81)w^2\), which the replay bounds below by \(G_0>0\). On \(3/80\le w\le1/2\) with \(u+v<1\), use \(p\ge4/5\) and \(p^2(1-u-v)^2\le(1-3/80)^2\). The other affine ranges use the existing \(1/4\) mean-square bound. The local check may omit the nonnegative bonus, and the exterior check uses a guaranteed lower bound on each parameter box.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_middle_activation_bridges.py sparse-cutoff --jobs 2
~~~

The production replay covers the three closed activation slabs with endpoints \(123/200,\ 2461/4000,\ 1231/2000,\ 77/125\). A replay of the previous positive-bonus mode also covers \([.616,.6161]\).

### Balanced row correction through activation 0.61

On \([.61,.615]\) use \(\kappa=5/8\), \(B(q)=.00965-.121(q-.61)\) and \(\epsilon(q)=.001-.06(q-.61)\). Add \(\epsilon(q)(V(p)-H_1(p)-H_2(p))\) to the weighted row target, where
\[
V(p)=(50p-49)_+^2,\qquad
H_1(p)=\min(1,\max(0,5.5-10p)),\qquad
H_2(p)=\min(1,(3-50p)_+^2).
\]
The added term is zero in a neighborhood of \(p=2/3\). It has nonpositive sum whenever three efficiencies satisfy \(p_1+p_2+p_3\le2\). With no row above \(49/50\) this follows from \(H_1,H_2\ge0\). If two rows are above \(49/50\), the remaining row lies below \(1/25\) and its two charges are both one. If exactly one high row has \(p=1-\delta\), the other two sum to at most \(1+\delta\). Since \(H_1(p)+H_1(1-p)=1\) and \(H_1\) is decreasing and \(10\)-Lipschitz, these two rows give a total charge at least \(1-10\delta\). This bounds \((1-50\delta)^2\) from above for \(0\le\delta\le1/50\). Thus the correction keeps the existing aggregate projector bound.

The affine comparison retains the whole positive correction at \(p=1\) and bounds its decline near \(u=v=0\) by \(100\epsilon(q)(1-p)\). Both charges vanish on this affine subrange \(p\ge4/5\). Farther from the origin the replay pays the two charges using the loss margin. The local shape check lies entirely in the region where the correction vanishes. The exterior check uses interval lower bounds for the complete signed correction. The replay includes the exact signs and bounds at the moving bias, the affine conditions and the correction's rational thresholds.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_middle_activation_bridges.py balanced --width 1/4000 --jobs 2
~~~

The production replay closes five local activation slabs and twenty consecutive exterior slabs. The three partner-atom patterns use 8,545,958, 723,720 and 1,089,936 exterior boxes. The legacy replay on \([.62499,.624991]\) also passes.

Lean verifies the three-efficiency budget for the complete signed correction. [Lean budget](../Formal/MAISO4RowEfficiency.lean)
