# Scalar comparison near the equilateral projector

Fix \(0.967\le q\le1\), let \(\mu=q/2\), \(S=1-q\), and write \(V=q/3-\mu^2\). Consider a rank-two tied Gram with positive diagonal and arbitrary biases. For a unit null vector \(z\), put \(w_i=z_i^2\), \(s_i=1-w_i\), and \(p_i=G_{ii}^2/(G^2)_{ii}\). Under the two bounds
\[
\max_i w_i\le0.35,\qquad D=2-\sum_i p_i\le0.003,
\]
the common-length all-negative equilateral Gram with equal biases is optimal in this region. It is unique for \(q<1\). At \(q=1\), sign flips preserve the loss after adjusting the raw biases to keep the centered intercepts fixed, and these are the only additional optima. This near comparison needs no stationary equations for the Gram. A global result still requires localization and a separate exterior comparison.

## Signs and offsets

Use the normalized row score \(X+\beta+Z\), where \(Z\) is the centered sum of the two signed partner terms with magnitudes \(u\ge v>0\). Write \(p=1/(1+u^2+v^2)\) and \(d=u-v\). The geometry proved below gives \(0.647\le p\le0.70\), \(0\le d\le0.162\) and a feasible all-negative orientation. Put \(h=0.425\). Since \(|Z|\le(1-\mu)\sqrt{2(1/0.647-1)}<1-h\), every \(\beta\ge-h\) satisfies the [centered sign comparison](SIGN-COMPARISON.md). We can bound each such row by its all-negative gain. At the equilateral solution the reflected clipping threshold is strictly positive, giving strict sign preference for \(q<1\).

For \(\beta\le-h\) the output is zero whenever \(X\le x=h-Z\). This costs at least \(q\mathbb E[x_+^3]/3\) since \(x<1\). On the support of \(x\),
\[
x_+^3\ge h^3+3h^2(x-h)+0.65(x-h)^2.
\]
For \(x\ge0\) the difference factors as \((x-h)^2(x+2h-0.65)\). For \(x\le0\) the right side is convex and negative at both endpoints of the enclosing interval. Thus the cost is at least \(q[h^3+0.65V(1/p-1)]/3>V(1-p)\), the affine row loss. This holds for all signs.

For \(-h\le\beta\le0\), write \(\ell=(1-\mu)(u+v)-\beta\) and \(J_n=\mathbb E[(\ell-uY_1-vY_2)_+^n]\), where the two independent reflected partners have law \(q\,\mathrm{Unif}[0,1]+S\delta_1\). Replacing both by uniforms and integrating over the full positive quadrant gives \(J_n\le\ell^{n+2}/((n+1)(n+2)uv)\). With the moments defined below, \(C_0=C-N>0\), and \(\gamma=\beta-\mu(1/p-1)\), the verifier checks
\[
C^2-F_0H=F_0M+2C_0N+N^2-Vp\gamma^2<0,\qquad F_0=\mu^2+Vp.
\]
Both negative-offset ranges therefore have gain below \(F_0\). The positive affine intercept \(\beta=\mu(1/p-1)\) attains at least \(F_0\) after clipping, since replacing negative predictions by zero cannot increase squared error.

## A signed bound on the off-coefficient derivative

Put \(y=u+v=\sqrt{2/p-2-d^2}\). Let \(\Phi(p,d)\) be the independently optimized gain \(C^2/H\) over nonnegative centered intercepts \(\beta\). The [row root test](verify_tied_three_feature_projection.cjs) and [scalar verifier](verify_tied_three_feature_scalar.cjs) give, on \(0.647\le p\le0.70\), \(0\le d\le0.162\),
\[
\Phi_p>k=0.07,\qquad \Phi_d\le-2b d,\qquad b=0.000175.
\]

In detail, the root test isolates the optimum in the shift \(\gamma=\beta-\mu(1/p-1)\) between \(-0.04\) and \(0\). Below the bracket it checks either positive derivative or a gain below the affine reference \(F_0=\mu^2+Vp\). Above the bracket the derivative has the sign of \(-V\gamma\) minus nonnegative clipping terms. Within the bracket its sign function is strictly decreasing and changes sign. The maximizing threshold satisfies \(0<\ell=(1-\mu)y-\beta<v\). There the moments are
\[
J_n=\frac{q^2\ell^{n+2}}{(n+1)(n+2)uv},\quad
N=qJ_3/6,\quad M=2N+SJ_2,\quad
C=V+\mu(\mu+\beta)+N,\quad H=V/p+(\mu+\beta)^2-M.
\]
At the root the intercept derivative vanishes, so the other derivatives can hold \(\beta\) fixed. Set \(a=C/H\) and
\[
L_n(c)=J_n\left(\frac c{uv}-\frac{(n+2)(1-\mu)}{\ell y}\right),\qquad
T(c)=\frac{q a(1+a)}3 L_3(c)+S a^2 L_2(c).
\]
Since \(uv=(1/p-1-d^2)/2\), we have \(\Phi_d=d T(1)\) and \(\Phi_p=(V a^2+T(1/2))/p^2\). The verifier bounds \(T(1)\) from above, including its continuous value at \(d=0\).

## A one-dimensional curvature bound

Define \(P(s)=\Phi(s,0)-\mu^2-Vs\). The table gives certified upper bounds on \(P''/2\). All four intervals use the full activation range.

| Efficiency interval | Upper bound | Boxes checked |
| --- | ---: | ---: |
| \([159/240,0.70]\) | 0.000135 | 4,039 |
| \([158/240,159/240]\) | 0.000220 | 1,659 |
| \([157/240,158/240]\) | 0.000300 | 1,787 |
| \([0.65,157/240]\) | 0.000380 | 1,899 |

For the derivative calculation use \(y=\sqrt{2/s-2}\), \(t=s\gamma\) and \(F_0=\mu^2+Vs\). Before profiling, the premium \(U=C^2/H-F_0\) simplifies to
\[
U(y,\gamma)=\frac{F_0s^2M+2(F_0+\mu t)sN+(sN)^2-Vs t^2}
{Vs+(\mu+t)^2-s^2M}.
\]
The root satisfies \(U_\gamma=0\) and the verifier checks \(U_{\gamma\gamma}<0\). Implicit differentiation and the change of variable give
\[
P''(s)=\frac{U_{yy}-U_{y\gamma}^2/U_{\gamma\gamma}+(2sy-1/y)U_y}{s^4 y^2}.
\]
Integrate from \(s_0=2/3\) toward \(s\) in four equal steps. For \(s\le s_0\) the \(i\)-th step lies in the first \(i\) table intervals, whose bounds increase. For \(s\ge s_0\) the first bound applies throughout. Integrating the weight \(2(1-r)\) over the four quarters of \(0\le r\le1\) gives weights \((7,5,3,1)/16\). Thus
\[
P(s)\le P(s_0)+P'(s_0)(s-s_0)+0.0002078125(s-s_0)^2.
\]

## Summing the rows

Let \(d_i^*\) denote the imbalance in the normalized row of \(I-zz^\top\). As in the [projector comparison](TIED-PROJECTOR-SLAB-Q979.md), \(\delta_i=s_i-p_i\ge0\), \(\sum_i\delta_i=D\) and
\[
(d_i-d_i^*)^2\le\frac{2\delta_i}{s_ip_i},\qquad
(d_i^*)^2=\frac{w_i(w_j-w_k)^2}{s_i^2(\sqrt{w_j}+\sqrt{w_k})^2}.
\]
Here \(0.30\le w_i\le0.35\), \(0.65\le s_i\le0.70\), \(p_i\ge0.647\). Choose column signs making \(z_i>0\). The squared normalized row distance to the projector is \(\delta_i/(s_i p_i)\), since both rows lie in \(z^\perp\), have own coordinate one, and their difference is orthogonal to the projector row. The distance is below \(0.30/0.70\), a lower bound for every normalized off magnitude of the projector. Thus this orientation is all-negative. Substitution into the two estimates gives \(d_i<0.162\). Integrating the signed derivatives and completing the square gives
\[
\Phi(p_i,d_i)\le\Phi(s_i,0)-k\delta_i-bd_i^2
\le\Phi(s_i,0)-\frac{b}{1+2b/(k\cdot0.65\cdot0.647)}(d_i^*)^2.
\]
The summed penalty is at least
\[
\frac{b}{1+2b/(k\cdot0.65\cdot0.647)}
\frac{3\cdot0.30}{4\cdot0.35\cdot0.70^2}
\sum_i(w_i-1/3)^2.
\]
The coefficient exceeds \(0.000226894\). This dominates the tangent excess, since \(\sum_i(s_i-2/3)=0\) and \((s_i-2/3)^2=(w_i-1/3)^2\). A nonequilateral null direction therefore loses strictly. At the equilateral null direction the first row bound is strict relative to \(\Phi(s_i,0)\) whenever \(\delta_i>0\). Equality requires every normalized row to be the corresponding projector row. Symmetry fixes a common scale, and the identical positive optimal amplitudes and unique intercept roots are jointly attainable.

## Replay

Run from the repository root.

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_tied_three_feature_scalar.cjs
~~~

The negative-offset cover checks 1,451 boxes and the signed derivative cover checks 853. All six covers finish with zero open boxes.
