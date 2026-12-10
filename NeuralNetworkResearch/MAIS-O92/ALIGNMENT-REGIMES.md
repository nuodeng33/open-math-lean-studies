# Fourier alignment requires a finite endpoint for the single ReLU neuron

For every prime $p\ge5$, every norm-divergent ReLU trajectory whose normalized parameters converge has a mixed limiting spectrum. There is an explicit positive lower bound on the centered energy outside each individual Fourier class. This applies to every choice of Clarke trajectory. Consequently, up to a Gaussian null set, O92(1) is equivalent to asking whether convergence to a **finite pure stationary parameter** has positive probability. The reduction does not determine that probability. The argument below also specifies the step that requires ReLU and the degenerate cases $p=2,3$.

## Structural theorem for divergent trajectories

Write $R=\|(u,v,w)\|_2$. Suppose $R(t)\to\infty$ and $(u,v,w)/R\to(U,V,W)$. Center each block separately when computing purity. Then

1. $W$ has mean zero and $\|W\|^2=\|U\|^2+\|V\|^2=1/2$. The input means satisfy $\bar U=\bar V$.
2. Both input profiles are nonconstant, and their extrema obey
   $$\min U=-\max V<0,\qquad \min V=-\max U<0.$$
3. If $k=|\operatorname{argmax} W|$, then at least $p-k$ coordinates of $U$ attain its minimum. The same assertion holds for $V$.

**Proof.** At a smooth parameter let $s_{ab}=u_a+v_b$, $h_{ab}=(s_{ab})_+$, $y=a+b$, and $r_{ab}=\pi(h_{ab} w)\cdot w-w_y$, where $\pi$ denotes softmax. For the mean full-table loss $L$,

$$
 p^2\partial_{u_a}L=\sum_b {\bf1}_{s_{ab}>0}r_{ab},\quad
 p^2\partial_{v_b}L=\sum_a {\bf1}_{s_{ab}>0}r_{ab},\quad
 p^2\nabla_w L=\sum_{a,b} h_{ab}(\pi(h_{ab}w)-e_y).
$$

Summing the first two blocks separately gives equal totals. The output gradient has zero mean. Taking inner products gives $u\cdot\nabla_uL+v\cdot\nabla_vL=w\cdot\nabla_wL$, since $s_{ab}{\bf1}_{s_{ab}>0}=h_{ab}$. All three linear identities in the gradient extend to limits of smooth gradients and their convex hull at a fixed parameter. Therefore $\bar u-\bar v$, $\bar w$, and $\|u\|^2+\|v\|^2-\|w\|^2$ are conserved along every Clarke trajectory. Division by $R$ or $R^2$ proves 1. In particular $W$ is nonconstant.

The loss is nonincreasing along these trajectories. Indeed, along an absolutely continuous parameter curve, each $s_{ab}$ has zero derivative almost everywhere on its zero set. All possible kink slopes then give the same directional chain rule there; each limiting chamber gradient and each convex combination pairs with the velocity to give the derivative of the loss at almost every time. For a Clarke trajectory this gives $dL/dt=-\|\dot\theta\|^2$. Each summand of the cross-entropy is nonnegative and hence at most $p^2 L(0)$. As it is also at least $h_{ab}(\max_c w_c-w_{a+b})$, passage to the limit proves

$$
  U_a+V_b>0\quad\Longrightarrow\quad a+b\in\operatorname{argmax} W. \tag{1}
$$

If $U_a+\max V<0$, every preactivation in row $a$ is strictly negative for all sufficiently large times. Every Clarke subgradient then has zero $u_a$ component. The row parameter is constant from that time onward, so

$$
 U_a+\max V<0\quad\Longrightarrow\quad U_a=0. \tag{2}
$$

The same implication holds with rows and columns interchanged. It uses convergence of the direction, not just a convergent subsequence.

If $U\ge0$ coordinatewise, a positive entry $V_b$ would make every gate in column $b$ strictly positive in (1), forcing every label to maximize $W$. Thus $V\le0$. Equality of the two means would give $U=V=0$, contrary to 1. Consequently $\min U<0$, and by symmetry $\min V<0$. Applying (2) to a minimizing row yields $\min U+\max V\ge0$. Strict inequality would make the entire column at a maximizer of $V$ positive in (1), which is impossible. This proves the first extremum identity. The second follows by symmetry. In particular both inputs have positive maxima and are nonconstant.

Fix a maximizer $b$ of $V$. Each row with $U_a>\min U$ now satisfies $U_a+V_b>0$. The corresponding labels $a+b$ are distinct, so (1) bounds the number of these rows by $k$. Interchanging $U,V$ proves 3.  ∎

## Fourier consequence and an explicit gap

A nonconstant real sinusoid of a nonzero frequency on $C_p$ takes any particular value at most twice. A projection of the $p$ distinct unit roots onto a fixed line has that property. If the full centered direction were supported on a single Fourier class, $W$ would be such a sinusoid, so $k\le 2$. The nonconstant $U$ would be a sinusoid plus a constant, but at least $p-2\ge3$ entries would attain its minimum. This is impossible.

More quantitatively, put

$$
 d_p=\frac{4\sin^6(\pi/p)}{3p},\qquad
 \eta_p=\frac{d_p}{4p(1+d_p)}.
$$

For every nonzero real Fourier class, the fraction of total centered energy outside that class is at least $\eta_p$. This bound is conservative.

To prove it, let $x$ be a centered vector with three equal entries at distinct indices $i,j,l$. Write $x=f+g$ with $f$ its projection on the proposed class. Put $f_a=A\cos(2\pi\zeta a/p)+B\sin(2\pi\zeta a/p)$ and $q_a=(\cos(2\pi\zeta a/p),\sin(2\pi\zeta a/p))$. The matrix with rows $q_j-q_i,q_l-q_i$ has largest singular value at most $2\sqrt2$. Its absolute determinant is four times the product of the three absolute half-angle sines for the pairwise differences, hence is at least $4\sin^3(\pi/p)$. Its smallest singular value is at least $\sqrt2\sin^3(\pi/p)$. The two differences of $f$ equal the negatives of the corresponding differences of $g$; the map taking those two differences has norm $\sqrt3$. Since $\|f\|^2=p(A^2+B^2)/2$, this gives $\|g\|^2\ge d_p\|f\|^2$, or $\|g\|^2\ge d_p\|x\|^2/(1+d_p)$.

When $k\ge3$, apply this estimate to $W$, whose squared norm is $1/2$. When $k\le2$, apply it to both centered inputs, each of which has three equal entries by part 3. The two inputs have a common range $D>0$ by part 2 and each has both signs. Thus $1/2=\|U\|^2+\|V\|^2\le 2pD^2$. The squared centered norm of each input is at least $D^2/2$ by using a minimum and a maximum coordinate. Together the inputs have centered squared norm at least $D^2\ge1/(4p)$. The total centered energy of the unit direction is at most one, which proves the claimed fraction in both cases.

## Reduction to finite endpoints

For independent Gaussians of any scale $\tau>0$, the conserved mean $\bar w(0)$ is nonzero almost surely, also conditional on initial activity. If the normalized trajectory converges, $\bar w(0)/R(t)$ has a limit. A zero limit forces $R(t)\to\infty$. A nonzero limit forces $R(t)$ to converge to a finite positive number, and the parameters themselves then converge. Every finite limit is Clarke critical. Otherwise upper semicontinuity of the compact convex Clarke subdifferential supplies a fixed direction whose pairing with every nearby subgradient is bounded below by a positive constant. The flow's displacement in that direction would exclude convergence.

### Pure endpoints with all gates strictly active have zero Gaussian basin

Suppose $p\ge5$. In the all-active chamber, set $x=(u,v)$ and $z=w-\bar w{\bf1}$. With $\mu(h,z)=z\cdot\pi(hz)$, the row equation is $p^2\dot u_a=-\sum_b\mu(h_{ab},z)$ and the column equation has the analogous form. The correct-label terms sum to zero separately in each row and column. For $h>0$, $\mu(h,z)=\int_0^h\operatorname{Var}_{\pi(sz)}(z)\,ds\ge0$, strictly if $z\ne0$. Thus every input coordinate is nonincreasing in this chamber. If the flow is inside it at time $t$, it was inside from time zero. Indeed, going backwards in the connected time interval of strict full activity, every preactivation is bounded below by its strictly positive value at $t$, so the interval cannot have a boundary of first entry. If the endpoint is strictly all-active, it therefore comes from smooth flow throughout. The stationary condition on a row also forces $z=0$ at that endpoint.

We give the local measure argument because a lower-dimensional family of endpoints can in general attract positive measure. Fix a strictly all-active input $x_*$ and use a small compact box surrounding it inside this chamber. Write the reduced field as $(F(x,z),G(x,z))$ on the centered output space. The output correct-label term cancels because $\sum_a h_{a,c-a}$ is independent of $c$. Hence $p^2G=-\sum_{ab}h_{ab}(\pi(h_{ab}z)-{\bf1}/p)$. Taylor expansion on the box gives

$$
 F=O(|z|^2),\qquad G=-a(x)z+O(|z|^2),\qquad
 a(x)=p^{-3}\sum_{a,b}h_{ab}^2>0.
$$

Smoothness gives $F_x=O(|z|^2)$, $F_z=O(|z|)$, $G_x=O(|z|)$, and $G_z=-a(x)I+O(|z|)$. Uniformly on a smaller convex input box and for $|z_0|\le\epsilon$ sufficiently small, norm differentiation gives $|z(t)|\le\epsilon e^{-ct}$ for some $c>0$. Integrating $F$ bounds the input displacement by $C\epsilon^2$, so the whole neighborhood stays inside the larger box.

For fixed $z_0$, differentiate with respect to $x_0$, writing $X(t)=D_{x_0}x(t)$ and $Z(t)=D_{x_0}z(t)$. Initially $X=I$, $Z=0$. On every finite interval the negative symmetric part of $G_z$ gives a propagator bounded by $e^{-c(t-s)}$ for the $Z$ equation. Variation of constants and the preceding derivative bounds give

$$
 \sup_{s\le t}|Z(s)|\le C\epsilon\sup_{s\le t}|X(s)|,\qquad
 \sup_{s\le t}|X(s)-I|\le C'\epsilon^2\sup_{s\le t}|X(s)|.
$$

For the second inequality integrate $\dot X=F_xX+F_zZ$, using the integrability of $e^{-ct}$. Choosing $\epsilon$ smaller makes $\sup_t|X(t)-I|<1/2$. Thus on that convex input box the map $x_0\mapsto x(t)$ differs from the identity by a Lipschitz function with constant $<1/2$, uniformly in $t$. The limit $x_\infty$ exists by integrability of $F$, and its map obeys the same bound. In particular its inverse on its image is Lipschitz.

At $z_\infty=0$ the pure inputs are contained in the finite union, over frequencies, of $(\operatorname{span}({\bf1},\cos_\zeta,\sin_\zeta))^2$. These linear subspaces have dimension six in $\mathbb R^{2p}$. For fixed $z_0$ their inverse images under the limiting input map have Lebesgue measure zero. Fubini gives a null set in the full neighborhood, including the independent, dynamically irrelevant output mean. Cover the strictly all-active stationary manifold by countably many such open neighborhoods. Any trajectory converging to a strictly all-active pure endpoint eventually enters one of them at an integer time. The smooth flow map up to that time is a local diffeomorphism on the open set of trajectories that stay strictly all-active on the finite interval. Its inverse preserves null sets locally. Countable pullback and Gaussian absolute continuity prove the assertion for every Clarke selection.

A finite endpoint with every preactivation strictly negative also cannot arise from an initially active state. Once inside that open chamber the vector field vanishes, and local backwards uniqueness there prevents entry. Hence the finite stationary cases left by these results contain a boundary gate or contain both strictly positive and strictly negative gates.

### Two pure nonconstant inputs preclude a uniform stationary output in mixed gates

Fix $p\ge5$ and a nonzero frequency $\zeta$. Let $u_a$ and $v_b$ both be nonconstant sinusoids of this frequency plus arbitrary constants. For $h_{ab}=\sigma(u_a+v_b)$ define

$$
 H_\zeta=\sum_{a,b} h_{ab} e^{2\pi i\zeta(a+b)/p}.
$$

For softplus, $H_\zeta\ne0$. For ReLU, $H_\zeta\ne0$ whenever some preactivation is strictly positive and another is strictly negative. At a constant output block $w$, stationarity requires every diagonal gate sum $\sum_a h_{a,c-a}$ to be independent of $c$, so either conclusion rules out such a stationary parameter. This includes nonsmooth ReLU parameters because the output component of every Clarke subgradient equals the ordinary output gradient.

To see the claim, put $\xi_a=2\pi\zeta a/p$ and write $u_a=m+A\cos(\xi_a-\phi)$, $A>0$. For a threshold $s$, set $P_u(s)=\sum_{u_a>s} e^{i\xi_a}$. For $\min u<s<\max u$ the superlevel set comprises $j$ consecutive roots of the $p$th roots of unity, $1\le j\le p-1$. Their sum has magnitude $\sin(j\pi/p)/\sin(\pi/p)>0$ and points in the direction of the midpoint of the discrete arc. The continuous superlevel arc is centered at $\phi$. Its two endpoints differ from the corresponding extreme included grid angles by at most one grid spacing, so its midpoint and the discrete midpoint differ by at most $\pi/p$. This holds also if the arc wraps past angle zero, by lifting it to the line. Define $P_v(t)$ in the same way for the second phase $\psi$. Every nonzero product $P_u(s)P_v(t)$ has a strictly positive projection on angle $\phi+\psi$ because its angular error is at most $2\pi/p<\pi/2$.

For softplus, subtract the row-only and column-only terms in the fundamental theorem of calculus on $[\min u,u_a]\times[\min v,v_b]$. Such terms have zero coefficient in $H_\zeta$. The result is

$$
 H_\zeta=\int_{\min u}^{\max u}\int_{\min v}^{\max v}
 \sigma_\beta''(s+t)P_u(s)P_v(t)\,dt\,ds.
$$

The kernel is strictly positive throughout, and the rectangle has positive area. For ReLU, integrating its step derivative first gives

$$
 H_\zeta=\int_{\min u}^{\max u}P_u(s)P_v(-s)\,ds .
$$

Here $P_v=0$ when the superlevel set is empty or the entire group. Strict mixed signs mean exactly that $(\min u,\max u)$ and $(-\max v,-\min v)$ overlap in a nonempty open interval. On this interval the product has strictly positive projection, while it vanishes elsewhere except possibly at the endpoints. This proves both claims.

## Small primes and softplus

For $p=2,3$ there is only one nontrivial real Fourier class and every direction with positive centered energy is pure. For example, an open all-active region with a finite nonconstant limit yields positive alignment probability at these primes: take $u$ near a nonconstant vector strictly inside $(1,2)^p$, $v\in(1,2)^p$, and the range of $w$ sufficiently small. The full-activity estimates in the [finite-endpoint proof](PROOF.md) are valid for both primes: the displacement of every input coordinate is at most $3(\max w(0)-\min w(0))^2/2$. Choose this below half the initial $u$ range to retain a nonconstant input at the limit. This observation does not address the multi-frequency case.

For softplus, the two linear mean invariants and the bounded-loss condition (1) still hold whenever $R\to\infty$ and the direction converges. In fact $\sigma_\beta(Rs)/R\to s_+$, uniformly in $s$, as $0\le\sigma_\beta(x)-x_+\le (\log2)/\beta$. The homogeneous norm balance uses $s\sigma'(s)=\sigma(s)$, which fails for softplus. A strictly negative limiting row can also keep moving. Small slopes alone do not imply finite total displacement over infinite time. These differences prevent the ReLU proof from establishing O92(4). The [softplus saddle analysis](SOFTPLUS-SADDLES.md) already excludes Gaussian attraction to finite uniform stationary parameters with a nonconstant input.

## Source comparison

The published [O60 counterexample](https://arxiv.org/abs/2608.04451) and [issue 1](https://github.com/Math-for-AI-Safety/MAIS/issues/1) construct particular open sets with mixed endpoints, including a divergent one-entry memorization regime. The necessary extremum and multiplicity conditions above apply to every norm-divergent trajectory with a limiting direction. The [O92 statement](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O92.md) asks about the Gaussian probability across all regimes. The [controlled-initialization analysis of He et al.](https://arxiv.org/abs/2602.16849) studies Fourier leakage near prescribed initial Fourier features; it does not supply a positive-measure pure finite-endpoint basin for this one-neuron problem.
