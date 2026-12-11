# Dense three-feature stationary comparison outside the near-balanced band

At $S=0$, every unconstrained planar three-feature minimizer is equilateral up to orthogonal transformations, permutation and column signs with their corresponding dense bias shifts. The interval certificate below excludes global minimizers with $\max_i z_i^2\ge0.4$ for a positive unit Gram null vector $z$. The complementary directions are covered by the near-balanced theorem. Sort $w_i=z_i^2$ with $w_1\ge w_2\ge w_3$ and use $w_2=1-w_1-w_3$. [Near-balanced comparison](DENSE-NEAR-BALANCED.md)

## 1. Compact stationary domain

A candidate has loss at most the equilateral benchmark, so it has rank two, all three columns are nonzero, and after orienting the columns its off-diagonal Gram entries are negative. Put $P=I-zz^\top$, $H=G-P$, $s_i=1-w_i$, and use the centered physical biases $e_i$. Sections 4, 5 and 8 of [DENSE-TIED-PROFILE.md](DENSE-TIED-PROFILE.md) give
$$
0\preceq H\preceq \eta P,\qquad \eta=0.0872,\qquad
H z=0,\qquad 0\le H_{ii}<0.055,\qquad \operatorname{tr}H<0.124 .
$$
They also give $a_i=G_{ii}<0.937$, $-(1+a_i)/400<e_i\le0$, a positive normalized centered intercept, and a reflected threshold $B_i<0.4$ in own-coefficient-one units. The outer rectangle for $(w_1,w_3)$ is $[0.4,0.764]\times[0.118,0.3]$. The interval verifier intersects each rectangle with the ordering constraints $2w_1+w_3\ge1$ and $w_1+2w_3\le1$.

For an initial interval enclosure of $H_{ij}$, use $\|H-\eta P/2\|_{\rm op}\le\eta/2$ and its support on $z^\perp$ to obtain
$$
\frac{\eta}{2}(P_{ij}-\sqrt{s_i s_j})\le H_{ij}
 \le\frac{\eta}{2}(P_{ij}+\sqrt{s_i s_j}) .
$$
Each step also uses the linear null equations and the nonnegative principal minors of $H$. Writing $h_i=H_{ii}$, the null equations give
$$
H_{ij}=\frac{w_k h_k-w_i h_i-w_j h_j}{2z_i z_j},\qquad j\ne i,\ k\ne i,j.
$$
This yields correlated enclosures for off-coefficient ratios and for the sum of the two off magnitudes. In particular the two partner-diagonal terms in that sum cancel when $w_j=w_k$. The relative interval $[0.828,1.172]$ for the ratio of an actual normalized off coefficient to its ideal null-row value follows from the dense efficiency inequality:
$$
\left|\frac{u}{u_0}-1\right|
\le \sqrt{\frac{D(1+D/p_i)}{w_iw_j}}<0.172,\qquad u_0=\frac{z_i z_j}{s_i}.
$$
Here $D<0.000407$, $p_i>0.237$ and $w_i,w_j>0.118$. [Efficiency and null-row comparison](DENSE-SECOND-CAP.md)

## 2. Exact moment and stationarity contractions

For a row, let $u,v>0$ be the reflected normalized off coefficients, $B$ its normalized threshold, and $D_0=(B-uY-vZ)_+$. For $m=2,3$ let $J_m=\mathbb E[D_0^m]$ and put
$$
W_\ell=B_+^\ell-(B-u)_+^\ell-(B-v)_+^\ell+(B-u-v)_+^\ell .
$$
Then $J_2=W_4/(12uv)$, $J_3=W_5/(20uv)$, and the clipping saving is $S=a(a+1)J_3/3$. The own integral is exact since $B<0.4<1$. The centered residual satisfies $e=a(1+u+v)/2-aB-1/2$. Differentiating $e^2-S$ in $B$ gives $a\Theta(B)$, where
$$
\Theta(B)=2aB-a(1+u+v)+1-(a+1)J_2.
$$
At the root, $e=-(a+1)J_2/2$. The unique bias optimum and the derivative sign on either side justify interval contraction. A positive sign means the test threshold is above the minimizer. The verifier encloses the affine term and the moment term separately, using the pointwise monotonicity of $J_2$ in each partner magnitude to bound that moment by two corner evaluations. The sign contraction also checks the explicit threshold $B=1/4$ at $u=v=1/2$ and $a=767/1153$, where $J_2=1/768$.

Let $T$ be the derivative of the three savings with respect to the signed Gram entries in their own rows, at fixed centered biases. Integration over the own variable gives
$$
T_{ii}=\mathbb E\left[D_0^2\left(\frac{a+1}{2}-\frac{a+2}{3}D_0\right)\right],
\qquad
-T_{ij}=(a+1)u\,\mathbb E[Y(1-Y)D_0].
$$
The off formula follows by integration by parts in the reflected partner $Y$. The weighted moment is exactly
$$
\mathbb E[Y(1-Y)D_0]=
\frac{W_4+2((B-u)_+^4-(B-u-v)_+^4)}{24u^2v}
-\frac{W_5}{60u^3v}.
$$
One derivation is to write it as $-\partial_u J_2/2-\partial_u^2 J_3/6$ at fixed $B,v$. Both the ordinary and weighted moments are nondecreasing in $B$ and nonincreasing in each partner coefficient. The same is true of the diagonal expression, which also increases in $a$. Its integrand as a function of $D_0$ has derivative $D_0((a+1)-(a+2)D_0)\ge0$ for $D_0\le0.4$. The verifier uses these monotonicities to enclose the moment or derivative by two corner evaluations.

Write $K=(T+T^\top)/2$. At a global candidate, $Kz=\nu z$ and $H=6PKP=6(K-\nu zz^\top)$. The verifier intersects the enclosures of $\nu$ from the three eigenvector equations, the Rayleigh quotient, the trace, and the six component equations. It intersects the current state with the resulting $H$ image and the bias images $-(a+1)J_2/2$. Empty intersections exclude the null cell. The direct loss expression is
$$
L=1/12+\|H\|_F^2/12+\sum_i e_i^2-\sum_i S_i .
$$

## 3. A quadratic loss bound at a positive semidefinite center

The total clipping saving $\sum_i S_i$ is convex in the signed symmetric Gram and centered biases. Indeed before integrating, each saving is $(P_i)_-^2+2X_i(P_i)_-$ for an affine preactivation $P_i$, and both terms are convex in $P_i$ with $X_i\ge0$. The affine part of the loss is exactly quadratic. Therefore at a competitive global stationary point,
$$
L(G_c,e_c)-L(G,e)\le
\langle\nabla_G L(G,e),G_c-G\rangle
+\nabla_e L(G,e)\cdot(e_c-e)
+\|G_c-G\|_F^2/12+\|e_c-e\|^2 .
$$
The bias gradient vanishes and $\nabla_G L=(-1/6-\nu)zz^\top$. Since $|\nu|\le\|K\|_F\le3\max_i|e_i|<1/6$, the first term is nonpositive for every PSD center $G_c$. This gives a quadratic error bound for lower-bounding the candidate loss by the center loss.

The verifier takes $z_c$ from the midpoint of the two outer null coordinates and the exact normalization equation for the third coordinate. Let $P_c=I-z_cz_c^\top$ and let $H_m$ be the symmetric midpoint matrix of the current $H$ interval. The verifier checks its absolute row sums are less than one. Thus $G_c=P_c+P_cH_mP_c$ is positive semidefinite. It evaluates the affine loss exactly in interval form. Extending the own-coordinate clipping integral gives an upper bound on the center's savings even if its threshold lies above its own-coordinate endpoint. The loss bound remains valid with this lower bound on $L(G_c,e_c)$.

## 4. Replay

The verifier bisects boxes in the sorted null rectangle when their stationary images and loss bounds do not exclude all candidates. Each interval tightening preserves every competitive global stationary point in the cell. It reports an incomplete cover if its cell budget is exhausted.

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_dense_outside_balanced.cjs --cover 24000
~~~

The full replay checks 9,643 cells, makes 4,821 subdivisions and leaves no open cells. Of the excluded leaves, 35 use the direct loss bound, 4,637 use the PSD-center loss bound, 75 use Gram stationarity, 60 use the Gram constraints, and 15 are outside the sorted null simplex.

The separate probe mode checks four representative point cells, including one close to the known suboptimal isosceles branch.

## 5. The unconstrained optimum at small positive sparsity

For all sufficiently small positive $S$, every unconstrained planar three-feature optimizer is the all-negative equilateral model. Hence $c^*(3,2,S)=1/2$, and the three-feature constrained value is constant for $1/2\le c\le1$ there.

For this continuation let $q=1-S$ and $\mu=q/2$. Write the signed preactivation of a single row as
$$
a_iX_i+\gamma_i+\sum_{j\ne i}G_{ij}(X_j-\mu),
\qquad \gamma_i=b_i+\mu\sum_{j\ne i}G_{ij}.
$$
For any column sign change $G\mapsto DGD$, keep $\gamma_i$ fixed by shifting the raw bias to $\gamma_i-\mu\sum_{j\ne i}(DGD)_{ij}$. At $S=0$, reflecting a uniform partner exactly reverses its centered coefficient. Thus this raw-bias shift is an equality of tied model losses between the dense sign orbits. The positive-null orientation gives the all-negative Gram. The other orbit has one negative and two positive off-diagonal entries, up to permutation.

The common compact domain near $S=0$ makes every limit of unconstrained minimizers a dense minimizer. The equilateral trial is continuous and beats the loss of a dropped column near $S=0$, so all optimizing columns remain nonzero. Modulo orthogonal transformations and permutation, all unconstrained minimizers therefore lie near the two dense equilateral sign orbits for sufficiently small $S$. [Common compact domain](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain)

For each row define $\beta_{\mathrm{cen}}=\gamma_i/a_i$, $U=\sum_{j\ne i}|G_{ij}|/a_i$, and let $B=\beta_{\mathrm{cen}}+\mu U$ be its hypothetical all-negative normalized raw bias. At a dense equilateral optimizer $U=1$ and $\beta_{\mathrm{cen}}\in(1/8,1/4]$ by the equal-off intercept range in the near-balanced comparison, with $x=1/2$. Hence $B\in(5/8,3/4]\subset(U-1,U)$. By continuity, $U-1<B<U$ holds on every row in sufficiently small neighborhoods of both dense sign orbits for $S$ near zero. [Dense intercept range](DENSE-NEAR-BALANCED.md#1-the-row-profiles-and-their-global-intercept-range)

In those neighborhoods the product of the three off-diagonal signs is negative, so a column sign change can make all three entries negative. With centered biases fixed, the strict row sign comparison applies when $0<S<1$ and $U-1<B<U$. It decreases the loss of each affected row, while all other rows have the same loss. This comparison can replace signs one at a time within each row, and the simultaneous all-negative endpoint is the feasible tied Gram $DGD$ with the raw bias shifts above. Therefore a mixed-sign candidate has strictly higher loss than its all-negative counterpart at the same lengths and absolute correlations. [Strict centered sign comparison](SIGN-COMPARISON.md#consequence-for-simplex-sign-choices)

All nearby global optimizers thus belong to the all-negative orbit. The verified positive definite full Hessian and analytic loss chambers give a unique free stationary branch near the dense all-negative optimizer. The exact equilateral profile is stationary by permutation symmetry and the optimizing common amplitude and bias, so it is this branch. Its coherence is $1/2$, giving the stated critical cap. [Full Hessian and equilateral branch](DENSE-FIRST-CAP.md#4-the-finite-sparsity-rectangle)
