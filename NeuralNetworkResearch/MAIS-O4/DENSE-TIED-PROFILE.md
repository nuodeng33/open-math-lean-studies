# Tied bias and Gram reductions for the dense three-feature problem

At $S=0$, let $X_1,X_2,X_3$ be independent uniforms on $[0,1]$. For a positive semidefinite $3\times3$ Gram matrix $G$ of rank at most two, the loss is the sum of the three mean squared errors for predictions $(\sum_jG_{ij}X_j+b_i)_+$. Each fixed $G$ has a unique optimal bias vector. Every Gram with loss at most the dense equilateral value can be oriented to have strictly negative off-diagonal entries and a strictly positive null vector. The resulting five-dimensional Gram search still contains both the equilateral and the suboptimal isosceles stationary points. [Dense equilateral value](DENSE-FIRST-CAP.md) · [Dense isosceles point](DENSE-ISOSCELES-LOCAL.md)

## 1. Unique optimal bias for a fixed row

Reflect each partner uniform whose coefficient is negative and absorb the constant into the bias. The own input and the transformed partners remain independent. Write the score as $T-d$, where
$$
T=aX+gY+hZ,\qquad a>0,\quad g,h\ge0,\qquad M=a+g+h.
$$
The variable $T$ has no atoms because $aX$ has no atoms. Let $P(d)=\Pr(T>d)$. For $d<M$ define $R(d)=\mathbb E[T-d\mid T>d]$ and $Q(d)=\mathbb E[X\mid T>d]$. Differentiation under the bounded cube integral gives
$$
\frac{d}{dd}\mathbb E[(X-(T-d)_+)^2]=-2P(d)\,[R(d)-Q(d)].
$$

The functions $P(d)$ and $P_N(t)=\Pr(gY+hZ>t)$ are log-concave. Apply Prékopa's marginal theorem to the indicator of the intersection of the cube with the half-space defining the survival event, viewing the threshold as one of the joint variables. This also applies if one or both partner coefficients vanish. In the latter case $P_N(t)=\mathbf 1_{\{t<0\}}$. [Prékopa, *On logarithmic concave measures and functions*, Theorem 6, p. 342](https://acta.bibl.u-szeged.hu/14411/1/math_034_335-343.pdf#page=8)

For each $s\ge0$, the ratio $P(d+s)/P(d)$ is nonincreasing in $d<M$, since the increments of the concave function $\log P$ are nonincreasing on its positive support and the ratio vanishes when $d+s\ge M$. Also,
$$
R(d)=\int_0^\infty\frac{P(d+s)}{P(d)}\,ds.
$$
If $d_1<d_2<M$, the integrand at $d_1$ is strictly positive for $M-d_2<s<M-d_1$, where the integrand at $d_2$ vanishes. The finite upper endpoint therefore makes $R$ strictly decreasing.

The conditional density of $X$ is proportional to $P_N(d-a x)$ on $[0,1]$. For $d_2>d_1$, the ratio of the two densities is nondecreasing in $x$ wherever both are positive, again by decreasing increments of $\log P_N$. The support of the second density is a right subinterval of the support of the first. Hence for $y>x$, the densities satisfy $f_{d_2}(y)f_{d_1}(x)\ge f_{d_2}(x)f_{d_1}(y)$ on the full square, up to a null set. Integration against $y-x$ over $y>x$ gives $Q(d_2)\ge Q(d_1)$.

Both conditional expectations are continuous for $d<M$. For $d<0$ the whole cube is active, so $R(d)=\mathbb E[T]-d$ and $Q(d)=1/2$. As $d$ increases to $M$, $R(d)$ tends to zero and $Q(d)$ tends to one, since $X>1-(M-d)/a$ on the active event. Thus $R(d)=Q(d)$ has exactly one solution. The loss decreases strictly before it and increases strictly up to $M$ after it. The region $d\ge M$ has loss $1/3$, strictly above the minimum. These conclusions also cover $g=h=0$. If instead $a=0$ in a positive semidefinite Gram matrix, the entire row is zero and the unique optimal raw bias is $1/2$.

The minimizing bias also has positive curvature. If at least one partner coefficient is positive, $T$ has continuous density, and $Q$ is differentiable by integrating $P_N(d-a x)$ against $1$ and $x$. Write $\kappa(d)=-P'(d)/P(d)\ge0$. Concavity of $\log P$ implies $P(d+s)/P(d)\le \exp(-\kappa(d)s)$ for $s\ge0$. With the finite endpoint in the integral for $R$ this gives
$$
R'(d)=-1+\kappa(d)R(d)\le-\exp(-\kappa(d)(M-d)).
$$
Since $Q'(d)\ge0$, the bias second derivative at the root is at least $2P(d)\exp(-\kappa(d)(M-d))>0$. For $g=h=0$, direct integration over $X$ gives the root $d=(a-1)/2$ for $a\le1$ and $d=a(a-1)/(a+1)$ for $a>1$. The second derivative is $2$ for $a\le1$ and $2/a$ for $a>1$.

Write $e=\mathbb E[T-d]-1/2$ and $p=T-d$, with $p_-=\max(-p,0)$. At the minimizing threshold the bias derivative gives $\mathbb E[p_+]=\mathbb E[X\mathbf 1_{\{p>0\}}]$, hence
$$
e=-\mathbb E[(X-p)\mathbf 1_{\{p<0\}}]\le0,\qquad
d=\frac{a+g+h-1}{2}-e.
$$

## 2. Orientation and the remaining shape variables

For a Gram achieving the equilateral benchmark, the dense interval comparison gives rank two, three positive diagonal entries and
$$
p_i=\frac{G_{ii}^2}{(G^2)_{ii}}<0.881,\qquad
D=2-\sum_i p_i<0.000407.
$$
Let $G=\tau(P+E)$ with $\tau=\operatorname{tr}(G)/2$, $P=I-zz^\top$ for a unit null vector $z$, and $E$ supported on $z^\perp$ with eigenvalues $\pm\rho$ there. For $w_i=z_i^2$ and $s_i=1-w_i$, the existing efficiency bounds give $p_i\le s_i\le p_i+D$, so $w_i>0.118$. If $v_1,v_2$ are the unit eigenvectors on the plane, the overlap inequality gives
$$
\sum_i v_{1i}^2v_{2i}^2\ge
\frac{6V}{U+\sqrt{U^2-48V}},\qquad
V=\prod_iw_i,\quad U=\sum_i s_i^2.
$$
Here $U\le2$. Writing $w_i=0.118+\eta_i$ with $\eta_i\ge0$ and expanding gives $V\ge0.118^2(1-2\cdot0.118)$. Thus the overlap exceeds $0.0159$, and $D\ge4(\rho/(1+\rho))^2\sum_i v_{1i}^2v_{2i}^2$ gives $\rho<0.089$. [Efficiency and overlap inequalities](DENSE-CRITICAL-CAP.md#a-stronger-bound-near-zero-sparsity) · [Interval comparison](verify_dense_second_cap.cjs)

For $i\ne j$, support of $E$ on the plane gives $|E_{ij}|\le\rho\sqrt{s_i s_j}$, while $|P_{ij}|/\sqrt{s_i s_j}>0.118/0.882>\rho$. Every off-diagonal sign therefore agrees with the sign of $P_{ij}=-z_i z_j$. In particular every pairwise coherence exceeds $(0.118/0.882-0.089)/(1+0.089)>0.04$. At $S=0$, reflecting partner uniforms and shifting the raw biases preserves the optimized row losses when the column signs change. We can thus assume $z_i>0$ and $G_{ij}<0$ for $i\ne j$.

For fixed positive unit $z$, all such Grams have the representation
$$
G=\sum_{i<j} \omega_{ij}(e_i^{\mathrm{std}}/z_i-e_j^{\mathrm{std}}/z_j)
                  (e_i^{\mathrm{std}}/z_i-e_j^{\mathrm{std}}/z_j)^\top,
\qquad \omega_{ij}=-G_{ij}z_i z_j>0,
$$
where $e_i^{\mathrm{std}}$ is the $i$-th standard basis vector. The null equation gives $G_{ii}z_i^2=\sum_{j\ne i}\omega_{ij}$, and conversely positive edge weights give a rank-two positive semidefinite Gram with null vector $z$. This leaves two null-direction variables, two trace-normalized edge-weight variables and a common scale.

## 3. Tied scale and a quantitative penalty

For a trace-two shape $A=P+E$, use $G=\tau A$ and $b=\tau\gamma$. Define $R_i=\sum_j A_{ij}X_j+\gamma_i$, $C_i=\mathbb E[X_i(R_i)_+]$ and $H_i=\mathbb E[(R_i)_+^2]$. For a nonzero prediction the minimizing common scale is $\tau=\sum_i C_i/\sum_i H_i$, and the exact gain over the zero predictor is
$$
\frac{(\sum_i C_i)^2}{\sum_i H_i}
 =\sum_i\frac{C_i^2}{H_i}
 -\frac{\sum_{i<j}H_iH_j(C_i/H_i-C_j/H_j)^2}{\sum_iH_i}.
$$
Omit rows with $H_i=0$, including from the sums of pair terms. If all $H_i=0$, the gain is zero.

The [weighted completion of the square](../Formal/MAISO4RowEfficiency.lean) used in the common-amplitude comparison is checked in Lean.

Alternatively, normalize each row to own coefficient one and keep its actual $a_i=G_{ii}$. In the remainder of this section $C_i,H_i$ are the moments for this normalized score $X_i+u_i(Y-1/2)+v_i(Z-1/2)+\beta_i$, with the off coefficients made nonnegative by reflection. Put $F_i=C_i^2/H_i$ and let $F_i^*$ be its supremum over $\beta_i$. For every model achieving the dense equilateral benchmark,
$$
\sum_i(F_i^*-F_i)+\sum_i H_i(a_i-C_i/H_i)^2
 < \epsilon,\qquad
\epsilon=0.00002826.
$$
Indeed the left side is the excess of the tied loss over the minimum with independently profiled biases and amplitudes on its Gram shape. The latter has lower bound $1/12-0.000272$ by the dense row comparison, and the equilateral loss is below $1/12-0.000243740$. Also $F_i^*\ge1/4+p_i/12$ by affine regression and clipping, so $F_i\ge1/4+p_i/12-\epsilon>0$. This last inequality also justifies that all $H_i$ are positive here, interpreting $F_i=0$ when $H_i=0$ in the preceding excess identity. [Independent-amplitude lower bound](DENSE-SECOND-CAP.md#three-feature-bound-at-every-cap-when-s0) · [Equilateral benchmark](DENSE-FIRST-CAP.md#3-a-sharp-row-gain-bound-and-the-dense-optimum)

Let $\pi_i=\Pr(R_i>0)$ for the normalized score. On fixing the partners, write $m$ for the length of the active own interval. Its contribution to the own squared target is $(1-(1-m)^3)/3$, and its contribution to $H_i$ is at least $m^3/3$. Averaging, Jensen's inequality and Cauchy–Schwarz give
$$
F_i\le\mathbb E[X_i^2\mathbf 1_{\{R_i>0\}}]\le\frac{1-(1-\pi_i)^3}{3},
\qquad H_i\ge\frac{\pi_i^3}{3}.
$$
The efficiency bounds imply every $p_i>0.237$ and at least one $p_i>(2-0.000407)/3$. Hence every $\pi_i>0.424$, and at least one $\pi_i>0.56$. For every row $|a_i-C_i/H_i|<0.034$, and for the specified higher-efficiency row it is below $0.022$.

At a bias optimum there is also an intercept derivative bound for the independent-amplitude profile $F_i(\beta_i)$. Write $r_i=C_i/H_i$ and $m_i=\mathbb E[(R_i)_+]$. Differentiation in the normalized intercept gives $C_i'=a_i m_i$ by the tied bias equation and $H_i'=2m_i$. Hence $F_i'/(2r_i)=(a_i-r_i)m_i$, so
$$
\sum_i\left(\frac{F_i'}{2r_i}\right)^2
 \le \sum_i H_i(a_i-r_i)^2 < \epsilon .
$$
This uses Cauchy–Schwarz, $m_i^2\le H_i$, and holds in clipped rows as well. At a joint optimum the Gram scaling derivative at fixed normalized intercepts also gives $\sum_i H_i a_i(a_i-r_i)=0$.

There is an additional bias restriction for a row whose normalized score is affine on the whole cube. In that chamber
$$
H_i=(\beta_i+1/2)^2+\frac1{12p_i},\qquad
\frac14+\frac{p_i}{12}-F_i
   =\frac{p_i(\beta_i-\beta_0)^2}{12H_i},\qquad
\beta_0=\frac{1-p_i}{2p_i}.
$$
The loss gap bounds this last difference by $\epsilon$. With $r=\sqrt{12\epsilon/p_i}<1$, the triangle inequality for $\sqrt{H_i}$ gives
$$
|\beta_i-\beta_0|\le
   \frac{r}{1-r}\sqrt{\frac{3+p_i}{12p_i^2}}.
$$

## 4. Spectral equation at an unconstrained optimum

Use centered inputs in the original signed Gram, keeping the preactivation means $1/2+e_i$ as independent bias coordinates. Let $P_i$ now denote the signed preactivation in row $i$. The exact affine loss and the clipping saving in that row are
$$
L_{\mathrm{aff}}=\frac{\|I-G\|_F^2}{12}+\sum_i e_i^2,
\qquad S_i=\mathbb E[(P_i)_-^2+2X_i(P_i)_-].
$$
At the bias optima, the formula for $e_i$ from Section 1 also holds for the unreflected variables. Differentiate the savings row by row at fixed $e_i$, and write
$$
T_{ij}=-2\mathbb E[(X_i-P_i)\mathbf 1_{\{P_i<0\}}(X_j-1/2)],
\qquad K=(T+T^\top)/2.
$$
In particular $|T_{ij}|\le |e_i|$. At an unconstrained rank-two optimum, the symmetric matrix $(G-I)/6-K$ is normal to the rank-two Gram manifold. Its normal space is spanned by $zz^\top$. Therefore
$$
G-P=6PKP,\qquad Kz\ \text{is proportional to } z,\qquad
(\lambda_1(G)-1)^2+(\lambda_2(G)-1)^2\le108\sum_i e_i^2,
$$
where $\lambda_1(G),\lambda_2(G)$ are the positive eigenvalues. In the all-negative orientation, conditional on the other coordinates, $(X_i-P_i)\mathbf 1_{\{P_i<0\}}$ is nondecreasing in each $X_j$ with $j\ne i$. Its covariance with $X_j$ is nonnegative, giving $K_{ij}\le0$. Since $z>0$, the bottom eigenvalue of $K$ is the one with eigenvector $z$, by the Perron–Frobenius theorem applied to a diagonally shifted $-K$.

## 5. Competitive rows clip only below own input $2/5$

Consider any tied model with loss at most the dense equilateral benchmark. Use Section 3's normalized row score $W+\beta$, where $W=X+u(Y-1/2)+v(Z-1/2)$ and $u\ge v\ge0$. Write $B=(u+v)/2-\beta=d/a$ for the reflected threshold, $x=\sqrt{(u^2+v^2)/2}$, $p=1/(1+2x^2)$ and $F_{\mathrm{aff}}=1/4+p/12$. The candidate bounds give $p>0.237$, so $u<1.8$ and $x<1.27$. We prove $B<2/5$ in every row.

First, we need that the row gain $F(\beta)$ is nondecreasing for $\beta<0$ throughout this coefficient range. The [dense first-cap argument](DENSE-FIRST-CAP.md#appendix-a-positive-centered-offsets-suffice-in-the-dense-row-problem) proves it for $u,v\le1$ from monotonicity of $\mathbb E[X\mid W=t]/t$ for $t>0$. Here is the extension for $u>1$ and $v>0$. Put $R=(u+v)/2$, $\xi=(u-v)/2$ and $N=u(Y-1/2)+v(Z-1/2)$. Then $1/2<R\le x<1.27$. The density of $N$ is trapezoidal, with plateau $[-\xi,\xi]$. Write $\nu(t)=\mathbb E[N\mid t-1\le N\le t]$ and $m(t)=t-\nu(t)$. For $t\le1/2$, the proof uses only $\nu(t)\le0$ and the nondecreasing truncated mean. For $t\ge R$, the same proof uses only the upper endpoint being above the support, $v\le R$ and $uv\le R^2$. Both parts therefore apply. It remains to consider $1/2\le t\le R$.

- When the lower endpoint is in the negative tail and the upper one in the positive tail, put $r=R-1/2$ and $d_0=t-1/2$. The first-cap formula gives $\nu(t)=d_0(r-2d_0^2/3)/(uv-r^2-d_0^2)$. Its denominator is positive by the mass of the conditioning interval. The numerator that determines the sign of $(\nu(t)/t)'$ is
  $$
  (uv-r^2)(r/2-d_0^2-4d_0^3/3)+d_0^4/3+r(2d_0^3+d_0^2/2).
  $$
  It is nonnegative if the coefficient of $uv-r^2$ is nonnegative. Otherwise use $uv-r^2\le r+1/4$ and put $d_0=ry$ with $0\le y\le1$. After division by $r/24$, the lower bound is
  $$
  8r^3 y^4+(16r^3-8r^2)y^3-(12r^2+6r)y^2+12r+3.
  $$
  For $r\le1/2$ this is at least $3+2r(2r-1)(4r-3)\ge3$. For $1/2\le r<0.77$, drop the nonnegative quartic and cubic terms to get $-12r^2+6r+3>0$.
- If both endpoints are on the plateau, $m(t)=1/2$. An upper endpoint on the plateau with a lower endpoint strictly in the negative tail would require $t\le\xi$ and $t+\xi<1$, impossible for $t\ge1/2$.
- When the lower endpoint is on the plateau and the upper one in the positive tail, put $s=t-\xi\in[0,\min(v,1)]$ and $k=s/v$. Conditional on $W=t$, the density of $X$ is proportional to $1-(s-X)_+/v$ on $[0,1]$. Thus $m=(1/2-ks^2/6)/(1-ks/2)$. Differentiating with $v$ fixed gives
  $$
  2(1-ks/2)^2(m-tm')
    =1-k(s/2+s^2/3+t(1-s))-k^2\xi s^2/6 .
  $$
  The right side decreases with $k$. Set $k=1$ in the right side and use $2\xi+s\le u<1.8$ to bound it below by $(1-s)/10+s^2/60+s^3/12>0$.
- If both endpoints are in the positive tail, put $c=R-t\ge0$. The conditional density of $X$ is proportional to $c+X$. Hence $m\ge1/2$, $m'=1/[12(c+1/2)^2]\le1/3$, and $t<1.27$ gives $m-tm'>0$.

The formulas join continuously and exhaust the endpoint configurations. This gives nonincreasing $m(t)/t$, and for $\beta<0$ the ratio $m(t)/(t+\beta)$ is also nonincreasing on $t>-\beta$. Taking covariance with the decreasing function $1/(t+\beta)$ under the measure proportional to $(t+\beta)^2\,d\Pr_W(t)$ gives $C'/C\ge H'/(2H)$, so $F(\beta)=C^2/H$ is nondecreasing there. The zero gain region and rows with $v=0$ follow by continuity or the zero-score convention.

For the gain comparison at $\beta\ge0$, extend the negative-part moment integrals in the own coordinate from $[0,1]$ to $[0,\infty)$. Conditional on the partners let $D=B-uY-vZ$. The extensions are $D_+^3/3$ for the negative square and $D_+^3/6$ for its product with $X$. Thus if $M$ is the cube-averaged extension of the negative square, $H\ge H_0-M$ and $C\le C_0+M/2$, where $H_0=(\beta+1/2)^2+1/(12p)$ and $C_0=1/3+\beta/2$ are the unrectified moments. Integration gives
$$
M=\frac{((u+v)/2-\beta)_+^5-((u-v)/2-\beta)_+^5}{60uv}.
$$
The two other endpoint terms in the difference vanish since $\beta\ge0$. This is a secant slope of $(\sqrt{z}/2-\beta)_+^5$, up to a constant. At fixed $u^2+v^2$, its midpoint is fixed and its slope increases as either endpoint moves farther from the midpoint. This follows from convexity of the derivative of that function. The slope is maximal at $u=v=x$, so $M\le M_*=(x-\beta)_+^5/(60x^2)$. This comparison uses the extended own-coordinate moments and therefore also holds when their actual integration endpoint is cut off by $X=1$. Zero partner coefficients follow by continuity. [Secant-slope argument](DENSE-FIRST-CAP.md#2-equalizing-the-two-off-coefficients)

Assume now $B\ge2/5$. If $x\le0.17$, then $uY+vZ\le2x<2/5$. The active region is contained in the one at threshold $2/5$. Cauchy–Schwarz and the lower bound on $F$ from Section 3 would require
$$
\mathbb E[(2/5-uY-vZ)^3]\le(1-p)/4+3\epsilon.
$$
Symmetry of the two partner uniforms gives the expectation as $(2/5-R)^3+(2/5-R)x^2/2$. Since $R\le x$, this is at least $(2/5-x)^3+(2/5-x)x^2/2$, which decreases on $[0,0.17]$. Its value at $0.17$ exceeds $(1-1/(1+2\cdot0.17^2))/4+3\epsilon$, a contradiction. Thus $x>0.17$.

Now $M_*<0.035$ for $\beta\ge0$, and $H_0-M_*>0$ in the comparison below. The identity $F_{\mathrm{aff}}H_0-C_0^2=(p/12)(x^2-\beta)^2$ gives
$$
F_{\mathrm{aff}}-F(\beta)\ \ge\
\frac{(p/12)(x^2-\beta)^2-M_*(F_{\mathrm{aff}}+C_0)-M_*^2/4}
     {H_0-M_*}\qquad(\beta\ge0).
$$

If the candidate has $\beta\le0$, first use $F(\beta)\le F(0)$. At zero intercept, the last numerator is
$$
x^3\left[\frac{x}{12(1+2x^2)}-\frac{7+p}{720}-\frac{x^3}{14400}\right].
$$
On $[0.17,0.25]$, $x/(1+2x^2)>0.1607$, so the bracket exceeds $0.0021$ and $H_0<0.344$. On $[0.25,1.27]$, $x/(1+2x^2)>0.22$, the bracket exceeds $0.007$ and $H_0<0.625$. Each ratio bound follows by checking the endpoints, since the only interior critical point is a maximum. Each resulting gain deficit exceeds $\epsilon$.

If the candidate has $\beta\ge0$, then $\beta\le x-2/5$ and $x\ge2/5$. The log derivative of $(x-\beta)^5/(x^2-\beta)^2$ is
$$
\frac{2x-5x^2+3\beta}{(x-\beta)(x^2-\beta)}.
$$
For $x\ge3/5$ the numerator is at most $5x-5x^2-6/5\le0$. For $2/5\le x\le3/5$ it is at most $1/20$, while $x-\beta\ge2/5$ and $x^2-\beta\ge3/20$. Thus the ratio is at most $6/5$ times its value at $\beta=0$ on this second range, using $\beta\le1/5$ and $\exp(1/6)<6/5$.

At $\beta=0$ we have $M_* /(x^2-\beta)^2=1/(60x)$. Also $5px\ge1.5$ on $[2/5,1.27]$ by checking the endpoints. For $2/5\le x\le3/5$, we have $F_{\mathrm{aff}}+C_0+M_*/4<4/5$ and $H_0<1$, so the gain deficit exceeds $(1/2)(3/20)^2/(60\cdot3/5)>\epsilon$. For $3/5\le x<1.27$, we have $F_{\mathrm{aff}}+C_0+M_*/4<9/8$, $x^2-\beta\ge0.16$ and $H_0<9/4$. The gain deficit then exceeds $(3/8)\cdot 0.16^2/(60\cdot1.27\cdot9/4)>\epsilon$.

Both cases contradict $F\ge F_{\mathrm{aff}}-\epsilon$ from Section 3. Thus $B<2/5$. In particular at an unconstrained optimum a row clips only on $X_i<2/5$. The formula for $T_{ii}$ in Section 4 then gives $K_{ii}\ge0$. The symmetric hollow matrix formed by the off-diagonal part of $-K$ has nonnegative entries, zero trace and determinant equal to twice the product of its three upper-triangular entries. It has at most one positive eigenvalue, including when the determinant vanishes. Adding the nonnegative diagonal of $K$ to the negative of this hollow matrix shows $K$ has at most one negative eigenvalue. The positive null vector $z$ selects the bottom eigenvalue of $K$, so $PKP$ is positive semidefinite. Both positive eigenvalues of an unconstrained minimizing Gram therefore satisfy $\lambda_i(G)\ge1$.

## 6. Exact clipping expression and a sufficient convexity region

In a row with reflected physical coefficients $(a,g,h)$ and threshold $d$, put $D_0=d-gY-hZ$. Integrating the nonnegative saving over the own variable from zero to $(D_0)_+/a$ bounds the actual integral over $[0,1]$ by $(a+1)(D_0)_+^3/(3a^2)$. For $g,h>0$, integration over the partners gives
$$
S_i\le\frac{a+1}{60a^2gh}
    \big[d_+^5-(d-g)_+^5-(d-h)_+^5+(d-g-h)_+^5\big].
$$
This is exact if $d\le a$, in particular for every candidate in Section 5. Together with
$$
L_{\mathrm{aff}}=\frac1{12}+\frac{(\tau-1)^2+\tau^2\rho^2}{6}+\sum_i e_i^2,
$$
it gives a bound directly on tied parameters. The clipping formula is exact in the verified equilateral and isosceles neighborhoods. [Equilateral chamber](DENSE-FIRST-CAP.md) · [Isosceles chamber](DENSE-ISOSCELES-LOCAL.md)

A sufficient condition for strict convexity of the row loss in the physical coefficient and centered bias variables is
$$
10(1+1/a)\frac{d_+^3}{6agh}<1.
$$
For an affine score perturbation $\dot P_i$, Cauchy–Schwarz in the basis of the constant and the three centered uniforms gives
$$
\dot P_i^2\le \ell(X,Y,Z)\mathbb E[\dot P_i^2],
\qquad \ell=1+12\big((X-1/2)^2+(Y-1/2)^2+(Z-1/2)^2\big).
$$
The clipping saving has second variation $2\mathbb E[\dot P_i^2\mathbf 1_{\{P_i<0\}}]+2\mathbb E[X_i\dot P_i^2\delta(P_i)]$, where the second term denotes the integral over the hinge with the affine change-of-variable factor. This identity follows by differentiating the cube integral across the hinge, or by first conditioning on the partners and integrating in $X_i$ with coefficient $a>0$. Using $\ell\le10$ in the cube and extending the clipped volume and the hinge's own-coordinate moment to the nonnegative orthant gives the displayed criterion.

For the following region, the moments of $\ell$ give a stronger criterion. The row loss is strictly convex throughout
$$
a\ge1/2,\qquad g,h\ge(2/5)a,\qquad d\le(2/5)a .
$$
All inequalities are linear in the physical coefficients and the centered bias, since $d=(a+g+h-1)/2-e$. To see the curvature bound, when $0<B=d/a\le2/5$ put $u=g/a$, $v=h/a$ and $(b_1,b_2,b_3)=(B,B/u,B/v)$. The clipped region is the simplex $\sum_j X_j/b_j<1$ in the nonnegative orthant, contained in the cube. Its mass is $V=B b_2 b_3/6$. Under uniform measure on this simplex the normalized coordinates $X_j/b_j$ have first and second moments $1/4$ and $1/10$ by the Dirichlet$(1,1,1,1)$ formula. The hinge measure $X\delta(P_i)$ has mass $V/a$. Under this weighted hinge measure the normalized coordinates have Dirichlet$(2,1,1)$ moments, namely first and second moments $1/2$ and $3/10$ for the own coordinate and $1/4$ and $1/10$ for each partner. The two averages of $\ell$ are therefore
$$
L_0=10-3(b_1+b_2+b_3)+(6/5)(b_1^2+b_2^2+b_3^2),\qquad
L_1=10-6b_1-3(b_2+b_3)+(18/5)b_1^2+(6/5)(b_2^2+b_3^2).
$$
The saving's second variation is at most $2V(L_0+L_1/a)\mathbb E[\dot P_i^2]$. The products $V L_0$ and $V L_1$ increase with each $b_2,b_3$ for $0\le b_2,b_3\le1$, $0<B\le2/5$. For example, after removing $Bb_3/6$, the $b_2$ derivative in the hinge case is
$$
10-6B+(18/5)B^2-3b_3+(6/5)b_3^2-6b_2+(18/5)b_2^2
\ \ge\ 10-1.824-1.8-2.5>0.
$$
The volume-case derivative is at least this large. Set $b_2=b_3=5B/2$, their largest allowed values. The two products are positive constants times $B^3(10-18B+16.2B^2)$ and $B^3(10-21B+18.6B^2)$. Both increase with $B$, since the quadratics in their derivatives have negative discriminant and positive leading coefficient. At $B=2/5$ and $a=1/2$ the resulting total bound is
$$
V(L_0+L_1/a)\le (5.392+2\cdot4.576)/15=0.9696<1.
$$
The affine loss has second variation $2\mathbb E[\dot P_i^2]$, yielding strict convexity. If $d\le0$, the score is nonnegative throughout the cube and the same conclusion holds by the affine formula, including the boundary by continuity.

At fixed $z$, the edge weights in Section 2 give a linear parametrization of the Gram and the centered biases stay independent. Imposing the above inequalities in every row thus gives a convex set of edge weights and biases. The row inequalities also imply positive edge weights. The total Hessian is positive definite on this set, since any nonzero variation changes at least one physical row or centered bias.

## 7. Global optimum at fixed symmetric null direction

Fix a positive unit $z$ and minimize with $Gz=0$. If the infimum is at most the equilateral benchmark, take a minimizing sequence in a sublevel strictly below $1/12$. The individual row sublevel bounds put the sequence in the common compact Gram domain. Restricting each bias to its compact interval preserves or improves loss without changing $G$. The condition $Gz=0$ is closed, so a minimum exists. It has rank two and its off-diagonal entries are strictly negative by Section 2. The fixed-null constraint has a linear tangent space of symmetric variations $\dot G$ with $\dot Gz=0$ at this Gram. Positive definiteness on $z^\perp$ is open there, so every such variation is admissible for sufficiently small positive and negative steps. The derivative equation is $G-P=6PKP$. [Compact search domain](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain)

Suppose $0.31\le w_i=z_i^2\le0.36$ in all three coordinates. The null row inequality used in the dense row comparison gives
$$
\left\|(u,v)-\frac{z_i}{s_i}(z_j,z_k)\right\|
\le \sqrt{\frac{D}{s_i p_i}}<0.032 .
$$
Here $0.64\le s_i\le0.69$ and $p_i\ge s_i-D$. Each ideal partner coefficient is at least $0.31/0.69$, so $u,v>0.417$. At the minimizing bias, the formula for $e_i$ in Section 1 can now be integrated over the own variable exactly. Since $(B-uY-vZ)_+\le B_+<2/5$, we have
$$
|e_i|=\frac{a_i+1}{2}\mathbb E[(B-uY-vZ)_+^2]
\le\frac{(a_{\max}+1)(2/5)^4}{24(0.417)^2},
\qquad a_{\max}=\max_i a_i .
$$
The inequality integrates the partners over the nonnegative orthant. Since $\|Pe_i^{\mathrm{std}}\|_1\le s_i+\sqrt{2w_i s_i}<1.37$, the fixed-null derivative equation and $|T_{ij}|\le|e_i|$ give
$$
|a_i-s_i|\le6\|Pe_i^{\mathrm{std}}\|_1^2\max_j |e_j|
 <0.07(a_{\max}+1).
$$
Then $a_{\max}\le(0.69+0.07)/(1-0.07)$ and every $a_i\ge0.64-0.07(a_{\max}+1)>1/2$. Every global minimizer attaining the benchmark in this null-direction band therefore lies in the strict convexity region from Section 6. In particular there is at most one minimizing Gram and bias vector for each such fixed null direction.

For $z=(1,1,1)/\sqrt3$, the equilateral Gram attains the benchmark and has this null direction. It is stationary under all fixed-null variations: permutation symmetry makes the three edge-weight derivatives equal, and the optimized common scale makes their sum zero. Each bias derivative vanishes by Section 1. The equilateral Gram lies in the same strict convexity region, by the bounds above applied to this stationary point, or directly from its certified parameters. It follows that it is the unique global minimizer at this fixed null direction. The comparison over different null directions remains open. [Equilateral parameters and stationarity](DENSE-FIRST-CAP.md)

The [near-balanced comparison](DENSE-NEAR-BALANCED.md) rules out every other null direction with $\max_i z_i^2\le0.4$. The [outside-band comparison](DENSE-OUTSIDE-BALANCED.md) covers the remaining null directions and gives the unconstrained equilateral optimum at zero and sufficiently small positive sparsity.

## 8. Bias and spectrum localization

At a competitive Gram with optimized biases, write $a$ for the own coefficient and $x^2=(u^2+v^2)/2$. The efficiency bounds imply $1/4<x<1.27$. The zero-intercept comparison in Section 5 on this interval gives a gain deficit larger than $\epsilon$. Since the row gain is nondecreasing for negative intercepts, every competitive row has $\beta>0$.

For $M=(u+v)/2$, the square moment of the partner tail is
$$
J_2=\mathbb E[(M-\beta-uY-vZ)_+^2]
    =\frac{(M-\beta)_+^4-(|u-v|/2-\beta)_+^4}{12uv}.
$$
The secant argument applies here with $f(y)=(\sqrt y/2-\beta)_+^4$. Its derivative is convex, since on the positive branch $f'''(y)=3\beta(y-4\beta^2)/(16y^{5/2})\ge0$, and its second derivative joins the zero branch continuously. At fixed $x$ the largest secant slope occurs for $u=v=x$, so $J_2\le(x-\beta)_+^4/(12x^2)$. The bias equation and the shallow clipping bound give $|e|/(a+1)=J_2/2$.

The extended equalized quotient from Section 5 bounds the candidate's gain above, so it must reach at least $F_{\rm aff}-\epsilon$. For $\beta\ge x$ the bias ratio is zero. On $0\le\beta\le x$, put $t=(x-\beta)/x$, so the extended negative-square moment is $x^3t^5/60$. The [localization verifier](verify_dense_bias_localization.cjs) covers $(x,t)\in[1/4,1.27]\times[0,1]$ by checking on each box either $x^2t^4/24<1/400$ or that the extended quotient is strictly below $F_{\rm aff}-\epsilon$. It follows that $|e_i|/(a_i+1)<1/400$ in every competitive row at its optimized bias.

At an unconstrained optimum put $H=G-P\succeq0$ and $a_{\max}=\max_i a_i$. The spectral equation and $\|Pe_i^{\mathrm{std}}\|_1\le(1+\sqrt3)/2<1.37$ give
$$
0\le a_i-s_i\le 6(1.37)^2\max_j|e_j|<6(1.37)^2(a_{\max}+1)/400.
$$
Using $s_i<0.882$ first bounds $a_{\max}<0.937$. In turn $0\le a_i-s_i<0.055$ and $\|H\|_F\le18\max_j|e_j|<0.0872$. The rank-two positive semidefinite perturbation gives $\tau<1.062$ and $\rho<0.042$. The verifier checks these rational deductions as well as the 405-box bias cover.

```text
node NeuralNetworkResearch/MAIS-O4/verify_dense_bias_localization.cjs
```
