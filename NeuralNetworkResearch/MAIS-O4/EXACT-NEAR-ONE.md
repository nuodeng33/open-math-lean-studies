# Exact local branch of the three-feature O4 frontier near cap one

Fix a sufficiently small positive $q=1-S$, with $m=3$ and $n=2$. The [nonanalytic endpoint theorem](FIXED-SPARSITY-NONANALYTIC-ENDPOINT.md) identifies the unique leading scaled optimizer near $c=1$. For this fixed $q$, all optimizers at $c<1$ sufficiently close to $1$ in fact lie on one analytic branch in $\delta=\arccos c$, up to permutations and orthogonal maps. The pair angles are exactly $\alpha=\beta=-\delta/2$, the pair lengths and biases are equal, and the absolute inner product of the unit pair directions is exactly $c$. Four explicit stationary equations give the value on this interval. The interval can depend on $q$.

## Analytic rescaling and active cap

Use the scaled coordinates in the [endpoint proof](FIXED-SPARSITY-NONANALYTIC-ENDPOINT.md#2-the-quadratic-problem), including the centered pair intercepts $\widehat b_i$. Denote the scaled tuple by $w=(p,z_1,z_2,u,b)$, and its unique leading optimizer by $w_0$. There $p=0$, $z_1=z_2=-1/2$, and $b>0$ is of order $q^2$. The endpoint proof gives convergence of scaled minimizers to $w_0$. This applies to all minimizers: the [deletion inequality](ATTAINMENT-AND-PLANAR-JUMPS.md) strictly improves any column outside the stated length bound; an excessively positive bias can be decreased for strict improvement since all targets are at most one; and a bias below the lower bound makes an identically zero row and costs $q/3$, more than the optimal loss near $c=1$ for small $q$. Thus all minimizers can be kept in the common compact domain used in the localization.

Let $L_\delta(w)$ denote the actual risk. Near $w_0$ each pair-to-singleton Gram entry is $g_{i3}=-\delta h_i(\delta,w)$, where $h_i$ is analytic through $\delta=0$ and $h_i(0,w_0)=\sqrt A/2>0$. This follows by extending $\sin(\delta z_i)/\delta$, with positive square roots for the lengths. We may work with $0<b<\min(h_1,h_2)$ throughout this neighborhood. Two formulas give an analytic extension of the expression for $L_\delta$ on the physical side $\delta>0$.

- The pair core row risk is analytic in its parameters and intercept in the chamber $0<z<k$, $z-k>-a$, where $a$ is the own squared length and $-k$ is the partner entry. At the endpoint the bias is positive and these inequalities remain strict for all nuisance inputs for small $\delta$. The exact row formula below is polynomial in the intercept with rational coefficients in $a,k$. Integrating its affine intercept substitution over the nuisance input preserves analyticity.
- Write the singleton intercept as $\delta Z$, with $Z=b-h_1 X_1-h_2 X_2$. For $j=2,3$ its positive-part moments are
  $$
  \mathbb E(Z_+)^j=S^2 b^j+
       \frac{Sq b^{j+1}}{j+1}(1/h_1+1/h_2)
       +\frac{q^2 b^{j+2}}{(j+1)(j+2)h_1h_2}.
  $$
  In the two-active case the positive region is a triangle below the upper boundaries of the unit square, by $b<\min(h_1,h_2)$. Unconditional moments are polynomials. Using the own-uniform clipped risk formula with $\delta Z$ gives an analytic expression for the singleton risk, with a factor $\delta^2$.

For all nearby scaled parameters the analytic expression at $\delta=0$ is $P_q(1)$ and its first $\delta$ derivative vanishes. In the pair, displacement of lengths and centered intercepts is along a stationary endpoint, the nuisance intercept is centered, and the internal angle enters the Gram matrix at order two. The singleton risk has its factor $\delta^2$. Thus $\mathcal F(\delta,w)=(L_\delta(w)-P_q(1))/\delta^2$ extends analytically with $\mathcal F(0,w)=Q_q(w)$.

Only the angular constraint $g(w)=-z_1-z_2\ge1$ is relevant near $w_0$. The gradient of $Q_q$ at $w_0$ is a multiple of $\nabla g$. By two-homogeneity and $g(w_0)=1$, the multiplier is $2Q_q(w_0)>0$. The gradient of the scaled objective therefore remains nonzero nearby, so a near-endpoint optimizer cannot be strictly feasible in this constraint. On the affine boundary $g=1$, the Hessian of $Q_q$ is positive definite. Indeed the restored pair Hessian is positive definite in $p$, the pair angle quadratic form is positive definite in $z$ at small $q$, and when $z=0$ the singleton own-uniform square is positive definite in $(u,b)$. The remaining target-zero contribution is convex and smooth here. The analytic implicit function theorem for restricted stationarity gives a unique analytic branch near $w_0$. Every actual global optimizer is near $w_0$ in these coordinates and hence lies on the branch. Exchanging the pair labels while reflecting the first basis direction preserves the constraint and objective. Uniqueness then forces $z_1=z_2=-1/2$ and equality of the pair lengths and centered intercepts, hence also of their physical biases.

The endpoint value consequently has a convergent expansion in the angle on a one-sided interval. After passage to $c$, this is a convergent expansion in $\sqrt{1-c}$, whose nonzero $3/2$ coefficient excludes analytic extension as a function of $c$.

## Explicit risk at the minimizing geometry

Put $r=\sqrt{(1-c)/2}=\sin(\delta/2)$. Let $a,e$ be the common pair squared length and the singleton squared length, and let $\beta,d$ be the common centered pair intercept and physical singleton intercept. Set $h=\sqrt{ae}\,r$, $k=ac$. For a pair row the risk at intercept $z$ is
$$
\begin{aligned}
R(a,k,z)={}&S^2z^2+\frac{Sq\,z^3}{3k}
  +Sq\left(\frac{(a-1)^2}{3}+(a-1)z+z^2\right)\\
&+q^2\left[\frac{(a-1)^2}{3}+(a-1)(z-k/2)+z^2-zk+k^2/3
  -\frac{(a+1)(z-k)^4}{12a^2k}\right].
\end{aligned}
$$
The final term integrates the own-uniform clipping correction over the partner interval $y>z/k$; the chamber conditions are as given above.

Put $Y=d-h(X_1+X_2)$. The singleton risk is
$$
T(e,h,d)=S\,\mathbb E(Y_+)^2+
q\left[\frac{(e-1)^2}{3}+(e-1)\mathbb EY+\mathbb EY^2
+\frac{e+1}{3e^2}\left(\mathbb EY^3-\mathbb E(Y_+)^3\right)\right].
$$
Here $0<d<h$ on the branch, and its moment formulas are those above with equal coefficients and intercept $d$. The exact frontier on the near-one interval is the value
$$
2\,\mathbb E_{X_3} R(a,k,\beta-h(X_3-\mu))+T(e,h,d)
$$
at its stationary branch in $(a,e,\beta,d)$, where $\mu=q/2$. The four stationary equations determine this branch uniquely near the specified scaled optimizer. The pair expectation integrates a polynomial in the intercept and the singleton moments are explicit. Thus the prescription uses finite polynomial moments and the unique local roots of the stationary equations.
