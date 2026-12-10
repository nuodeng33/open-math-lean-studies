# Exact equilateral plateau near the dense end of the planar frontier

There are $S_0>0$ and $\varepsilon>0$ such that for
$$
0<S<S_0,\qquad \frac12\le c\le\frac12+\varepsilon ,
$$
every three-feature planar optimizer is the oriented regular triangle with common length and bias, up to permutation and orthogonal transformation. Its exact loss is the [equilateral profile](EQUILATERAL-ALL-SPARSITIES.md). Taking $\varepsilon<1/\sqrt2-1/2$, the five-feature frontier on the same rectangle adds $2v$ for the two dropped features. This gives an exact finite-sparsity plateau at the dense end.

The proof starts at $S=0$, where the three coordinates are independent uniforms. At cap $1/2$ that limiting problem has an exact equilateral solution. At $S=0$ the column sign choices give the same optimized value after bias shifts. The order-$S^2$ comparison selects the all-negative signed Gram matrix for positive small $S$.

## 1. Length ratios at the dense packing cap

At cap $1/2$ the [simplex packing bound](SIMPLEX-JUMPS.md#the-first-packing-jump-at-every-sparsity) forces any three nonzero columns to have absolute normalized correlations $1/2$. The centered affine equilateral trial has dense loss $1/12-1/4608$, so a global optimizer cannot drop a column.

For a dense row with one other uniform input of normalized coefficient $z$, the [two-input gain bound](DENSE-CRITICAL-CAP.md#2-a-lower-bound-for-a-collinear-pair) implies
$$
L_{\rm row}\ge\frac{1}{12}\frac{z^2}{1+z^2}-10^{-4}.
$$
This holds with arbitrary nonnegative output scale and intercept, also for $z>1$ by swapping which variate is the larger score coefficient. Signs of other uniform inputs can be reflected with a matching bias shift. When there are two independent other inputs with coefficients $u,v>0$, conditioning on one gives the same bound with the other coefficient. Alternatively, condition on the difference of the two off-target uniforms. Given the difference, their common remaining uniform interval has length $T=1-|Y-Z|$ and the row sees coefficient magnitude $(u+v)T$. Since $T$ has density $2t$ on $[0,1]$, this yields
$$
L_{\rm row}\ge\frac1{12}\left(1-\frac{\log(1+(u+v)^2)}{(u+v)^2}\right)-10^{-4}.
$$

Normalize the largest squared length to one and write the other two relative squared lengths as $r^2,s^2$ with $0<s\le r\le1$. The normalized off coefficients in the three row profiles are $(r,s)/2$, $(1,s)/(2r)$ and $(1,r)/(2s)$. For $s\le1/2$, the [exact verifier](verify_dense_first_cap.py) proves that the sum of the three row bounds, taking the larger bound in each row, exceeds $1.0015/12-3\cdot10^{-4}$. It checks two-dimensional rectangles in $(r,s)$ using monotonicity in each bound's scalar coefficient and an upper rational series for the logarithm. This lower bound exceeds $1/12-1/4608$. Thus every dense optimizer at the cap has all squared length ratios strictly below four, and both normalized off coefficients in every row are at most one.

## 2. Equalizing the two off coefficients

Reflect the off-target uniforms as needed and write the normalized row score as $T+\beta$, where
$$
T=X+N,\qquad N=u(Y-1/2)+v(Z-1/2),\qquad 0<u,v\le1 .
$$
Here the ReLU output is a nonnegative scalar times $(T+\beta)_+$. It suffices to optimize over centered offsets $\beta\ge0$. In fact, set $m(t)=\mathbb E[X\mid T=t]$ on the score support. Appendix A shows that $m(t)/t$ is nonincreasing for $t>0$. For $\beta<0$ the ratio $m(t)/(t+\beta)$ is therefore decreasing on the active score range. The covariance argument from the [equilateral profile](EQUILATERAL-ALL-SPARSITIES.md#profile-and-exterior-offsets) makes the profiled gain increase with $\beta$ there.

For $\beta\ge0$ put $\tau=u+v$, $\delta=|u-v|$, and $z=\tau/2-\beta$. The score before rectification is distributed as $X+uY+vZ-z$. Since $z\le\min(1,\max(u,v))$, iterated integration gives the squared negative tail
$$
B=\mathbb E[(T+\beta)_-^2]
 =\frac{(\tau/2-\beta)_+^5-(\delta/2-\beta)_+^5}{60uv}.
$$
The corresponding mixed moment $\mathbb E[X(T+\beta)_-]$ is $B/2$. Indeed, differentiate the negative square moment in the own coefficient before setting it to one. In this chamber the conditional terms with own endpoint one vanish, so the derivative only acts on the denominator. The boundary $z=1$ follows by continuity.

Let $f(y)=(\sqrt y/2-\beta)_+^5$. The displayed $B$ is a positive multiple of the secant slope of $f$ between $\delta^2$ and $\tau^2$. At fixed $u^2+v^2$ their midpoint is fixed. The function $f'$ is convex: on the positive-power side,
$$
f'''(y)=\frac{15(\sqrt y-2\beta)^2(\sqrt y+2\beta)^2}{256y^{5/2}}\ge0,
$$
and the derivative joins the zero branch continuously with its first derivative. A longer symmetric interval gives a larger average of a convex function. Consequently $B$ does not decrease on equalizing $u,v$ with $u^2+v^2$ fixed. Both values remain at most one.

The square moment of the rectified score is its affine square moment minus $B$. The target-score moment is its affine moment plus $B/2$. The affine terms depend on $u,v$ only through $u^2+v^2$. Thus equalizing the off magnitudes cannot decrease the optimized row gain.

## 3. A sharp row gain bound and the dense optimum

In the equated row put $x=\sqrt{(u^2+v^2)/2}$ and $p=1/(1+8x^2)$. At the simplex packing cap this is $p=a_i/\sum_j a_j$. For $0\le\beta\le x$ write $t=\beta/x$, with the zero-coefficient case interpreted by continuity. The equalized row has
$$
B=\frac{x^3(1-t)^5}{60},\qquad
C=\frac13+\frac{xt}{2}+\frac B2,\qquad
H=\frac13+xt+x^2t^2+\frac{x^2}{6}-B.
$$
The best scale gives row gain $C^2/H$. Let $A$ be that gain at $x=1/2$ and its maximizing $t_*$, and let $D_*$ be its derivative with respect to $p$ there after profiling $t$. The verifier proves the supporting inequality
$$
\frac{C^2}{H}\le A+D_*\,(p-1/3)
$$
for $0\le x\le1$, with equality only at $x=1/2,t=t_*$. Near that point it verifies a positive Hessian of the difference after multiplying by $(1+8x^2)H$. The difference and its gradient vanish at the certified root. Off that box it bounds a polynomial below using rational Bernstein coefficients after clearing the denominators. For $\beta\ge x$ the model is unrectified; the same tangent strictly dominates the affine least-squares gain $1/4+p/[3(1+3p)]$.

Since $\sum_i p_i=1$, summing these row bounds gives total loss at least $1-3A$. Equality is attained by the common-length equilateral model. The equality conditions force equal lengths and the same centered bias in each row. The verifier encloses
$$
A\in(0.305636802386,0.305636802394).
$$
At $S=0$ each choice of column signs gives this same loss with its corresponding bias shift.

## 4. The finite-sparsity rectangle

Use the two free angular gaps of the oriented triangle and their rational tangent-half-angle coordinates, the three column norms, and the three biases after centering the off-target inputs by $\mu=q/2$. The dense verifier checks positive definiteness of the full eight-variable Hessian at the optimizer. All conditional cube vertices are away from their hinges in these coordinates, so the finite-sparsity exact loss has an analytic extension around the dense optimizer for each sign pattern. Compactness and the dense cap classification localize all constrained minimizers to these neighborhoods as $(S,c)\to(0,1/2)$ with $S\ge0,c\ge1/2$. The implicit function theorem gives a unique free stationary branch in each neighborhood, and there the Hessian remains positive definite.

There are two sign orbits, all negative and two positive pairs with one negative pair. Their first-order coefficients in $S$ agree as functions of the centered parameters. To see the cancellation, change one off coefficient in a row from $-g$ to $+g$. The centered intercept on the full continuous support changes at first order by $Sg$, giving $g$ times the dense bias derivative. The support on which just that other input is zero has coefficient $S$. Its change at $S=0$ is the difference of conditional losses at shifts $-g/2,+g/2$. By differentiating the average over the missing input in the dense law, this difference equals minus $g$ times the dense bias derivative. Every other single-missing-support contribution is unchanged by reflection of the still-uniform input. The same argument applies to every sign change.

Thus the stationary branches have the same first-order displacement in the centered coordinates. Their optimized loss difference at order $S^2$ is just the difference of the second-order objective coefficients evaluated at the dense optimizer. The rational cube-moment verifier bounds the mixed-sign loss minus the all-negative loss coefficient in
$$
(0.0099387,0.0099389).
$$
It is positive. A constrained mixed-sign optimum can only cost more than its free stationary value within the localized neighborhood.

The symmetric equilateral profile has equal length and bias derivatives by permutation symmetry, and setting the common scalar derivatives to zero makes each vanish. The oriented-gap derivatives are also all equal, so the derivative on the gap-sum constraint vanishes. This identifies the all-negative free stationary branch with the exact equilateral profile and keeps it feasible for every $c\ge1/2$. The strict comparison excludes the mixed orbit throughout a sufficiently small rectangle.

## Appendix A. Positive centered offsets suffice in the dense row problem

Assume $1\ge u\ge v>0$ and put $R=(u+v)/2$, $\xi=(u-v)/2$. The density of $N$ is even and trapezoidal, supported on $[-R,R]$, constant on $[-\xi,\xi]$ and linearly decreasing on its positive tail. Write $\nu(t)=\mathbb E[N\mid t-1\le N\le t]$. Then $m(t)=t-\nu(t)$. For $0<t\le1/2$ the truncated mean is nonpositive and nondecreasing, so $m(t)/t$ is nonincreasing.

For $t\ge1/2$, we show that $\nu(t)/t$ is nondecreasing. When $1/2\le t<R$, both endpoints cut triangular tails, since $R+\xi\le1$. Put $r=R-1/2$, $d=t-1/2$, $C=uv-r^2$. The elementary triangular moments give
$$
\nu(t)=\frac{d(r-2d^2/3)}{C-d^2},\qquad 0\le d\le r\le1/2.
$$
The sign of $(\nu(t)/t)'$ is the sign of
$$
C(r/2-d^2-4d^3/3)+d^4/3+r(2d^3+d^2/2).
$$
This is nonnegative when the coefficient of $C$ is nonnegative. Otherwise use $C\le r+1/4$. Substituting $d=rx$ into the resulting lower bound and dividing by $r/24$ gives
$$
8r^3x^4+16r^3x^3-8r^2x^3-12r^2x^2-6rx^2+12r+3.
$$
It is at least $16r^3-20r^2+6r+3\ge1$ for $0\le x\le1$, $0\le r\le1/2$.

Once the upper endpoint is above the support, the conditional mean is zero if the lower endpoint has not yet entered the support. While the lower endpoint cuts the negative triangular tail, write $z=R+t-1\in[0,v]$. The mean is $z^2(R-2z/3)/(2uv-z^2)$. Its ratio to $z$ is increasing: after clearing denominators the derivative is $2uv(R-4z/3)+Rz^2>0$, using $z\le R$ and $uv\le R^2$. Since $z/t$ is nondecreasing, so is $\nu(t)/t$. While the lower endpoint is on the plateau, let $z=\xi+1-t$. Direct integration gives $\nu=\xi-z/2+v/4+v^2/[24(z+v/2)]$, convex as a function of $t$. The ratio keeps increasing since $t\nu'-\nu$ is nondecreasing and matches the preceding boundary. On the final triangular tail, $\nu=(2(t-1)+R)/3$ so the ratio is nondecreasing there as well. This proves the needed score-ratio monotonicity.

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_dense_first_cap.py` and `python -B NeuralNetworkResearch/MAIS-O4/verify_dense_critical_cap.py`. The latter verifies the two-input inequalities used in the extreme-length exclusion.

The two-input bound, dense supporting inequality, trapezoid score argument and orientation comparison were independently reviewed. The reviewer reran both verifiers.
