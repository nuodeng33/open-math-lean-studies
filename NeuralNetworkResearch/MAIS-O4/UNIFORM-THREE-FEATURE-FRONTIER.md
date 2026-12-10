# The three-feature frontier for all caps at high sparsity

Put $q=1-S$ and $P_q(c)=P_{3,2,1-q}(c)$ for [MAIS-O4](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O4.md). There exists $q_0>0$ such that for every $0<q<q_0$ the exact three-feature frontier is specified for every cap $c\in[0,1]$. Below $1/2$ the optimum drops one feature. Between $1/2$ and the [shape switch](EXACT-SPARSE-SHAPE-SWITCH.md), the optimum is equilateral, with its known analytic value. Above the switch all optimizers have normalized Gram entries
$$
(-c,-t_c,-t_c),\qquad t_c=\sqrt{(1-c)/2},
$$
up to relabeling. Both branches attain the value at the switch. The coefficient regime is one uniform interval in $q$ over the entire cap range. The four length and bias parameters of the isosceles branch, including through the near-endpoint hinge changes, are determined by the conditional moment equations below.

The new assertion needed here is uniform over $c$ close to $1$. The previous [near-one result](EXACT-NEAR-ONE.md) takes $q$ fixed, whereas the [interior isosceles result](EXACT-HIGH-CAP-ISOSCELES.md) holds uniformly on compact subintervals away from $1$. To join them we prove the constrained symmetry on a fixed angular neighborhood, then compare the two symmetric orientations by reflecting the centered nuisance inputs. The last section gives an exact reflection identity valid at every sparsity.

## 1. A joint convexity estimate near the antipodal frame

Align the singleton with the second coordinate axis. Use squared lengths $a_i$, biases $b_i$, and signed angles $\theta_1,\theta_2$ with normalized pair directions $(\cos\theta_1,\sin\theta_1)$ and $(-\cos\theta_2,\sin\theta_2)$. Write $g_{12}=-\sqrt{a_1a_2}\cos(\theta_1+\theta_2)$ and $g_{i3}=\sqrt{a_i a_3}\sin\theta_i$ for $i=1,2$. In a sufficiently small fixed box about $a_i=1,b_i=0,\theta_i=0$, restrict the positive biases by $b_i\le Mq$ for fixed $M$. For small $q>0$ the loss has curvature bounded below by
$$
\gamma q\|\xi\|^2+\gamma q^2\|\zeta\|^2
$$
along line segments in this box. Here $\xi$ is the increment in lengths and biases, $\zeta$ is the two-angle increment, and $\gamma>0$ is uniform in $q$. More precisely, the stated quadratic bound holds for the second derivative in the line direction almost everywhere. Integrating gives strict convexity.

To prove the bound, first split by whether the target coordinate is active. The conditionally active row risk at intercept $z$ and squared length $a$ is
$$
\phi_a(z)=\int_0^1 [x-(ax+z)_+]^2\,dx .
$$
It is $C^{1,1}$ on compact parameter sets with $a>0$, by the [piecewise integral formula](EXACT-HIGH-CAP-ISOSCELES.md#3-exact-analytic-stationary-system). Near $a=1,z=0$, the affine squared risk differs by the term $(a+1)\min(z,0)^3/(3a^2)$ and has the same first two derivatives at zero intercept. For each own-only input support, of probability $q(1-q)^2$, its Hessian in $(a,b)$ is positive definite near $(1,0)$.

In the own-active terms with exactly one other coordinate active, the limiting sum of conditional angular Hessians at the central tuple is
$$
\frac43(\zeta_1^2+\zeta_2^2)-\frac13(\zeta_1+\zeta_2)^2.
$$
For a weak edge each of its two rows contributes $2\int_0^1 y^2\,dy=2/3$. For the strong edge each row has raw-entry derivative $-1/6$ at $g_{12}=-1$, obtained from the residual $\min(x,y)$, and $g_{12}$ has second angular variation $(\zeta_1+\zeta_2)^2$. The weak-edge conditional Hessians are continuous at the tuple by the small-intercept formula. For the strong edge, a possible jump of a second derivative of $\phi_a(z)$ at $z=-a$ is sampled at only a null set of the other uniform coordinate because $g_{12}$ stays nonzero. Local uniform boundedness and dominated convergence give continuity of the averaged Hessian. Thus the positive angular block persists on a small box, with weight $q^2(1-q)$. The mixed and remaining length-bias derivatives of these terms are bounded before weighting. All three-active terms have uniformly Lipschitz first derivatives and weight $q^3$. The own-active sum consequently has lower curvature at least $\kappa q\|\xi\|^2+\kappa q^2\|\zeta\|^2$ for some $\kappa>0$, by absorbing the $O(q^2)\|\xi\|\|\zeta\|$ mixed term into these two scales.

It remains to control the rows on supports with inactive target. The all-zero term is convex in the bias. For one active strong neighbor, the row risk integrated over that neighbor is $(b_+)^3/(3|g_{12}|)$, since $g_{12}$ is bounded strictly below zero and $(b)_+\le Mq$. At fixed bias and coefficient the integrated risk is a convex function of the two arguments. Its possible negative Hessian on composition comes from multiplying the raw-entry gradient, which is $O(q^3)$, by the bounded second derivative of $g_{12}$. Including its support weight gives an $O(q^4)$ lower-curvature error. When both other inputs are active, the row preactivation is bounded above by $O(\epsilon+Mq)$ on a box of radius $\epsilon$, since all strong entries are negative and the weak ones are $O(\epsilon)$. For a squared positive part of a smooth preactivation, the second derivative is a nonnegative square plus twice the positive part times the second preactivation derivative. Thus these supports cause a lower-curvature error $O(q^2(\epsilon+Mq))(\|\xi\|^2+\|\zeta\|^2)$.

For one active weak neighbor put
$$
\Psi(g,b)=\int_0^1(b+gx)_+^2\,dx,\qquad
g=f(a_i,a_3)\sin\theta_i,\quad f=\sqrt{a_i a_3}.
$$
The index $i=1,2$ here identifies the weak edge regardless of which end is the inactive target. Along a line denote the convex first-derivative-square contribution by $B=2\int \mathbf1_{b+gx>0}(Db+xDg)^2\,dx$. Define $W=2\int\mathbf1_{b+gx>0}x^2\,dx$. We have $B\ge0$ and
$$
B\ge k W\zeta_i^2-C\|\xi\|^2,\qquad
0\le\Psi_g\le |g| W+b_+ ,
$$
for constants $k,C>0$, since $\partial_{\theta_i}g$ is bounded away from zero and the other first coefficients are bounded. The bound for $\Psi_g$ uses $\int_0^1 2x\,dx=1$. Further,
$$
|D^2g|\le C\left[\epsilon\zeta_i^2+\|\xi\||\zeta_i|+\epsilon\|\xi\|^2\right].
$$
Hence the part of $\Psi_g D^2g$ due to $|g|W$ is bounded below by $-C\epsilon B-C\epsilon\|\xi\|^2$, by the estimate on $B$. Its other part, due to $b_+\le Mq$, is bounded below by
$$
-C Mq\left[\epsilon\zeta_i^2+\|\xi\||\zeta_i|+\epsilon\|\xi\|^2\right].
$$
Including the support weight of order $q$, these errors are absorbed in the own-active lower bounds by taking the box small and then $q$ small. The estimates apply on almost every point of each line: squared positive part is $C^{1,1}$ and contributes zero curvature where the preactivation and its line derivative vanish. This completes the proof of the joint curvature bound.

## 2. Saturation and reflection in a fixed cap interval

The [uniform leading classification](THREE-FEATURE-HIGH-SPARSITY.md) implies that as $(q,c)\to(0,1)$ all minimizers approach the antipodal pair and orthogonal singleton after relabeling and an orthogonal map. The $O(q^2)$ objective upper bound gives $b_{i,+}\le M_0 q$ from the all-zero support. Thus for some fixed $c_*<1$ and small positive $q$, every optimizer with $c_*\le c\le1$ fits into the convexity box with $M>M_0$, and with its angle, length, and negative-bias coordinates interior. The unconstrained optimum is the [exact orthogonal block model](HIGH-SPARSITY-CRITICAL-CAP.md), with angles zero, balanced pair squared length $A(q)$ and bias $b_*(q)=O(q^2)$, and singleton squared length one and bias zero. It also belongs to this box.

The weak correlations are uniformly below the cap in the box. With $\delta=\arccos c$, the only active condition is $|\theta_1+\theta_2|\ge\delta$. On either halfspace, strict convexity permits at most one minimizing labeled tuple. An optimizer with strict angular inequality can be moved partway toward the unconstrained optimizer while remaining on that halfspace, strictly improving the loss by convexity. So the constraint is saturated. Reflecting about the singleton axis and exchanging the pair labels preserves the risk and each halfspace. Uniqueness forces common pair lengths and biases and $\theta_1=\theta_2=\pm\delta/2$. This leaves only the sign of the weak correlations to determine.

## 3. Uniform orientation comparison

Suppose a positive-angle optimizer exists, and put $\rho=\sqrt{a e}\sin(\delta/2)>0$, with pair squared length $a$ and singleton squared length $e$. When varying parameters write $\hat b_i$ for the centered bias: actual bias plus $\mu=q/2$ times the sum of the weak entries in row $i$. Thus a pair row's intercept before its own input has the form $\hat b_P-kX+\rho Z_1$, with $k=ac$, and the singleton intercept is $\hat b_D+\rho Z_2$. Here $Z_j$ is the sum of $j$ independent copies of $X-\mu$. We compare to reversing the weak entries while keeping lengths, the strong entry, and the centered biases fixed.

We first bound the centered singleton bias in the positive-angle optimizer. At the positive-angle geometry take a reference tuple with the endpoint lengths and centered biases. Its physical biases differ from the endpoint values by $O(q\delta)$. Its gradient in lengths and physical biases is $O(q\delta)$: on the all-zero support only the small bias shift matters, and the remaining conditional terms have uniformly Lipschitz gradients, bounded support sum of order $q$, and angle increment $O(\delta)$. For active targets the Lipschitz bound follows from $\phi_a$, and for inactive targets from squared positive part. The angle-fixed version of the curvature bound now yields $O(\delta)=O(\rho)$ distance between the optimizer and the reference in length and bias variables. To see this, integrate the lower Hessian bound along their segment and use the zero length-bias gradient at the optimizer. The reference remains within the positive-bias cutoff for an enlarged fixed $M$. In particular $e-1=O(\rho)$ and $\hat b_D=O(\rho)$.

Consider stationarity in $e$ while keeping the centered biases fixed, so $\partial_e\rho=\rho/(2e)$. In each pair row, the part of its $e$ derivative coming through $\rho$ is $O(q\rho^2)$: the intercept derivative is uniformly Lipschitz, $Z_1$ has mean zero and second moment $O(q)$, and multiplication by $\partial_e\rho$ contributes another factor of $\rho$. For the inactive singleton loss, the same bound follows from $(\hat b_D+\rho Z_2)_+=O(\rho)$ and $\mathbb E|Z_2|=O(q)$. The active singleton derivative has leading term $q[2(e-1)/3+\hat b_D]$ by the small-intercept formula for $\phi_e$. Its error is $O(q\rho^2)$, including the $\partial_e\rho$ term. Thus
$$
e-1=-\tfrac32\hat b_D+O(\rho^2).
$$
The singleton bias derivative is therefore
$$
2(1-q)\mathbb E(\hat b_D+\rho Z_2)_+
+q\,[\hat b_D/2+O(\rho^2)].
$$
If $\hat b_D/\rho\ge9/10$ it is positive. If $\hat b_D/\rho\le-9/10$, the all-zero partners give no output, a single uniform active partner contributes at most $\rho \int_{9/10}^1(x-9/10)\,dx=\rho/200$ conditionally, and the two-active partners contribute $O(q^2\rho)$ unconditionally. Dividing the displayed derivative by $q\rho$, its upper limit in the small box is at most $4/200-9/20<0$. Stationarity excludes both possibilities uniformly, giving $|\hat b_D|<9\rho/10$.

For any real $b$ and $j=1,2$, one has
$$
D_j(b):=\mathbb E(b+\rho Z_j)_+^2-\mathbb E(b-\rho Z_j)_+^2\ \ge0
$$
for all sufficiently small $q$. The difference is even in $b$ by the identity $v_+^2+(-v)_+^2=v^2$ and the zero mean of $Z_j$. Put $s=|b|/\rho$ and examine the difference at $b=-s\rho$. If $s\ge j\mu$, the reflected negative-side output vanishes. If $s<j\mu$, it is bounded in square by $\rho^2(j\mu)^2$, whereas the unreflected side gains at least $\rho^2 j q(1-q)^{j-1}(1-s-j\mu)^3/3$ from exactly one active input. This lower bound exceeds the reflected bound at small $q$. The same estimates show $D_j(b)\ge k_0 q\rho^2$ for some uniform $k_0>0$ whenever $|b|\le9\rho/10$: for $s\ge j\mu$ in that interval the one-active integral is bounded below by a fixed multiple of $q$.

The pair target-zero supports with their strong partner inactive contribute $(1-q)^2D_1(\hat b_P)$ in each row, and the singleton target-zero support contributes $(1-q)D_2(\hat b_D)$. The remaining terms have total difference $O(q^2\rho^2)$ in either direction: each contains a factor of order $q$ from its own activity or strong-partner activity, and changing $\rho Z_j$ to $-\rho Z_j$ at fixed centered intercept changes its expectation by at most a constant times $\rho^2\mathbb E Z_j^2$. This is the centered Taylor bound for an intercept risk with Lipschitz first derivative. Therefore the positive-angle optimizer has strictly larger loss than its feasible negative-angle counterpart when $q$ is sufficiently small. This proves that only the negative-angle form is optimal throughout the joint endpoint interval, including $\delta$ arbitrarily small.

## 4. Exact evaluation and joining the intervals

For $c_* \le c<1$, set $k=ac$, $h=\sqrt{ae}\,t_c$. The isosceles paired squared length and physical bias are $(a,B)$, and the singleton parameters are $(e,E)$. With independent sparse-uniform $X,Y$, use the exact row moment
$$
\mathcal R(q;a,b,u,v)=(1-q)\,\mathbb E(b+uX+vY)_+^2
+q\,\mathbb E\phi_a(b+uX+vY).
$$
The expectations evaluate by splitting into supports and integrating truncated powers, as in the [cube formulas](EXACT-FOUR-LINE-CAP.md#4-exact-finite-sparsity-evaluation) or the [pair row formulas](EXACT-HIGH-CAP-ISOSCELES.md#3-exact-analytic-stationary-system). Keep the full positive parts at every breakpoint. The exact value is
$$
J=2\mathcal R(q;a,B,-k,-h)+\mathcal R(q;e,E,-h,-h)
$$
at the unique solution of $\nabla_{a,e,B,E}J=0$ inside the small convexity box with the bias upper bounds. Existence follows from the global optimizers just identified. Uniqueness follows from strict convexity at fixed angles on the symmetric length-and-bias slice. At $c=1$ the zero coefficients can be dropped, giving the balanced pair and exact singleton.

Pick a fixed $c_{\max}<1$ in this endpoint neighborhood and above the switch neighborhood. The [exact switch theorem](EXACT-SPARSE-SHAPE-SWITCH.md#uniform-exact-interval-below-any-fixed-cap-less-than-one) supplies one high-sparsity interval for all caps up to $c_{\max}$. The new result supplies one for all caps from $c_*$ to $1$. On their overlap both prescriptions select the same optimum. Taking the smaller $q$ threshold proves the uniform all-cap result for three features. The remaining portion of O4(1) asks for all sparsities and the full five-feature frontier, and the general critical cap in O4(3) remains open.

## 5. Exact single-edge reflection at any sparsity

For one centered sparse-uniform input $Z=X-\mu$, any scale $\rho>0$, and $j=2,3$, put
$$
T_j(b)=\mathbb E(b+\rho Z)_+^j-\mathbb E(b-\rho Z)_+^j .
$$
Let $s=|b|/\rho$ and $r=\mu-s$. The evenness used in §3 gives the explicit formula
$$
\frac{T_2(b)}{\rho^2}
=\begin{cases}
(1-q)^2\bigl(q(1-q)/3+qr-r^2\bigr), & 0\le s\le\mu,\\
q(1-\mu-s)_+^3/3, & s\ge\mu.
\end{cases}
$$
For $s\le\mu$ the direct integral is $q[(1-q+r)^3-r^3]/3-(1-q)r^2$, which simplifies to the displayed first case. The formula is nonnegative for every $q\in(0,1)$ and nonincreasing in $s$: in the first case its derivative in $s$ is $-2(1-q)^2s$. Conditioning on other independent inputs also proves that flipping any number of positive centered coefficients to negative weakly decreases the expected squared positive part. This exact comparison holds beyond the small-$q$ estimates needed in §3.

Consider one row with squared length $a>0$. Hold its centered base intercept $z$ fixed conditional on all neighbors except the reflected neighbor. The difference in its full row loss, positive entry minus negative entry at the same centered bias, equals
$$
(1-q)T_2(z)+q\left[
\frac{a+1}{a^2}\int_{-a-z}^{-z} T_2(u)\,du-\frac{T_2(-a-z)}a
\right].
$$
Indeed, the affine squared term in $\phi_a$ has identical expectation under reflection, and its two cubic corrections contribute $(a+1)[T_3(-z)-T_3(-a-z)]/(3a^2)$. Its lower-end quadratic correction contributes $-T_2(-a-z)/a$. The identity follows from $T_3'=3T_2$ and the inactive row difference. In particular, if $z\ge-a/2$ then $|-z|\le|-a-z|$. Every value of $T_2$ in the integration interval is at least $T_2(-a-z)$ by the explicit even, decreasing profile. The row difference is then nonnegative. This supplies a sufficient condition for negative orientation to help at arbitrary sparsity, conditional on the remaining cross inputs. The proof of the uniform endpoint result uses the smaller-error argument in §3, which applies even when a strong negative neighbor takes the base intercept below this half-slope bound.

The [exact verifier](verify_sparse_frontier.py) checks the angular block, centered-tail signs, and single-edge reflection polynomial. The joint curvature and finite-$q$ comparison are classical proofs. A separate Sol review checked the joint estimates, geometry and orientation comparison, and independently replayed the arithmetic.
