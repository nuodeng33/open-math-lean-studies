# Five-feature O4 plateau from the packing cap to one

Let $q=1-S$, $h=\cos(\pi/5)$, and $d=\cos(2\pi/5)$. For all sufficiently small positive $q$, the exact five-feature frontier satisfies
$$
P_{5,2,1-q}(c)=P_{5,2,1-q}(h)=P_{5,2,1-q}(1)
\qquad(h\le c\le1).
$$
The plateau value is the [single-equation pentagon value](EXACT-FIVE-LINE-CAP.md#4-single-equation-evaluation). Every unconstrained optimizer has five equal-length columns forming a regular pentagon, with equal biases. Hence $c^*(5,2,1-q)=h$ for these activation probabilities.

The unconstrained pentagon classification was already proposed in [MAIS-O40 issue #33](https://github.com/Math-for-AI-Safety/MAIS/issues/33), building on [the singleton result in issue #17](https://github.com/Math-for-AI-Safety/MAIS/issues/17). The proof here derives the needed global inequality from the scalar row profile and combines it with the existing conditional moments to evaluate this part of the O4 frontier. It does not take the unconstrained candidate as a hypothesis.

## 1. Supporting line in the angular variable

Use the twice-weighted leakage profile from the [five-line cap proof](EXACT-FIVE-LINE-CAP.md#2-a-global-length-and-bias-comparison-at-the-cap):
$$
F_2(u,t)=\frac{4-3t^2-t^3}{12\bigl(1+2(u-t)_+^3/[u(1-t)^3]\bigr)},\qquad
I_2(u)=\max_{0\le t<1}F_2(u,t).
$$
Set $I_2(0)=1/3$, the gain when no positive cross entry is present. Write $\phi_*=2\pi/5$ and $\lambda=-\sqrt{1-d^2}\,I_2'(d)>0$. The angular support inequality is
$$
I_2(u)\le I_2(d)+\lambda(\arccos u-\phi_*)\qquad(0\le u\le9/10),
$$
with equality only at $u=d$. The [exact certificate](verify_pentagon_angular_tangent.py) checks it as follows.

On $u\in[1/4,2/5]$ all maximizing thresholds satisfy $t=uw$ with $3/5<w<7/10$. The Hessian of $(\beta,w)\mapsto F_2(\cos\beta,w\cos\beta)$ on this rectangle in $(\cos\beta,w)$ is negative definite. The sign checks use rational Bernstein coefficients, with
$$
D_{\beta\beta}=(1-u^2)D_{uu}-uD_u,\qquad
D_{\beta w}=-\sqrt{1-u^2}\,D_{uw}
$$
acting on the rational expression $F_2(u,uw)$. Its maximum over the common $w$ interval is strictly concave in $\beta$. The maximizing threshold at $d$ is interior, and the derivative of the envelope there is $\lambda$, giving the claimed tangent and equality statement on the central interval.

On the exterior intervals the verifier brackets $I_2(d)$ and $\lambda$ from the known $d,t_*$ intervals by rational quantities. For $u<d$, the integral for $\arccos u-\arccos d$ is at least $d-u$. For $u>d$ the opposite integral is bounded above by the trapezoid with endpoints $(1-d^2)^{-1/2}$ and $(1-u^2)^{-1/2}$, since the integrand is convex. Rational lower square-root bounds therefore give a rational lower bound on the angular tangent. On each checked subinterval the profile upper bound at the left endpoint is compared to the tangent lower bound at the right endpoint. Both the profile and the tangent decrease with $u$. At $u\le1/8$ one uses $I_2(u)\le1/3$, and on $[19/25,9/10]$ the single upper bound at $19/25$ suffices. These are strict comparisons.

The certificate also shows $(1/3-I_2(9/10))/2>2/25$. At $u=9/10$ the same univariate threshold bisection is justified by the transformed [threshold polynomial](EXACT-FIVE-LINE-CAP.md#2-a-global-length-and-bias-comparison-at-the-cap): its derivative in $w$ is
$$
7-6u-4u^2+2(1+2u)x-9x^2-4x^3,\qquad x=(1-u)w .
$$
For $x\ge0$ this is at most $7-6u-4u^2+(1+2u)^2/9<0$ at $u=9/10$. The polynomial starts positive and tends to minus infinity, so the root bracket is valid.

## 2. Global singleton lower bound

Consider a five-column model with nonpositive biases and singleton objective below $2/25$. The regular-pentagon witness has such a value. This low-loss bound implies positive lengths and thresholds $t_i=-b_i/a_i<1$; a zero column or an identically zero own singleton prediction by itself costs $1/3$. Order the oriented directions cyclically with gaps $\phi_e\in[0,2\pi]$, summing to $2\pi$. For each consecutive edge keep half of each endpoint's own singleton cost and both directed leakage terms if $\phi_e<\pi/2$. If $\phi_e\ge\pi/2$, keep the half own costs alone. Discard other leakage terms. The five edge costs then lower-bound the full singleton objective, since every column occurs in two edges and the kept leakage terms are distinct.

For a kept positive directed edge let $u=\cos\phi_e\sqrt{a_j/a_i}$. Twice the assigned half-row cost is the full own cost plus double leakage at ratio $u$. Completing its square in the row slope lower-bounds the assigned half-row cost by $(1/3-I_2(u))/2$. Thus no kept ratio can be at least $9/10$: that one half-row would cost more than $2/25$ by §1 and monotonicity. Zero gaps are also excluded, because their two ratios have product one. For an edge with $\phi_e\ge\pi/2$, use the same row bound with $u=0$.

For a kept acute edge with its two ratios $u,v$, put $\beta_u=\arccos u,\ \beta_v=\arccos v$. Since $uv=\cos^2\phi_e$, the concavity of $x\mapsto\arccos(e^x)$ for $x<0$ implies
$$
\tfrac12(\beta_u+\beta_v)\le\phi_e .
$$
For the other edges the two zero ratios give the same inequality since $\phi_e\ge\pi/2$. By the angular support bound the cost of each edge is at least
$$
\frac13-I_2(d)-\lambda(\phi_e-\phi_*).
$$
The angular terms sum to zero. The total is at least $5(1/3-I_2(d))$, attained by the regular pentagon. Equality requires every directed ratio to be $d$, by strictness of the supporting line. Hence every gap is acute and exactly $\phi_*$, and all adjacent squared lengths are equal. Equality of the row-scale relaxations then gives the unique common positive slope and threshold from the five-line cap proof. In particular, there are no extra minimum configurations hidden at obtuse or repeated directions.

## 3. Exact plateau and critical cap

For the full finite-$q$ loss the regular pentagon gives the same $O(q)$ upper bound with scaled loss below $2/25$ for sufficiently small $q$. The [compactness and singleton limit](EXACT-FIVE-LINE-CAP.md#1-limiting-reduction-and-the-signs-of-the-frame) use only that loss bound and apply before a cap is imposed. In particular, a dropped column costs $q/3-q^2/4$; all five lengths stay bounded above and away from zero, and the positive biases tend to zero. Every cluster point of unconstrained optimizers minimizes the leading singleton objective, by the singleton lower bound and the same fixed pentagon for the upper bound. Section 2 therefore localizes all unconstrained optimizers to the regular pentagon tuple at small $q$.

In that neighborhood the [strict angular and length-bias curvature](EXACT-FIVE-LINE-CAP.md#3-positive-curvature-including-the-angles) was proved on the entire affine gap-sum subspace, before the cap inequalities were imposed. Strict convexity of the scaled finite-$q$ loss persists in a fixed cyclically invariant convex neighborhood. Consequently there is a unique labeled optimizer there with global rotation removed, and cyclic symmetry forces equal gaps, lengths and biases. Every unconstrained global optimizer is consequently a regular pentagon, with the scalar optimum in the five-line cap proof.

All of these optimizers have coherence $h$. They are feasible for every $c\ge h$, giving the exact plateau there. For $c<h$, [compact attainment at every cap](ATTAINMENT-AND-PLANAR-JUMPS.md) would turn equality to the unconstrained value into an unconstrained optimizer with coherence below $h$. This contradicts the classification, giving strict inequality and the stated critical cap.

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_pentagon_angular_tangent.py` from the repository root. It checks the profile and angular signs with rational arithmetic. A separate Sol review checked the global tangent, cyclic decomposition, equality and finite-$q$ transfer, and independently reran the verifier. The equality analysis, compactness, and continuation to positive $q$ are analytical.
