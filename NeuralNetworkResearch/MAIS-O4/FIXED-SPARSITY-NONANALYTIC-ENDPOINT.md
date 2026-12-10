# A nonanalytic O4 frontier at fixed high sparsity

For the tied ReLU loss in [MAIS-O4](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O4.md), put $m=3$, $n=2$, $q=1-S$, and $P_q(c)=P_{3,2,1-q}(c)$. For every sufficiently small fixed $q>0$ there are $k_q>0$ and $d_q>0$ such that

$$
P_q(c)=P_q(1)+k_q(1-c)+d_q(1-c)^{3/2}+o\bigl((1-c)^{3/2}\bigr)
\qquad(c\uparrow1).
$$

The coefficients satisfy $k_q/q\to1/3$ and $d_q/q^2\to\sqrt2/8$ as $q\downarrow0$. In particular, no real-analytic function on a neighborhood of $1$ agrees with $P_q$ on a left neighborhood of $1$. This gives a negative answer to O4(2). The order of limits is fixed $q$ first, followed by $q\downarrow0$ for the coefficient estimates.

## 1. Local coordinates and the endpoint optimizer

Write $S=1-q$, $\mu=q/2$, and $\sigma^2=q/3-q^2/4$. By the [strict block comparison](HIGH-SPARSITY-CRITICAL-CAP.md) and the [balanced-pair theorem](../MAIS-O49/BALANCED-PAIR.md), for small $q$ the endpoint optimizer, up to permutations and ambient orthogonal maps, is a balanced antipodal pair of squared length $A=A(q)$ and common bias $b_*=b_*(q)>0$, together with an orthogonal unit singleton of bias zero. The pair has $A\to1$ and $b_*\to0$. In fact $b_*=O(q^2)$. To see this, use the offset $\xi=b_*/A$ and stationary polynomial $K(\xi)$ of the balanced-pair theorem. Its displayed formulas give $K(\xi)/q\to-2\xi/3$ as a polynomial in $\xi$, while $K(0)=q^3(4S+1)/72$. The root tends to zero, so the mean value theorem gives $\xi=O(q^2)$.

Fix such a $q>0$, put $\delta=\arccos c$, and work near the endpoint optimum. Align the singleton with the positive second axis, and write the unit pair directions as $(\cos\alpha,\sin\alpha)$ and $(-\cos\beta,\sin\beta)$. Denote the squared lengths by $a_1,a_2,a_3$. The Gram entries are

$$
g_{12}=-\sqrt{a_1a_2}\cos(\alpha+\beta),\qquad
g_{13}=\sqrt{a_1a_3}\sin\alpha,\qquad
g_{23}=\sqrt{a_2a_3}\sin\beta.
$$

Here the cap on the pair is exactly $|\alpha+\beta|\ge\delta$. The other constraints are inactive in a neighborhood of this endpoint. Use mean-centered pair intercepts $\widehat b_i=b_i+\mu g_{i3}$ for $i=1,2$, so $g_{i3}(X_3-\mu)$ is the nuisance added to pair row $i$. Keep the actual singleton intercept $b_3$.

The [endpoint comparison](ENDPOINT-LINEAR-ORDER.md) gives $P_q(c)-P_q(1)=O(\delta^2)$. The strict block comparison bounds the same loss gap below by a positive constant times $g_{13}^2+g_{23}^2$, plus the gap between the loss of the restored block configuration and $P_q(1)$. The restored configuration preserves the squared lengths, uses the intercepts $\widehat b_1,\widehat b_2$ in the pair, and uses $b_3+\mu(g_{13}+g_{23})$ in the singleton. The antipodal pair loss is locally strongly convex in its squared lengths and intercepts by the balanced-pair theorem. The singleton's positive-probability own-uniform loss is locally strongly convex at $(1,0)$, and its other term is the convex squared positive part of its intercept. The restored block loss gap therefore controls the sum of squared deviations of these lengths and intercepts. All these constants may depend on the fixed $q$. Compact attainment and endpoint localization allow application of the comparison to all sufficiently near-endpoint cap minimizers chosen in the common compact domain. Thus at such minimizers $\alpha,\beta$ and all length and bias deviations are $O(\delta)$. Replacing the restored singleton intercept by $b_3$ preserves this bound since $g_{13},g_{23}=O(\delta)$.

## 2. The quadratic problem

Use the scaled variables

$$
(\alpha,\beta)=\delta(z_1,z_2),\qquad
(a_1,a_2,\widehat b_1,\widehat b_2)=(A,A,b_*,b_*)+\delta p,\qquad
a_3=1+\delta u,\quad b_3=\delta b.
$$

Here $p\in\mathbb R^4$. In these variables the only cap constraint, on any bounded scaled set for small $\delta$, is $|z_1+z_2|\ge1$. Let $H$ be the Hessian of the restored antipodal pair loss at the endpoint pair. Let $R_i(a_i,g,b)$ be the core expected loss of pair row $i$ with own squared length $a_i$, partner entry $g$, and intercept $b$. Write $R_{bb},R_{bbb}$ for the intercept derivatives of either row at $(A,-A,b_*)$, and set $D_g=\partial_g(R_1+R_2)|_{(A,A,-A,b_*,b_*)}$.

For fixed $q>0$ the pair rows are analytic near this endpoint. In their core, the offset $b+gX_j$ stays above $-a_i$, and the zero of $b+gy$ is in the interior for uniform partner input $y$. Integrating over the appropriate intervals gives analytic expressions. The bounds needed below are

$$
R_{bb}\longrightarrow2,\qquad R_{bbb}/q\longrightarrow2,\qquad D_g=O(q^2)\quad(q\downarrow0).
$$

For detail, the target-zero part of the core risk for $g<0$ is $S^2 b^2+Sq\, b^3/(3|g|)$. Its second derivative tends to $2$ and its third derivative divided by $q$ tends to $2$. When the own input is uniform and the partner is zero, the risk is quadratic in the positive intercept. When both are uniform, the own-input integrated risk and its derivatives through third order in the intercept are bounded near the endpoint. This follows from the quadratic formula with the correction $(a_i+1)(b+gy)^3/(3a_i^2)$ on $b+gy<0$ and its integral over $y>b/|g|$. This support has probability $q^2$. The partner derivative has the same $q^2$ bound on that support; the target-zero support contributes $O(q b_*^3)$ and the partner-zero supports have no $g$ dependence. These observations give the displayed estimates.

Let $U$ be an independent uniform own input for the singleton, put $V=\sqrt A(z_1X_1+z_2X_2)$, and write $L=b+V$. The exact risk has a uniform expansion on every bounded scaled set,

$$
P_q(1)+\delta^2 Q_q(p,z,u,b)+\delta^3 C_q(p,z,u,b)+o(\delta^3).
$$

The quadratic coefficient is

$$
\begin{aligned}
Q_q={}&\tfrac12p^\top H p+\tfrac A2 D_g(z_1+z_2)^2
       +\tfrac A2\sigma^2 R_{bb}(z_1^2+z_2^2)\\
     &+ S\,\mathbb E(L_+)^2+q\,\mathbb E(uU+L)^2.
\end{aligned}
$$

For the pair this uses $\mathbb E(X_3-\mu)=0$ and the change in its internal Gram entry $A\delta^2(z_1+z_2)^2/2+O(\delta^3)$. For the singleton the target-zero squared hinge contributes the fourth term. For the own-uniform case, its affine residual gives the last term, and clipping first contributes at cubic order.

The uniform expansion for the pair follows from analyticity and bounded inputs, by taking $\delta$ small relative to the fixed positive endpoint bias. For the singleton, its offset is $\delta L+O(\delta^2)$ uniformly in the inputs, with the second-order offset coefficient a continuous polynomial in the scaled variables. The squared positive part has Lipschitz derivative, so Taylor expansion at $L$ gives the target-zero expansion with a uniform remainder after factoring out $\delta^2$. The own-uniform row integral is exactly

$$
\frac{(a_3-1)^2}{3}+(a_3-1)z+z^2+
\frac{a_3+1}{3a_3^2}\min(z,0)^3
$$

for the small intercept $z=b_3+g_{13}X_1+g_{23}X_2$. This formula gives a uniform cubic expansion as well. In particular $C_q$ is continuous in all scaled variables.

## 3. Optimizing the quadratic coefficient

Profiling $u$ gives $u=-3\mathbb E L/2$ and the profiled singleton own-uniform term $q\bigl(\operatorname{Var}V+(\mathbb E L)^2/4\bigr)$. The pair term depending on $z$ is positive definite for small $q$, since its diagonal coefficient is $q/3+o(q)$ and its opening term has coefficients $O(q^2)$. With $H$ positive definite and $\mathbb E(uU+L)^2$ strictly convex in $(u,b)$ for fixed $z$, $Q_q$ is strictly convex and coercive. The other singleton term is convex as the expectation of a squared positive part of an affine form. The minimizer on each of the two feasible halfspaces is unique and satisfies $p=0$. Uniqueness and pair exchange symmetry give $z_1=z_2$. Positive homogeneity of degree two, together with positivity away from zero, puts each minimizer on its halfspace boundary. Thus $z_1=z_2=1/2$ on the positive halfspace and $z_1=z_2=-1/2$ on the negative halfspace.

The negative halfspace wins for sufficiently small $q$. The two symmetric angle pairs have equal pair contributions and equal $\operatorname{Var}V$. On the negative side the choice $b=0$ makes the target-zero term vanish and gives $(\mathbb EV)^2/4=O(q^2)$. A competitive positive-side choice would need $b\to0$ to have $(b+\mathbb EV)^2/4\to0$. But the target-zero singleton term on the event where only the first pair feature is active, divided by $q$, would give a lower limit of $\int_0^1(x/2)^2\,dx=1/12$. This is a contradiction.

At the winning angle pair $V=-(\sqrt A/2)(X_1+X_2)$. After profiling $u$, the first derivative of $Q_q$ in $b$ is

$$
2S\,\mathbb E(b+V)_++\frac q2(b-\sqrt A\,\mu).
$$

At zero it is negative. At the unique root $b>0$, the all-zero partner event implies $2S^3 b\le(q/2)\sqrt A\,\mu$. Thus $b=O(q^2)$ and $u=-3(b-\sqrt A\,\mu)/2$ satisfies $u/q\to3/4$. The minimum $Q_q^*$ obeys $Q_q^*/q\to1/6$ by the isotropic lower bound and the same negative trial.

## 4. Cubic coefficient at the unique quadratic optimizer

Evaluate $C_q$ at this optimizer. Set $D_i=\sqrt A\,z_i$ for $i=1,2$ and $\kappa_3=\mathbb E(X_3-\mu)^3$. Since the pair scale and intercept shifts vanish there,

$$
g_{i3}=\delta D_i+\tfrac12\delta^2 uD_i+O(\delta^3),\qquad
g_{12}=-A+\tfrac12 A\delta^2+O(\delta^4).
$$

The internal pair entry therefore contributes no cubic term. The two pair rows together give the cubic coefficient

$$
\frac12 R_{bb}\sigma^2 u\sum_{i=1}^2D_i^2
+\frac16R_{bbb}\kappa_3\sum_{i=1}^2D_i^3.
$$

The first term comes from the expansion of the nuisance variance and the second from its third centered moment. Since $\sigma^2/q\to1/3$, $\kappa_3/q\to1/4$, $\sum D_i^2\to1/2$, and $\sum D_i^3\to-1/4$, the two terms divided by $q^2$ tend to $1/8$ and $-1/48$.

For the singleton the offset is $\delta L+\delta^2 uV/2+O(\delta^3)$. Its target-zero cubic term is $S u\,\mathbb E[L_+V]=O(q^5)$, because $V\le0$, $L_+>0$ implies $|V|\le b$, and $u=O(q)$, $b=O(q^2)$. The active affine cubic term is $q u\,\mathbb E[(uU+L)V]=O(q^3)$, using $\mathbb E|V|=O(q)$ and $\mathbb E V^2=O(q)$. The active clipping cubic term is $(2q/3)\mathbb E\min(L,0)^3$. The all-zero partner event contributes zero to this moment. Each of the two one-active partner events has probability $qS$ and contributes, conditionally, a limit of $(-1/2)^3/4=-1/32$. The two-active event is $O(q^2)$. Consequently the clipping term divided by $q^2$ tends to $-1/24$. The full evaluated cubic coefficient $C_q^*$ satisfies

$$
\frac{C_q^*}{q^2}\longrightarrow\frac18-\frac1{48}-\frac1{24}=\frac1{16}>0.
$$

## 5. Passing the expansion to the optimized value

At fixed small $q$, the scaled cap minimizers stay bounded by §1. The quadratic optimizer is itself feasible in scaled coordinates, hence gives an upper bound using the uniform expansion. Compactness and uniqueness of the quadratic optimizer imply convergence of the scaled minimizers to it. For the lower bound, the quadratic part at every scaled minimizer is at least $Q_q^*$ and its cubic part tends to $C_q^*$. The upper and lower bounds therefore give

$$
P_q(\cos\delta)=P_q(1)+\delta^2 Q_q^*+\delta^3 C_q^*+o(\delta^3).
$$

Since $\delta^2=2(1-c)+O((1-c)^2)$ and $\delta^3=2\sqrt2(1-c)^{3/2}+o((1-c)^{3/2})$, the coefficients in the first display are $k_q=2Q_q^*$ and $d_q=2\sqrt2\,C_q^*$. An analytic extension across $1$ would have a remainder of order at least two after its constant and linear terms. The positive $3/2$ term contradicts that extension.
