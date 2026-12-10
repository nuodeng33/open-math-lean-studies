# Exact O4 value at the first planar packing cap for three features

For the [original tied ReLU objective](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O4.md), let $m=3$, $n=2$, $q=1-S$, and fix the coherence cap $c=1/2$. For all sufficiently small $q>0$, every global optimizer has three directions forming an oriented equilateral triangle, a common squared length $a(q)$, and a common bias $b(q)>0$. The pair $(a(q),b(q))$ is the branch through $(1,0)$ of two explicit rational stationary equations below. This gives the exact fixed-$q$ value at the cap, rather than only the leading sparse limit. The [all-sparsity equilateral profile](EQUILATERAL-ALL-SPARSITIES.md) also evaluates this symmetric family outside the range of the global theorem. The [dense plateau theorem](DENSE-FIRST-CAP.md) establishes global optimality for sufficiently small positive $S$ near the first packing cap. In particular,
$$
P_{3,2,1-q}(1/2)=\frac38 q^2+\frac7{1024}q^3+O(q^4).
$$

## Geometry and strict convexity near the limiting triangle

The [high-sparsity envelope](THREE-FEATURE-HIGH-SPARSITY.md) at $c=1/2$ gives column lengths tending to one and biases to zero, with limiting unit Gram matrix having all off-diagonal entries $-1/2$. For any three nonzero columns at this cap the projective gaps are all $\pi/3$: each is at least $\pi/3$ and the sum is $\pi$. Their absolute correlations are therefore exactly $1/2$. The limiting classification forces every actual optimizer at small $q$ to have all three signed correlations equal to $-1/2$.

Write $a_i=\|W_i\|^2$ and $b_i$ for the six remaining parameters; the off-diagonal entry is $-\sqrt{a_i a_j}/2$. The loss is strongly convex on a small fixed convex box about $a_i=1,b_i=0$ for sufficiently small $q$. This follows by separating event weights in each row:

- When only the row's own input is uniform the contribution is $q(1-q)^2\phi_{a_i}(b_i)$, where $\phi_a(z)=\int_0^1[x-(ax+z)_+]^2\,dx$. At $(a,z)=(1,0)$ its Hessian is $\begin{psmallmatrix}2/3&1\\1&2\end{psmallmatrix}$, positive definite. The $-a<z<0$ formula differs from the $z\ge0$ formula by $(a+1)z^3/(3a^2)$, so their Hessians agree as $z\to0$. The sum of these terms supplies a strong convexity constant $\gamma q$ on a sufficiently small fixed box, for some $\gamma>0$.
- The all-zero term $(1-q)^3(b_i)_+^2$ is convex. When the row input is zero and exactly one partner is uniform, its conditional risk is $(b_i)_+^3/(3h)$, with $h=\sqrt{a_i a_j}/2$, since $b_i<h$ on the box. These terms have weights at most $q$. Their second derivatives tend uniformly to zero as the box shrinks toward $a_i=1,b_i=0$. Choose a small enough fixed box that their combined negative curvature is bounded by $\gamma q/2$.
- All remaining terms have total weight $O(q^2)$ and gradients that are uniformly Lipschitz on the box. To see this before averaging over the partner inputs, the row input is either zero, giving $z_+^2$, or uniform, giving $\phi_a(z)$. The first derivatives of $\phi_a$ agree at $z=-a,0$ and the piecewise Hessians are bounded when $a$ is bounded away from zero and $z$ is bounded. The translated intercepts and their derivatives in the parameters are uniformly bounded on the box. The gradient Lipschitz bound thus survives averaging over the partners.

With the signed triangle held fixed, every length and bias in this box is feasible at cap $1/2$. The box gives strict convexity for sufficiently small $q$, and the high-sparsity localization contains every global minimizer in its interior. The loss is invariant under simultaneous permutation of the pairs $(a_i,b_i)$. Uniqueness in the box then gives $a_i=a$ and $b_i=b$ for all three features. The remaining geometric freedom is ambient orthogonal transformation.

## Exact scalar formula and the analytic branch

Set $S=1-q$, $h=a/2$, and $Z=b-h(X_2+X_3)$, with the original independent input law. For $0<b<h$, one always has $Z>-a$. Put $m_0=1$, $m_j=q/(j+1)$ for $j\ge1$, and define
$$
M_j=\sum_{k=0}^{j}\binom jk m_k m_{j-k},\quad
Z_j=\sum_{k=0}^{j}\binom jk b^{j-k}(-h)^k M_k,\quad
Z_j^+=S^2 b^j+\frac{2qS\,b^{j+1}}{h(j+1)}
              +\frac{q^2 b^{j+2}}{h^2(j+1)(j+2)}\quad(j=2,3).
$$
Here $Z_j=\mathbb E Z^j$ and $Z_j^+=\mathbb E(Z_+)^j$. The positive-part formula comes from the three partner support cases: zero uniform partners, one uniform partner restricted to $[0,b/h]$, and two uniform partners restricted to $x+y\le b/h<1$.

The exact row risk is
$$
R(q,a,b)=S Z_2^+
 +q\left[\frac{(a-1)^2}{3}+(a-1)Z_1+Z_2
           +\frac{a+1}{3a^2}(Z_3-Z_3^+)\right].
$$
For the uniform own input, start from the unclipped quadratic and integrate the difference on $0\le x\le -z/a$ if $-a<z<0$. The correction is $(a+1)z^3/(3a^2)$ there and zero for $z\ge0$, giving the third-moment difference in this formula.

The rational expression for $R$ extends analytically to a neighborhood of $(q,a,b)=(0,1,0)$, even though $Z_j^+$ was derived on the positive-bias side. At $q=0$ it is $b^2$, independent of $a$, so $R_a/q$ extends analytically. The stationary equations are
$$
R_a/q=0,\qquad R_b=0.
$$
Both vanish at $(0,1,0)$, and their $(a,b)$-Jacobian there is $\begin{psmallmatrix}2/3&1\\0&2\end{psmallmatrix}$. The implicit function theorem gives a unique analytic branch. Substituting the moments gives $a'(0)=11/32$, $b'(0)=0$, and
$$
R_b(q,1+(11/32)q,0)=-\frac{31}{96}q^2+O(q^3).
$$
The coefficient of order $q^2$ in $a(q)$ affects this derivative only at order $q^3$, since the $a$-derivative of $R_b$ vanishes identically in $a,b$ at $q=0$. Consequently
$$
a(q)=1+\frac{11}{32}q+O(q^2),\qquad
b(q)=\frac{31}{192}q^2+O(q^3)>0.
$$
Thus $0<b(q)<a(q)/2$ for positive small $q$, and the branch does lie on the side where the expression equals the actual row risk. The branch is stationary in the full six-parameter box: the partial derivatives of each kind agree by symmetry, and their sum is zero on the common-parameter restriction. Strong convexity and localization identify it with the global minimizer.

The exact cap value in this regime is therefore $3R(q,a(q),b(q))$. Its expansion is $3q^2/8+7q^3/1024+O(q^4)$, independent through degree three of the unknown coefficient of order $q^2$ in $a$ and order $q^3$ in $b$. The Taylor coefficients and Jacobian were checked by exact symbolic manipulation. The localization, strong convexity and implicit-function steps are classical.
