# A uniformly convergent formula for both planar frontiers

For $m=3,5$, write $q=1-S$, $v=q/3-q^2/4$ and $P(c)=P_{m,2,S}(c)$. The [finite root rule](FINITE-ROOT-FORMULA.md) determines the exact value with large trace matrices. Here is a second formula using only separate one-variable bias profiles, finite comparisons and an absolutely converging series. Its error bound holds **simultaneously** for $0<q<1$ and $0\le c\le1$, including at the support jumps. The number of length and angle grid indices is at most nine. The grid still grows rapidly with resolution.

## 1. A common bound independent of sparsity

At every optimizer every row costs at most $v$: deleting a column and setting its bias to the mean can only improve the remaining rows after [conditional bias shifts](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain). For a column of squared length $a\ge1$ its row costs at least $q(a-1)^2/[3(a+1)^2]$. For $q\ge1/9$ these bounds imply $a<49$, since
$$
\frac{1}{3}\left(\frac{48}{50}\right)^2>\frac13-\frac1{36}\ge v/q .
$$

For $0<q\le1/9$ let $r$ be the largest feasible column count, namely the largest of $2,\ldots,m$ with $c\ge\cos(\pi/r)$. In any optimizer at least $m-r$ rows cost $v$ because they have zero columns, and the best possible constant is the mean. We exhibit a feasible $r$-column block of cost less than $3q/10$. Thus every stored row in an optimum costs less than $3q/10$, which again implies $a<49$.

* For two columns use exact orthogonal storage. For three take the unit equilateral triangle with negative cross entries and zero biases.
* For four take the vectors $(6/5,0),(0,1),(-7/10,-7/10),(17/20,-17/20)$ with biases $-1/2,0,0,-1/2$.
* For five take oriented regular pentagon directions, common squared length $5/4$ and bias $-1/4$.

For a fixed trial, loss divided by $q$ is a polynomial of degree at most $r-1$ since the empty support has zero loss. The [exact replay](verify_uniform_planar_series.py) checks its Bernstein coefficients on $[0,1/9]$ over $\mathbb Q$ or $\mathbb Q(\sqrt5)$. Upper bounds for all coefficients are $0.044,0.272,0.285$ for $r=3,4,5$ respectively. Hence **all** column norms at all planar optima in these two problems are at most seven. Clamping biases to $[-49m,1+49m]$ preserves the minimum: beyond these bounds predictions vanish or are at least one throughout the cube.

## 2. A finite table at resolution $N$

Let $\alpha=\arccos c$. For each feasible count $r=2,\ldots,m$ put $B_r=\pi-r\alpha$ and list the following encoders:
$$
\begin{aligned}
\theta_1&=0,\qquad \theta_i=(i-1)\alpha+B_r j_i/N \quad(2\le i\le r),\\
0&=j_1\le j_2\le\cdots\le j_r\le N,\\
W_i&=\epsilon_i(7 k_i/N)(\cos\theta_i,\sin\theta_i),\quad
k_i\in\{0,\ldots,N\},\quad\epsilon_i=\pm1,\quad \epsilon_1=1.
\end{aligned}
$$
All indices are integers. Append $m-r$ zero columns. Every consecutive projective gap, including the wrap, is at least $\alpha$. This is exactly the cap condition for the listed directions. Zero lengths can only drop constraints. At $c=1$ repeated lines and the end angle $\pi$ are allowed. With the fractions $j_i/N,k_i/N$ replaced by ordered angle coordinates and arbitrary length fractions in $[0,1]$, this list covers an optimizer by cyclic projective order and the bound in §1. At $B_r=0$ the angle list collapses to the unique equally spaced line system.

For fixed columns, independently minimize each row in its one raw bias. Break the bias interval at the negatives of all subset sums of that Gram row. On each resulting piece the [conditional cube formula](STATIONARY-CRITICAL-CAP.md#52-exact-generator-of-rational-pieces) gives a polynomial of degree at most $r+2$ in the bias, dropping zero nuisance coefficients before integration. A zero column costs $v$. Use endpoints and every real derivative root in the piece, taking endpoints alone for a constant polynomial. Thus the largest bias-root degree is $r+1\le6$. At algebraic cap the directions are algebraic: the complex number with argument $B_r$ on the upper semicircle is $-(c-\mathrm i\sqrt{1-c^2})^r$, and the required $N$th root has argument in $[0,\pi/N]$. Select that unique root and take its indicated powers.

Write $U_N$ for the smallest summed loss in the finite table. This uses at most $\sum_r 2^{r-1}(N+1)^r\binom{N+r-1}{r-1}$ rows of encoder choices. Separate support counts allow for the case where old directions prevent insertion of a new line.

## 3. A quadratic error bound through every hinge

Put $K=49$, $T=\sum_{j=1}^m X_j$, $M=\mathbb E T^2=mq/3+m(m-1)q^2/4$. Then
$$
0\le U_N-P(c)\le\frac{C_m(q)}{N^2},\qquad
C_m(q)=3mK^2M+\frac{\pi^2K}{4}\sqrt{(m-2)v\,m M}.
$$

To prove this, round an optimal tuple while keeping its biases fixed. Round each length fraction independently to the two neighboring grid points with probabilities preserving its mean. For all angle fractions $u_i$ use **one common** $Z$ uniform on $[0,1)$, independent of the length roundings, and set $j_i=\lfloor Nu_i+Z\rfloor$. Order and both endpoints are preserved. The rounded difference of any two angle indices is one of the two neighboring integers to $N(u_i-u_j)$ and has that exact mean. Its error in radians has mean zero and variance at most $\pi^2/(4N^2)$.

Write $\Delta G$ for the change of Gram and use $\mathbb E_R$ for the rounding expectation. For $i\ne j$ the lengths are independent and unbiased, and Taylor's bound on the cosine gives $|\mathbb E_R\Delta G_{ij}|\le K\pi^2/(8N^2)$. The diagonal mean error is a variance, at most $K/(4N^2)$. For a bound on the second moment of an off-diagonal error, first vary the angle with both rounded lengths fixed. Its squared change averages at most $K^2\pi^2/(4N^2)$. At the original angle the two rounded lengths give a product error of mean zero and second moment at most $K^2/(2N^2)$ by independence. A sharper combination follows by conditioning on the angle first: the product of rounded lengths has the original product as its conditional mean, so the cross term between its centered error times the rounded cosine and the change of cosine times the original product vanishes. The product variance estimate uses $\mathbb E A^2\,\mathrm{Var}(B)+(\mathbb E B)^2\mathrm{Var}(A)$ for independent rounded lengths $A,B$. The sum is bounded by $K^2(2+\pi^2)/(4N^2)<3K^2/N^2$. On the diagonal the square map on $[0,7]$ is $14$-Lipschitz, giving at most $K^2/N^2$.

At a target $x\ge0$, write $\ell(z)=(x-z_+)^2$. The function $\ell(z)-z^2=x^2-(-z)_+^2-2xz_+$ is concave, so for every increment $e$,
$$
\ell(z+e)\le\ell(z)+g(z)e+e^2,\qquad
g(z)=2(z_+-x)\mathbf1_{z>0}.
$$
The chosen supergradient is valid also at zero. With $e_i=(\Delta G X)_i$ the conditional means have absolute value at most $K\pi^2 T/(8N^2)$ and the conditional second moments are at most $3K^2 T^2/N^2$ by weighted Cauchy–Schwarz. The summed expected squared first-order coefficients satisfy $\sum_i\mathbb E g_i^2\le4P(c)\le4(m-2)v$. Applying Cauchy–Schwarz to the linear term proves the stated upper bound on the mean rounded loss. The best grid point, after bias optimization, is at least as good. Feasibility gives the lower bound.

Consequently on the whole parameter domain
$$
P(c)=U_1-\sum_{j=0}^{\infty}\bigl(U_{2^j}-U_{2^{j+1}}\bigr).
$$
The grids are nested, the terms being subtracted are nonnegative, and the residual after reaching resolution $2^j$ is at most $4^{-j} C_m(q)$. Here $C_m(q)=O_m(q)$ as $q\downarrow0$, so even the expansion of $P(c)/q$ is uniformly convergent. For a known support count the corresponding mean and second-moment bounds on each Gram entry can be sharpened to $K\max(2,B_r^2)/(8N^2)$ and $K^2\max(4,2+B_r^2)/(4N^2)$. The constant terms retain diagonal rounding even if $B_r=0$. When several counts can be optimal take the largest resulting error bound. Replacing seven by a smaller certified norm bound also requires rescaling the length grid. In particular the sign of a strict value improvement can be certified from disjoint finite enclosures. Exact equality, which matters for the critical cap, is handled by the [finite sign formula](FINITE-ROOT-FORMULA.md).
