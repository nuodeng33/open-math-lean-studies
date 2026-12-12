# A monotone series for the critical coherence in all dimensions

Let $m>n\ge2$, $q=1-S\in(0,1)$, and $v=q/3-q^2/4$. Write $L_*$ for the unrestricted minimum, $c_*$ for the first cap attaining it, $K_0=16/(3q)$, $M=mq/3+m(m-1)q^2/4$, and
$$
e_N=\frac{\sqrt{K_0}(\sqrt n+1/2)}{N},\qquad
E_N=\left(4mK_0 M+2\sqrt{(m-n)v\,mM}\right)e_N^2.
$$
The following finite tables use only direction grids, length grids and one-variable bias minimization. They produce certified **lower** bounds on $c_*$ that increase to its exact value. This gives a second representation of the general critical cap, alongside the [finite univariate root formula](FINITE-ROOT-FORMULA.md). It does not require constructing any of the large trace matrices.

## 1. Explicit tables

For integer $N\ge1$, list the nonzero directions $u=z/\|z\|$ for integer vectors $z$ with $\|z\|_\infty=N$. List all $m$-column encoders whose columns are zero or $(j/N)\sqrt{K_0}\,u$, $1\le j\le N$. At each encoder $W$ let $F(W)$ be its least loss over biases. Evaluate this by minimizing each row's piecewise polynomial in its raw bias at breakpoints, endpoints and derivative roots of degree at most $m+1$, as in the [planar series](UNIFORM-PLANAR-SERIES.md#2-a-finite-table-at-resolution-n). The same compact bias interval $[-mK_0,1+mK_0]$ works by clamping. Zero columns use the mean bias.

Let $U_N$ be the smallest listed loss, and let $a_N$ be the smallest coherence among entries with $F(W)\le U_N+E_N$. Use zero coherence when there are fewer than two nonzero columns. Define
$$
b_N=\max(0,a_N-2\sqrt n/N),\qquad
B_j=\max_{0\le i\le j}b_{2^i}.
$$
Then
$$
L_*\le U_N\le L_*+E_N,\qquad
B_j\uparrow c_*,\qquad
c_*=B_0+\sum_{j\ge1}(B_j-B_{j-1}).
$$
The series has nonnegative terms. Selecting all entries within the stated tolerance is essential: the best grid representative alone could select an optimum with higher coherence at a tie.

## 2. Rounding an unrestricted optimizer

By [compact attainment](ATTAINMENT-AND-PLANAR-JUMPS.md), take an unrestricted minimizer of coherence $c_*$ with column norms at most $\sqrt{K_0}$. For each nonzero unit direction $u$, round the coordinates of $Nu/\|u\|_\infty$ to nearest integers. The resulting vector has sup norm $N$. Its normalization is within $\sqrt n/N$ in Euclidean distance of $u$, since the original vector has norm at least $N$, the rounding error has norm at most $\sqrt n/2$, and normalization costs at most twice the error divided by the original norm. Round each length to nearest grid level, keeping exact zeros. A column can disappear, which removes pair constraints. Each error column has norm at most $e_N$ and every surviving normalized pair changes its inner product by at most $2\sqrt n/N$. Hence the rounded coherence is at most $c_*+2\sqrt n/N$.

Let $\Delta$ be the change of encoder, and keep the original optimal biases. With $T=\sum_iX_i$ write the score increment as
$$
\Delta Z=(W^\top\Delta+\Delta^\top W)X+\Delta^\top\Delta X .
$$
The absolute values of the coordinates of $\Delta Z$ and of the last term alone are bounded by $2\sqrt{K_0}e_N T$ and $e_N^2 T$, respectively, using the length bound on both encoders for the first estimate. Let $g_i=2((Z_i)_+-X_i)\mathbf1_{Z_i>0}$ at the original score. The differential of the loss with respect to the encoder in direction $\Delta$ is $\mathbb E[g^\top(W^\top\Delta+\Delta^\top W)X]$. If the own column is nonzero and its input is uniform, the tie has measure zero conditional on the others. On the zero-input atom squared positive part is differentiable. A dropped column has positive mean bias. Bounded difference quotients justify integration. Since the minimum is unrestricted the differential vanishes.

The [one-sided quadratic bound](UNIFORM-PLANAR-SERIES.md#3-a-quadratic-error-bound-through-every-hinge) therefore bounds the cost increase by
$$
\mathbb E\|\Delta Z\|^2 + \mathbb E[g^\top\Delta^\top\Delta X]
\le 4mK_0 e_N^2 M+2\sqrt{(m-n)v\,mM}\,e_N^2,
$$
where $\mathbb E\|g\|^2\le4L_*\le4(m-n)v$. Reoptimizing the biases can only improve this bound. The rounded optimizer qualifies for the comparison defining $a_N$, so $b_N\le c_*$. Conversely a minimizing entry for $a_N$ has loss at most $L_*+2E_N$. Its encoders and optimized biases lie in a common compact set. Any subsequential limit is optimal and has coherence at most the corresponding limiting coherence by the closed squared Gram inequalities. Taking a subsequence realizing the lower limit shows $\liminf a_N\ge c_*$, proving convergence.

## 3. A dimension-dependent asymptotic exponent

For fixed $m,n,q$ write $\rho(s)$ for the smallest squared cap attaining loss at most $L_*+s$, $s\ge0$. The compactness argument gives $\rho(s)\to h_*=c_*^2$ as $s\downarrow0$. For $K$ the algebraic degree bound of [the compressed sign table](FINITE-ROOT-FORMULA.md#5-table-size-and-algebraic-degrees),
$$
h_*-\rho(s)=O_{m,n,q}(s^{1/(2K)}).
$$
Indeed, specialize the table at this $q$ and $y=L_*+s$. Drop polynomials vanishing identically in $(s,h)$, and in each remaining polynomial divide out the largest common power of $s$. Include the endpoints $h,1-h$. The resulting finite family $f(s,h)$ has $f(0,h)$ a nonzero polynomial of degree at most $2K$. Every $\rho(s)$ for $s>0$ is a root of some member by the threshold rule. Members that are nonzero at $(0,h_*)$ cannot contribute for sufficiently small $s$. For each remaining member the multiplicity $j$ of $h_*$ in $f(0,h)$ lies between one and $2K$. Near $h_*$ its absolute value is bounded below by a positive constant times $|h-h_*|^j$. Its variation in $s$ is uniformly $O(s)$ there. Comparing these bounds at a root yields the assertion for the finite family.

Now $a_N^2\ge\rho(2E_N)$, and $c_*\ge1/n$ by the [simplex jump](SIMPLEX-JUMPS.md#the-first-packing-jump-at-every-sparsity). Division by $c_*+a_N$ gives
$$
0\le c_*-B_j\le n\bigl(h_*-\rho(2E_{2^j})\bigr)+2\sqrt n/2^j=O_{m,n,q}(2^{-j/K}).
$$
The exponent is a worst-case algebraic bound. Its implicit constant can depend on the input. The finite-table lower bounds in §1 are valid at every resolution without that constant.
