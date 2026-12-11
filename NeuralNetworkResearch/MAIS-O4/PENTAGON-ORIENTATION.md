# Regular pentagon directions through activation 0.087

Let $q=1-S$ and $h=(1+\sqrt5)/4$. At $c=h$ and $0<q\le87/1000$, every minimizer of $P_{5,2,S}(c)$ has the oriented directions of a regular pentagon. The proof determines the directions at this cap. The equal-length and equal-bias conclusions at sufficiently high sparsity use the separate local curvature argument. [Five-line cap theorem](EXACT-FIVE-LINE-CAP.md)

The support theorem through $q=173/1000$ forces five nonzero columns and equally spaced projective lines. Write $d=h-1/2$. For the regular orientations, correlations of projectively adjacent lines are $-h$, and those at distance two are $d$. Reversing any subset of the five directions multiplies incident correlations by the corresponding signs. Up to simultaneous reversal and the dihedral group of the projective gaps, the nonregular orientations are reversals of one line, two adjacent lines, or two lines at distance two. [Third packing jump](ATTAINMENT-AND-PLANAR-JUMPS.md#an-explicit-third-packing-jump-through-q0173)

## A bound using the positive partners of each row

Let $a>0$ be a row's diagonal Gram entry, and let $a u_1,\ldots,a u_k$ be its positive off-diagonal entries. Retain the own singleton with probability $qS^4$ and the event in which the target and all nonpositive partners are inactive. On the latter event, the $k$ positive partner inputs retain independent sparse-uniform laws. Zero correlations, if present, can also be required inactive. The event has probability $S^{5-k}$, so the retained risk divided by $qS^4$ is
$$
R(a,b)=\int_0^1 ((a x+b)_+-x)^2\,dx
       + \frac{W}{q}\,\mathbb E\left[\left(a\sum_j u_j X_j+b\right)_+^2\right],
\qquad W=S^{1-k}.
$$
Both original supports are disjoint. The expression is nondecreasing in each $u_j$ because its second term is the squared positive part of an increasing affine score.

For $b=-at\le0$ with $t<1$, the clipping inequality
$$
\left(\sum_j u_jX_j-t\right)_+\ge\sum_j (u_jX_j-t)_+
$$
allows all the individual second moments and all the pairwise products of first moments to be retained. Each first moment is $q(u_j-t)_+^2/(2u_j)$, and each second moment is $q(u_j-t)_+^3/(3u_j)$. At a zero ratio take both expressions to be zero. Independence gives the row gain bound relative to $1/3$
$$
G_{-}(t) =
\frac{4-3t^2-t^3}{
12\left[1+
W\displaystyle\sum_j \frac{(u_j-t)_+^3}{u_j(1-t)^3}
+\frac{3qW}{2}\displaystyle\sum_{j<\ell}
\frac{(u_j-t)_+^2(u_\ell-t)_+^2}{u_j u_\ell(1-t)^3}\right]}.
$$
Indeed the own singleton contributes the linear term $-a(1-t)^2(t+2)/3$ and quadratic term $a^2(1-t)^3/3$. Minimization of the quadratic in the free slope gives the stated gain. For $t\ge1$ the own singleton alone costs $1/3$. The clipping inequality follows by summing the terms with $u_jX_j>t$, which subtracts at least one copy of $t$ whenever the right-hand side is positive. [Lean clipping inequality](../Formal/MAISSparseUniform.lean)

For $b\ge0$, the retained risk is the quadratic
$$
R(a,b) = \frac13-\frac{2a}{3}-b+\frac{D}{3}a^2+C ab+B b^2,
$$
where
$$
D=1+W\sum_j u_j^2+\frac{3qW}{2}\sum_{j<\ell}u_j u_\ell,\qquad
C=1+W\sum_j u_j,\qquad B=1+\frac{W}{q}.
$$
If $q\in[q_-,q_+]$, use $W_-=(1-q_-)^{1-k}$ in the positive sums when $k\ge1$, and $q_-$ for the pair factor. The constant $B$ is at least both $1+W_-/q_+$ and $k+1/q_+$ by $(1-q)^{1-k}\ge1+(k-1)q$. At degree zero $B=1/q$. All these substitutions bound the quadratic from below for $a,b\ge0$. For the substituted coefficients, eliminating $a$ over $\mathbb R$ and minimizing over $b\ge0$ bounds the gain by
$$
G_+=\frac{1}{3D}+\frac{(D-C)_+^2}{D(4BD-3C^2)}.
$$
The verifier checks positivity of the denominator for each vector of lower ratios it uses.

## Rational cover and comparison

Sort the column lengths in nondecreasing order and use the four ratios of consecutive lengths as coordinates on $[0,1]^4$. The smaller over the larger norm at ranks $i<j$ is the product of the consecutive ratios from $i$ to $j-1$. Its reciprocal gives the other directed ratio on the same edge. Every positive Gram ratio is bounded below by using the lower endpoints for the product and the upper endpoints for the product being inverted. Use $809/1000<h$, $309/1000<d$, truncate at $4$, and round downward to a multiple of $1/512$. There are 180 distinct graphs after ordering the three sign patterns by length, including every tie.

For the nonpositive bias bound, subdivide $0\le t\le1$. The numerator is decreasing. The singleton leakage normalized by $(1-t)^3$ is decreasing for $u\le1$ and increasing for $u\ge1$, so an endpoint bounds it from below. For the pair term use the upper endpoint of $t$ in each numerator and the lower endpoint of $t$ in the denominator. Round leakage and pair quantities down and gains up, using integer arithmetic. For each ratio box, sum the larger of the two sign-specific gains over the five rows. Subdivide until the sum establishes the loss floor on that box. [Rational cover](verify_pentagon_orientation.cjs)

| Activation interval | Nonregular loss floor in units of $qS^4$ | Ratio boxes |
| --- | ---: | ---: |
| $(0,41/500]$ | $1/3$ | 36,816 |
| $[41/500,87/1000]$ | $349/1000$ | 68,382 |

The symmetric trial with squared length $5/4$ and bias $-6/25$ beats the first floor. The trial with squared length $123/100$ and bias $-1097/5000$ beats the second. Exact conditional cube moments enclose $\sqrt5$ and verify the positive margin on each closed interval after removing the common factor $q$. Hence every nonregular orientation loses strictly on both intervals. [Exact trial comparison](exact_support_loss.py)

Run from the repository root.

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_pentagon_orientation.cjs
python -B NeuralNetworkResearch/MAIS-O4/exact_support_loss.py
~~~
