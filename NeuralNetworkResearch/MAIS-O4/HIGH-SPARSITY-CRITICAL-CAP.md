# The critical coherence cap is one when $n<m\le 2n$ at high sparsity

For the tied ReLU autoencoder in [MAIS-A4, Problem 5.1](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A4/MAIS-A4.tex#L323), let $q=1-S$, $\mu=q/2$, and $v=q/3-q^2/4$. Each input coordinate is independently zero with probability $S$ and uniform on $[0,1]$ with probability $q$. Write $G=W^\top W=(g_{ij})$ for the Gram matrix and $a_i=g_{ii}$.

**Theorem.** For each $n\ge2$ and $n<m\le2n$, there is $q_0(m,n)>0$ such that for $0<q<q_0(m,n)$, every unconstrained minimizer has $d=m-n$ pairs of oppositely directed nonzero columns, together with $n-d$ single columns. The $n$ block directions are mutually orthogonal. In particular

$$
c^*(m,n,1-q)=1.
$$

For $m>2n$, the [general high-sparsity bounds](GENERAL-HIGH-SPARSITY-CRITICAL-BOUNDS.md) give a uniform singleton expansion and a critical-cap limit for fixed excess over $2n$. For $m=n+1$, the [explicit one-excess comparison](EXPLICIT-ONE-EXCESS-CRITICAL-CAP.md) gives the sufficient range $0<q\le1/(20000m^2)$. The [planar three-feature calculation](EXPLICIT-THREE-FEATURE-CRITICAL-CAP.md) gives $0<q\le10^{-4}$ when $m=3$.

## 1. Localization at unit antipodal blocks

Use $d$ unit antipodal pairs and $n-d$ perpendicular unit single columns, with all biases zero. Each single coordinate is reconstructed exactly. In a pair, the only error occurs when both members are active and equals $2\min(X_i,X_j)^2$. Thus the loss is exactly $dq^2/3$. Attainment at $c=1$, as at every cap, follows from the [common compact domain argument](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain).

Take any sequence of unconstrained minimizers with $q\downarrow0$. On the event that only coordinate $i$ is active, the conditional own-row integral

$$
\int_0^1 [x-(a_i x+b_i)_+]^2\,dx
$$

is at most $dq/(3S^{m-1})$. Pick one point in each of $[1/8,1/4]$ and $[3/4,7/8]$ where the squared residual is at most eight times this integral. Both predictions are eventually positive. Subtracting the two affine residual equations gives $a_i\to1$, and then $b_i\to0$. On the same event, every other row $j$ has $\int_0^1(g_{ji}x+b_j)_+^2\,dx\to0$. The columns are bounded since their squared lengths tend to one. Thus every convergent subsequence has limiting unit columns, zero bias, and nonpositive off-diagonal Gram entries.

Write a limiting Gram matrix as $I-H$, with $H$ symmetric, entrywise nonnegative, and zero on the diagonal. Each entry $h_{ij}\le1$. On a two-active input with coordinates $i,j$, the two active rows have residuals $\min(x,h_{ij}y)$ and $\min(y,h_{ij}x)$, with all other rows zero. Since

$$
\int_0^1\!\int_0^1\min(x,hy)^2\,dx\,dy=\frac{h^2}{3}-\frac{h^3}{6}\qquad (0\le h\le1),
$$

the scaled loss along the subsequence has limit inferior at least $F(H)/3$, where

$$
F(H)=\sum_{i<j} h_{ij}^2(2-h_{ij}).
$$

This follows by retaining only exact two-active events, each having probability $q^2S^{m-2}$, and passing to the limit in their continuous conditional integrals. The trial loss bound gives $F(H)\le d$.

The matrix $I-H$ is positive semidefinite with rank at most $n$. Decompose $H$ along the connected components of its positive-entry graph. Each component has Perron eigenvalue at most one. Perron–Frobenius simplicity of the top eigenvalue on a connected component means that at least $d$ components have Perron eigenvalue one, since $I-H$ has nullity at least $d$.

For any one of those components let $x\ge0$ be a unit Perron vector. Cauchy–Schwarz gives

$$
1=\left(2\sum_{i<j}h_{ij}x_ix_j\right)^2
\le F(H_{\mathrm{block}})\left(4\sum_{i<j}\frac{x_i^2x_j^2}{2-h_{ij}}\right).
$$

The secant estimate $1/(2-h)\le (1+h)/2$ on $[0,1]$ bounds the parenthesized factor by

$$
1-\sum_i x_i^4+\langle x^{\circ2},H_{\mathrm{block}}x^{\circ2}\rangle\le1,
$$

where $x^{\circ2}$ has coordinates $x_i^2$. Hence every such block contributes at least one to $F(H)$. Equality forces $h_{ij}=1$ for some pair with $h_{ij}x_ix_j>0$, since the secant estimate is strict when $0<h_{ij}<1$. This one edge already contributes one, so the other entries of its block are zero. With $F(H)\le d$, exactly $d$ blocks are unit edges, and the remaining blocks are isolated vertices. This gives the stated limiting Gram patterns. Since there are finitely many such patterns and every minimizing sequence along $q\downarrow0$ has a convergent subsequence with one of these limits, the minimizers all lie in any prescribed fixed neighborhood of the patterns for sufficiently small $q$.

## 2. A strict comparison in a fixed neighborhood

Fix one of the block patterns. Set $\epsilon=1/(10^5m)$ and assume the parameters satisfy the following inequalities.

- $|a_i-1|\le\epsilon$ and $|b_i|\le\epsilon$ for every $i$.
- $|g_{ij}+1|\le\epsilon$ within a designated pair.
- $|g_{ij}|\le\epsilon$ between distinct blocks.

Assume $0<q\le1/100$. We compare this configuration with the orthogonal block configuration that preserves every $a_i$, replaces the pair entry $g_{ij}$ by $-\sqrt{a_i a_j}$, and sets all entries between blocks to zero. Such a configuration fits in $n$ dimensions. The bias comparison below includes a mean shift for each row.

### 2.1. The variance cost of interference between blocks

For row $i$, the core inputs are its own coordinate and its designated partner, if it has one. Define $R_i(z)$ to be its expected squared error on these core inputs with intercept $z$ and with the current Gram entries inside the block. In the original row, write

$$
z_i=b_i+\mu\sum_{j\text{ outside the block}}g_{ij},\qquad
Y_i=\sum_{j\text{ outside the block}}g_{ij}(X_j-\mu).
$$

The original row loss is $\mathbb E R_i(z_i+Y_i)$. The nuisance $Y_i$ is independent of the core inputs, has mean zero, and has variance $v\sum_{j\text{ outside the block}}g_{ij}^2$. Both $z_i$ and the whole range of $z_i+Y_i$ are contained in $[-10^{-5},10^{-5}]$.

For $a>0$ let $\phi_a(z)=\int_0^1[x-(ax+z)_+]^2\,dx$. Differentiation of the active-input integral gives a continuous first derivative and a piecewise second derivative.

$$
\phi_a''(z)=
\begin{cases}
0,&z<-a,\\
2[1+z(a+1)/a^2],&-a<z<0,\\
2,&z>0.
\end{cases}
$$

For the middle formula, the derivative of the first-derivative integral has the usual moving-boundary term at $x=-z/a$. The first derivative joins continuously at both breakpoints, so lower second-derivative bounds integrate across them. For $a\in[1-\epsilon,1+\epsilon]$, we have $-2/a\ge-3$ and $(a+1)/a^2\le3$. The global lower bound is therefore $-3$, and the lower bound on $[-10^{-5},10^{-5}]$ is $19/10$.

The core contribution with $X_i=0$ is convex in $z$, since the squared positive part is convex. For an active $X_i$ and inactive partner, the curvature bound is $19/10$ for $\phi_{a_i}$ on the indicated interval. For an active $X_i$ and an active partner, each shifted $\phi_{a_i}$ has lower curvature $-3$. Averaging these inequalities shows that $R_i(z)-(7q/8)z^2$ is convex on $[-10^{-5},10^{-5}]$, using $q[(1-q)(19/10)-3q]\ge7q/4$. Without a partner, the active-$X_i$ contribution directly has lower curvature $q(19/10)$. Jensen's inequality therefore gives

$$
\mathbb E R_i(z_i+Y_i)
\ge R_i(z_i)+\frac78 qv\sum_{j\text{ outside the block}}g_{ij}^2.
$$

Let $U=\sum_{i<j\,\text{in distinct blocks}}g_{ij}^2$. Summing rows makes the total extra term at least $(7/4)qv U$.

### 2.2. The cost of restoring exact antipodality

For a pair $i,j$, put $D_{ij}=g_{ij}+\sqrt{a_i a_j}\ge0$. At fixed shifted bias $z_i$, replacing $g_{ij}$ by $-\sqrt{a_i a_j}$ can increase the core row loss only on the joint active event, of probability $q^2$. The partner-inactive term is independent of $g_{ij}$. When the target is zero, decreasing $g_{ij}$ decreases the squared positive part because the partner input is nonnegative.

On the joint event the conditional loss has derivative with respect to $g$ equal to

$$
2\int_{[0,1]^2} y\,(a_i x+gy+z_i-x)\mathbf 1_{\{a_i x+gy+z_i>0\}}\,dx\,dy.
$$

The exceptional preactivation-zero line has measure zero since $a_i>0$, and the difference quotients are bounded uniformly on the neighborhood, justifying differentiation under the integral. At $(a_i,g,z_i)=(1,-1,0)$ this derivative is $-2\int_0^1y^2(1-y)\,dy=-1/6$. To bound the change, put $\eta=|a_i-1|+|g+1|+|z_i|\le3\cdot10^{-5}$ on the whole segment between the two pair entries. The preactivation differs from $x-y$ by at most $\eta$. Where both are positive the derivative integrands differ by at most $2\eta$. Where their signs differ, the area is at most $2\eta$ and the integrands differ by at most $6$. The total change is at most $14\eta<1/30$. The derivative is therefore bounded below by $-1/5$ throughout the segment. The core loss of a pair can increase by at most $(2/5)q^2D_{ij}$ on restoring exact antipodality.

We bound the sum of deficits $D_{ij}$ using the rank restriction. For a fixed pair $i,j$, take one column representative from each other pair and every single column. Let $J$ be those $n-1$ representatives. Their unit vectors have Gram $B\succeq(1-2m\epsilon)I$, since its diagonal is one and the other entries have magnitude at most $2\epsilon$. The representatives span an $(n-1)$-dimensional hyperplane. Let $p_i,p_j$ be the projections of the two unit pair directions onto it. With $r_i=\|p_i\|^2$, the projection formula using $B^{-1}$ gives

$$
r_i\le\frac{\sum_{k\in J}g_{ik}^2}{(1-2m\epsilon)(1-\epsilon)^2}\le 2m\epsilon^2,
$$

and the same holds for $r_j$. Their orthogonal components have opposite signs, since their inner product is negative and equal signs would give an inner product at least $1-2\max(r_i,r_j)>0$. Consequently,

$$
\frac{D_{ij}}{\sqrt{a_i a_j}}
=\frac12\left[\|p_i+p_j\|^2+\bigl(\sqrt{1-r_i}-\sqrt{1-r_j}\bigr)^2\right]
\le (r_i+r_j)\left(1+\frac{r_*}{4(1-r_*)}\right),
\qquad r_*=\max(r_i,r_j).
$$

The last inequality follows from $\|p_i+p_j\|^2\le2(r_i+r_j)$, rationalizing the square-root difference, and $r_i+r_j\le2r_*$. Since $r_*\le2m\epsilon^2<1/100$, the coefficient after substituting the projection bounds is at most

$$
\frac{(1+\epsilon)(1+r_*/[4(1-r_*)])}{(1-2m\epsilon)(1-\epsilon)^2}
\le \frac{101}{100}\frac{397}{396}\left(\frac{100}{99}\right)^3<\frac98.
$$

Thus $D_{ij}\le(9/8)\sum_{k\in J}(g_{ik}^2+g_{jk}^2)$. Average over all choices of representatives and sum over the pairs. A pair-to-single edge is counted once. An edge between two pairs is counted with weight $1/2$ from each pair. A single-to-single edge contributes zero. It follows that $\sum_{\mathrm{pairs}}D_{ij}\le(9/8)U$.

In the orthogonal block competitor use the shifted biases $z_i$. The loss saved from eliminating between-block interference is at least $(7/4)qv U$. The increase from restoring antipodality is at most $(9/20)q^2U$. Since $v/q=1/3-q/4$, the former is strictly larger for $q\le1/100$ whenever $U>0$. Hence a minimizer in the neighborhood must have $U=0$. The deficit bound then gives $D_{ij}=0$ for every designated pair. This proves the exact block theorem in a neighborhood containing all minimizers for sufficiently small $q$.

## 3. The critical cap and the balanced-pair value

Since $m>n$, each minimizing block configuration contains at least one antipodal pair and has coherence one. By [attainment at each cap](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain), equality $P_{m,n,S}(c)=P_{m,n,S}(1)$ would produce an unconstrained minimizer with coherence at most $c$. Thus $c^*=1$ in the stated high-sparsity regime.

The isolated pairs and singles separate in the loss. Every single column in a minimizer has squared length one and bias zero, since it can achieve zero loss. Write $B_2(S)$ for the explicit balanced-pair value in [the O49 balanced-pair note](../MAIS-O49/BALANCED-PAIR.md). That note also proves equality with the unrestricted one-axis two-feature value and uniqueness there for all sufficiently high sparsities. On the common high-sparsity range of that result and the present block theorem,

$$
P_{m,n,S}(1)=(m-n)B_2(S),\qquad
\lim_{S\uparrow1}\frac{P_{m,n,S}(1)}{(1-S)^2}=\frac{m-n}{3}.
$$

The O49 multidimensional theorem imposes a column-sparsity constraint. Here the orthogonal block geometry is forced by minimization over arbitrary tied weights, and the O49 result supplies the exact pair value only after that geometry has been proved. In the one-axis two-feature subproblem the column-sparsity restriction is automatic. The pentagon candidate for $m=5,n=2$ concerns $m>2n$ and a different regime. [MAIS-O40 issue #33](https://github.com/Math-for-AI-Safety/MAIS/issues/33)

## 4. Explicit localization when $m=n+1$

Use the $\epsilon$ of §2 and put $\delta=\epsilon^2/(5000m^5)=1/(5\cdot10^{13}m^7)$. It suffices to assume $0<q\le\delta^2/9$, which is implied by $q\le10^{-29}m^{-14}$. In particular $S^{m-1}\ge1/2$ and $q\le1/100$.

The trial loss bound is $q^2/3$, so the own-singleton integral is at most $2q/3<\delta^2/8$. In each of the two intervals used in §1 there is therefore a point with residual magnitude at most $\delta$. Both gates are active at those points. Solving the two affine inequalities gives $|a_i-1|\le4\delta$ and $|b_i|\le2\delta$. A cross-singleton loss is also at most $2q/3$. For a positive entry $g_{ij}$, restricting the cross-singleton integral to $[1/2,1]$ gives

$$
(g_{ij}/2-|b_i|)_+\le \sqrt{4q/3},\qquad (g_{ij})_+\le 8\delta.
$$

Normalize each column and write its Gram as $I-H+P$, where $H$ contains the negative magnitudes off the diagonal, and $P$ the positive entries. Both have zero diagonal. Since $\sqrt{a_i a_j}\ge1-4\delta\ge1/2$, the entries of $P$ are at most $16\delta$ and its operator norm is at most $16m\delta$. Positive semidefiniteness bounds every unit Rayleigh quotient of $H$ by $1+16m\delta$. On a unit null vector of the normalized Gram matrix, the Rayleigh quotient of $H$ is at least $1-16m\delta$. Thus

$$
\rho(H)\le1+16m\delta,\qquad \rho(H)\ge1-16m\delta.
$$

On a pair event, compare the actual row $i$ preactivation $a_i x+g_{ij}y+b_i$ with $x-h_{ij}y$. Since $|g_{ij}+h_{ij}|\le8\delta$, their difference is at most $15\delta$. The ideal residual is at most one in magnitude. The squared residual changes by at most $15\delta(2+15\delta)\le45\delta$, using the Lipschitz property of the rectifier. Sum this estimate over the $m(m-1)$ ordered row contributions from exact pair events. Since the other loss terms are nonnegative, the bound $L\le q^2/3$ gives

$$
F(H)\le S^{-(m-2)}+135m^2\delta\le1+137m^2\delta.
$$

Here $S^{-(m-2)}\le1+2mq$ and $q\le\delta$. Put $\widetilde H=H/\rho(H)$. Its entries are at most one, since the Rayleigh quotient of a unit vector equally supported on the two endpoints of any edge equals the edge weight. Each entry changes from $H$ by at most $16m\delta$. The function $h^2(2-h)$ is $2$-Lipschitz on $[0,1]$, so

$$
F(\widetilde H)\le1+200m^3\delta.
$$

Write $h_*$ for the largest entry of $\widetilde H$ and $N=\binom m2$. The secant estimate used in §1 has the quantitative gap

$$
4\left(\frac{1+h}{2}-\frac1{2-h}\right)\ge h(1-h_*)\quad(0\le h\le h_*).
$$

For a unit nonnegative Perron vector of $\widetilde H$, weighted Cauchy–Schwarz gives $\sum_{i<j}h_{ij}x_i^2x_j^2\ge1/(4N)$, since $\sum_{i<j}h_{ij}x_ix_j=1/2$ and $\sum_{i<j}h_{ij}\le N$. Thus the factor multiplying $F(\widetilde H)$ in the §1 estimate is at most $1-(1-h_*)/(4N)$. It follows that

$$
1-h_*\le400m^5\delta,\qquad
\sum_{\text{other edges}}h_{ij}^2\le1000m^5\delta,
$$

where $h_{ij}$ here denotes an entry of $\widetilde H$, and one maximal edge is excluded in the second sum. For the second inequality, $h^2(2-h)\ge h^2$, and removing the maximal edge leaves energy at most $F(\widetilde H)-1+2(1-h_*)$.

Returning to the raw Gram, the maximal normalized negative edge gives $|g_{ij}+1|\le500m^5\delta$. The other raw entries have magnitude at most $\max(8\delta,2\sqrt{1000m^5\delta})$, since their negative magnitudes are obtained by multiplying by $\rho(H)\sqrt{a_i a_j}\le2$. The diagonal, bias, pair and nonpair bounds are all at most $\epsilon$. Hence the fixed-neighborhood comparison in §2 applies with this explicit $q$.
