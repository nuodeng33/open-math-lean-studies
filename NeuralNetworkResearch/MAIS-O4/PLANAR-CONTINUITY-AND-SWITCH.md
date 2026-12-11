# Planar O4: possible jump locations and finite-sparsity coexistence

This note treats the [original O4 objective](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O4.md) for hidden dimension two. It uses [compact attainment](ATTAINMENT-AND-PLANAR-JUMPS.md) and the [three-feature high-sparsity envelope](THREE-FEATURE-HIGH-SPARSITY.md). Write $P_{m,q}(c)=P_{m,2,1-q}(c)$, $q=1-S$, and let $v=q/3-q^2/4$ be the cost of dropping one feature. The arguments are classical.

## 1. Left continuity away from packing thresholds

Put $c_r=\cos(\pi/r)$ for $r\ge2$. For each $q\in(0,1)$ the only possible discontinuities of $P_{m,q}$ on $[0,1]$ are $c_r$ with $3\le r\le m$. Their left limits are
$$
P_{m,q}(c_r^-)=(m-r+1)v+P_{r-1,q}(c_r).
$$
In particular, the three jumps proved earlier for $m=5$ are all its discontinuities in the stated high-sparsity regime. At arbitrary sparsity the [affine simplex comparison](SIMPLEX-JUMPS.md#the-first-packing-jump-at-every-sparsity) proves the first jump at $c_3=1/2$. It is the only discontinuity for three features. At the second packing cap, the [dense four-column comparison](DENSE-SECOND-CAP.md) proves a strict jump for $0<S\le10^{-6}$, and the [intermediate-sparsity comparison](SECOND-CAP-ROW-REDUCTION.md) proves continuity on a neighborhood of $S=53/200$. At the remaining packing caps and sparsities the left-limit formula identifies the comparison required to test a jump.

Fix a matrix feasible at cap $c>0$ with $r\ge2$ nonzero columns. Order its projective angles modulo $\pi$ and let $d_1,\ldots,d_r$ be the cyclic gaps. Feasibility implies $d_i\ge\theta=\arccos c$: a consecutive gap smaller than $\theta$ would give an absolute normalized product greater than $c$. Conversely, when all gaps are at least $\theta$, each of the two arcs between a pair contains at least one gap, hence each pair has projective angular distance at least $\theta$.

When $r\theta<\pi$, put $d_i(t)=(1-t)d_i+t\pi/r$ for $0<t<1$. Choose the cut for the projective representatives away from all the column lines. Keep the first representative fixed, reconstruct the others by successive sums, and retain each column length and sign relative to its original representative. Thus $W(t)\to W$ and its coherence is at most $\cos((1-t)\theta+t\pi/r)<c$. At $c=1$, use repeated representatives for coincident lines and break their label ties arbitrarily before deformation. Zero columns remain zero and biases stay fixed. When $r\le1$ the original matrix is feasible at any smaller positive cap.

At any positive cap other than the $c_r$, a minimizing matrix has $r\theta<\pi$ whenever $r\ge2$. Deforming it and using continuity of the loss give $P_{m,q}(c^-)\le P_{m,q}(c)$; monotonicity gives the reverse inequality. This also proves left continuity at $1$. Right continuity, including at $0$, follows from compact attainment. For caps below $c_r$ and close to it, at most $r-1$ columns can be nonzero. Removing or appending zero columns gives $P_{m,q}(c)=(m-r+1)v+P_{r-1,q}(c)$. The last term is left-continuous at $c_r$ by the same deformation since $r-1<r$. This proves the formula.

## 2. A finite-sparsity optimizer switch for three features

Let $m=3$ and let $c_0\simeq0.60997578$ be the transition of the second-order high-sparsity envelope. For all sufficiently small positive $q$ there is a cap $c_q\in(1/2,1)$ with two global minimizers whose coherences are separated by a gap bounded below independently of $q$. These caps can be chosen so $c_q\to c_0$. In a fixed neighborhood of $c_0$ the value is constant to the left of $c_q$ and strictly below that constant to its right. There is no continuous choice of minimizer across this whole neighborhood. The claim describes coexistence and the switch, without a formula for the finite-$q$ descending branch or a conclusion about one-sided analyticity.

Fix $I=[l,u]\subset(1/2,1)$ with $l<c_0<u$, and choose $1/2<\alpha<\beta<l$. For sufficiently small $q>0$, every minimizing matrix for caps in $I$ has three nonzero columns and either coherence at most $\alpha$ or coherence at least $\beta$. Otherwise take $q_j\to0$, caps $c_j\to c\in I$ along a subsequence, and minimizing matrices contradicting this assertion. The singleton estimates give column norms tending to one, and the uniform high-sparsity theorem gives a limiting unit frame optimal for the second-order envelope at cap $c$. Its coherence is either $1/2$ or $c$, with the latter possibility confined to $c\ge c_0$. Both are outside $[\alpha,\beta]$, and coherence is continuous at the limiting unit frame. This is a contradiction. The same argument at the two fixed endpoint caps proves that every optimum at $l$ has coherence at most $\alpha$ and every optimum at $u$ has coherence at least $\beta$.

Fix such a $q$. Let $L_{\mathrm{lo}}=P_{3,q}(\alpha)$. A cap-$\alpha$ minimizer is feasible throughout $I$. The cap-$l$ minimizers are feasible at $\alpha$, so $P_{3,q}(l)=L_{\mathrm{lo}}$. At $u$ the inequality is strict because none of its optimizers is feasible at $\alpha$. Continuity and monotonicity give
$$
\{c\in I:P_{3,q}(c)=L_{\mathrm{lo}}\}=[l,c_q],\qquad c_q<u.
$$
At $c_q$ a minimizer at cap $\alpha$ supplies the low-coherence optimum. Every optimum to the right of $c_q$ has coherence at least $\beta$, since otherwise its loss would be at least $L_{\mathrm{lo}}$. Take a sequence of caps approaching $c_q$ from above and choose their optimizers in the common compact domain. Compactness, continuity and closedness of the cap constraints give a limiting optimum at $c_q$. It has three nonzero columns by the uniform classification for this fixed $q$, so its coherence is at least $\beta$. In particular $c_q>l$, as high-coherence optimizers were excluded at $l$.

For fixed $c^-<c_0<c^+$ in $I$, the same limiting classification gives only low-coherence optima at $c^-$ and only high-coherence optima at $c^+$ once $q$ is small. Thus $c^-\le c_q<c^+$ and $c_q\to c_0$. A continuous optimizer selection on $I$ would give a continuous coherence function from a value at most $\alpha$ to one at least $\beta$, although the intermediate coherences are unavailable.

## 3. Coexistence at the end of any strict equilateral plateau

Fix an interior activation \(q\) for which \(P_{3,q}(1)<P_{3,q}(1/2)\). This includes every \(0<q<q_{\rm pair}\) by the [balanced-pair comparison](THREE-FEATURE-SPARSE-FIRST-CAP-SEPARATION.md). Let \(E=P_{3,q}(1/2)\) and put
\[
c_{\rm eq}(q)=\max\{c\in[1/2,1]:P_{3,q}(c)=E\}.
\]
Then \(1/2<c_{\rm eq}<c^*(3,2,1-q)\), and at cap \(c_{\rm eq}\) there are global optimizers of coherences exactly \(1/2\) and \(c_{\rm eq}\). The separation is bounded below by the common plateau width in the [all-activation first-cap theorem](RECIPROCAL-Q-SLABS.md).

Indeed continuity and monotonicity make the set in the maximum a closed interval. The all-activation plateau makes it nondegenerate, and attainment of the strictly smaller unrestricted value at \(c^*\) gives the strict upper bound on \(c_{\rm eq}\). The equilateral fit attains \(E\) throughout the plateau. Take global optimizers at a sequence of caps decreasing to \(c_{\rm eq}\) from above, using the common compact domain. A subsequence converges to an optimizer at \(c_{\rm eq}\). It has three nonzero columns because \(E<v\) by the first packing jump. If its coherence were smaller than \(c_{\rm eq}\), continuity of coherence at this nonzero configuration would put the approximating optimizers inside the plateau. Their losses are strictly below \(E\), a contradiction.

There is no continuous optimizer selection from \(c=1/2\) to a cap strictly beyond \(c_{\rm eq}\). At \(c=1/2\) the optimizer lies in the equilateral orbit under rotations, reflections and relabeling. The [full equilateral Hessian](EQUILATERAL-LOCAL-STABILITY.md) makes that orbit a strict local minimum in the quotient by the common rotation. Throughout the plateau its loss is the optimal value, so membership in the orbit is both open and closed along a continuous optimizer selection on \([1/2,c_{\rm eq}]\). Such a selection must stay in the orbit and cannot continue to the lower-loss region.

The graph of \(c_{\rm eq}(q)\) on its defining activation set is semialgebraic by the [planar frontier rule](PLANAR-STATIONARY-FRONTIER.md). In particular \(c_{\rm eq}(q)\) is a real algebraic number at every algebraic activation in that set.
