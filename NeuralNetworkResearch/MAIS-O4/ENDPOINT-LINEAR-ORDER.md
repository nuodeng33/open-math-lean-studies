# O4 near the unconstrained endpoint at fixed high sparsity

Write $P(c)=P_{m,n,1-q}(c)$ for [O4](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O4.md), with $n<m\le2n$. For each sufficiently small fixed $q>0$, the comparison underlying the [exact critical-cap theorem](HIGH-SPARSITY-CRITICAL-CAP.md) implies constants $0<\kappa_q\le M_q<\infty$ such that
$$
\kappa_q(1-c)\ \le\ P(c)-P(1)\ \le\ M_q(1-c)
$$
for all $c<1$ sufficiently close to $1$. This gives the order of the approach to the unconstrained value at fixed $q$. It does not assert differentiability or a higher-order expansion.

## Upper bound by a bias-centered deformation

Take an unconstrained minimizer. By the critical-cap theorem its nonzero directions consist of $d=m-n$ antipodal pairs and $n-d$ independent singleton directions, all blocks mutually orthogonal. Use an orthonormal basis $e_1,\ldots,e_n$ aligned with the blocks. For cap $c$ close to $1$ let $t=\tfrac12\arccos c$. Rotate the two unit directions of each pair from $\pm e_i$ to
$$
\pm\cos(t)e_i+\sin(t)e_{i+1}
$$
with cyclic indexing; $n\ge2$. Keep each column norm and every singleton direction fixed. The absolute normalized inner product inside each pair is now $\cos(2t)=c$. Between two rotated blocks, the two possible contributions have magnitude at most $\sin(t)\cos(t)$ each, even when $n=2$ and both directions tilt into one another's original axes. Pair–singleton products have magnitude at most $\sin(t)$; singleton–singleton products are zero. Hence all interblock products obey the cap for small $t$. Denote the perturbed Gram matrix by $G$. The pair entry changes by $\sqrt{G_{ii}G_{jj}}(1-c)=O(1-c)$ while each interblock entry is $O(t)$.

Choose the new bias for row $i$ to be its original bias minus $\frac q2\sum_{j\notin B_i}G_{ij}$, where $B_i$ is its block. The offset from inputs outside the block is then the mean-zero random variable $Y_i=\sum_{j\notin B_i}G_{ij}(X_j-q/2)$, independent of the core inputs. It has variance $v\sum_{j\notin B_i}G_{ij}^2$.

The conditional core risk as a function of an intercept has a Lipschitz derivative with constant uniform over the small deformation. Indeed, integrating over the row's own input gives a mixture of $z_+^2$ and $\phi_a(z)=\int_0^1[x-(ax+z)_+]^2\,dx$, translated by the partner input if there is one. The piecewise second derivatives of $\phi_a$ are bounded when the own squared norm $a$ stays bounded away from zero. Its first derivative agrees at the joins and is therefore Lipschitz. The function $z_+^2$ has a Lipschitz derivative as well. The Taylor bound and $\mathbb E Y_i=0$ now bound the increase due to interblock terms by a constant times $\mathbb E Y_i^2$. The additional core loss from changing the partner entry by $O(1-c)$ is at most another constant times $1-c$, by boundedness of the parameters and the Lipschitz property of ReLU. Summing the rows gives $P(c)-P(1)=O(1-c)$, because $t^2=O(1-c)$.

## Lower bound by strict block comparison

Choose $q$ small enough that the unrestricted minimizers lie strictly inside the neighborhoods where the quantitative block comparison applies, by using a tighter localization box in the critical-cap theorem. At this fixed $q$, choose all cap-constrained minimizers from the common compact domain. For $c$ sufficiently close to $1$, these representatives lie in the comparison neighborhoods. Otherwise a subsequence would converge to an unconstrained minimizer outside them, since the upper bound just proved gives convergence of the losses to $P(1)$.

For a minimizing matrix in one such neighborhood the comparison replaces it by an unconstrained orthogonal-block competitor, improving the loss by at least
$$
\left(\frac74 q v-\frac9{20}q^2\right)\sum_{\{i,j\}\text{ interblock}}G_{ij}^2.
$$
The coefficient is positive for the small $q$ under consideration. The geometric estimate in the comparison gives
$$
\sum_{\{i,j\}\text{ pair}}\bigl(\sqrt{G_{ii}G_{jj}}+G_{ij}\bigr)
\le \frac98\sum_{\{i,j\}\text{ interblock}}G_{ij}^2.
$$
In the same neighborhood the pair entries are negative and their squared column lengths are bounded below by a positive constant. The coherence cap gives
$$
\sqrt{G_{ii}G_{jj}}+G_{ij}\ \ge\ (1-c)\sqrt{G_{ii}G_{jj}}
$$
for each of the $d\ge1$ pairs. Hence the interblock sum is bounded below by a positive multiple of $1-c$. The competitor's loss is at least $P(1)$, proving the lower bound.
