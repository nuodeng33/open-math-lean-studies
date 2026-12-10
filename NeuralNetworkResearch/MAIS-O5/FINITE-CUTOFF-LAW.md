# An explicitly computed nonabelian finite-cutoff law

For $G=\mathrm{SL}_2(\mathbb F_{512})$, width $m=1$, $\lambda=\tau=1$ and $\varepsilon=1/200$, either of the two A5 activations gives

$$
\mu_t(\{\varnothing\})=\mu_\infty(\{\varnothing\})=1 .
$$

All remaining masses are exactly zero. The cutoff is the $0.005$ example discussed with the [agenda's spectral observable](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A5/MAIS-A5.tex). This answers the reading of O5(c) requesting **one explicit tuple including the threshold**. It does not compute a law on a fixed group for almost every threshold on an entire interval adjoining zero. These quantifiers matter. Indeed, the quadratic law on this same group has [full support](QUADRATIC-SUPPORT.md) at all sufficiently small generic thresholds.

## A rank bound from character orthogonality

Use the uniform inner products on $G^2$ and $G$. Regard centered logits $V$ as a matrix with row index $(a,b)$ and column index $c$. It is a sum of at most $m$ outer products of gate tables and centered output vectors. In the same matrix space the normalized target $\psi_\rho(a,b,c)=\chi_\rho(abc^{-1})$ has exactly $d^2$ equal singular values $1/d$ for an irrep of degree $d$. Indeed

$$
\psi_\rho(a,b,c)=\sum_{i,j}\rho(ab)_{ij}\overline{\rho(c)_{ij}} .
$$

On each side the functions $\sqrt d\,\rho(\cdot)_{ij}$ are orthonormal by Schur orthogonality, since $ab$ is uniform. A unit Frobenius-norm matrix of rank at most $m$ has nuclear norm at most $\sqrt m$; pairing it with $\psi_\rho$ has magnitude at most $\sqrt m/d$ by singular-value duality. For $V=0$ the zero-weight convention suffices. Grouping the at most two conjugate irreps gives

$$
b_{[\rho]}\le \frac{\sqrt{|[\rho]|m}}d .
$$

## Degree bound for the example

For a power of two $q$, write $U=\{I+tE_{12}:t\in\mathbb F_q\}$. The normal closure of $U$ in $\mathrm{SL}_2(\mathbb F_q)$ contains the lower unipotents by conjugation. Together upper and lower elementary matrices generate the group by Gaussian elimination (the diagonal matrix $\operatorname{diag}(a,a^{-1})$ is the product of $\left(\begin{smallmatrix}0&a\\-a^{-1}&0\end{smallmatrix}\right)$ with $\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$, each a product of three elementary matrices). A nontrivial complex irrep must therefore contain a nontrivial character on restriction to $U$. Conjugation by $\operatorname{diag}(a,a^{-1})$ acts by $t\mapsto a^2 t$ and permutes the occurring weights. Squaring is bijective on $\mathbb F_q^\times$. Multiplication acts transitively on the $q-1$ nontrivial additive characters: a nonidentity scalar fixes none, since $t\mapsto (a-1)t$ is onto. Thus the degree is at least $q-1$.

For $q=512$ the ceiling $\sqrt2/511$ is strictly less than $1/200$. This forces the empty key set at every parameter before any ODE is solved. Increasing $q$ gives examples at arbitrarily small *prescribed* positive cutoffs by changing the group. This calculation concerns what a width-limited predictor can display to the specified detector. The probabilities for a regime with competing detectable classes are still unknown.
