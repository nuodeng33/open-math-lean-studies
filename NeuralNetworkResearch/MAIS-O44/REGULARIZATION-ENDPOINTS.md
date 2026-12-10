# O44 regularization endpoints, phase bracket, and prior-work audit

Consider [A4, Problem 5.4](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A4/MAIS-A4.tex#L374), with $m>n\ge2$, $0<S<1$, $q=1-S$, $v=q/3-q^2/4$, and $B=(m-n)v$. Write $F(\lambda)=\min(L+\lambda R)$ and use the ordered-pair penalty of A4. The [column-deletion lemma](../MAIS-O4/ATTAINMENT-AND-PLANAR-JUMPS.md) supplies one explicit compact domain for all these minimizations, including $\lambda=0$.

## The endpoint at zero

Let $R_0=\min\{R(W):(W,b)\in\operatorname{argmin}L\}$, which exists on the compact domain. Choose any minimizer at $\lambda>0$, with values $L_\lambda,R_\lambda$. Comparing with the defining optimum for $R_0$ gives

$$
0\le L_\lambda-F(0)\le\lambda(R_0-R_\lambda),\qquad 0\le R_\lambda\le R_0.
$$

All minimizer weights belong to the compact bounds of the deletion lemma, and large negative biases can be clamped without changing the achieved objective or weights. Every sequence of such normalized minimizers with $\lambda\downarrow0$ has a subsequence converging to an unregularized global minimizer. Continuity gives a limiting penalty at most $R_0$, hence equal to $R_0$. It follows for arbitrary choices of minimizers that $R_\lambda\to R_0$, $L_\lambda=F(0)+o(\lambda)$ and $F(\lambda)=F(0)+\lambda R_0+o(\lambda)$.

Coherence can lose a pair when a column vanishes. Nevertheless each pair present at a subsequential limit has its coherence equal to the limit of its pairwise values. Thus $\liminf_{\lambda\downarrow0}\inf_{\operatorname{argmin}(L+\lambda R)}\mu(W)$ is at least the minimum coherence over the $R_0$-minimizing unregularized optima. If every such optimum has all columns nonzero and the same coherence $\gamma$, the whole set of minimizing coherences tends to $\{\gamma\}$: every sequence of elements tends to $\gamma$. In particular the previously submitted high-sparsity pentagon classification in [issue 33](https://github.com/Math-for-AI-Safety/MAIS/issues/33), **if its candidate proof holds**, gives $\gamma=\cos(\pi/5)$ for $(m,n)=(5,2)$ and all sufficiently small positive $q$. Its interval has no explicit endpoint, so this reasoning does not assign the claimed pentagon to $S=0.999$. Issue 33 also gives the high-sparsity single-orbit claim in O47(1) as a direct consequence of its stated classification.

## The threshold of exact orthogonal storage

Prior [issue 37, §1](https://github.com/Math-for-AI-Safety/MAIS/issues/37) proves $L+vR\ge B$ for every network and gives exactly the pure orthonormal storage minimizers for $\lambda>v$. Its proof bounds each row loss by $v(1-\|W_i\|^2)_+^2$ by conditional variance. Truncating column norms to one produces a Gram matrix $H$ of rank at most $n$. Its diagonal deficits squared and off-diagonal squares add to $\|I-H\|_F^2\ge m-n$. The earlier threshold $16(m-n)(m-n+1)^2v$ in the [local note](PROOF.md) is a valid, weaker sufficient bound. The issue includes a contributor's public report that their Lean transcription of the strict tail compiled. This audit read their result and comparison inequality; it did not rebuild that external formalization.

Define

$$
\lambda_*=\max\left(0,\sup_{R(W)>0}\frac{B-L(W,b)}{R(W)}\right).
$$

Then $0\le\lambda_*\le v$. For $0<\lambda<\lambda_*$ there are competitors with $L+\lambda R<B$, so every minimizer has task loss strictly below $B$ and coherence at least $1/n$ by planar or general Welch packing. For $\lambda>\lambda_*$ only exact pure storage minimizes. Indeed, each competitor with $R>0$ has objective strictly above $B$, and equality among those with $R=0$ forces $n$ orthonormal unit columns and the stated biases. At $\lambda=\lambda_*>0$ the minimum equals $B$; positive-penalty ties there are equivalent to attainment of the displayed quotient at positive $R$. This characterization leaves the numerical threshold and any such ties to be determined.

The simplex witness of the [small-penalty proof](PROOF.md#3-a-nonempty-small-penalty-region-with-guaranteed-attainment) gives

$$
\lambda_*\ge\frac{n}{n+1}\big[v-B_n(q)\big],\qquad
B_n(q)=\frac{n+1}{3n}q^2+\frac{(n+1)(n-1)}{4n}q^3 .
$$

For $(5,2)$ and $S=999/1000$, this brackets the transition between $\tfrac23(v-q^2/2-3q^3/8)$ and $v=3997/12000000$. It identifies two explicit ranges of the requested map. Below the positive lower endpoint all optimal coherences belong to $[1/2,1]$, and above the upper endpoint they form $\{0\}$. The phase bracket gives neither a specific nonorthogonal optimizing coherence nor the strict ordering between regularized and unregularized optimal coherences required by O44(1).

## Audit limits

The original positive-penalty escape argument controls bounded off-diagonal Gram entries, extracts limiting orthogonal directions for divergent columns, and freezes their independent nuisance inputs separately per surviving row; each step is compatible with arbitrary output biases. The new column-deletion argument also covers zero penalty without any off-diagonal bounds. Rechecking the dimension count in the original large-penalty proof gives the stated sufficient tail, superseded by issue 37. Scalarization alone compares penalties; neither that comparison nor the compactness argument orders the worst pairwise cosines. The finite-dimensional coherent-storage experiments of [Elhage et al.](https://transformer-circuits.pub/2022/toy_model/index.html) and the large-system symmetric constructions of [Cowsik, Dolev and Infanger](https://arxiv.org/abs/2410.12101) address different parts of this comparison. No complete intermediate coherence map is claimed.
