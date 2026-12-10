# O45(2) with an overcomplete interpreter at interior sparsity

In the exact [A4, Problem 5.5](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A4/MAIS-A4.tex#L395) model, a witness for the transfer question is

$$
(m,n,S,\lambda)=(2,1,1/100,1),\qquad (d,\alpha,\varepsilon)=(3,19/10,1/4).
$$

The argument works for every finite $d\ge2$. Every regularized minimizer is recovered by every optimal dictionary. For **each** unregularized minimizer, a dictionary with only one nonzero atom is globally optimal and fails recovery. Thus an interpreter with more slots than source features can still fail. The hidden state in this witness is scalar, and regularization drops a feature.

## 1. The trained representations

Put $q=99/100$, $u=q/2$, $v=q/3-u^2=3399/40000$. For $\lambda>v$, the earlier [issue 37, §1](https://github.com/Math-for-AI-Safety/MAIS/issues/37) gives exactly one unit column and one zero column (up to sign and permutation), with biases $0,u$. Here is a short direct check for the stated $\lambda=1$. Write $A_i=w_i^2$. Conditional on the other feature, output $f_i$ is $A_i$-Lipschitz in $X_i$. The independent-copy covariance identity gives $\operatorname{Cov}(X_i,f_i)\le A_i v$. Expanding about $u$ gives $L_i\ge v-2A_i v$. Pure storage achieves $v$. Any competitor of total objective at most $v$ must have $A_1+A_2\ge1/2$ by summing the row bounds, so $M=\max A_i\ge1/4$. With $\ell=\min A_i$, the objective is at least $v-2\ell v+2\ell M$. Since $M>v$, $\ell=0$. The zero column costs at least $v$, forcing exact reconstruction for the other row and hence unit squared norm and zero bias. The dropped row requires constant prediction $u$.

For the unregularized model take $w=(3/5,4/5)$, the projection $P=w^\top w$, and bias $b=(I-P)(u,u)^\top$. The affine reconstruction has loss $v\operatorname{tr}(I-P)=v$. Rectifying a prediction can only reduce squared error against nonnegative targets. The second bias is $-3u/25$, so rectification reduces error strictly on the all-zero event of probability $S^2>0$. Thus $\min L<v$ and both columns of every minimizer are nonzero. Attainment follows from the [compact search domain](../MAIS-O4/ATTAINMENT-AND-PLANAR-JUMPS.md). The same projection was used at $S=0$ in issue 37. Its centered version above works for every $0<S<1$.

## 2. The trained mixed state has a weak column

Let $c=|w_1w_2|$. Conditional on both coordinates being sampled uniformly, fix a target coordinate at $x\in[0,1]$. Its preactivation as the other coordinate varies has uniform range of width $c$. Reversing the nuisance coordinate when its coefficient is negative preserves the uniform law. Allowing an arbitrary intercept gives the following lower bound on row risk for $c>0$:

$$
g_c(x)=\inf_z\int_0^1 [x-(cy+z)_+]^2dy
=\begin{cases}
c^2/12, & c\le2x,\\
x^2-4x^3/(3c), & c\ge2x .
\end{cases}
$$

In the fully active range the risk is $(x-z-c/2)^2+c^2/12$, whose unconstrained minimizer is feasible if $x\ge c/2$. In the partially active range let $a=c+z\in[0,c]$ be the upper endpoint. The risk is $x^2+(a^3/3-xa^2)/c$, minimized there at $\min(2x,c)$. These expressions agree at $z=0$; the completely inactive risk $x^2$ cannot improve the minimum. In particular $g_c(x)$ is nondecreasing in $c$, including at the join. For $0<c\le2$,

$$
H(c)=\int_0^1 g_c(x)\,dx=c^2/12-c^3/48.
$$

If $c\ge9/10$, discarding the risk on all events except the uniform-uniform one yields

$$
L\ge 2q^2H(9/10)=\frac{8203437}{80000000}
> \frac{3399}{40000}=v .
$$

It follows that $|w_1w_2|<9/10<(19/20)^2$ at every unregularized minimizer. At least one source column has magnitude strictly below $\tau=\alpha/2=19/20$.

## 3. Scalar coding and the two recovery quantifiers

For a scalar activation $h$, write $z=Da$ for the represented scalar. Unit-ball dictionary atoms and nonnegative coefficients imply $\|a\|_1\ge|z|$. Minimizing $(h-z)^2+\alpha|z|$ over all real $z$ gives the universal lower bound $h^2-(|h|-\tau)_+^2$. A single unit atom of the same sign as $h$ attains this value, as does the zero code whenever $|h|\le\tau$. Dictionary minima exist by compactness: $h$ is bounded for each fixed $W$, and comparison to the zero code bounds the optimal code norm by $\sup|h|^2/\alpha$.

For a pure trained representation, $h=sX$, $s\in\{-1,1\}$. A dictionary containing $s$ attains the bound pointwise. If a dictionary contains no atom $s$, its best scalar alignment in that sign is $r=\max(0,\max_j sD_j)<1$. To produce aligned amplitude $t>0$ requires $\|a\|_1\ge t/r$ when $r>0$, and is impossible when $r=0$. Predictions of the other sign give no improvement. On $X>\tau$, which has positive probability, the resulting improvement is strictly below $(X-\tau)^2$. Thus every global optimum contains $s$ and recovers the sole nonzero column.

For mixed $W$ with both columns of the same sign, one unit atom of that sign attains the universal bound everywhere. For opposite signs, select the sign of the column of larger magnitude (either sign at a tie). Any input resulting in $h$ of the other sign has $|h|$ at most the smaller column magnitude, strictly below $\tau$, since $0\le X_i\le1$. A single unit atom with the selected sign again attains the bound everywhere. Pad with $d-1$ zero atoms. This is a globally optimal dictionary, and its one nonzero atom cannot be matched injectively to the two nonzero trained columns. The failure concerns the “every dictionary minimizer” definition; some padded optimizers could recover both directions.

## Prior work and scope

The [previous construction](PROOF.md) and its [higher-dimensional version](DIMENSION-GENERAL-TRANSFER.md) use $d<m$. The present witness works at $d>m$ and $0<S<1$. The mechanism combines the strong-penalty pure representation with a nuisance-slope bound and an explicit optimal overcomplete codebook. The [O46 construction in issue 20](https://github.com/Math-for-AI-Safety/MAIS/issues/20) compares two *prescribed* dictionaries and previously proved an antipodal recovery instance by a solo-event gap. The population SAE in [Cui et al.](https://arxiv.org/abs/2506.15963) studies a different model. Neither comparison is an independent novelty certification. This is a candidate solution of the existential part (2). Transfer with both $n\ge2$ and $d\ge m$, and the phase classification in part (1), remain separate. The exact arithmetic in §2 is reproducible with [the rational check](check_transfer.py).
