# At high sparsity every optimal one-wire dictionary exceeds two stored columns per hidden axis on average

For the freely biased tied network and population loss in [MAIS-O49](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O49.md), write $q=1-S$ and $v=q/3-q^2/4$. If $m\ge2n+1$, $n\ge1$, then for all sufficiently small $q>0$ **every global minimizer has at least $2n+1$ nonzero columns**. In particular every optimizer uses at least three columns on one hidden axis. For $m=2n+1$ it stores every feature. A sufficient range is
$$
0<q<\frac{\gamma}{49/4+(n-1)/3},\qquad
\gamma=\frac18\left(\frac{35}{169}\right)^2 .
$$
This sharpens the earlier [balanced-pair result for $m=2n$](BALANCED-PAIR.md) by showing that the optimal support itself changes with the addition of a feature. It does not assert that all features are stored for arbitrary $m>2n+1$ or evaluate the complete infimum.

## A biased triple on one axis

Take the three weights $(a,c,-1)=(12/13,5/13,-1)$ and biases $(-d,0,0)$ with $d=c(a-c)/4=35/676$. Then $a^2+c^2=1$. On the singleton inputs of the first two features, before shifting the first bias the two positive-feature predictions are the rank-one orthogonal projection $P=(a,c)^\top(a,c)$ of their data. The negative feature is predicted exactly on its own singleton, and identically zero on either positive singleton. The sum of the three conditional singleton risks is initially $\|I_2-P\|_F^2/3=1/3$.

Lower the bias of the first output to $-d$. For the first two singleton inputs with amplitude $x$, using the affine first output instead of its positive part gives an upper bound on risk, since the targets are nonnegative. The changes in the two integrated risks are at most $(1-a^2)d+d^2$ and $-acd+d^2$, respectively. The other outputs and the negative singleton are unchanged. Thus the sum of the singleton risks is at most
$$
1/3-c(a-c)d+2d^2=1/3-\gamma .
$$
The atom at zero has zero loss. On the whole cube the first prediction is in $[0,204/169]$, the second in $[0,85/169]$ and the third in $[0,1]$. The triple's squared error is bounded by $(5/4)^2+1+1<4$. At least two active input coordinates among the three occur with probability at most $3q^2$. Since each singleton has probability $q(1-q)^2$, the triple risk is at most $q(1/3-\gamma)+12q^2$.

## From a trial to a statement about every optimizer

On each of the other $n-1$ axes use the weights $(1,-1)$ with zero biases. Their loss is exactly $q^2/3$ per pair. Give each of the remaining $m-2n-1$ features a zero column and its mean bias. Independence and block diagonality give
$$
Q_{m,n,S}
\le (m-2n-1)v+q(1/3-\gamma)+[12+(n-1)/3]q^2
<(m-2n)v
$$
in the stated range. Every zero column forces a constant prediction for that coordinate and costs at least $v$. A network with at most $2n$ nonzero columns thus cannot reach the optimum. Column sparsity one and the pigeonhole principle give the axis count. Existence follows from the [column-deletion compactness proof](../MAIS-O4/ATTAINMENT-AND-PLANAR-JUMPS.md): deleting a column preserves column sparsity and the union of one-wire support patterns is closed. When $n=1,m=3$ the rational choice $q=1/10000$ is in this range.

The quantitative saving is already of order $q$ whereas the exactly antipodal pair's collision loss is of order $q^2$. It arises from a nonuniform pair of positive weights and a small negative bias on the larger-weight output. Relative to the best network using at most $2n$ columns the demonstrated gap is at least $q\gamma-[49/4+(n-1)/3]q^2$. Lower bounds on the actual loss or its leading constant for general $m>2n$ are separate problems.

This is a classical AI-generated candidate argument. The finite arithmetic and the signs of the singleton terms can be checked with [the exact sparse triple calculation](verify_extra_storage.py).
