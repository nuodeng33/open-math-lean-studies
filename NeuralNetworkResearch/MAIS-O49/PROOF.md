# O49 — the printed cost formula is strictly false at every sparsity

Source: [MAIS-O49, Problem 5.9](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O49.md) (source blob bc556196128f706adaa7aaed0127fa24669848e3). AI-assisted candidate proof, 2026-12-10.

Write q=1-S, mu=q/2, v=q(1+3S)/12. The question conjectures Q_{m,n,S}=min{(m-n)v, n q^2/3+(m-2n)v} for m>=2n>=2, 0<S<1. We prove the strict inequality

$$Q_{m,n,S}<\min\{(m-n)v,\ n q^2/3+(m-2n)v\}$$

for **every** such triple. This refutes the displayed conjecture, not the request to determine the true infimum.

## 1. Improve the antipodal candidate

For m=2,n=1 choose W=(sqrt(t),-sqrt(t)), b=0, t>=0. The two outputs are t(X-Y)_+,t(Y-X)_+. Direct integration under the independent mixture gives
$$C=E[X(X-Y)_+ +Y(Y-X)_+]=2Sq/3+q^2/4,\quad D=E[(X-Y)^2]=2v.$$
Indeed the exactly-one-active events contribute 2Sq/3 to both quantities; on both-active events the integrals are 2 int_0^1 int_0^x x(x-y) dy dx=1/4 and 2 int_0^1 int_0^x (x-y)^2 dy dx=1/6. Thus
$$L(t)=2q/3-2Ct+Dt^2.$$
The minimizing scale is t*=(3+5S)/(2(1+3S)); the derivative at t=1 is -q^2/6<0. In particular
$$L(t*)=q^2/3-\frac{q^3}{24(1+3S)}=\frac{q^2(25S+7)}{24(1+3S)}<q^2/3.$$
At S=1/2, t=11/10 gives 13/160<1/12<5/48. A fully rational weight witness is W=(21/20,-21/20), b=0, with loss 62401/768000<1/12. The crossing of the optimized antipodal upper bound and the old orthogonal upper bound is (3+4 sqrt(14))/43, not a proved global transition.

## 2. Improve the orthogonal candidate even at arbitrarily low positive sparsity

Let 0<e<<1, set
$$w_1=1+(3S/8)e,\quad w_2=e,\quad b_1=-e/2,\quad b_2=\mu(1-w_1w_2-w_2^2).$$
This is an admissible one-axis two-feature model. For small e the second output is strictly positive on the input cube (mu>0), so its loss is exactly
$$L_2=v[(1-e^2)^2+(w_1e)^2]=v-ve^2+O(e^3).$$
The first preactivation is X+e(3SX/4+Y-1/2)+O(e^2), with uniform remainder on the cube. At X>0 its prediction error divided by e converges to 3SX/4+Y-1/2. At X=0 it converges to (Y-1/2)_+. By the 1-Lipschitz property of ReLU the squared scaled error is uniformly bounded, so dominated convergence yields
$$L_1=e^2 H_+(S)+o(e^2),$$
where
$$H_+=qv+q(1/2-\mu)^2/4+Sq/24=q(4+10S-9S^2)/48.$$
Here on X>0, X is uniform; the slope 3S/4 is the least-squares choice cancelling the mean offset in the one-dimensional regression. On X=0, E[(Y-1/2)_+^2]=q/24. Therefore
$$L_1+L_2=v-\frac{qS(2+9S)}{48}e^2+o(e^2)<v$$
for every fixed 0<S<1 and all sufficiently small positive e. No numerical minimization, claim about a global minimizer, or nonuniform exchange of limits is required.

## 3. General m,n and a precise rank-one reduction

Put n independent copies of either pair construction on disjoint hidden coordinates, and give each of the m-2n remaining features zero weight column and bias mu. All columns have at most one nonzero. The loss is n times the pair loss plus (m-2n)v. Section 1 gives strict improvement over the antipodal baseline; Section 2 gives strict improvement over the orthogonal baseline. Since Q is an infimum, it is strictly below each baseline, hence below their minimum.

Moreover, let F_r be the infimum of the tied ReLU reconstruction loss for r independent inputs and one hidden dimension (allow zero weights); put F_0=0. There is an exact decomposition
$$Q_{m,n,S}=\min_{r_1+\cdots+r_n=m,\ r_j\in\mathbb N_0}\sum_{j=1}^n F_{r_j}(S).$$
Every nonzero column belongs to a unique axis, so W^T W is block diagonal after permutation; zero columns can be assigned to any axis. The loss decomposes across axes and is at least the corresponding sum of F's. Conversely pick approximations to the infima on each block and concatenate them; there are finitely many integer partitions. This is a reduction, not a solution of F_r. It suggests that proving rank-one bounds, rather than classifying all m-by-n sparse matrices, is the correct next step.

The general recovery-constrained frontiers remain open. A [one-dimensional recovery classification and strict frontier comparison](RECOVERY-COMPARISON.md) are established for the parameter settings stated there.

## Audit scope

Exact mixture integrals, scale, rational witness and perturbative coefficient were recomputed in verify_static.py. The dominated-convergence and block decomposition arguments are classical, not end-to-end Lean. Novelty and external acceptance are not yet established.

See [the clipped opposite projection and one-dimensional recovery comparison](RECOVERY-COMPARISON.md) for the elementary nonasymptotic refutation, and [the optimized balanced pair and global high-sparsity candidate theorem](BALANCED-PAIR.md) for later progress on the infimum.
