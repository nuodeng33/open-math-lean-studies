# General high-sparsity bounds for critical coherence

Write $q=1-S$ and let $P_{m,n,1-q}(c)$ be the [O4 coherence-constrained reconstruction loss](PROOF.md). The following estimates and limiting structure hold.

- For every fixed $m>n\ge2$, the loss divided by $q$ converges uniformly in $c\in[0,1]$ to the optimal singleton loss with nonpositive biases. This includes $m>2n$, where the leading term need not vanish.
- If $m>2n$, the unconstrained singleton infimum satisfies $A(1)\ge1/(576m)$. For fixed $k=m-2n\ge1$ this and a block trial give $A(1)=\Theta_k(n^{-1})$.
- Fix an integer $k\ge1$. There is a constant $C_k$ such that, for all sufficiently large $n$,
  $$
  \lim_{q\downarrow0} c^*(2n+k,n,1-q)\ge 1-\frac{C_k}{n}.
  $$
- At each fixed sufficiently large $n$ and fixed $k$, take limits of the parameters of unconstrained optimizers as $q\downarrow0$. The limiting normalized Gram has a matching of negative entries covering all but $O_k(1)$ columns. The sum over its edges of one minus squared normalized correlation is $O_k(1)$.

In particular $\lim_{n\to\infty}\lim_{q\downarrow0} c^*(2n+k,n,1-q)=1$ for fixed $k$. The inner limit exists for every fixed $m,n$ by Section 5. The bound takes $q\downarrow0$ at fixed $(n,k)$. It gives no common sparsity cutoff in $n$, and it does not determine the finite-dimensional critical cap. This complements the [exact unit cap for $n<m\le2n$ at high sparsity](HIGH-SPARSITY-CRITICAL-CAP.md) and the [strictly subunit cap for $m=n+1$ at low sparsity](DENSE-CRITICAL-CAP.md).

## 1. The singleton limit uniformly in the cap

For $G=W^\top W$ and componentwise ReLU, set
$$
D(W,b)=\sum_{j=1}^m\int_0^1\|x e_j-(xG e_j+b)_+\|^2\,dx,
\qquad
A(c)=\inf_{\mu(W)\le c,\ b\le0} D(W,b).
$$
Here $D$ is the sum of losses on the conditional supports with exactly one active input. In particular $0\le A(c)\le m/3$.

Write $\beta_i=(b_i)_+$ and $b^-_i=\min(b_i,0)$. On the own singleton of row $i$, replacing $b_i$ by $b_i^-$ decreases its prediction from $y$ to $y'$, with $0\le y-y'\le\beta_i$. Its increase in loss is $(y-y')(2x-y-y')\le2x\beta_i$. Integration gives an increase of at most $\beta_i$. On other singletons lowering the prediction decreases the row's loss. Thus $D(W,b)\ge D(W,b^-)-\sum_i\beta_i$. Keep only the all-zero and singleton supports in the full loss and complete squares in the positive biases to obtain
$$
\begin{aligned}
L(W,b)
&\ge (1-q)^m\sum_i\beta_i^2
 +q(1-q)^{m-1}\left[D(W,b^-)-\sum_i\beta_i\right]\
&\ge q(1-q)^{m-1}D(W,b^-)-\frac{m q^2(1-q)^{m-2}}4 .
\end{aligned}
$$
This proves the cap-uniform lower estimate with $A(c)$ in place of $D(W,b^-)$.

For the upper estimate, start with any singleton trial satisfying $b\le0$. Fix $K\ge1$. Delete each column with squared length $a_i>K$, set its bias to zero, and retain the other biases. Pairs of retained columns still satisfy the cap. Singleton leakage involving a deleted column vanishes and the retained own rows are unchanged. On the own singleton of a deleted row its new loss is $1/3$ and its old loss is at least
$$
\psi(a_i)=\frac{(a_i-1)^2}{3(a_i+1)^2}
$$
by the [conditional own-row calculation](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain). The increase is at most $1/3-\psi(a_i)=4a_i/[3(a_i+1)^2]\le4/(3K)$. After deletion every Gram entry has magnitude at most $K$. The nonpositive biases give zero loss at the origin and a loss at most $m(1+mK)^2$ everywhere in the input cube. The probability of at least two active inputs is at most $\binom m2 q^2$. Taking trials tending to the singleton infimum therefore gives
$$
P_{m,n,1-q}(c)
\le q(1-q)^{m-1}\left(A(c)+\frac{4m}{3K}\right)
  +\binom m2 q^2 m(1+mK)^2 .
$$
With $K=q^{-1/3}$ the two estimates imply
$$
\sup_{0\le c\le1} \left|\frac{P_{m,n,1-q}(c)}q-A(c)\right|
 =O_m(q^{1/3}).
$$
No compactness assumption on the singleton infimum is needed for this expansion. For example, if $A(c)>A(1)$ at a fixed cap $c$, then $P_{m,n,1-q}(c)>P_{m,n,1-q}(1)$ for all sufficiently small $q$. Hence that cap is strictly below the critical cap in that regime.

## 2. Small singleton loss at fixed excess

Let $m=2n+k$ and $n\ge2k$. Split the hidden space into $k$ orthogonal blocks of dimensions $d$ equal to $\lfloor n/k\rfloor$ or $\lceil n/k\rceil$, summing to $n$. In a block of dimension $d\ge2$, start with the $d+1$ unit vertices of a regular simplex. Include both signs of $d$ vertices and one sign of the remaining vertex. There are $2d+1$ columns. Between distinct columns all positive normalized inner products are at most $1/d$.

In each block take threshold $t=1/d$, squared length $a=(2+t)/(2(1-t))$, and bias $-at$ for every column. Each cross-singleton prediction is zero because $g_{ij}\le a/d$. For an own singleton the conditional loss has the square completion
$$
\int_0^1[x-a(x-t)_+]^2,dx
=\frac{t^2(t+3)}{12}
 +\frac{(1-t)^3}3
 \left(a-\frac{2+t}{2(1-t)}\right)^2,\qquad 0\le t<1 .
$$
Thus the trial has singleton loss
$$
B_{n,k}=\sum_{\text{blocks }d}\frac{(2d+1)(3+1/d)}{12d^2}
\le\frac{35k^2}{24n}.
$$
Indeed $2d+1\le 5d/2$, $3+1/d\le 7/2$, and $d\ge n/(2k)$. Its all-zero loss is zero. At fixed $n,k$ this gives $P_{m,n,1-q}(1)\le q B_{n,k}+O_{n,k}(q^2)$.

For sufficiently large $n$ at fixed $k$, take $2B_{n,k}<1/12$. Consider any sequence $q_i\downarrow0$ and unconstrained minimizers. These exist by [compact attainment](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain). The lower estimate before taking the singleton infimum gives $D(W,b^-)\le B_{n,k}+O_{n,k}(q)$ on these minimizers. When $D(W,b^-)\le2B_{n,k}$, every column has squared length in $[1/2,3]$. For $a_i\le1$ its own singleton costs at least $(1-a_i)^2/3$, since the output is at most $a_i x$. For $a_i\ge1$ it costs at least $\psi(a_i)$ from Section 1. A bias $b_i^-\le-a_i$ would cost $1/3$ on its own singleton, so $-a_i<b_i^-\le0$. The columns and clipped biases are consequently precompact at fixed $n,k$. The original biases have the same subsequential limits, since the all-zero event gives $\sum_i(b_i)_+^2\le P_{m,n,1-q}(1)/(1-q)^m=O_{n,k}(q)$. Every limit has nonzero columns and nonpositive biases. By Section 1, the bound on $D(W,b^-)$ before taking the singleton infimum and continuity give singleton loss exactly $A(1)\le B_{n,k}$ at the limit. The coherence of the columns also passes to that limit.

## 3. Stability of the orthoplex pattern in the singleton problem

It suffices to derive a geometric estimate for any configuration with $b\le0$ and $D(W,b)\le B_{n,k}$ for the dimensions above. Let $\Gamma$ be the Gram of the unit column directions and write
$$
\Gamma=I-H+P,
\qquad h_{ij}=(-\Gamma_{ij})_+,quad p_{ij}=(\Gamma_{ij})_+\quad(i\ne j),
$$
with both diagonals zero. Both $H$ and $P$ are symmetric and entrywise nonnegative, and have disjoint supports.

Put $t_i=-b_i/a_i\in[0,1)$. The own singleton formula gives $\sum_i t_i^2\le4B_{n,k}$. For an off-target singleton let $u_{ij}=p_{ij}\sqrt{a_j/a_i}$ and let $\ell_{ij}$ be row $i$'s loss when only feature $j$ is uniform. For $u_{ij}>0$ this loss is $a_i^2(u_{ij}-t_i)_+^3/(3u_{ij})$. Bernoulli's inequality on $[0,1]$ gives $(1-z)^{3/2}\ge1-3z/2$. Including the case where the rectifier is shut, this proves
$$
\ell_{ij}\ge\frac{a_i^2}{3}(u_{ij}-3t_i/2)_+^2.
$$
It follows that $u_{ij}^2\le (9/2)t_i^2+6\ell_{ij}/a_i^2$, also valid when $u_{ij}=0$. By $1/2\le a_i\le3$, $\sum\ell_{ij}\le B_{n,k}$ and $mB_{n,k}=O_k(1)$, we obtain
$$
\|P\|_F^2=\sum_{i\ne j} \frac{a_i}{a_j}u_{ij}^2=O_k(1).
$$

Let $\lambda_1\ge\cdots\ge\lambda_m$ be the eigenvalues of $H$ and put $r=m-n=n+k$. Since $H=I-\Gamma+P$ and $\Gamma$ is positive semidefinite, $\lambda_1\le1+\|P\|_{\rm op}$. For a symmetric nonnegative matrix the largest eigenvalue bounds all eigenvalue magnitudes. This also follows by replacing any vector by its componentwise absolute value in the Rayleigh quotient. Hence $|\lambda_i|=O_k(1)$ uniformly.

The sum of squared deviations of the top $r$ eigenvalues from one is $O_k(1)$. For the positive deviations, $H-I=P-\Gamma\preceq P$ and the min-max principle give $\sum_{i\le r}(\lambda_i-1)_+^2\le\|P\|_F^2$. For the negative deviations, compress $H-I$ to an $r$-dimensional subspace of $\ker\Gamma$, which exists since $\operatorname{rank}\Gamma\le n$. That compression equals the compression of $P$. The min-max principle bounds each of its ordered eigenvalues above by the corresponding top eigenvalue of $H-I$. Therefore $\sum_{i\le r}(1-\lambda_i)_+^2\le\|P\|_F^2$ also. In particular
$$
\lambda_j\le\lambda_r\le1+O_k(n^{-1/2})\le3/2\qquad(j>r)
$$
for sufficiently large $n$. If $\lambda_r>1$, the second inequality follows by charging at least $(\lambda_r-1)^2$ to each of the $r$ squared deviations.

Write $E=\sum_{i\le r}(\lambda_i-1)$. Since the eigenvalues are bounded and the squared deviations sum to $O_k(1)$,
$$
\sum_{i\le r}\lambda_i^3=r+3E+O_k(1).
$$
The diagonal of $H$ is zero, so $\sum_{j>r}\lambda_j=-r-E$. For each bottom eigenvalue use the exact identity $x^3=3x+2+(x+1)^2(x-2)$. The linear terms in $E$ cancel, giving
$$
0\le\operatorname{tr}H^3
=-2k+O_k(1)-\sum_{j>r}(\lambda_j+1)^2(2-\lambda_j).
$$
The first inequality uses entrywise nonnegativity. Because $2-\lambda_j\ge1/2$ on the bottom indices, $\sum_{j>r}(\lambda_j+1)^2=O_k(1)$. Together the two squared-deviation bounds imply
$$
\|H^2-I\|_F^2=O_k(1).
$$

Set $s_i=\sum_j h_{ij}^2$ and $T=\sum_i s_i=\operatorname{tr}H^2$. The rank and trace of $\Gamma$ give $\operatorname{tr}\Gamma^2\ge m^2/n$. Disjoint supports of $H,P$ then give
$$
T=\|I-\Gamma\|_F^2-\|P\|_F^2
 \ge m^2/n-m-O_k(1)\ge m-O_k(1).
$$
Expansion of the off-diagonal squares of $H^2$, using nonnegative entries, yields
$$
\sum_i\sum_{j\ne l}h_{ij}^2h_{il}^2
 \le\sum_{j\ne l}(H^2_{jl})^2=O_k(1).
$$
Therefore
$$
\sum_{i,j} h_{ij}^4
 \ge\sum_i s_i^2-O_k(1)
 \ge T^2/m-O_k(1).
$$
On the other hand the fourth-power sum is at most $(\max_{i,j}h_{ij}^2)T$. Hence $\max h_{ij}^2\ge T/m-O_k(1)/T\ge1-O_k(n^{-1})$, as claimed for the coherence.

For the matching conclusion, all but $O_k(1)$ rows have $3/4\le s_i\le5/4$ and $d_i\le1/8$, where $d_i=\sum_{j\ne l}h_{ij}^2h_{il}^2$. This follows by summing $(s_i-1)^2$ and $d_i$ under the bounds on $H^2-I$. For such a row,
$$
\max_j h_{ij}^2\ge s_i-d_i/s_i>1/2,
$$
and it has just one entry above $1/2$ in square, because two would give $d_i>1/2$. Each of the exceptional rows can meet only $O_k(1)$ such large entries because $s_i\le\|H\|_{\rm op}^2=O_k(1)$. Removing exceptional rows and their large-edge neighbors leaves a matching covering all but $O_k(1)$ vertices. On each matched row the total squared mass off its matching edge is at most $d_i/s_i$. Summing shows that the squared entries on the matching, counted in both directions, have total at least $T-O_k(1)\ge m-O_k(1)$. This bounds the sum of the matching deficits $1-h_{ij}^2$ by $O_k(1)$.

Finally, at each fixed sufficiently large $n$, the critical cap is attained as the smallest coherence of an unconstrained optimizer by [compact attainment and the closed cap constraint](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain). Apply the compactness result of Section 2 to optimizers realizing the critical cap along a sequence realizing its lower limit. Coherence is continuous on the resulting nonzero columns. The estimate of Section 3 therefore proves the asserted lower limit, with constants depending only on $k$.
## 4. A singleton lower bound whenever $m>2n$

In any normalized Gram $\Gamma$ of $m>2n$ columns in $\mathbb R^n$, write $F=\|P\|_F$ for the Frobenius norm of its positive off-diagonal part. Then $F>1/2$. Indeed, if $F\le1/2$, all eigenvalues of $H$ are at most $1+F\le3/2$. With $r=m-n$, the two min-max bounds above give $\sum_{i\le r}(\lambda_i-1)^2\le2F^2$. After the linear cancellation in the cubic trace, the only positive contribution available against $-2(m-2n)$ is at most
$$
\sum_{i\le r}(\lambda_i-1)^2(2+\lambda_i)
\le (3+F)\,2F^2\le7/4.
$$
The bottom eigenvalues each contribute $(\lambda_i+1)^2(\lambda_i-2)\le0$. Since $m-2n\ge1$, this would give $\operatorname{tr}H^3<0$, a contradiction.

For any singleton trial with $D(W,b)\le1/12$ and $b\le0$, all squared lengths are in $[1/2,3]$ by the own-row bounds in Section 2. In particular all columns are nonzero and can be normalized. The entrywise leakage bound in Section 3 gives
$$
\|P\|_F^2
\le 6\left[\frac92(m-1)\cdot4D(W,b)+24D(W,b)\right]
\le144mD(W,b).
$$
As $\|P\|_F^2>1/4$, one has $D(W,b)>1/(576m)$. Trials with $D(W,b)>1/12$ already satisfy this lower bound. Taking the infimum gives $A(1)\ge1/(576m)$ even without attainment of the singleton infimum. For fixed $k$ and $m=2n+k$, this and the upper bound in Section 2 prove the stated order in $n$.

## 5. Existence of the inner critical-cap limit

For every fixed $m,n$, the [joint semialgebraicity of the frontier](PROOF.md#1-general-semialgebraicity) gives a semialgebraic set of pairs $(q,c)$ with $P_{m,n,1-q}(c)=P_{m,n,1-q}(1)$. The fiber at fixed $q$ is $[c^*,1]$ by [compact attainment](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain). The property of belonging to this set with no smaller $c$ in the same fiber is a semialgebraic formula by quantifier elimination. Hence $q\mapsto c^*(m,n,1-q)$ is a bounded semialgebraic function.

If its lower and upper limits at $q=0$ differed, choose a threshold strictly between them. The two sets of $q$ where the function lies below and above that threshold would both be semialgebraic and accumulate at zero. A semialgebraic subset of the real line is a finite union of points and intervals, so each set would contain a right neighborhood of zero with zero omitted. The two sets are disjoint. This proves existence of the inner limit, and the bound in Section 3 implies
$$
\lim_{n\to\infty}\lim_{q\downarrow0} c^*(2n+k,n,1-q)=1
\qquad\text{for each fixed }k\ge1.
$$
