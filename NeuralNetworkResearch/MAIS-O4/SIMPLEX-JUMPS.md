# O4 — coherence thresholds in arbitrary dimension

AI-assisted extension of [PROOF.md](PROOF.md), 2026-12-10. For every m>n>=2 and 0<S<1, put q=1-S and v=q(4-3q)/12.

The exact plateau holds for all 0<=c<1/n:
$$P_{m,n,S}(c)=(m-n)v.$$
Indeed any r>=n+1 nonzero normalized columns have coherence at least sqrt((r-n)/(n(r-1)))>=1/n by Welch. Thus at most n features can be stored. The bound for dropped features is achieved by orthogonal storage of n features and constant-mean predictions for the others.

## The first packing jump at every sparsity

Let $k=n+1$ and $Q=I_k-\mathbf{1}\mathbf{1}^\top/k$. Take the stored Gram matrix to be $Q$, using an orthonormal row basis of $\mathbf{1}^\perp$ as the encoder, and use the common bias $\mu=q/2$. The normalized off-diagonal magnitude is $1/n$, so the encoder is feasible at the packing threshold. Before rectification its output is $QX+\mu\mathbf{1}$. Its expected squared error on the $k$ stored coordinates is exactly $v$, since the residual is projection of $X-\mu\mathbf{1}$ onto a unit direction and $\operatorname{Cov}(X)=vI_k$.

Clipping a negative prediction decreases squared error for a nonnegative target. More quantitatively, on the event
$$
X_i\le 1/16,\qquad X_j\ge15/16\quad(j\ne i)
$$
the affine prediction in row $i$ is at most $\mu-7n/[8(n+1)]<0$. The probability of this event is $(S+q/16)(q/16)^n$, and the decrease in squared error in that row is at least $(7n/[8(n+1)]-\mu)^2$. The rowwise decreases add. Thus, after appending $m-n-1$ dropped features with their mean biases,
$$
P_{m,n,S}(1/n)\le (m-n)v-\Delta_n(S),\qquad
\Delta_n(S)=(n+1)(S+q/16)(q/16)^n
               \left(\frac{7n}{8(n+1)}-\frac{q}{2}\right)^2>0 .
$$
Together with the plateau below $1/n$, this proves a strict downward jump at the first packing cap for every $m>n\ge2$ and every $0<S<1$. In particular $c^*(m,n,S)\ge1/n$. In the planar three-feature problem this is the unique discontinuity, by the [classification of possible planar jump locations](PLANAR-CONTINUITY-AND-SWITCH.md#1-left-continuity-away-from-packing-thresholds).

The [Lean frontier theorems](../Formal/MAISO4FirstCap.lean) verify the plateau below $1/n$ and the strict inequality at the cap for the tied model and shared product law. They combine the [simplex encoder](../Formal/MAISO4SimplexEncoder.lean), the [normalized Gram packing inequality](../Formal/MAISO4RowEfficiency.lean), the exact loss comparisons and the constrained infimum.

Every optimizer at the cap $1/n$ stores exactly $n+1$ features. Indeed, the strict improvement requires more than $n$ and the Welch bound excludes $n+2$ or more at that cap. Equality in the Welch bound forces the normalized Gram matrix to have nonzero eigenvalues all equal to $(n+1)/n$ and nullity one. Since its diagonal entries are one, its unit null vector has coordinates of magnitude $1/\sqrt{n+1}$. Thus, up to relabeling and orthogonal transformations, its line frame is the regular simplex. The only remaining geometric choice is the sign of each column, up to a common sign. This reduces the exact value at the cap to the simplex sign choices, column lengths and biases for every sparsity.

The affine-simplex trial itself also has an exact loss formula at every sparsity. Put $a=n/(n+1)$ and let $Z=\mu-\sum_{j=1}^n X_j/(n+1)$ be the intercept of any stored row conditional on the other inputs. Then $Z>-a$. For an active own input $x\sim\mathrm{Unif}[0,1]$, the clipping saving at $Z<0$ is the integral of $(ax+Z)^2-2x(ax+Z)$ over $0\le x<-Z/a$, which equals $(a+1)(-Z)^3/(3a^2)$. For an inactive own input it is $(-Z)_+^2$. Set
$$
J_j=\frac{j!}{(n+1)^j}
\sum_{\ell=0}^n
\frac{\binom n\ell q^\ell S^{n-\ell}}{(j+\ell)!}
\sum_{i=0}^\ell (-1)^i\binom\ell i
\bigl(\ell-i-(n+1)\mu\bigr)_+^{j+\ell}.
$$
This is $\mathbb E[(-Z)_+^j]$: condition on $\ell$ active neighbors and integrate the positive power of their sum by iterated antiderivatives. The exact loss of the stated feasible model, including the dropped features, is
$$
(m-n)v-(n+1)\left[SJ_2+q\frac{a+1}{3a^2}J_3\right].
$$
In the $n=2$, $q\ge2/3$ chamber this specializes to the [dense equilateral trial](DENSE-CRITICAL-CAP.md#3-an-explicit-equilateral-improvement). The [exact rational support evaluator](exact_support_loss.py) checks this formula against the original model across dimensions and support chambers. The [optimized symmetric equilateral trial](EQUILATERAL-ALL-SPARSITIES.md) improves the three-feature upper bound.

## A support-count lower bound for the critical cap

Set $d=\min(n,m-n)$ and use $d$ independent opposite pairs and $n-d$ single coordinates. Each single coordinate is reconstructed exactly. A pair with weights $(1/\sqrt2,-1/\sqrt2)$ and both biases equal to $\mu$ is a centered rank-one projection before clipping, with affine error $v$. The two events in which the target coordinate is zero and its partner exceeds $q$ give total clipping saving $qS^4/6$, as in the [opposite projection comparison](../MAIS-O49/RECOVERY-COMPARISON.md#an-opposite-pair-alone-beats-both-proposed-strategies). A separate zero-bias trial with weights $(\sqrt t,-\sqrt t)$ has risk
$$
\frac{2qS}{3}(1-t)^2+q^2\left(\frac23-\frac t2+\frac{t^2}{6}\right).
$$
The first term is the loss on singleton supports. The second uses $\mathbb E[\max(X,Y)|X-Y|]=1/4$ and $\mathbb E[(X-Y)^2]=1/6$ for two independent uniforms. Its minimizing $t$ is $(8-5q)/(8-6q)$, with risk $q^2/3-q^3/[24(4-3q)]$.

For $n=1$ this also gives the exact critical cap. Every $c<1$ permits at most one nonzero column, so $P_{m,1,S}(c)=(m-1)v$. At $c=1$ a single opposite pair and $m-2$ dropped features attain at most $(m-1)v-qS^4/6$. The saving is positive for every $0<S<1$, hence $c^*(m,1,S)=1$ for every $m>1$.

The [width-one theorem in Lean](../Formal/MAISO4FirstCap.lean) uses the same centered pair and a clipping event with $X_0=0$ and $X_1\ge1-S/2$. It proves that a cap in $[0,1]$ attains the unrestricted frontier exactly at $1$.

Define the guaranteed saving per pair by
$$
\gamma(S)=\max\left\{\frac{q S^4}{6},\quad
 v-\frac{q^2}{3}+\frac{q^3}{24(4-3q)}\right\}.
$$
Stacking the better pair on each of the $d$ axes leaves $m-n-d$ features dropped, so $P_{m,n,S}(1)\le(m-n)v-d\gamma(S)$. Every model storing at most $K$ features costs at least $(m-K)v$. Therefore every unconstrained optimum stores at least $k_*=n+\lceil d\gamma(S)/v\rceil$ features. This gives the general, explicit bound
$$
c^*(m,n,S)\ \ge\ \sqrt{\frac{k_*-n}{n(k_*-1)}}.
$$
For $n=2$ the projective packing bound improves the right-hand side to $\cos(\pi/k_*)$. Also, even without making the zero-bias scale optimal, if $q<4/(4d+3)$ then $d q^2/3<v$. The unit opposite-pair trial then forces every optimum to store at least $n+d$ features. These are lower bounds on the critical cap. Its exact value outside the regimes identified in the [O4 audit](../A4-AUDIT.md) remains open.

## Dependence of the critical cap on sparsity

For fixed $m,n$, the critical cap $c^*(m,n,S)$ is lower semicontinuous and semialgebraic on $0<S<1$. On every compact interior sparsity interval, $P_{m,n,S}(c)$ is Lipschitz in $S$ with one constant valid for all caps. Indeed the [compact search domain](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain) can be chosen uniformly there. On that domain the loss is a finite sum of conditional support losses multiplied by the polynomials $S^{m-|I|}(1-S)^{|I|}$. The conditional losses are uniformly bounded. Thus the bound on the derivative in $S$ is uniform before minimizing and is inherited by the minima at every fixed cap.

If $S_j\to S$ and $c^*(m,n,S_j)\to c$ along a subsequence attaining the lower limit, choose an unconstrained optimizer feasible at the critical cap for each $j$. Compactness gives a convergent parameter subsequence. Its limit is an unconstrained optimizer at $S$ by the preceding continuity. The squared Gram feasibility inequalities are closed jointly in the parameter and cap, so the limit is feasible at $c$ even if some columns vanish. Therefore $c^*(m,n,S)\le c$. Semialgebraicity follows from the [exact support integration](PROOF.md) and the characterization of the cap as the smallest $c$ satisfying $P_{m,n,S}(c)=P_{m,n,S}(1)$. All jump locations and endpoints of intervals of constant critical cap in the interior are consequently real algebraic numbers.

## A second jump bound for high sparsity

At c=1/n choose n+1 unit regular-simplex columns in R^n, with pairwise dot products -1/n, zero stored biases, and drop the other m-n-1 features at their mean. For any stored coordinate the reconstruction is ReLU(X_i-(1/n) sum_{j!=i} X_j), so the squared error is at most 1_{X_i>0}(sum_{j!=i} X_j)^2/n^2. Independence and the first two moments give
$$
P_{m,n,S}(1/n)\le (m-n-1)v+B_n(q),
\quad B_n(q)=\frac{n+1}{3n}q^2+\frac{(n+1)(n-1)}{4n}q^3.
$$
Consequently whenever B_n(q)<v the frontier has a genuine downward jump at 1/n and c*>=1/n. For example at q=1/(4n) the gap is bounded below by
$$
v-B_n(q)=\frac{64n^3-31n^2-16n+3}{768n^4}>0.
$$
Positivity follows by substituting n=j+2, j>=0, whose numerator has positive coefficients. Dividing B_n(q) and v by q shows the inequality remains true for every 0<q<=1/(4n): B_n(q)/q is increasing, v/q decreasing. This can give a larger gap than the affine-projection bound at high sparsity. The constants in this zero-bias estimate are checked by `verify_stage3.py`.
