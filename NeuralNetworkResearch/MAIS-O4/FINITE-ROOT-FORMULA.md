# Exact univariate root formulas for the capped loss and critical coherence

Write $q=1-S$, $v=q/3-q^2/4$ and $P(h)=P_{m,n,S}(\sqrt h)$, where $h$ denotes a **squared** cap throughout this note. Let $m>n\ge2$, $0<q<1$ and $0\le h\le1$. The variables $X_i$ are independent with law $(1-q)\delta_0+q\,\mathrm{Unif}[0,1]$. Put $G=W^\top W$, where $W$ has size $n$ by $m$, and $L=\mathbb E\|X-(GX+b)_+\|^2$.

## The formula

Construct the list $\mathcal A\subset\mathbb Q[q,h,y]$ and the Boolean function $B(q,h,y)$ of its signs by §§1–4. For $z=y$ or $z=h$ substitute the other parameters first. Let $\mathcal R_z[l,u]$ be the ascending list of the endpoints and all distinct real roots in $[l,u]$ of the resulting **nonzero** univariate polynomials. Identically zero specializations still contribute zero signs in $B$.

**Theorem.** The following rules determine the scalar quantities in [MAIS-O4](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O4.md) parts (1) and (3) over their entire domains:
$$
\begin{aligned}
P_{m,n,S}(c)&=\text{first }y\text{ in }\mathcal R_y[0,(m-n)v]\text{ with }B(q,c^2,y)=1,\\
L_*&=P_{m,n,S}(1),\\
c^*(m,n,S)&=\sqrt{\text{first }h\text{ in }\mathcal R_h[0,1]\text{ with }B(q,h,L_*)=1}.
\end{aligned}
$$
For the planar questions insert $(m,n)=(3,2)$ or $(5,2)$. The operations are arithmetic, comparisons and ordered distinct real roots of univariate polynomials. At algebraic inputs these are effective. For arbitrary real inputs take exact comparisons in the generated ordered field and its real algebraic extensions. A finite-precision oracle need not decide equality.

The [previous planar selector](PLANAR-STATIONARY-FRONTIER.md) requires real feasibility after elimination. The [critical-cap selector](STATIONARY-CRITICAL-CAP.md#54-exact-selection-of-the-critical-cap-with-zero-columns-and-all-ties) also projects the optimizing set. The new rule specifies the entire sign calculation, including at exceptional parameters. No multivariate solver or parameter limit is left in the expressions. The tables are large. The formula gives values, whereas an explicit phase diagram with optimizing geometries gives further information. The [fixed-sparsity endpoint counterexample](FIXED-SPARSITY-NONANALYTIC-ENDPOINT.md) answers part (2) separately.

## 1. A single perturbation that keeps zero columns

Apply a common orthogonal transformation to all columns of $W$ so that the first $n$ columns are upper triangular, using QR with arbitrary orthogonal completion at a zero pivot. The diagonal signs are unrestricted. Keep the remaining entries and all raw biases as $x\in\mathbb R^d$. Define
$$
\begin{gathered}
d=nm-n(n-1)/2+m,\qquad f_{ij}=hG_{ii}G_{jj}-G_{ij}^2,\\
D=\left(\prod_{i\le j}G_{ij}\right)\left(\prod_iG_{ii}\right),\quad
t=m(m+3),\quad a=t+7,\quad b_0=2t+3,\\
R=1+16m/3+m(1+16m/3)^2-q^2\|x\|^2 .
\end{gathered}
$$
Feasibility is exactly $f_{ij}\ge0$ for $i<j$, including dropped columns. The homogeneous polynomial $D$ of degree $t$ is nonzero at the encoder whose first row consists of ones and whose other entries vanish. Each cap has an optimizer with $R\ge1$, by the [compact domain](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain) with squared lengths bounded by $16/(3q)$ and absolute biases by $1+16m/(3q)$.

For a sign $\sigma=\pm1$ and $\delta>0$, consider on $R\ge0,\ \sigma D\ge0$ the continuous function
$$
H_\sigma=\delta\,\sigma D R(y+\delta-L)
-\sum_{i<j}\min(0,f_{ij}+\delta)^2
-\delta^{b_0}\sum_{\ell=1}^d x_\ell^{a+1}.
$$

**Perturbation lemma.** The inequality $P(h)\le y$ holds exactly when for every sufficiently small $\delta>0$ at least one sign has a point with $R>0,\ \sigma D>0,\ H_\sigma>0$. Existence along a sequence decreasing to zero also suffices.

Take an optimizer $x_*$ with $R\ge1$ and a fixed vector $v_0$ satisfying $D(v_0)\ne0$. Along $x_*+\delta^2v_0$ the loss and cap residuals change by $O(\delta^2)$ by local Lipschitz continuity and bounded inputs. If $P(h)\le y$, all the penalty squares vanish and the loss margin is at least $\delta/2$ for small $\delta$. The polynomial $D(x_*+uv_0)$ has degree $t$ with leading coefficient $D(v_0)\ne0$. Its order at zero is at most $t$, giving $|D(x_*+\delta^2 v_0)|\ge C\delta^{2t}$ for some $C>0$. With the corresponding sign the positive term is at least a constant times $\delta^{2t+2}$, dominating the last term of order $O(\delta^{2t+3})$.

Conversely, positivity gives $L<y+\delta$ and a sum of penalty squares of order $O(\delta)$ by boundedness on the ball. Thus every $f_{ij}\ge-\delta-O(\sqrt\delta)$. A convergent subsequence yields a point of loss at most $y$ satisfying the original Gram inequalities. The additive perturbation handles zero columns directly. Since $a+1$ is even, the value on either boundary of the signed ball is nonpositive. A positive maximum must be interior.

## 2. Polynomial pieces and critical samples

Temporarily write $g_j=G_{ij}$ for an independent row and $b=b_i$. At $D\ne0$ put
$$
T_i=\sum_{J\subseteq[m]}\frac{2q^{|J|}(1-q)^{m-|J|}}{(|J|+2)!\prod_{j\in J}g_j}
\sum_{K\subseteq J}(-1)^{|J|-|K|}
\left(b+\sum_{j\in K}g_j\right)_+^{|J|+2}.
$$
Iterated antiderivatives integrate the squared output on each conditional input cube. Differentiating before tying gives $L=mq/3+\sum_i(T_i-\partial_{g_i} T_i)$, since the derivative of the squared output contributes twice the mixed moment. Each denominator divides $D$ after tying, including the extra own factor in the derivative. For each choice of vertex signs, $DL$ is polynomial of degree at most $t+4$ in $x$. Both weak signs are allowed at equality. Each vertex power remaining in the own derivative has exponent at least two, so the formulas agree to first order on all such ties.

For each $\sigma$, enumerate choices of the row vertex signs and nonpositive or nonnegative branches of each $f_{ij}+\delta$. All branch guards are weak. The cap penalty is also continuously differentiable. Put $A$ equal to the polynomial for the first two terms of $H_\sigma$ on that branch. Use the three strict guards $R>0,\ \sigma D>0,\ H_\sigma>0$ together with the weak guards. An interior positive maximum belongs to a branch and satisfies
$$
x_\ell^a=\frac{\partial_{x_\ell} A}{(a+1)\delta^{b_0}},\qquad 1\le\ell\le d .
$$
Conversely every real solution satisfying the guards gives a positive witness. No assumption about isolated optima of the original problem enters this equivalence.

The degree of $A$ is at most $t+6=a-1$. Use the $N=a^d$ basis monomials with each exponent below $a$. Replace higher powers by the displayed rules. Each replacement lowers total degree by at least two. To check independence of order, in a monomial divisible by both $x_i^a$ and $x_j^a$, replace both marked factors. Either order yields the same product of their right sides times the remaining monomial. Induction on degree proves uniqueness of the linear normal form $\operatorname{NF}$. It kills every multiple of each defining equation and fixes the listed monomials. Thus they are a basis of the quotient algebra for every $\delta>0$.

## 3. Counting real samples by signs

For any polynomial $U$ form the symmetric matrix indexed by basis monomials
$$
\mathcal H_U[\alpha,\beta]=
\sum_{\gamma\in\{0,\ldots,a-1\}^d}
[x^\gamma]\operatorname{NF}\left(U x^{\alpha+\beta+\gamma}\right).
$$
Each entry is the trace of multiplication by $Ux^{\alpha+\beta}$ in the quotient. Its signature is
$$
\operatorname{sig}\mathcal H_U=\sum_{x\text{ distinct real root}}\operatorname{sgn}U(x).
$$
Indeed the commuting multiplication matrices over $\mathbb C$ decompose into simultaneous generalized eigenspaces. Their joint eigenvalue tuples satisfy the polynomial equations, and evaluation at any complex root gives a common eigenvector of the transposes, so every root occurs. On a joint block the trace of a polynomial multiplier is its value times the positive block dimension, by simultaneous triangularization. Thus the trace form factors through evaluation on the distinct roots. Evaluation is onto the product of the real coordinates and one complex coordinate per nonreal conjugate pair, by interpolation at finitely many points and conjugation averaging. Each real coordinate contributes the sign in the sum. A nonreal pair contributes a real form proportional to $\operatorname{Re}(U(x)z^2)$, of signature zero also when $U(x)=0$. All remaining directions are in the radical. This is the multivariate Hermite trace theorem, including nonradical algebras.

Write $g_1,\ldots,g_s$ for the guard polynomials, with their directions chosen so that a strict guard means positive and a weak guard means nonnegative. There are $s=3+\binom m2+m2^m$ guards. For $z\in\{-1,0,1\}$ the strict indicator is $(z^2+z)/2$ and the weak indicator is $(2+z-z^2)/2$. Multiply these indicators over all guards and expand as $\sum_e b_e z^e$. The number of distinct guarded real roots is exactly
$$
\sum_e b_e\,\operatorname{sig}\mathcal H_{\prod_i g_i^{e_i}} .
$$
Section 5 gives a smaller equivalent fixed family of matrices.

## 4. Removing the perturbation and reading both answers

Every matrix entry is a Laurent polynomial in $\delta$ with rational polynomial coefficients in $q,h,y$. Clear negative powers in each matrix by a common positive power of $\delta$. If $p(\lambda)$ is the characteristic polynomial, use the number of sign variations of its descending coefficients, omitting zeros, minus that for $p(-\lambda)$. This is the signature. All roots are real, so Descartes' rule is exact: after removing powers of $\lambda$, the two variation counts together are at most the degree, and must account for all nonzero roots with multiplicity.

For each characteristic coefficient take the sign of the first nonzero coefficient in **ascending** powers of $\delta$, after parameter substitution. If all coefficients vanish, take zero. These are the exact signs for sufficiently small positive $\delta$, simultaneously for the finite table. The list $\mathcal A$ in the answer consists of those rational polynomial coefficients in $q,h,y$. Sum the guarded counts over all branches. Set $B(q,h,y)$ to one if the sum is positive and zero otherwise. Multiple counting on chamber boundaries is immaterial to this positivity test.

The perturbation lemma and the real counts prove $B(q,h,y)=1$ exactly when $P(h)\le y$. At fixed $q,h$ it therefore turns on at the optimum, which lies in $[0,(m-n)v]$ by the orthogonal trial. At fixed $q,y=L_*$ it turns on at the smallest squared cap achieving that value, since the cap constraints are nested and the attaining set is closed by compactness. Each test is constant between consecutive roots of the nonzero specialized members of $\mathcal A$. Both thresholds are included in their respective true sets, so the two first-root formulas follow. They cover singleton true sets, in particular the case where only $h=1$ achieves $L_*$. At a specialization where an entire polynomial vanishes, its signs in the table are all zero. The other polynomials and the endpoints still determine the threshold.

## 5. Table size and algebraic degrees

The $V=m2^m$ vertex levels are linear forms in $u=m(m+3)/2$ formal coordinates (the symmetric Gram entries and the biases). They span the dual space since the empty and singleton levels recover the individual entries. Two elementary reductions exploit this linear structure.

**Sign lists.** Enumerate only strict vertex-sign lists of those linear forms on the independent formal coordinates. Obtain a covering family by setting any $u$ independent evaluations equal to prescribed signs $\pm1$, solving the linear system, and retaining the signs of all evaluations if none vanish. Indeed any strict separator can be scaled so that its signed evaluations are at least one. If tight normals do not span, move in their common kernel toward a new tight inequality. The full normals span, so a direction decreasing some nontight evaluation exists. At the first new tight constraint their rank increases. Iteration proves the assertion. At a vertex tie one may perturb the formal biases slightly to extend the other signs to a strict list. The weak guards of that list still contain the original point, and the derivatives there agree. This enumeration uses at most $2^{1+\binom m2+u}\binom Vu$ branches, including $\sigma$ and cap-penalty choices.

**Products of signs.** For a real vertex level let $p_i,n_i$ be the indicators of its positive and negative sign. These are $(z_i^2\pm z_i)/2$ with $z_i$ its sign. Use $p_i^2=p_i$, $n_i^2=n_i$, $p_i n_i=0$. Products can be reduced to ones supported on linearly independent forms. To see this, select a minimal dependence among the forms in the support and reverse individual forms as necessary, exchanging $p_i,n_i$, to write a positive linear combination summing to zero. Let $I$ be its index set and $J\subseteq I$ the indices carrying positive indicators in a particular product. If $J$ is empty the product is zero. Otherwise
$$
\prod_{i\in J}p_i\prod_{i\in I\setminus J}(1-n_i)=0
$$
because the indicated forms cannot all be nonnegative with at least one strictly positive. On expanding, the sole term of full support is the original product on $I$, up to sign. All other terms have smaller support. Apply this rule while multiplying in the guard factors, including weak guards $1-p_i$ or $1-n_i$. After expanding the surviving indicators into signs and sign squares, at most
$$
3^{3+\binom m2}\sum_{j=0}^{u}\binom Vj2^j
$$
trace matrices per branch suffice. These identities hold also when some vertex levels vanish. Both the number of branches and the number of matrices per branch are bounded by $2^{O(m^3)}$.

Use the compressed sign calculation just proved for both threshold tests. For this compressed coefficient list put
$$
k=3+\binom m2+u,\qquad
J_0=\left\lfloor\frac{2k(a+1)+3d(a-1)}2\right\rfloor,\qquad K=N(2k+J_0).
$$
Every guard has $x$-degree at most $a+1$. The traced monomials start at degree at most $2k(a+1)+3d(a-1)$, so at most $J_0$ substitutions occur along a reduction path. Multiplication by $\delta^{b_0J_0}$ clears all negative powers. Each guard or substitution numerator has degree at most one in $y$ and two in $h$. The corresponding degrees of every characteristic coefficient are therefore at most $K,2K$. The same holds for its individual coefficients in $\delta$. The corresponding degrees in $q$ and $\delta$ are at most $(m+2)K$ and $b_0K$, since the row weights have degree at most $m$ in $q$, $R$ adds two, and every numerator has $\delta$-degree at most $b_0$. Consequently
$$
[P(h):\mathbb Q(q,h)]\le K,\qquad [c^*:\mathbb Q(q)]\le4K^2
$$
where brackets denote degrees of algebraic elements over the indicated fields. For the second inequality first adjoin $L_*$, then the squared-cap root, then its square root. The endpoint values satisfy the bounds too.

| $(m,n)$ | $d$ | $a$ | Order $N$ of a full trace matrix |
| --- | ---: | ---: | ---: |
| $(3,2)$ | 8 | 25 | $25^8$ |
| $(5,2)$ | 14 | 47 | $47^{14}$ |

The size bounds explain why specialized geometric proofs and smaller enclosures remain useful. The full matrices above have not been materialized.

## Provenance and verification

Critical-point sampling by polynomial perturbation and real-root counting by signatures are established methods. See [Grigoriev and Vorobjov, *Solving systems of polynomial inequalities in subexponential time*](https://www.sciencedirect.com/science/article/pii/S0747717188800051) and [Pedersen, Roy and Szpirglas, *Counting real zeros in the multivariate case*, pp. 203–224](https://link.springer.com/book/10.1007/978-1-4612-2752-6). The problem-specific steps are the common denominator for the mixed cube moments, the additive Gram residuals and the single perturbation power that keeps dropped columns and tied vertices in the two threshold tests.

[Lean](../Formal/MAISO4Threshold.lean) proves the compact continuous residual criterion and its Gram specialization under the stated compactness and continuity hypotheses. The polynomial deformation, trace calculation and degree bounds are classical arguments. The [arithmetic replay](verify_finite_root_formula.py) checks explicit components including ties, multiple roots and specialization. These checks have smaller scope than the all-parameter proof.

A separate Astra review checked the signed perturbation, all counts and degree bounds, including the nonradical case and the compression at zero vertex levels. The [kernel log](review-logs/MAISO4Threshold-trust0.log) records a targeted Lake build and seven named axiom queries on Lean 4.24.0. From the formal project run `lake build +MAISO4Threshold` and `lake env lean --trust=0 MAISO4Threshold.lean`. The recorded run uses local paths at the pinned dependency revisions.

For an exact numerical example, at $q=1/4$ and $c=1/2$ the [first-cap classification](RECIPROCAL-Q-SLABS.md) reduces the problem to its symmetric equilateral face. The companion script computes the degree-nine loss pencil on the maximizing threshold chamber and selects the unique value in $(1985/86218,3947/171437)$ by signed traces. This smaller computation uses the face classification. The test of the single perturbation at a vanishing denominator is a separate scalar model.
