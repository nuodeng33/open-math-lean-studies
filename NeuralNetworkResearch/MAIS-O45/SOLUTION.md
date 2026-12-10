# Antipodal dictionary recovery and interference-penalty transfer

For a dictionary of the four signed coordinate directions, a first-quadrant input can be coded optimally using just the two positive atoms. The same reduction works between consecutive atoms of any dictionary of distinct unit directions. Integrating the resulting two-atom problems gives an exact algebraic description of the recovery region and generates a quantifier-free membership test for each finite width. See MAIS-O45 [1](#references) and the ReLU model of Elhage et al. [2](#references).

For the training question, a two-feature network with one hidden coordinate already exhibits transfer. The interference penalty makes the network store one feature at unit scale. Without the penalty, every training optimum stores both features, yet an optimal dictionary can explain its activations using one atom. The interpreter has three available slots in this example.

## Model

The coordinates $X_i$ are independent, each equal to zero with probability $S$ and otherwise uniform on $[0,1]$. Write $q=1-S$ and $t_+=\max(t,0)$. For $W\in\mathbb R^{n\times m}$ and $b\in\mathbb R^m$, let

$$
L(W,b)=\mathbb E\|X-(W^\top WX+b)_+\|^2,\qquad
R(W)=\sum_{i\ne j}(W_i\cdot W_j)^2,
$$

where the positive part acts coordinatewise and $W_i$ denotes column $i$. The dictionary sees $h=WX$. Its $d$ columns have norm at most one, and it minimizes the population objective

$$
J(D)=\mathbb E\min_{a\ge0}\bigl(\|h-Da\|^2+\alpha\textstyle\sum_j a_j\bigr).
$$

A dictionary **$\varepsilon$-recovers** $W$ when one can match every nonzero column of $W$ to a distinct nonzero dictionary column with cosine similarity at least $1-\varepsilon$. We use $\mathrm{REC}_S(W;d,\alpha,\varepsilon)=1$ when every global minimizer of $J$ has such a matching, and $0$ otherwise.

## 1. Recovery for the antipodal dictionary

Put $W^\ast=(e_1,-e_1,e_2,-e_2)$ and $\tau=\alpha/2$. For each integer $d\ge4$, we construct two real polynomial predicates $A_d(q,\tau,z)$ and $B_d(q,\tau,\varepsilon,z)$ in §1.4. The first describes attainable gains of distinct unit atoms. The second describes attainable gains subject to failure of the required matching. Let $\operatorname{Elim}$ be the explicit elimination procedure in §3.

**Theorem 1 (Recovery region).** For each $S\in(0,1)$ and integer $d\ge4$, the requested set of $(d,\alpha,\varepsilon)$ consists of those satisfying $0<\alpha$, $\alpha^2<8$, $0<2\varepsilon<1$, and

$$
\left.
\operatorname{Elim}\!\left[
\exists z\,\left(
\begin{aligned}
&A_d(q,\tau,z)\\
&{}\land\neg\exists z'\,(A_d(q,\tau,z')\land z'>z)\\
&{}\land\neg B_d(q,\tau,\varepsilon,z)
\end{aligned}
\right)\right]
\right|_{q=1-S,\ \tau=\alpha/2}.
$$

The construction returns a Boolean combination of polynomial equalities and strict inequalities in $S,\alpha,\varepsilon$ using rational coefficients. Its input is the width $d$. The set is thus given by a formula generator, with a single local integration rule for all widths.

### 1.1. Optimal dictionaries have distinct unit atoms

Define the pointwise improvement over the zero code by

$$
G_D(h)=\max_{a\ge0}
\left(2h\cdot Da-\|Da\|^2-2\tau\sum_j a_j\right).
$$

Minimizing $J$ is equivalent to maximizing $\mathbb E G_D(h)$. Comparison to the zero code bounds $\sum_j a_j$ at an optimum by $\|h\|^2/(2\tau)$. Indeed, codes above that bound have cost strictly greater than $\|h\|^2$. On bounded activation support this gives a single compact coding domain. The maximum over that domain is continuous jointly in $D,h$, by uniform continuity of its integrand on compact sets. Taking the expectation preserves continuity in $D$. The dictionary domain is compact, so an optimum exists at every finite width.

If $r=\|Da\|$, the unit-ball constraints imply $\sum_j a_j\ge r$. Cauchy–Schwarz gives

$$
G_D(h)\le \max_{r\ge0}\bigl(2(\|h\|-\tau)r-r^2\bigr)
=(\|h\|-\tau)_+^2.
$$

For $\|h\|>\tau$, equality forces a nonzero $Da$ in the direction of $h$. Equality in the triangle inequality and in the bound $\|D_j\|\le1$ forces every atom with a positive coefficient to equal $h/\|h\|$. Conversely, that unit atom alone attains the bound.

The support of $h=(X_1-X_2,X_3-X_4)$ is the square $[-1,1]^2$. If $\tau\ge\sqrt2$, every dictionary has zero gain. The all-zero dictionary is optimal and fails recovery. Suppose $0<\tau<\sqrt2$. For any finite dictionary there is a point of the open square of norm greater than $\tau$ whose direction is absent from the dictionary. Appending that unit direction strictly improves the gain there. By continuity it strictly improves the gain on an open neighborhood. The law has positive density in the open square away from the coordinate axes, so the improvement has positive expectation. Applying this construction to an optimum at the smaller width shows that the optimum gain increases strictly with each width increment.

Consequently deleting any atom of an optimal dictionary strictly lowers the expected gain. A zero atom or duplicate can be deleted while preserving the gain everywhere. If an atom has norm $r\in(0,1)$, replacing it by its unit direction and multiplying its code coefficient by $r$ preserves reconstruction and weakly improves gain everywhere. Where deletion strictly lowers the gain, every optimal code uses the atom with a positive coefficient, so the replacement strictly improves gain there. That event has positive probability. This would contradict optimality, proving the claim.

### 1.2. Adjacent angular sectors

For a tuple of distinct unit directions ordered counterclockwise, take two consecutive atoms $u,v$ (including the pair across the last and first directions). If $h$ lies in the closed counterclockwise sector from $u$ to $v$, its gain equals the gain for the two-atom dictionary $(u,v)$.

To prove this, let $y=h-Da$ be the residual of a feasible code. A code is optimal precisely when $D_j\cdot y\le\tau$ for all $j$, with equality whenever $a_j>0$. Necessity follows by varying a single coefficient. For sufficiency, the difference in code cost at a second feasible code $a'$ is

$$
\|D(a'-a)\|^2+2\sum_j(\tau-D_j\cdot y)(a'_j-a_j)\ge0.
$$

For a nonzero vector in the closed sector, a nearest dictionary direction in circular angular distance can always be chosen among $u,v$. Indeed, either oriented arc from that vector to an atom outside the sector first meets an endpoint. Thus a residual in the sector which satisfies the two endpoint inequalities satisfies all dictionary inequalities.

Write $g\in(0,2\pi)$ for the sector's angular width and $\theta\in[0,g]$ for the angle from $u$ to $h$. The case $h=0$ gives zero gain. If $g<\pi$, take an optimal code for the two endpoints. When both coefficients vanish, $y=h$ lies in the sector. When only $u$ is used, its positive coefficient is $u\cdot h-\tau$, so $\theta<\pi/2$ and $y=\tau u+\ell u^\perp$ with $\ell\ge0$, where $u^\perp$ is the counterclockwise perpendicular. The inequality $v\cdot y\le\tau$ gives

$$
\ell\le \tau\,\frac{1-\cos g}{\sin g}=\tau\tan(g/2).
$$

Thus the residual lies between $u$ and the bisector. Reflection interchanges $u$ and $v$ and proves the corresponding assertion when only $v$ is used. When both coefficients are positive, the two tight equations give $y=\tau(u+v)/(1+u\cdot v)$, on the bisector. Each of these two-atom codes therefore satisfies all full-dictionary inequalities.

If $g\ge\pi$ and both $\theta$ and $g-\theta$ are at least $\pi/2$, the endpoint dot products are nonpositive. Every dictionary atom then has nonpositive dot product with $h$, and the zero code is optimal. Otherwise one endpoint is less than $\pi/2$ away along the sector. Assume it is $u$, so that $\theta<\pi/2$ and $g-\theta>\pi/2$. Any arc to another atom either passes through $u$ or runs at least $g-\theta$ before reaching $v$. Thus $u$ is a nearest dictionary direction. If $u\cdot h\le\tau$, the zero code is optimal. Otherwise the singleton code at $u$ leaves a residual $\tau u+\ell u^\perp$ with $\ell\ge0$. Its angle from $u$ is in $[0,\pi/2)$ and its distance along the sector to $v$ exceeds $\pi/2$. The same nearest-direction argument shows that this residual satisfies all dictionary inequalities. Reflection treats the case of $v$. This includes antipodal endpoints. At a shared boundary ray the atom on that ray attains the upper bound of §1.1 by itself, so either adjacent pair gives the same gain there.

### 1.3. An exact two-atom integral

The scalar difference of two independent inputs has an atom of mass $S^2$ at zero. At $x\in(-1,1)\setminus\{0\}$ its density is $qS+q^2(1-|x|)=q(1-q|x|)$, from the single uniform input and the difference of two uniforms respectively. The coordinates of $h$ are independent. The law of $h$ therefore has an off-axis density $q^2(1-q|x|)(1-q|y|)$, a density $q(1-q)^2(1-qt)$ on each signed coordinate ray $te$ for $0<t<1$, and an atom at the origin. The origin has zero gain.

For distinct unit $u,v$, let $K(q,\tau,u,v)$ be the expected two-atom gain integrated over the counterclockwise sector from $u$ to $v$, with its start included and its end excluded. For a cyclically ordered dictionary $D=(u_1,\ldots,u_d)$ and $u_{d+1}=u_1$, the adjacent-sector result gives

$$
\mathbb E G_D(h)=\sum_{i=1}^d K(q,\tau,u_i,u_{i+1}).
$$

Counting each boundary ray once matters because some carry positive mass. The local kernel has a polynomial description. Set $\rho=u\cdot v$, $P=u\cdot h-\tau$, $Q=v\cdot h-\tau$, and $\Delta=1-\rho^2$. The two-atom optimality conditions give the following table. The zero code covers all remaining inputs.

| Support | Conditions | Gain |
| --- | --- | --- |
| $u$ | $P\ge0,\ Q-\rho P\le0$ | $P^2$ |
| $v$ | $Q\ge0,\ P-\rho Q\le0$ | $Q^2$ |
| both | $\Delta>0,\ P-\rho Q\ge0,\ Q-\rho P\ge0$ | $(P^2-2\rho P Q+Q^2)/\Delta$ |

In the last row the coefficients are $(P-\rho Q)/\Delta$ and $(Q-\rho P)/\Delta$. For antipodal atoms, two positive coefficients would require incompatible tight residual constraints, and the first two rows still apply. With distinct nonantipodal atoms the Gram matrix is positive definite, so the optimal code is unique. Thus the listed chambers overlap only where at least one of their code coefficients vanishes. The singleton numerators have constant term $-\tau$ in $h$, and the two-atom numerators have constant term $-\tau(1-\rho)$. These constants are nonzero. Consequently chamber overlap is null for area measure and also for length measure on every ray $h=te$, where the same constants apply at $t=0$. The contributions of the listed chambers may be integrated separately and added.

Put $[a,b]=a_1b_2-a_2b_1$. The closed sector is the intersection of $[u,h]\ge0$ and $[h,v]\ge0$ if $[u,v]\ge0$, and the union of these two halfplanes if $[u,v]<0$. The zero determinant case is a semicircle because the unit endpoints are distinct. For the area integral, each union can be evaluated by inclusion–exclusion. On each axis first test membership in the closed sector and exclude the end direction $e=v$. This implements the half-open convention without any choice on boundary mass.

To generate the graph predicate $\mathcal K(q,\tau,u,v,k)$ for $k=K(q,\tau,u,v)$, perform the following finite operations symbolically.

1. For each quadrant of the square, clip its closed polygon by the sector halfplanes and the chamber inequalities. Include terms with the inclusion–exclusion signs when the sector is a union. In clipping by an affine condition $F\ge0$, retain vertices with $F\ge0$ and, at a strict crossing of an edge $p r$, insert $p+\frac{F(p)}{F(p)-F(r)}(r-p)$ in boundary order. At an equality retain the existing boundary vertex. An empty polygon or a polygon of zero area contributes zero. Triangulate a polygon of positive area by joining its first vertex to the other vertices in order.
2. On each triangle with vertices $p,r,s$, use the substitution $h=p+(r-p)\xi+(s-p)\eta$ and the absolute Jacobian $|[r-p,s-p]|$. Expand the chamber gain times the density, with $|x|,|y|$ replaced by their signed linear expressions for the quadrant. Integrate using $\int_{\xi,\eta\ge0,\ \xi+\eta\le1}\xi^i\eta^j\,d\xi\,d\eta=i!j!/(i+j+2)!$. This identity follows by integrating in $\eta$ and then using integration by parts in $\xi$.
3. For each included signed coordinate ray, substitute $h=te$ and intersect each chamber with $0\le t\le1$. For an affine condition $a t+b\ge0$, clip the lower endpoint at $-b/a$ when $a>0$, the upper endpoint at $-b/a$ when $a<0$, and use the constant test $b\ge0$ when $a=0$. Integrate the chamber gain times $q(1-q)^2(1-qt)$ by evaluating a polynomial antiderivative at the endpoints of each nonempty interval.
4. Branch on each sign test, including zero, and add the resulting rational expressions. For each branch include its guards and the equation that $k$ equals the sum. Take the disjunction of these branches, including the domain $0<q<1$, $\tau>0$, $\|u\|^2=\|v\|^2=1$, and $u\ne v$. Every division is guarded by a nonzero denominator. For example, a test of the sign of $N/M$ is the same as a test of the sign of $NM$ on its branch.

Each polygon starts with four vertices and only a fixed number of lines can clip it. The number of sign decisions used to generate $\mathcal K$ is therefore bounded independently of the width. The construction uses rational arithmetic and outputs only polynomial tests. It includes tangent cuts, degenerate triangles, intervals of zero length, and antipodal sectors.

### 1.4. Closing the cycle and testing recovery

Order the unit circle starting at $e_1$. Assign a direction to the first half if its second coordinate is positive or if it equals $e_1$. Assign it to the second half otherwise. For unit directions define $u\prec v$ if $u$ belongs to an earlier half or if they belong to the same half and $[u,v]>0$. This is the desired strict angular order and is given by polynomial comparisons.

Keep $q,\tau$ free. Let $C_j(u,v,g)$ describe an increasing chain of $j$ unit directions with endpoints $u,v$ and total gain $g$ over its $j-1$ internal edges. Generate these formulas by

$$
\begin{aligned}
C_1(u,v,g)&:\quad \|u\|^2=1\ \land\ v=u\ \land\ g=0,\\
C_{j+1}(u,w,g)&:\quad
\operatorname{Elim}\!\left[\exists v,h,k\,\big(
C_j(u,v,h)\land v\prec w\land\mathcal K(q,\tau,v,w,k)\land g=h+k
\big)\right].
\end{aligned}
$$

In these formulas a quantified direction stands for two real coordinates. The base chain has gain zero. In the induction step, appending $w$ adds one kernel and preserves strict order. Conversely any increasing chain of length $j+1$ decomposes into the first $j$ directions and the final edge. Close the chain by defining

$$
A_d(q,\tau,z)=\operatorname{Elim}\!\left[
\exists u,v,g,k\,\big(
C_d(u,v,g)\land\mathcal K(q,\tau,v,u,k)\land z=g+k
\big)\right].
$$

This computes the gain set of distinct unit dictionaries because every such tuple has one increasing ordering and the omitted edge is precisely the one from last to first. Each recurrence quantifies over a bounded number of new variables even as the width grows.

Let $E=\{e_1,-e_1,e_2,-e_2\}$. A unit atom $u$ is a neighbor of $e\in E$ if $e\cdot u\ge1-\varepsilon$. Hall's matching condition says that failure of recovery is equivalent to some nonempty $T\subseteq E$ having fewer than $|T|$ neighbors. To see necessity of the condition for a matching, count the distinct atoms matched to sources in $T$. To see sufficiency, start with a maximum matching. If it leaves a source unmatched, follow paths from that source using unmatched edges to atoms and the matched edges back to sources. All reached atoms must be matched, since reaching an unmatched atom permits reversing a path to enlarge the matching. The reached sources include their distinct matched partners and the initial unmatched source. Every neighbor of a reached source is reached, so the reached sources violate the condition.

For each of the fifteen nonempty subsets $T$, define $b_T(u)\in\{0,1\}$ by $b_T(u)=1$ if $e\cdot u\ge1-\varepsilon$ for some $e\in T$ and $0$ otherwise. For $0\le\ell<|T|$, build predicates $C^T_{j,\ell}$ using the same recurrence as $C_j$. In the base case require $b_T(u)=\ell$. In the induction step replace $C_j(u,v,h)$ by

$$
\bigvee_{\substack{r\in\{0,1\}\\r\le\ell}}
\big(C^T_{j,\ell-r}(u,v,h)\land b_T(w)=r\big).
$$

Keep $\varepsilon$ free when eliminating the quantified variables. The index $\ell$ counts distinct neighboring atoms, each once even when it belongs to several caps. Counts at or above $|T|$ can be discarded because appending directions never decreases the count. Close the cycle for each $C^T_{d,\ell}$ by the same formula as for $C_d$, then take the disjunction over the retained counts and all nonempty $T$. This is $B_d(q,\tau,\varepsilon,z)$. Its gain set consists precisely of gains attained by distinct unit dictionaries that fail the matching condition. The threshold equality counts as an eligible edge even when caps overlap.

On $0<\tau<\sqrt2$, the gain set $A_d$ has a largest element, by attainment and the unit-atom result of §1.1. The predicate in Theorem 1 asks whether this element is absent from $B_d$. In particular a nonrecovering dictionary which ties for the largest value causes failure, and a sequence of such dictionaries whose gains approach the largest value only affects the answer if a nonrecovering dictionary attains that value. This proves Theorem 1.

## 2. An overcomplete transfer example

ChengXinbu's MAIS-O47 contribution [3](#references) supplies the variance method behind the strong-penalty comparison and a boundary instance of the projection trial. A general compactification by column deletion appears in the O4 research note [4](#references). Sneiderman and GPT-5.6 Sol [5](#references) give a prior antipodal recovery example based on singleton events.

**Theorem 2 (Transfer).** The parameters

$$
(m,n,S,\lambda)=(2,1,1/100,1),\qquad
(d,\alpha,\varepsilon)=(3,19/10,1/4)
$$

give nonempty training argmins for $L+\lambda R$ and $L$. Every penalized training optimum is recovered by every optimal dictionary. Each unpenalized training optimum admits an optimal dictionary that fails recovery.

Here $W=(w_1,w_2)$, the activation is scalar, and $R=2w_1^2w_2^2$. Write $\mu=q/2=99/200$ and $\sigma^2=q/3-\mu^2=3399/40000$ for the mean and variance of one feature.

### 2.1. The penalized training optima store one column

For row $i$, let $A_i=w_i^2$ and let $F_i(X)$ be its prediction. Conditional on the other input, $F_i$ is $A_i$-Lipschitz in $X_i$. For independent copies $U,U'$ of $X_i$ and a fixed function $f$ with Lipschitz constant $A_i$,

$$
\operatorname{Cov}(U,f(U))
=\tfrac12\mathbb E[(U-U')(f(U)-f(U'))]
\le A_i\sigma^2.
$$

Since the two inputs are independent, averaging over the other input gives $\operatorname{Cov}(X_i,F_i)\le A_i\sigma^2$. Expanding the row error around $\mu$ gives $L_i=\sigma^2+\mathbb E(F_i-\mu)^2-2\operatorname{Cov}(X_i,F_i)\ge\sigma^2-2A_i\sigma^2$.

A pure representation $(w_1,w_2)=(1,0)$ with $b=(0,\mu)$ has objective $\sigma^2$. Any point with objective at most $\sigma^2$ must then satisfy $A_1+A_2\ge1/2$ by the sum of the row bounds. Put $M=\max(A_1,A_2)\ge1/4$ and $\ell=\min(A_1,A_2)$. Keeping the bound on the smaller row and using nonnegativity of the other row gives

$$
L+R\ge \sigma^2-2\ell\sigma^2+2\ell M.
$$

Since $M>\sigma^2$, we must have $\ell=0$. The zero column gives a constant prediction with error at least $\sigma^2$, and its unique optimal constant is $\mu$. The other row must reconstruct exactly. Its uniform component has positive density on $(0,1)$, so by continuity $(A_i t+b_i)_+=t$ on that interval. This forces $A_i=1$ and $b_i=0$. Thus the displayed pure representation attains the penalized minimum and describes every penalized optimum up to permutation and sign.

### 2.2. The unpenalized minimum is attained and uses both columns

Take $w=(3/5,4/5)$, $P=w^\top w$, and $b=(I-P)(\mu,\mu)^\top$. The matrix $P$ is an orthogonal projection of rank one. The affine reconstruction has error

$$
\mathbb E\|(I-P)(X-(\mu,\mu)^\top)\|^2
=\sigma^2\operatorname{tr}(I-P)=\sigma^2.
$$

Rectification can only decrease the squared error against a nonnegative target. On the all-zero event, which has probability $S^2>0$, the second affine prediction is $-3\mu/25$, and rectification strictly decreases its squared error. This candidate therefore has $L<\sigma^2$. Any zero column would impose error at least $\sigma^2$ on its row, so every unpenalized optimum has two nonzero columns once we show attainment.

The strict trial lets us restrict to the sublevel $L<\sigma^2$. To bound its weights, condition on the other input and write $a=w_i^2$ and $z$ for the offset of row $i$. Suppose $a\ge8$. If $13a/20+z\le0$, the row predicts zero on $[0,13/20]$ and its uniform error is at least $(13/20)^3/3$. If $13a/20+z>0$, then for $x\ge9/10$ the prediction is at least $a/4\ge2$. The error against $x\le1$ is at least one on this interval of length $1/10$. In both cases multiplying the lower bound by the uniform probability $q=99/100$ gives more than $\sigma^2$. Thus each squared weight in the sublevel is below eight.

With these weight bounds, each weight belongs to $[-3,3]$, so each preactivation without the bias lies in $[-18,18]$. Raising a bias below $-18$ to $-18$ preserves the zero prediction. Lowering one above $19$ to $19$ leaves the prediction at least one and weakly decreases its squared error. Hence each point of the sublevel can be improved within the compact box $|w_i|\le3$, $-18\le b_i\le19$. The clipped strict trial also lies in that box. By continuity the box minimum is attained and lies below $\sigma^2$, so it is also an unrestricted minimum.

### 2.3. A mixed optimum has a column below the coding threshold

Let $c=|w_1w_2|>0$ for an unpenalized optimum. Conditional on both features being uniform, fix one target at $x\in[0,1]$. The contribution of the other coordinate to the preactivation is uniform on an interval of width $c$. Reversing the nuisance coordinate if necessary and allowing any intercept gives the row error bound

$$
g_c(x)=\inf_{z\in\mathbb R}\int_0^1[x-(cy+z)_+]^2\,dy
=\begin{cases}
c^2/12,&c\le2x,\\
x^2-4x^3/(3c),&c\ge2x .
\end{cases}
$$

For a fully active interval, $z\ge0$, the risk is $(x-z-c/2)^2+c^2/12$. Its best intercept is $z=x-c/2$ when $x\ge c/2$, and $z=0$ otherwise. On a partially active interval with upper endpoint $a=c+z\in[0,c]$, the risk is $x^2+(a^3/3-xa^2)/c$. Its derivative in $a$ is $a(a-2x)/c$, so the minimum occurs at $a=\min(2x,c)$. These two ranges agree at $z=0$, and complete inactivity is included at $a=0$. Comparing their minima gives the formula. The two branches agree at $c=2x$ and each is nondecreasing in $c$. For $0<c\le2$ the integral over $x$ is $c^2/12-c^3/48$.

It follows that if $c\ge9/10$, the uniform–uniform event alone contributes

$$
L\ \ge\ 2q^2\!\int_0^1 g_{9/10}(x)\,dx
=\frac{8203437}{80000000}
>\frac{3399}{40000}=\sigma^2 .
$$

This contradicts the strict upper bound of §2.2. Since $9/10<(19/20)^2$, at least one column has magnitude strictly below $\tau=19/20$.

### 2.4. The optimal scalar dictionaries

For scalar $h$, every code with represented scalar $z=Da$ satisfies $\sum_j a_j\ge |z|$. The unconstrained scalar minimum of $(h-z)^2+2\tau|z|$ equals $h^2-(|h|-\tau)_+^2$, obtained at $z=\operatorname{sign}(h)(|h|-\tau)_+$. An atom of unit magnitude and the sign of $h$ attains this bound, as does the zero code whenever $|h|\le\tau$. For each fixed trained $W$ the dictionary minimum exists by the compactness argument of §1.1.

For a penalized training optimum, $h=sX_i$ with $s\in\{-1,1\}$. A dictionary containing the atom $s$ attains the scalar bound at every input. If $s$ is absent, let $r=\max(0,\max_j sD_j)<1$. For $sz>0$ a code must have $\sum_j a_j\ge sz/r$ when $r>0$, and that sign is infeasible when $r=0$. An output with $sz\le0$ gives cost at least $h^2$. Thus for $r>0$ the gain is at most $(X_i-\tau/r)_+^2$, and for $r=0$ the gain is zero. On the event $X_i>\tau$, which has positive probability, either bound is strictly less than $(X_i-\tau)^2$. Every global optimum must therefore contain $s$. This recovers the sole nonzero trained column.

For an unpenalized training optimum with both columns of the same sign, an atom of that sign attains the scalar bound everywhere. For opposite signs, take a unit atom of the sign of a larger-magnitude column. Whenever $h$ has the other sign, its magnitude is at most the smaller column magnitude since $0\le X_i\le1$. That magnitude is below $\tau$, so the zero code attains the scalar bound on those inputs. In either case the selected atom, padded with two zero columns, is an optimal dictionary. Two nonzero trained columns cannot be injected into its single nonzero atom. This completes the transfer proof at the stated parameters.

## 3. A polynomial elimination procedure

Theorem 1 uses elimination over the reals. The following finite sign procedure gives one implementation and specifies how it treats equality cases. Standard real closed field quantifier elimination also applies to the same input formulas. See Basu, Pollack and Roy [6](#references), Chapter 14.

It suffices to eliminate $\exists t$ from a Boolean formula of polynomial sign tests in $(x,t)$, where $x$ denotes all remaining variables. Process nested quantifiers from the inside out, using $\forall t\,F=\neg\exists t\,\neg F$. Let $p_1,\ldots,p_s$ be the polynomials tested. Branch on the signs of their coefficients in $t$ to fix their degrees and leading signs at $x$, recording any identically zero polynomials. On each branch let $P$ be the product of the nonconstant polynomials. If this list is empty, evaluate the original Boolean formula on the constant signs. Otherwise, the sign vector is constant on each open interval complementary to the real roots of $P$. On the two unbounded ends its signs follow from degree parity and leading signs. Between any consecutive distinct real roots of $P$, Rolle's theorem gives a root of $P'$ in the open interval. Thus all attainable sign vectors occur either in the unbounded end tests or at real roots of $PP'$.

Produce the monic square-free part $Q$ of $PP'$ by dividing out its greatest common divisor with its derivative, then normalizing the leading coefficient. To perform the Euclidean algorithm symbolically, branch on coefficient vanishing when a remainder's degree can drop. Each division is by a leading coefficient which is nonzero on that branch. All degrees are bounded by input degrees and decline in the remainder algorithm. We now count sign vectors at the distinct real roots of $Q$ by rational operations and sign tests.

For $g\in\mathbb R[t]$ use the real algebra $\mathcal A=\mathbb R[t]/(Q)$ and the symmetric bilinear form $H_g(a,b)=\operatorname{Tr}(m_{gab})$, where $m_c$ is multiplication by $c$ on $\mathcal A$. Its matrix in the basis of powers of $t$ is computed by polynomial remainders and traces of multiplication matrices. Its signature, the number of positive entries minus the number of negative entries in a real congruence diagonalization, is

$$
\operatorname{sig}(H_g)=\sum_{Q(r)=0,\ r\in\mathbb R}\operatorname{sign}(g(r)).
$$

Indeed, since $Q$ is square-free, factorization over $\mathbb R$ and the Chinese remainder theorem identify $\mathcal A$ with one $\mathbb R$ per real root and one $\mathbb C$ per conjugate pair. Each real component gives the form with coefficient $g(r)$. Each complex component gives $(a,b)\mapsto 2\operatorname{Re}(g(r)ab)$. For $g(r)=A+iB$, its matrix in the basis $(1,i)$ is $2\begin{pmatrix}A&-B\\-B&-A\end{pmatrix}$. Its signature is zero, whether $g(r)$ vanishes or the two eigenvalues have opposite signs. Signature is additive on this direct sum.

To compute the signature, take a nonzero diagonal pivot and use symmetric elimination. If all diagonals vanish, use the sum of two basis vectors with a nonzero off-diagonal entry to obtain a nonzero pivot in the new basis. Stop when the remaining form is zero.

Compute this signature for $g=\prod_i p_i^{e_i}$ with every $e\in\{0,1,2\}^s$. If $N_\sigma$ counts the real roots of $Q$ with sign vector $\sigma\in\{-1,0,1\}^s$, the signatures give the linear equations

$$
\operatorname{sig}(H_{\prod_i p_i^{e_i}})
=\sum_{\sigma\in\{-1,0,1\}^s}N_\sigma\prod_i\sigma_i^{e_i},
\qquad 0^0=1 .
$$

This system is invertible over the rationals. Its matrix is a tensor product of the evaluation matrix of $1,t,t^2$ on the three distinct points $-1,0,1$. A vector is realized at a root precisely when its count is positive. Keep a branch if either such a vector or one of the two end vectors satisfies the input Boolean formula.

All signature steps can branch by choosing the first available nonzero pivot in basis order and recording its sign. The counts are then fixed on a branch. For any rational test with denominator nonzero on a branch, multiplying numerator and denominator by that denominator yields an equivalent polynomial sign test. The disjunction of the kept branch guards is a quantifier-free formula for $\exists t$. Repeating this prescription at each occurrence of $\operatorname{Elim}$ gives Theorem 1's parameter region, with lower-dimensional equality cases decided by the same tests.

## Reproducibility

[Lean source](../Formal/MAISO45.lean) verifies adjacent-sector coding, Hall's criterion and the large-penalty failure regime. For the subcritical penalty, Lean proves [attainment and distinct unit atoms](../Formal/MAISO45OptimalDictionaries.lean), [the cyclic cover](../Formal/MAISO45CyclicCover.lean), and [the measurable sector sum for every optimum](../Formal/MAISO45Integrals.lean). It evaluates the four half-rays and four quadrants by [finite vertical slicing](../Formal/MAISO45ClippedArea.lean) and [identifies the sum with the population gain of every optimizer](../Formal/MAISO45AreaKernel.lean). The [transfer theorem](../Formal/MAISO45Transfer.lean) verifies Part 2, including attainment and both recovery quantifiers. Lean proves [symbolic real quantifier elimination](../Formal/MAISRealQuantifierElimination.lean) for rational-coefficient polynomial formulas, including nested quantifiers and specializations that lower degrees. The [gain graph and decision module](../Formal/MAISO45GainGraph.lean) connects that compiler to the original objective for every $d\ge4$. Its finite construction uses [symbolic vertical slicing](../Formal/MAISO45ClipBranch.lean), verifies the cyclic cover and the area and ray contributions, and checks recovery at the attained optimum. It also verifies rejection at $\tau\ge\sqrt{2}$. Sections 1.3–1.4 give the triangle-based integration and bounded-state recurrence. The formal test is stated over the reals, with no large-width timing claim. The [reproduction guide](../O45-O51-REPRODUCTION.md) gives the commands and exact declarations.

#### AI assistance

OpenAI Codex assisted with mathematical exploration, drafting, and development of the verification code. The named author is responsible for the manuscript.

## References

1. Math for AI Safety. *MAIS-O45: Does penalizing interference make features recoverable by dictionary learning?* [Problem statement](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O45.md).
2. N. Elhage et al. *Toy Models of Superposition*. Transformer Circuits Thread, 2022. [arXiv:2209.10652](https://arxiv.org/abs/2209.10652).
3. ChengXinbu. *MAIS-O47, part (2): An elementary candidate solution via strong regularization*. MAIS issue 37, 2026. [Discussion and proof](https://github.com/Math-for-AI-Safety/MAIS/issues/37).
4. *Attainment at every coherence cap and three planar discontinuities*. MAIS-O4 research note, 2026. [Compact search domain](https://github.com/nuodeng33/open-math-lean-studies/blob/6d21d7649b243b2c7e7ec5af9966287e373e45fc/NeuralNetworkResearch/MAIS-O4/ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain).
5. R. Sneiderman and GPT-5.6 Sol. *MAIS-O46: Lower coherence, worse recovery*. MAIS issue 20, 2026. [Candidate proof](https://github.com/Math-for-AI-Safety/MAIS/issues/20).
6. S. Basu, R. Pollack, and M.-F. Roy. *Algorithms in Real Algebraic Geometry*, second edition. Springer, 2006. [doi:10.1007/3-540-33099-2](https://doi.org/10.1007/3-540-33099-2).
