# Real images, the monomial test and the cost of lifting weighted rays

This note uses the [MF-25 model](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md). All products are scalar-polynomial products in the variable $X$; a linear combination of available registers is free. Statements about **sizes** of weights use the specific convention in §3. There is no size constraint in the original problem.

## 1. The precise boundaries

Write $P_r=\mathbb R[X]_{\le r}$, $P_r^*=\{p\in P_r:[X^r]p\ne0\}$. Let $E_{m,r}\subseteq P_r^*$ be the outputs of at most $m$ products **of exact output degree** $r$. All higher coefficients of the output must vanish before taking any closure. Put

* $d_{\rm alg}(m)$ equal to the largest $r$ for which no nonzero rational polynomial in the $r+1$ coefficients vanishes throughout $E_{m,r}$.
* $d_{\mathbb R}(m)=d(m)$ equal to the largest $r$ for which $E_{m,r}$ is Euclidean dense in $P_r^*$.
* $d_{\rm ex}(m)$ equal to the largest $r$ for which $E_{m,r}=P_r^*$.

The first test is equivalent to containing a nonempty Euclidean open set. Indeed these sets are semialgebraic over the rationals by [real quantifier elimination](https://arxiv.org/abs/1409.1534), since for fixed $m$ we take coefficients only through $2^m$. In a quantifier-free description discard identically zero tests. If the image has no interior, every point in it must make some test polynomial vanish. Their product gives a relation. Conversely a nonzero polynomial cannot vanish on an open ball. This definition does not replace the real programs by complex programs or project arbitrary higher-degree outputs to $P_r$.

For $p$ of degree $r$ and $s>0$ use the action
$$
        T_s p(X)=s^r p(X/s).
$$
It preserves each attainable set, with inverse $T_{1/s}$. The monic slice is preserved; coordinate $i$ there has weight $r-i$. In that slice, with all interiors and closures relative to the slice,

1. density is equivalent to $X^r$ being an interior point of the closure of the attainable set,
2. exact evaluation of every degree-$r$ polynomial is equivalent to $X^r$ being an interior point of the attainable set itself.

Indeed $T_s p\to X^r$ for every monic $p$ as $s\downarrow0$; invert the action after applying the neighborhood hypothesis. Nonzero leading coefficients are handled by free output scaling, including for the closure, as monic normalization is continuous on $P_r^*$. Equivalently one can work in $P_r^*$ throughout. An ordinary submersion at the monomial in a genuine family of degree at most $r$ gives the stronger conclusion. No surjectivity of a projection that drops higher coefficients suffices.

For $r\ge5$, remove the degree-$(r-1)$ coefficient by translation. The constant, linear and quadratic coefficients are free. Indeed the first nonredundant multiplication supplies $X^2$ modulo the span of $1,X$. Thus test just the coordinates $i=3,\ldots,r-2$. Every nonzero vector of these coordinates has exactly one positive rescaling satisfying
$$
                       \sum_{i=3}^{r-2}s^{2(r-i)}p_i^2=1 .
$$
The weighted orbits of this sphere cover the punctured space, with continuous normalization. For density the closure on the sphere must be the full sphere, including when the sphere is zero-dimensional. The origin follows by rescaling. For exactness one also tests the origin. Ordinary rays do not give this test: the complement of $u>0,\ u^2<v<2u^2$ is closed, invariant under weights $1,2$, and contains a germ of each ordinary ray through zero, but misses an open set arbitrarily close to zero.

## 2. A uniform transfer with a sublinear number of additional products

Let $t=\log_2 m$ and $f(m)=m^2-m^2/(t+\log_2 t)$. The [upper obstruction](SECOND-TERM.md) starts with algebraically independent output coefficients on an exact-degree branch. It therefore bounds $d_{\rm alg}$, as explained in [the field-point reduction](ROBUST-GROWTH.md). The [real construction](GENERAL-TAPERED.md) gives a regular monic chart at a monomial, with an additional computation of the monomial itself within the budget. Hence
$$
 f(m)-O(m^2/t^2)\ \le\ d_{\rm ex}(m)
 \ \le\ d_{\mathbb R}(m)\ \le\ d_{\rm alg}(m)
 \ \le\ f(m)+O(m^2/t^2).
$$
In particular, the entire difference between the algebraic and exact real boundaries is $O(m^2/t^2)$. No equality, bounded absolute difference or monotonicity in the target degree is used.

**Transfer theorem.** There is an absolute constant $C>0$ such that all sufficiently large $m$ admit a single wiring with at most
$$
                  m+\lceil C m/(\log_2 m)^2\rceil
$$
products evaluating **every** $p\in P_{d_{\rm alg}(m)}$. Its real weights can be chosen as global real analytic functions of the coefficients of $p$. This assertion allows changing the program completely; it does not promise to repair any prescribed branch.

Indeed $f'(x)=(2+o(1))x$. For $h=\lceil C m/t^2\rceil$ the gain in $f$ is $(2C+o(1))m^2/t^2$, so a fixed sufficiently large $C$ absorbs both error constants with a strict margin. At budget $m+h$, GENERAL-TAPERED gives an integer $R>d_{\rm alg}(m)$ and a polynomial family with monic output of degree $R$, submersive at $X^R$. It also pays for $X^R$ separately. Freeze the complementary variables in an invertible minor and choose the real analytic inverse near $X^R$. For
$$
              u(p)=A(1+\|p\|_2^2)
$$
with $A$ large enough depending on the wiring, $X^R+p/u(p)$ stays in this neighborhood for every $p$, since $\|p\|_2/u(p)\le1/(2A)$. Subtract $X^R$ and multiply by $u(p)$. This is a single analytic choice even at $p=0$ and across all changes of degree. The argument is existential and gives no uniform bound on numerical conditioning.

The [explicit-constant proof](EXPLICIT-TRANSFER.md) shows that any
$C\ge 3/2$ suffices in this theorem, even with rounding down,
and gives an eventual strict bound of 3 in the degree comparison
in units of $m^2/t^2$.

The same proof works if the algebraic starting threshold uses complex programs with exact-degree output and algebraically independent coefficients, since the obstruction works in characteristic zero. This observation does not assert that complex dominance implies real dominance at each fixed budget.

## 3. A general obstruction to bounded lifting

In §§3–5 take $r\ge1$. For the size convention we allow up to $m$ slots, including idle slots and scalar multiplications. This gives a closed domain on a bounded box. These slots can be substituted away for ordinary reachability, though the bounds on individual weights need not be preserved. Here each input and the final readout are one linear combination of $1,X$ and the preceding **actual product outputs**. Write $M$ for the maximum of 1 and the absolute values of all entries in these flattened lists. Splitting a scalar into arbitrarily many free instructions is not a way to measure $M$. An irredundant program has all the registers linearly independent, including $1,X$. A redundant gate can be omitted by substituting its expression into all later lists. Unused gates can be deleted as well.

Consider a program for $T_s p$ with $0<s\le1$. Pull it back to $p$ by $X\mapsto sX$ and readout scaling by $s^{-r}$. For every product $i$, remove the constant terms of its two pulled-back factors and make each monic to get $f_i,g_i$. Put $B_i=f_i g_i$. This normalization is defined for irredundant programs. It preserves every prefix span: modulo a nonzero scalar the old product changes by a combination of $1,f_i,g_i$. Express every $f_i,g_i$ uniquely in the previously normalized registers $X,B_1,\ldots,B_{i-1}$. Express the nonconstant part of $p$ in the same way using all registers.

Give $X$ formal degree 1. A linear combination with constant term removed gets the **largest formal degree of a register with nonzero coefficient**. A normalized product $B_i$ gets the sum $D_i$ of the two formal degrees of its factors. Write $D$ for the formal degree of the readout, so $D\ge r$. One need not subtract any high terms in this recursion.

Choose a highest formal degree register with nonzero coefficient in the readout. At each occurrence of a product, do the same independently for each factor, until reaching only $X$. Multiply the chosen normalized coefficients, including the readout coefficient and repeating a coefficient at each use. Denote the nonzero product by $w$. There are $D$ leaves and $2D-1$ coefficients.

**Weight inequality and matching rescaling.** For every such choice,
$$
 M\ \ge\ |w|^{1/(2D-1)}\,s^{-(D-r)/(2D-1)} .                    \tag{1}
$$
Conversely, for any fixed normalized representation of $p$ of formal degree $D$, there are programs for $T_s p$ of size
$$
 M\le C_p s^{-(D-r)/(2D-1)} .                                   \tag{2}
$$
Here $C_p$ can be the maximum of 1 and the absolute normalized weights. The estimates are tied to the representation. Taking a minimum over all programs requires control of $w$.

*Proof.* Modulo constants the pulled-back raw register at $i$ equals
$$
       \gamma_i B_i+c_i f_i+c'_i g_i,\qquad
       \gamma_i=\alpha_i\beta_i\ne0,
$$
where $\alpha_i,\beta_i$ are the leading coefficients of the two actual pulled-back factors. Both lower terms have strictly smaller formal degree than $B_i$. The input register $sX$ has diagonal scalar $\gamma_0=s$. The change of registers therefore preserves the filtration by formal degree and is diagonal on each successive quotient, including when degrees tie. In particular, no nonzero raw coefficient of higher formal degree can be hidden.

A chosen normalized coefficient in $f_i$ is its raw weight times the diagonal scalar of the selected register divided by $\alpha_i$, and similarly for $g_i$ with $\beta_i$. In the normalized readout the multiplier is the selected diagonal scalar divided by $s^r$. In their product every internal $\gamma_i$ cancels with $\alpha_i\beta_i$; the leaves give $s^D$. Hence $w=s^{D-r}$ times the product of the $2D-1$ selected raw weights. This proves (1).

For the converse put $L=s^{-(D-r)/(2D-1)}$ and compute $B_i(X/s)$ scaled by $L^{2D_i-2}s^{D_i}$, including the identity $L^0s(X/s)=X$ at the input. Each factor of formal degree $d$ gets scale $L^{2d-1}s^d$. The normalized weight of a register of formal degree $e\le d$ is multiplied by
$$
                        L(s L^2)^{d-e}\le L ,
$$
since $s L^2=s^{(2r-1)/(2D-1)}\le1$. At readout the factor on a register of degree $e\le D$ is $s^{r-e}L^{2-2e}=L(sL^2)^{D-e}$, and on the constant it is $s^r$. This proves (2).

For a fixed $r$, $(D-r)/(2D-1)$ is increasing in $D$. Thus a sufficient obstruction to a bounded lift over a generic neighborhood, provided no target there has a shorter representation than the full budget, is that every irredundant representation there has $D>r$ and some top product $|w|$ uniformly separated from zero. The upper bound $D\le2^m$ makes the list of exponents finite. In particular it suffices for such a nonzero $w$ to be selected from finitely many functions algebraic over the target coefficients. Clear denominators in equations for their reciprocals and avoid the zero sets of the resulting leading coefficients. The ordinary root bound on a compact subneighborhood then gives the required uniform separation for every such branch. A positive-dimensional fiber needs separate treatment if its available products can all become small.

One can also handle infinite fibers by a joint relation. On each of the finitely many possible support patterns write $\mathbf w$ for **all** of the highest tree products. If there is a polynomial $A$ with
$$
                A(p,\mathbf w)=0,\qquad A(y,0)\not\equiv0
$$
on that pattern (the second test is an identity test in the ambient target variable $y$), avoid the latter zero set. Continuity bounds $\max |w|$ away from zero near each remaining $p$. For the upper estimate on such an open set one can either give bounded representatives explicitly, or use semialgebraic choice on each locus where a given formal degree is attainable. A finite cell decomposition makes the choices continuous on the full-dimensional cells, hence locally bounded there. In the latter argument cells of smaller dimension may be discarded only for a generic conclusion.

### A balancing formula with no genericity requirement

There is an exact companion to (1) for arbitrary programs. Take the full expansion of a flattened program $\theta$ for $p$, including constants and without normalizing. Each term $T$ chooses one register at the readout, then one register in each of the two factors at every product occurrence. Write $n_T$ for the number of leaves, $d_T$ for the number labelled $X$, and $w_T$ for the product of the $2n_T-1$ weights, counting occurrences. Let $H_s(p)$ be the infimum of $M$ for programs computing $T_s p$ at the same budget. Then
$$
 H_s(p)=\inf_{\theta\text{ for }p}
       \max\left(1,\ \max_T
          \big(s^{r-d_T}|w_T|\big)^{1/(2n_T-1)}\right).                 \tag{3}
$$
This includes all terms whose sum cancels. An empty feasible set gives infinity. For an attainable target the left infimum is attained by compactness of a finite box of weights. The right one is then attained by pulling back a minimizing program.

For the lower bound pull back as before. A tree with $d_T$ input leaves picks up $s^{d_T-r}$, so its contribution to the maximum in (3) is at most the original cap. Conversely, fix $\theta$ and take $M$ equal to that maximum. Start with $A_X=s^{-1}, A_1=1$. For raw product $Z_i$ with input vectors $a,b$, put
$$
 U_i=M^{-1}\max_j|a_j|A_j,\quad
 V_i=M^{-1}\max_j|b_j|A_j,\qquad A_i=U_iV_i .
$$
Store $Z_i(X/s)/A_i$ by using the weights $a_j A_j/U_i,b_j A_j/V_i$. If $A_i=0$, every term in that product has a zero weight, so store zero and ignore the register. This does not require that all identically zero polynomials have $A_i=0$. By induction $A_i$ is the largest absolute tree contribution inside $Z_i$, with each edge divided by $M$ and each $X$ replaced by $s^{-1}$. The maxima multiply even if the two subtrees use the same register, since choices at distinct occurrences are independent. For readout coordinates $c_j$, precisely the inequalities in (3) give $s^r |c_j| A_j\le M$. This completes the balancing argument.

On programs in which every factor is nonconstant, any tree maximizing the number of input leaves among nonzero terms has no constant leaves. Otherwise one could select a path to $X$ at that occurrence, strictly increasing the input count. Such a tree with $D$ leaves therefore also gives a lower estimate of the form (1) directly, using raw weights for $p$, regardless of linear dependencies among registers.

At a fixed attainable $p$, $H_s(p)$ is semialgebraic in $s>0$, by quantifying over the original finite-dimensional weight box. In particular it is bounded or has a pure rational power leading asymptotic near zero, by the [one-variable semialgebraic growth lemma](https://math.ac.vn/public/uploads/files/IMH20200101.pdf#page=4). For fixed budget and target degree there are only **finitely many possible exponents**, even when the attainable target varies. Indeed take a quantifier-free description of the graph in $(p,s,H)$. On fixing $p$, discard identically zero tests. At least one of the remaining polynomials must vanish at each graph point, since the graph has no interior. By one-dimensional semialgebraicity a single such polynomial vanishes throughout a small interval $0<s<\epsilon_p$. Substituting $H_s(p)\sim c_p s^{-\beta}$, the least value of $i-\beta j$ among its nonzero terms $s^iH^j$ must be shared by two distinct terms. This gives finitely many possible rational slopes from the original finite list. No uniform lower bound for $\epsilon_p$ is asserted.

Formula (3) does not allow one to interchange the infimum over programs and a limit as $s$ tends to zero.

## 4. The seven-product test at 44

The [short sieve and parameterization](SEVEN-FLAG.md) give a nonempty Zariski open subset $\mathcal U\subset P_{44}^*$ on which any seven-product representation is irredundant and has exactly the described history. There are attainable targets in $\mathcal U$ by the [integer rank certificate](KHAN-BORDER.md). The monomial itself is attainable using the addition chain $1,2,4,8,12,24,20,44$, where $20=12+8$. A second, degree-only check in [weighted_tests.py](weighted_tests.py) starts with the positive pivot 1. Whenever an input degree sum is new it is appended; otherwise any missing smaller positive pivot is allowed. None of the 1,192 possible pivot sets after six products, or the earlier sets, contains 44. This latter test is not needed for the size estimate.

Now use $H_s(p)$ from (3) at budget seven. On arbitrarily small relatively compact neighborhoods of each point of $\mathcal U$, after shrinking $\mathcal U$ by a proper algebraic subset if needed, there are constants $c,C>0$ such that
$$
       c\,s^{-4/95}\le H_s(p)\le C\,s^{-4/95},
       \qquad p\in E_{7,44}\ \text{in the neighborhood},\quad 0<s\le1.       \tag{4}
$$
In particular, taking attainable $p_s\to p\in\mathcal U$ cannot prevent divergence. The same assertion holds on a generic monic slice. To see this even if an auxiliary exceptional polynomial vanishes on the slice, choose a fixed nonzero leading coefficient at which its restriction is not identically zero, and rescale the final readout by a fixed scalar.

**Lower bound.** Normalize the pulled-back program as in §3. At the first four gates the unique top degree registers have degrees $2,4,8,12$, which equal their formal degrees. The next two products are both of formal and actual degree 24, with monic degree-twelve inputs. In the notation of [the parameterization](SEVEN-FLAG.md#2-a-finite-collection-of-normalized-choices-at-a-generic-target), their difference modulo $W$ is $D'$, and
$$
                 \lambda=[X^{20}]D'\ne0 .
$$
Removing constants or changing the representative of $H$ by lower terms does not change the monic degree-24 products modulo $W$ when the actual input lines modulo constants are retained. At the final product the monic degree-24 factor has two coefficients on these registers summing to 1, hence at least one has absolute value at least $1/2$. The monic degree-20 factor has coefficients $(-1/\lambda,1/\lambda)$. All earlier top choices along these two paths have weight 1. The final nonconstant product has readout coefficient $p_{44}$. Thus $D=48$ and some $|w|\ge |p_{44}|/(2|\lambda|)$. By the algebraicity proof in SEVEN-FLAG, $|\lambda|$ is locally bounded on **all** the normalized choices. This gives the lower half of (4) by (1).

Equivalently, writing $b_j$ for the raw degree-24 coefficient of gate $j=5,6$, the raw leading coefficients through gate 6 are bounded respectively by
$M^2,M^6,M^{14},M^{22},M^{46},M^{46}$.
The final degree-20 factor has weights satisfying $u_5b_5+u_6b_6=0$, so its leading coefficient is $u_6 b_6 s^4\lambda$. The degree-24 factor has leading coefficient bounded by $2M^{47}$. The readout gives $|p_{44}|\le2M^{95}s^4|\lambda|$.

**Upper bound.** Use the normalized representatives in SEVEN-FLAG, choosing $u-w=1$ for the two scalars used to realize the degree-eight register there. All required raw coefficients in this wiring are locally bounded: equations (2) there give bounded parameters, the early linear system has constant nonzero determinant and the free reductions are by monic polynomials. The formal degrees of the seven products are
$$
                   2,4,8,12,24,24,48 .
$$
The factor of actual degree 20 is assigned formal degree 24. Apply (2) above, or use its rescaling directly on the unreduced wiring. The allowed register scales have exponents $2,6,14,22,46,46,94$ on $L=s^{-4/95}$. For a constant coordinate in a factor of formal degree $d$ the scale is $L^{2d-1}s^d\le L$. The [integer replay](weighted-replay.txt) includes all allowed input and readout edges.

## 5. What this decides

There is no locally bounded section in flattened weights for a full coefficient neighborhood of $X^{44}$ at seven products, even if target-dependent choices are allowed. A smooth real submersion of actual programs there would give such a section, by the inverse function theorem. Even approximation to all targets using **one** common bound on weights on that neighborhood is impossible, since the image of a closed bounded weight box with the high coefficients set to zero is compact.

This obstruction coexists with a regular point elsewhere, an exactly attainable monomial, and the regular monomial certificate at [degree 42](SEVEN-42.md). In particular a nonempty real open image and exact monomial attainment together do not imply the existence of a regular program at the monomial. The unrestricted real density question at 44 is still open here. Estimate (4) neither forces nor excludes an open hole when weights may diverge.
