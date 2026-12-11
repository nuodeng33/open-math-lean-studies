# The three-feature critical cap is below one at low sparsity

For $m=3,n=2$ and every $0<S<1$, all unconstrained optimizers store all three columns, and $c^*(3,2,S)\ge1/2$. The exact constrained minimum over models with coherence equal to one is the tied one-axis two-feature infimum. For $0<S\le1/3000$, the minimum-coherence optimal reconstruction satisfies the sharper inequality
$$
\frac12\le c^*(3,2,S)<1.
$$
In that dense interval every unconstrained optimizer has no collinear pair. The subsequent [dense global comparison](DENSE-OUTSIDE-BALANCED.md#5-the-unconstrained-optimum-at-small-positive-sparsity) gives $c^*(3,2,S)=1/2$ for sufficiently small positive $S$. The [high-sparsity critical-cap theorem](HIGH-SPARSITY-CRITICAL-CAP.md) gives $c^*(3,2,S)=1$ for $S$ sufficiently close to one.

For the three-feature first packing cap itself, the [dense first-cap theorem](DENSE-FIRST-CAP.md) gives the exact global equilateral value on a positive-sparsity rectangle. The collinear exclusion below also extends to every pair $(m,n)=(n+1,n)$ with $n\ge2$.

The [dense tied-profile reduction](DENSE-TIED-PROFILE.md) proves the unique optimal bias at fixed Gram, bounds the clipping depth of every competitive row, and gives the exact equilateral optimum at the fixed symmetric null direction.

## A stronger bound near zero sparsity

For sufficiently small positive $S$, every unconstrained three-feature optimizer has coherence less than $0.771$, so $c^*(3,2,S)<0.771$. At $S=0$ the certificate bounds the coherence of every model with loss at most the dense equilateral loss. The [dense row comparison](DENSE-SECOND-CAP.md) applies with excess gain threshold $3A-11/12>243740/10^9$, where $A>0.305636802386$ is the certified equilateral row gain. It excludes zero columns, whose loss would be at least $1/12$, and bounds the remaining efficiency triples $p_i=g_{ii}^2/(G^2)_{ii}$ in boxes with total deficiency $D=2-\sum_i p_i<0.000407$. Since the sum of efficiencies is at most the rank, each surviving model has rank two.

Normalize $G$ to trace two and write its positive eigenvalues as $1\pm h$ with corresponding unit eigenvectors $v_1,v_2$. For a unit null vector $z$, put $w_i=z_i^2$ and $s_i=1-w_i$. The row deficiency satisfies
$$
s_i-p_i=\frac{4h^2v_{1i}^2v_{2i}^2}{(1+h)^2v_{1i}^2+(1-h)^2v_{2i}^2},
\qquad
D\ge \frac{4h^2}{(1+h)^2}\sum_i v_{1i}^2v_{2i}^2.
$$
In each efficiency box, $p_i\le s_i\le p_i+D$. If $\theta_i$ is the angle of $(v_{1i},v_{2i})$, set $U=\sum_i s_i^2$ and $V=\prod_i w_i$. Orthogonality of the projection gives $\cos^2(\theta_i-\theta_j)=w_iw_j/(s_i s_j)$. It follows that $|\sum_i s_i^2 e^{4\mathrm i\theta_i}|^2=U^2-48V$ and thus
$$
\sum_i v_{1i}^2v_{2i}^2\ge \frac{6V}{U+\sqrt{U^2-48V}}.
$$
The projector $I-zz^\top$ differs from $G$ in operator norm by $h$, with the difference supported on the same plane. Consequently the pairwise coherence is at most $(\sqrt{w_iw_j/(s_i s_j)}+h)/(1-h)$. Run `node NeuralNetworkResearch/MAIS-O4/verify_dense_second_cap.cjs --coherence` to check this bound on the surviving boxes by outward interval arithmetic.

The common compact search domain is uniform for $q$ near one. Along any sequence of positive sparsities tending to zero, a convergent subsequence of optimizer Grams limits to a dense optimizer. Every dense optimizer has nonzero columns, so coherence is continuous there. The strict dense bound therefore also holds for all optimizers at sufficiently small positive sparsity.

The [exact mean-matched projector comparison](DENSE-CENTERED-PROJECTOR.md) excludes every dense rank-two orthogonal projector with mean preactivation $1/2$ by a strict loss gap from the optimized equilateral trial.

## 1. Exact reduction at coherence one, at every sparsity

Let $F_2(S)$ be the unrestricted tied one-axis two-feature infimum from [O49](../MAIS-O49/PROOF.md#3-general-mn-and-a-precise-rank-one-reduction). Consider a three-feature model with a nonzero collinear pair. Conditional on the third input, its two paired rows have the same lengths and mutual Gram entry, and the conditioned input adds a constant shift to each bias. Their conditional sum of row losses is therefore at least $F_2(S)$ by the product input law. The other row's loss is nonnegative. Conversely, the one-axis infimum is attained by [compactness](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain), with two nonzero columns because [the strict one-axis comparison](../MAIS-O49/PROOF.md#2-improve-the-orthogonal-candidate-even-at-arbitrarily-low-positive-sparsity) gives $F_2(S)<v$. Put this optimizer on one hidden axis and a unit singleton with zero bias on the other. Its coherence is one and its loss is exactly $F_2(S)$.

As a consequence $P_{3,2,S}(1)\le F_2(S)<v$ for all interior sparsities. Any fit with at least one zero column costs at least $v$, so every unconstrained optimizer stores all three. The line-packing bound then forces $c^*(3,2,S)\ge1/2$. To prove $c^*<1$ it suffices to beat $F_2(S)$: the exact coherence-one reduction then excludes every collinear pair. The following comparison does so in a dense interval without assuming a particular rank-one optimizer.

## 2. A lower bound for a collinear pair

Write $q=1-S$ and consider any two nonzero columns sharing a line. Condition on the remaining feature and on both features of the pair being active, an event of probability $q^2$. The pair inputs $X,Y$ are independent uniform variables on $[0,1]$. The remaining feature contributes only a constant shift in each row. Exchange the columns if necessary so the ratio of their norms is $r\in(0,1]$. For a negative cross entry, reflect the other uniform input separately in each row and absorb the shift into its bias. This preserves the target variable and its joint law with the reflected partner, and gives a positive cross entry. Consequently the two row losses can be expressed using a common score law $T=X+rY$ and targets $X$ and $Y$, respectively, with predictions of the form $s(T-t)_+$. We relax the tying between the two scales and optimize over each $s\ge0$ and $t\in\mathbb R$ independently.

For each row write $H=\mathbb E(T-t)_+^2$ and $C_U=\mathbb E[U(T-t)_+]$ for target $U=X,Y$. Minimizing over $s$ gives the row loss $1/3-C_U^2/H$ if $H>0$, and $1/3$ otherwise. We show the following upper bounds on the gains, uniform in $r,t$:
$$
\frac{C_X^2}{H}\le\frac14+\frac{1}{12(1+r^2)}+\frac1{10000},
\qquad
\frac{C_Y^2}{H}\le\frac14+\frac{r^2}{12(1+r^2)}.
$$
For $t\le0$ the predictor is affine in $T$ everywhere. Ordinary least squares with independent intercept and slope gives gain at most $\mathbb E[U]^2+\operatorname{Cov}(U,T)^2/\operatorname{Var}(T)$, yielding both bounds. For $t\ge1+r$ the predictor vanishes.

In the remaining range, iterating the uniform integral gives
$$
H=\frac{(1+r-t)_+^4-(1-t)_+^4-(r-t)_+^4+(-t)_+^4}{12r}.
$$
Differentiating the same square moment with respect to the coefficient on the target, then dividing by two, gives
$$
C_X=\frac{(1+r-t)_+^3-(1-t)_+^3}{6r}-\frac H2,\qquad
C_Y=\frac{(1+r-t)_+^3-(r-t)_+^3}{6r}-\frac H{2r}.
$$
For the first formula one differentiates before setting the coefficient on $X$ to one. These derivatives exist because the square of the positive part is continuously differentiable. Let $G_U$ be the stated gain bound. The [exact verifier](verify_dense_critical_cap.py) checks that $144(1+r^2)(G_U H-C_U^2)$ is nonnegative in the three threshold chambers using
$$
t=rw,\qquad t=r+(1-r)w,\qquad t=1+rw,\qquad 0\le w\le1.
$$
In the third chamber it divides out the nonnegative factor $r^3(1-w)^4$. After each substitution the expression is a polynomial in $(r,w)$. Rational Bernstein coefficients are nonnegative on the unit square for five of the six polynomials and on 14 dyadic rectangles covering that square for the remaining polynomial. The comparison remains valid at $r=1$ where the middle chamber collapses. The end with $H=0$ is already handled.

The sum of the two conditional row errors is therefore at least $1/12-1/10000$, without any restriction on the conditional biases or on the singleton's geometry. It follows that the full loss of any three-feature model with a nonzero collinear pair is at least
$$
q^2\left(\frac1{12}-\frac1{10000}\right).
$$

## 3. An explicit equilateral improvement

Take the planar equilateral Gram matrix with diagonal $2/3$ and off-diagonal $-1/3$, and give each row bias $q/2$. Before clipping, the residual on each row is the average of the three centered input coordinates, so the total affine loss is $v=q/3-q^2/4$. For $q\ge2/3$, a row's intercept can only be negative when both other features are active. Conditional on that support, reflecting the two uniform coordinates gives intercept $(u+w-d_0)/3$, where $d_0=2-3q/2\in[1/2,1]$. When the own input is inactive, clipping saves the squared negative intercept. When it is active, the integrated correction to the affine risk is $(a+1)\min(z,0)^3/(3a^2)$ with $a=2/3$ and intercept $z$. There is no correction from the lower-end chamber because $z>-a$.

Integrating $(d_0-u-w)_+^j$ over the unit square gives $d_0^{j+2}/[(j+1)(j+2)]$ for $j=2,3$. Thus the equilateral witness has exact loss
$$
L_\triangle(q)=v-Sq^2\frac{d_0^4}{36}-q^3\frac{d_0^5}{144}.
$$
Since $v=q^2/12+qS/3$, the gap to the collinear lower bound divided by $q^2$ is at least
$$
\frac{q}{4608}-\frac1{10000}-\frac{S}{3q}.
$$
The last quantity is positive for $q\ge2999/3000$ by the rational check in the verifier. The same witness has loss below $v$, so it also beats any configuration with a zero column.

By [attainment](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain), an unconstrained optimum exists. All such optima therefore have three positive lengths and coherence strictly less than one. This proves the claimed strict dense-regime separation in O4(3).

## 4. Extension to every width with one excess feature

Fix $n\ge2$ and $m=n+1$. For every $0<S<1$, the minimum restricted to models of coherence one is $F_2(S)$. The same conditioning argument as in §1 lower-bounds the two paired rows by $F_2(S)$, since the $m-2$ other features only shift their biases. Embedding a one-axis minimizer with $n-1$ orthogonal singleton columns attains the bound.

Moreover, every equality case in this restricted minimum has exactly that orthogonal decomposition. Each row outside the pair must have zero risk, since the two paired rows already cost at least $F_2(S)$. Its own singleton support, which has positive probability, forces squared length one and zero bias. On a support with that row and any one other feature active, exact reconstruction then forces the corresponding Gram entry to vanish. All $n-1$ other columns are consequently unit and mutually orthogonal, and the two paired columns lie in their one-dimensional orthogonal complement and attain $F_2(S)$ there.

In a model with a nonzero collinear pair, condition on all other inputs and on both pair inputs being sampled continuously. The other inputs change only the two bias offsets for the pair. Thus the two-input lower bound in §2 applies without change, and the total loss is at least $q^2(1/12-1/10000)$.

Conversely put the three-feature affine equilateral witness from §3 on two hidden axes and place each of the other $n-2$ features on a separate orthogonal axis with unit slope and zero bias. Those singleton rows reconstruct exactly. The total witness risk is precisely $L_\triangle(q)$, which is below both the collinear bound and $v$ for $0<S\le1/3000$. Every optimizer therefore has all $n+1$ columns nonzero and no pair collinear. Attainment and Welch give
$$
\frac1n\le c^*(n+1,n,S)<1\qquad (0<S\le1/3000).
$$
Together with the [high-sparsity critical-cap theorem](HIGH-SPARSITY-CRITICAL-CAP.md), this proves sparsity dependence for every $m=n+1$.

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_dense_critical_cap.py` from the repository root. It checks the two gain bounds and the rational comparison. A separate Sol review checked the conditioning, gain moments and equilateral comparison, and reran the certificate. The conditional reduction and its consequences use the classical proof above.

## Subunit caps at intermediate sparsity

At \(q=14/25\), the [exact collinear minimum and angular perturbation](ONE-EXCESS-ANGULAR-INSTABILITY.md) give \(c^*(n+1,n,11/25)<1\) for every \(n\ge2\). The strict inequality persists for \(q\) in an open neighborhood of \(14/25\), since the unrestricted value and the collinear value \(F_2(1-q)\) are continuous by the common compact parameter domain.

The [tied-amplitude exclusion](ONE-EXCESS-ANGULAR-INSTABILITY.md#quantitative-exclusion-from-activation-052495-through-0615) gives \(c^*(n+1,n,1-q)<1-1/100000\) for \(q\in[0.52495,0.615]\) and every \(n\ge2\). It overlaps the stronger \(q\in[0.605,0.69999]\) bound below.

The three-feature comparison gives a further transfer to arbitrary \(n\). In every regime where all three-feature unrestricted optima are equilateral, their loss is strictly below \(F_2\), since the collinear pair and singleton attain \(F_2\) in two dimensions. Embedding the equilateral model with \(n-2\) additional orthogonal singletons retains this strict bound in width \(n\). Consequently \(c^*(n+1,n,S)<1\) on all of those activation intervals, including the [certified continuous interval](ROW-EFFICIENCY-FRONTIER.md) and the [weighted-anisotropy intervals](THREE-FEATURE-ANISOTROPY-COMPENSATION.md). This comparison excludes collinearity without identifying the optimal cap in higher dimensions.

### Uniform explicit subunit cap on the middle plateau

For every \(n\ge2\) and \(0.605\le q\le0.69999\),
\[
c^*(n+1,n,1-q)<1-\frac1{25000}.
\]
In fact every unrestricted optimizer in these dimensions obeys this strict upper bound on its coherence. The proof quantifies the collinear-sector separation using the already certified row comparisons on the [middle three-feature plateau](THREE-FEATURE-ANISOTROPY-COMPENSATION.md).

Write \(P_\triangle=q-3A(q)\) for the equilateral loss, \(F_2\) for the optimal isolated one-axis pair loss, and \(\delta=3/10000\). We first prove \(F_2>P_\triangle+\delta\). An optimal one-axis pair stores both features, since its loss is strictly below the dropped-coordinate variance at these positive sparsities. Add an exact orthogonal singleton. Suppose its loss is at most \(P_\triangle+\delta\). The [ratio certificate](verify_one_excess_subunit_cap.py) evaluates the feasible equilateral bias \(5q/4-11/24\) with profiled common amplitude. It uses the resulting trial upper bound plus \(\delta\) in the [tied two-row own-loss test](ROW-EFFICIENCY-FRONTIER.md), proving that the absolute normalized off ratios in the padded pair are at most \(7\) throughout this activation interval.

The middle [row certificates](THREE-FEATURE-ANISOTROPY-COMPENSATION.md#continuous-extension-through-activation-067624) cover these ratios. A replay with a fixed tied ratio uses \(7\). The others use their default bound, which is at least \(7\) here. Indeed an exact Bernstein check gives \(P_\triangle>(17/20)v\) on the relevant lower bias chamber. In the default length tests the lower squared-length bound must then be below \(.079\), and the upper bound above \((1+.635)/(1-.635)\). The quotient exceeds \(49\), giving the required ratio bound.

Let \(t>0\) be the squared ratio of the two pair column norms. The two pair efficiencies sum to one and the singleton efficiency is one, so the three efficiency tangent terms sum to zero. In the ordinary anisotropy correction the pair's total squared imbalance is \(2t/(1+t)^2\le1/2\). In the weighted correction it is \((9/4)t(1+t^2)/(1+t)^4\le9/32\). These follow from \((1-t)^2\ge0\) and \((1-t)^4\ge0\). The singleton mean penalty contributes \(-B\kappa\). The positive corrections contribute at most \(6B/81\) across the three rows, since each contributes at most \(3B/81\) and the singleton and at most one pair row have efficiency above \(2/3\). The balanced corrections sum to a nonpositive quantity, including when used with the positive bonus on the lowest activation band. The weighted bands have \(B\ge11/2000\) and \(\kappa\ge57/100\). The ordinary bands have \(B\ge1/400\), \(\kappa\ge5/8\) and zero bonus. In either case the sum of the three row gain upper bounds is strictly below \(3A(q)-\delta\), contradicting the assumed loss of the pair-plus-singleton model. [Lean imbalance bounds](../Formal/MAISO4RowEfficiency.lean)

For general \(n\), pad the equilateral fit with \(n-2\) exact singleton rows to get an unrestricted \((n+1,n)\) trial of loss \(P_\triangle\). Let \(L\) be the loss of any unrestricted optimizer. Then \(L\le P_\triangle<F_2<v\), and every squared column length is below \(7\), since the exact conditional own-input penalty at slope \(7\) exceeds \(v/q\). For any two nonzero columns \(i,j\), put \(\rho=|G_{ij}|/\sqrt{a_i a_j}\). Condition their output rows on the other inputs and replace the common pair entry by the signed collinear value \(\pm\sqrt{a_i a_j}\), keeping their squared lengths and shifted biases. At every fixed conditioning input this is a feasible one-axis two-feature model. Each of its predictions differs from the former prediction by at most \(7(1-\rho)\). Integrating over all inputs and using the triangle inequality yields
\[
\sqrt{F_2}\le\sqrt L+10(1-\rho),\qquad
F_2\le L+(20/3)(1-\rho)+100(1-\rho)^2 ,
\]
where \(\sqrt L\le1/3\) follows from \(v\le1/9\). If \(1-\rho\le1/25000\), the two error terms sum to less than \(\delta\), contradicting \(F_2>P_\triangle+\delta\).

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_one_excess_subunit_cap.py
~~~

## Dense continuation of the subunit bound

For every \(n\ge2\) and \(q\in[0.6999,1]\), every unrestricted \((n+1,n)\) optimum has coherence below \(1-1/125000\). Combining the three overlapping activation bands gives this bound throughout \(q\in[0.52495,1]\).

The replay verifies lower bounds \(F_j\) for the optimized one-axis pair loss \(F_2(1-q_j)\) at the following rational activations. For each interior anchor, the conditional own-risk tests first bound the common scale and exclude a neighborhood of zero length ratio. On the remaining length ratios, relax the two output amplitudes independently. The [nonnegative offset comparison](SIGN-COMPARISON.md#a-nonnegative-offset-for-the-profiled-row) restricts each reflected row's normalized offset to be nonnegative. The affine branch is bounded by the usual affine regression gain. On the finitely many nonaffine chambers, the replay verifies \(C^2-T H<0\) for each proposed row-gain cap \(T\) using outward Bernstein bounds. It accepts a ratio interval only if both checks pass with caps summing below \(2q_j/3-F_j\). At \(q_j=1\) use the earlier dense two-row gain bound.

| \(q_j\) | \(F_j\) | Equilateral normalized bias |
| --- | --- | --- |
| \(0.6999\) | \(0.1042\) | \(0.41654\) |
| \(0.740\) | \(0.1053\) | \(0.465\) |
| \(0.770\) | \(0.1046\) | \(0.500\) |
| \(0.800\) | \(0.1042\) | \(0.532\) |
| \(0.840\) | \(0.1024\) | \(0.577\) |
| \(0.870\) | \(0.09995\) | \(0.609\) |
| \(0.900\) | \(0.09703\) | \(0.641\) |
| \(0.925\) | \(0.09407\) | \(0.667\) |
| \(0.945\) | \(0.09149\) | \(0.687\) |
| \(0.961\) | \(0.08925\) | \(0.703\) |
| \(0.976\) | \(0.08702\) | \(0.717\) |
| \(0.990\) | \(0.084865\) | \(0.729\) |
| \(1\) | \(1/12-1/10000\) | \(0.7387\) |

For interpolation, write the loss of a fixed pair as \(S^2 L_{00}+qS(L_{01}+L_{10})+q^2 L_{11}\) in conditional support losses. An optimal pair at any \(q\ge0.6999\) has squared lengths at most six by the conditional own-input bound and \(F_2(1-q)\le v\le1/9\). Bias stationarity gives \(\mathbb E Z_+\le q/2\) on each row, hence \(b\le(q/2)(1-a-g)\) for own slope \(a\) and signed cross entry \(g\). For the larger row this bounds the positive bias by \(1/2\), since its slope exceeds the absolute cross entry. For the smaller row, \(|g|-a\le6r(1-r)\le3/2\), so its positive bias is at most \(5/4\). These bounds also hold for zero rows at the optimizing mean bias. Thus \(L_{00}\le29/16\) and \(L_{11}\le v/q^2\), giving \(L_{00}+L_{11}\le41/20\).

For adjacent anchors \(l,r\), let \(B(q)\) interpolate their lower bounds. Applying the quadratic chord identity to a pair optimal at \(q\) gives
\[
F_2(1-q)\ge B(q)-\frac{41}{20}(q-l)(r-q) .
\]
Interpolate the listed normalized biases linearly on each interval and optimize the common equilateral amplitude there. The exact row formulas in each chamber give \(|E''|\le3/2\) for the trial loss by Bernstein positivity. Subtracting the two chord errors from the node gaps gives \(F_2(1-q)-E(q)>5.18\cdot10^{-5}\) throughout the dense continuation. The [coherence replacement bound](ONE-EXCESS-ANGULAR-INSTABILITY.md#quantitative-exclusion-from-activation-052495-through-0615) converts this into the stated strict cap bound. [Lean chord inequality](../Formal/MAISSparseUniform.lean)

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_dense_collinear_bridge.py
python -B NeuralNetworkResearch/MAIS-O4/verify_dense_critical_cap.py
~~~
