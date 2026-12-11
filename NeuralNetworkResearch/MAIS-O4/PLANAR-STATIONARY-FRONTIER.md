# A finite stationary-value rule for the planar three- and five-feature frontiers

Fix the planar tied ReLU problem with \(m\in\{3,5\}\), activation \(q=1-S>0\), and coherence cap \(0\le c\le1\). Write \(v=q/3-q^2/4\) for the variance of one input. This note gives a finite stationary-value rule for \(P_{m,2,S}(c)\). For algebraic \(S,c\), its input consists of explicit polynomials over a real algebraic field. It extends the Gram-chart scale profiling, row-moment generator, and stationary-value elimination from the O4(3) branch. [Stationary critical cap](STATIONARY-CRITICAL-CAP.md)

## 1. Ordered gaps give the exact cap constraints

By compact attainment and rank exhaustion, some optimum has rank two. Let \(r\) be its number of nonzero columns. Use permutation symmetry of the inputs and an ambient rotation to put the active projective lines in circular order, with the first at angle zero. Denote their cyclic gaps by \(\delta_1,\ldots,\delta_r\). They are nonnegative and sum to \(\pi\). If \(\alpha=\arccos c\), the coherence cap is equivalent to
\[
\delta_i\ge\alpha\qquad(1\le i\le r).
\]
Indeed, each projective pair distance is the smaller of the two cyclic path sums between its lines. If all gaps are at least \(\alpha\), both paths have length at least \(\alpha\). Conversely, the constraint on each consecutive pair implies that its gap is at least \(\alpha\). At \(c=1\), zero gaps record repeated projective lines. Rank two ensures every gap is strictly less than \(\pi\), including when some lines repeat. [Compact attainment](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain) · [Rank exhaustion](STATIONARY-CRITICAL-CAP.md#1-rank-exhaustion-exact-columns-and-orthogonal-block-reduction)

Set \(a=\sqrt{(1-c)/(1+c)}\) and \(t_i=\tan(\delta_i/2)\). Define real polynomials \(P,Y\) by
\[
P+\mathrm iY=\prod_{i=1}^r(1+\mathrm i t_i).
\]
The exact angular domain is \(t_i\ge a,\ P=0,\ Y>0\). For the converse, the argument of the product before reduction modulo \(2\pi\) is \(\sum_i\arctan t_i\in[0,r\pi/2)\). The conditions on \(P,Y\) make this sum \(\pi/2\) modulo \(2\pi\). Since \(r\le5\), the only possibility is \(\pi/2\), so \(\sum_i\delta_i=\pi\). The resulting lines have rank two. Otherwise all lines would coincide, forcing one gap to be \(\pi\), which requires an infinite \(t_i\).

Partition the angular domain by the **exact** saturated set \(A=\{i:t_i=a\}\), and let \(J\) be its complement. If \(J\ne\varnothing\), choose any \(j\in J\) and put
\[
R+\mathrm iI=\prod_{i\ne j}(1+\mathrm i t_i),\qquad t_j=R/I.
\]
On the guarded angular domain, \(I=Y/(1+t_j^2)>0\), so this elimination has no singular real case. Conversely \(I>0\) and \(t_j=R/I\) give \(P=0\) and \(Y=(1+t_j^2)I>0\). The remaining angular variables range over an open set defined by \(t_i>a\) for \(i\in J\) and \(I>0\), after substituting the fixed gaps. If all gaps are saturated, test \(P(a,\ldots,a)=0\) and \(Y(a,\ldots,a)>0\), then use a chart with no angular variables. This is precisely the packing cap \(c=\cos(\pi/r)\). In particular \(c=0,\ r=2\) is the orthogonal two-line packing, with \(a=1\). At \(c=1\), the same construction handles zero gaps even where derivatives of the squared Gram cap constraints vanish.

For a face with \(r-1\) saturated gaps, there are no remaining angular variables either. Up to a cyclic permutation, the directions have successive angles \(0,\alpha,\ldots,(r-1)\alpha\), and their unsigned-line Gram entries before applying the column signs and length ratios are \(\cos((i-j)\alpha)\). Thus all of these faces can use the Chebyshev recurrence in \(c\).

## 2. Full-rank normalized Gram and rational loss

Let \(\xi_i=\delta_1+\cdots+\delta_{i-1}\). For signs \(\epsilon_i\in\{1,-1\}\), \(\epsilon_1=1\), and positive length ratios \(d_i\), \(d_1=1\), use
\[
H_{ik}=\epsilon_i\epsilon_k d_i d_k\cos(\xi_i-\xi_k).
\]
Compute the cosine and sine of each gap as \((1-t_i^2)/(1+t_i^2)\) and \(2t_i/(1+t_i^2)\), then multiply the corresponding planar rotation matrices. The Gram entries are rational in the chart variables. Every rank-two feasible Gram with \(r\) stored columns is represented, up to relabeling, by \(G=\sigma H\) with \(\sigma>0\). Conversely every guarded choice gives a feasible rank-two Gram. All signs are enumerated, including at dense inputs and at duplicate lines.

Use raw biases \(b_i=\sigma\beta_i\) on the active rows. The dropped features have zero columns and use the constant prediction \(q/2\), contributing \((m-r)v\). For \(Z_i=H_iX+\beta_i\) on the stored inputs, let \(T=\sum_i\mathbb E[(Z_i)_+^2]\) and \(M=\sum_i\mathbb E[X_i(Z_i)_+]\). Then
\[
L=(m-r)v+rq/3-2\sigma M+\sigma^2T,\qquad
F=(m-r)v+rq/3-M^2/T .
\]
At a global optimum with \(q>0\), no active row is identically dead, because its loss would be \(q/3>v\). A nonzero output has a positive set of positive measure for the dense component, on which \(X_i>0\) almost everywhere. Hence \(T,M>0\) at such an optimum. With these guards the optimal scale is \(\sigma=M/T\), and the displayed profile \(F\) is attained for every guarded point.

Use the finite rational row chambers from the critical-cap proof to generate \(T,M\). Their guards fix each zero-coefficient pattern and the signs of all cube vertex levels in the repeated cube integration formula. They allow vertex-level equality in either adjoining sign chamber. For a row with positive own coefficient, the loss is continuously differentiable in the physical coefficients and bias. On the uniform own-input component the preactivation tie has measure zero, and on the own-zero atom the clipped square is continuously differentiable. The rational formulas have matching retained first derivatives at a clipping tie. The square moment uses truncated powers of exponent at least two. For the mixed moment, a contributing subset includes the own uniform variable, so the power remaining after the own-coefficient derivative is also at least two. If a nuisance coefficient is zero, the actual derivative in it is \(q/2\) times the bias derivative by independence. At an optimum the bias derivative vanishes, so omitting that zero coefficient in the rational chamber cannot remove a first-order term. This rowwise argument also applies when the zero Gram entry occurs in two different rows. [Rational row chambers](STATIONARY-CRITICAL-CAP.md#52-exact-generator-of-rational-pieces)

At an optimum the free length ratios, free biases, and free gaps of its own face are interior variables. Holding the minimizing scale fixed gives vanishing derivatives in these variables. The scale derivative is zero as well, so differentiating the branch after substituting the rational scale \(M/T\) gives the same stationarity. By the derivative facts above, any rational chamber valid at the optimum gives an ambient rational derivative equal to that first derivative there. This includes optima on omitted-coefficient loci and on intersections of clipping boundaries. An all-saturated face requires stationarity only in the length ratios and biases. The argument uses tangential stationarity within each face, so it does not require multipliers for the cap inequalities.

The dimension before selecting the row chambers is \(2r+|J|-2\) when \(J\ne\varnothing\), and \(2r-1\) when \(J=\varnothing\). In particular, the largest systems have seven free variables for \(r=3\) and thirteen for \(r=5\), before the scalar loss variable and one denominator-inverse variable.

## 3. Finite stationary-value selection

For fixed algebraic \(S,c\), specialize these parameters before elimination. Enumerate the feasible supports, gap faces, signs, and rational row chambers. In a resulting chart write \(F=N/D\) for its rational profile in its free variables \(x\), with \(D\ne0\) as a guard. The polynomial stationary system is
\[
N-zD=0,\qquad
\partial_{x_i}N-z\partial_{x_i}D=0\quad\text{for all }i,\qquad
wD-1=0.
\]
The eliminated stationary values \(z\) lie in a finite algebraic set even when the stationary tuples are positive-dimensional. Over an algebraic closure, differentiate \(N=zD\) in the function field of any irreducible component of this system. The derivative equations give \(D\,dz=0\), so \(dz=0\). In characteristic zero this implies \(z\) is constant on the component, since a transcendental \(z\) could be included in a separating transcendence basis. There are finitely many components, so their constants are annihilated by a nonzero elimination polynomial. Equivalently, a lexicographic Gröbner basis eliminating \(x,w\) contains a nonzero polynomial in \(z\), with the unit ideal allowed. The argument also proves finiteness over the field generated by arbitrary fixed real parameters, without an algorithmic claim for noncomputable input reals. [Stationary-value elimination](STATIONARY-CRITICAL-CAP.md#53-a-finite-list-of-loss-values-even-on-positive-dimensional-stationary-sets)

Isolate the real roots of those univariate polynomials. For each root, use exact real-algebraic feasibility to check the original equations together with the angular, sign-chamber, denominator, positive-length, and \(T,M>0\) guards. This last step compares a finite list of scalar values, with no objective remaining in the feasibility systems. Every retained root is an attainable capped loss. Every global optimum of rank two with the corresponding support is represented by at least one retained root, including at coincident stationary values. Therefore the least retained loss over the support list is the exact capped value. No generic isolation assumption about the stationary tuples is needed.

The support list can be shortened before elimination. The two-column contribution is always exactly \((m-2)v\) at its best, since the two active rows can be reconstructed exactly by orthogonal unit columns at every cap. For \(c<1/2\), projective packing excludes larger supports, so this is the answer. For \(c\ge1/2\), the clipped triangle trial strictly improves it. Thus in the three-feature problem only \(r=3\) is needed there. In the five-feature problem the supports are \(r=3\) on \([1/2,1/\sqrt2)\), \(r\in\{3,4\}\) on \([1/\sqrt2,\cos(\pi/5))\), and \(r\in\{3,4,5\}\) above and including the third cap. In the first of those intervals \(P_{5,2,S}(c)=P_{3,2,S}(c)+2v\). At \(q=0\) every input is zero, so the value is zero for every cap. [Strict triangle comparison](SIMPLEX-JUMPS.md#the-first-packing-jump-at-every-sparsity)

## 4. Uniform selector for real \(S,c\)

Keep \(S,c\) as free parameters and \(a\) as a parameter constrained by \(a\ge0,\ (1+c)a^2=1-c\). Compute the stationary equations by differentiating in the free chart coordinates with \(a\) held fixed. All guards and equations then use rational polynomials, since rational denominators can be cleared with their positive squares on the nonzero-denominator domain. Let \(\mathcal E_m(S,c,z)\) assert that \(z=(m-2)v\) or that a guarded stationary tuple of a support \(3\le r\le m\) exists. The angular guards themselves exclude supports that cannot fit at the given cap. The graph of the optimal loss on \(0\le S<1,\ 0\le c\le1\) is precisely
\[
\mathcal E_m(S,c,z)\ \wedge\
\neg\exists z'\,\bigl(z'<z\ \wedge\ \mathcal E_m(S,c,z')\bigr).
\]
The existence of \(a\) and all tuple variables is internal to \(\mathcal E_m\). The cap guards determine a unique \(a\) for every allowed \(c\). The graph formula holds at transcendental parameter values as well, and real quantifier elimination over the rationals can turn it into a uniform sign formula, with the terminal case \(S=1,z=0\) appended separately. The specialized algorithm above uses univariate stationary roots followed by feasibility, so it can evaluate algebraic parameter choices without computing this uniform graph.

## 5. Exact replay

~~~text
python NeuralNetworkResearch/MAIS-O4/verify_planar_stationary_frontier.py
~~~

The replay checks rational gap elimination and Gram reconstruction on constrained three- and five-line faces. It checks the algebraic all-saturated pentagon and the orthogonal \(c=0\) case, and exhibits why \(Y>0\) is needed in the five-line equation. At \(c=1,q=1/4\), it checks a duplicate-line stationary point with positive scale and loss \(13/192\) by differentiating the exact row formulas along its angular face. The triangle trial gives a smaller feasible loss than this stationary value. The replay tests the coordinate construction and a concrete stationary candidate. The finite selection theorem above supplies the certification of the rule for all inputs, while evaluating the full stationary root lists remains a separate calculation.
