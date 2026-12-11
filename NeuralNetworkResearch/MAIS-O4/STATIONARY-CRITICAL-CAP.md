# O4(3): exact rank reduction, corank-one stress, and stationary-root selection

Independent AI-assisted candidate proof, 2026-12-11. Additive to the O4 research at base f293a4418b7a89a4f795c9891bc87073169be3c4. The original question is [MAIS-O4, part (3)](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O4.md). This note gives new structural theorems, a uniform small-positive-sparsity comparison in every one-excess dimension, and an exact constructive stationary-root method for the critical cap. It does not claim to have run the full elimination in arbitrary dimensions or produced an expanded phase diagram. The independent run gives classical proofs and exact-arithmetic checks. Its [source commit](https://github.com/nuodeng33/open-math-lean-studies/commit/69f50ac5150c6503413fb9d0e2cf2a582ce1898a) is preserved for attribution.

Use the original tied ReLU model, independent coordinates with law S delta_0 + q Unif[0,1], q=1-S, mean u=q/2 and variance v=q/3-q^2/4. Let G=W^T W, Z=GX+b, Y=Z_+, and L_i=E[(Y_i-X_i)^2], L=sum L_i. We use compact attainment and the characterization of the critical cap as the minimum coherence of an unconstrained optimum from [ATTAINMENT-AND-PLANAR-JUMPS.md](ATTAINMENT-AND-PLANAR-JUMPS.md).

## 1. Rank exhaustion, exact columns, and orthogonal block reduction

**Theorem 1.** Every global minimizer at every coherence cap has rank n. At any such minimizer, a column is outside the span of all the other columns if and only if its feature is reconstructed exactly. In that case its squared length is one, its bias is zero, and it is orthogonal to every other column.

Proof. Deleting a set J of columns and conditioning each retained row on the independent inputs X_J cannot increase its best risk: choose a value t_j in the support cube of X_J minimizing that row's conditional risk, and add the corresponding old cross term to that row's bias. Different rows may choose different t_j. The retained Gram entries are unchanged. If just column i is deleted and replaced with zero, predicting the mean on that row costs v. Consequently every optimal row has L_i<=v. The same argument works at every cap, since deleting columns preserves the cap.

If rank W<n, at least one row has strictly positive risk. Indeed an exactly reconstructed row, by the full-support uniform component and continuity on the input cube, obeys Y_i=X_i everywhere. On the interior, the preactivation must then equal X_i; hence G_ii=1, G_ij=0 for j!=i, b_i=0. If all rows were exact G=I_m would contradict n<m. Choose a positive-risk row, delete its column, condition the retained rows as above, and give the selected row a unit column in a new direction orthogonal to the retained span and bias zero. Its risk becomes zero, all other risks do not increase, and the cap is preserved. This contradicts optimality. The same replacement is feasible if the chosen column is outside the span of the others (the others then span dimension n-1). So every such column must already reconstruct exactly. Conversely an exact row has the unit orthogonality properties just established, hence is outside the span of the others.

In particular the dimension monotonicity is quantitative. For 0<=d<n<=m, start with any d-dimensional fit and choose n-d rows of largest risk. Delete their columns, condition retained rows jointly on the deleted inputs, and restore those rows exactly on n-d new orthogonal axes. The largest n-d risks sum to at least (n-d)L/m. Thus, with the natural definition for the zero-dimensional model,

P_{m,n,S}(c) <= [1-(n-d)/m] P_{m,d,S}(c).

This also proves strict improvement in dimension whenever the smaller-dimensional loss is positive.

More generally, take any partition of the columns into blocks for which the sum of the within-block ranks is at most n. Preserve each within-block Gram and realize different blocks in mutually orthogonal subspaces. Remove the interference from inputs outside each row's block by conditioning, choosing each row's shifted bias to minimize its conditional loss. The new risk and coherence are no larger. In particular the minimum-coherence global optimizer may always be chosen orthogonal across the connected components of its column matroid, whose ranks add. For rank n, each nonsingleton such component consumes at least one unit of nullity; thus at most m-n nonsingleton components are needed (zero columns may be treated separately). This does not assert that every optimizer is orthogonal across arbitrary dependent blocks.

## 2. Exact stress and the one-excess circuit

Define
R_ij = E[(Z_i-X_i) 1_{Z_i>0} X_j],
r_i = E[(Z_i-X_i) 1_{Z_i>0}],
and L_act = sum_i E[(Z_i-X_i)^2 1_{Z_i>0}].

**Theorem 2.** At an unconstrained global optimizer,
r=0, W(R+R^T)=0, tr(R)=-L_act, L_act>0.
Moreover, for i!=j, G_ij=0 implies R_ij=R_ji=0.

Proof. Treat the entries of G as temporarily independent. At every positive squared length G_ii, the term whose own input is continuously sampled has probability zero of a preactivation tie: condition on all other inputs and use G_ii>0. On the own-zero atom the squared positive part is continuously differentiable even at a tie. Dominated convergence for the derivatives on a bounded neighborhood gives C^1 row loss at such a point, with derivatives 2 R_ij and 2 r_i. For a zero column at an optimum, G_i=0 and b_i=u>0, so the entire row is locally strictly active and the same differentiability holds. Vary W,b in the unrestricted parameter space. The derivative with respect to W is 2 W(R+R^T), and the derivative with respect to b is 2r. Both vanish.

Taking the Frobenius product of R+R^T with G and using stationarity gives sum_ij R_ij G_ij=0. Using r_i=0, this is sum_i E[(Z_i-X_i)1_{Z_i>0} Z_i]=0. Subtracting tr(R) gives L_act, proving the trace identity. If L_act=0, every row has zero error wherever it is positive, almost everywhere. No row is identically dead, since its risk would be q/3>v, contradicting the deletion argument. Each row is therefore positive on some open part of the interior cube. On that part the affine preactivation agrees with X_i, by continuity and the positive uniform-component density. The affine coefficients must be those of the exact row. If this held for all rows G=I_m, impossible. Thus L_act>0. Finally if G_ij=0 with i!=j, the integrand defining R_ij except for X_j is independent of X_j. Therefore R_ij=u r_i=0, and likewise R_ji=0.

For m=n+1, let z be a unit vector spanning ker W=ker G. Symmetry, W(R+R^T)=0 and its trace give the exact identity
R+R^T = -2 L_act z z^T.
In particular R_ii=-L_act z_i^2. The [corank-one factorization](../Formal/MAISO4RowEfficiency.lean) is checked in Lean. Combining this with Theorem 1 and the zero-entry identity proves:

**Corollary (one-excess geometry).** At every unconstrained global optimizer for m=n+1, the indices outside supp(z) are exact orthogonal singleton columns. Within supp(z), all distinct columns have nonzero Gram inner product. This block is a single minimal linear dependence of k=|supp(z)| columns in dimension k-1. At interior sparsities every column is nonzero: the earlier [simplex comparison](SIMPLEX-JUMPS.md) strictly beats v for m=n+1, whereas a zero column alone costs v. Thus 2<=k<=n+1. A collinear pair is possible only for k=2. A useful bound, obtained by taking the inner product of Wz=0 with column i, is
mu(W) >= max_{i in supp(z)} |z_i| ||W_i|| / sum_{j!=i} |z_j| ||W_j||.

The decomposition into one dependent block and exact singletons holds even at a constrained optimizer (Theorem 1 and the dimension count), allowing a zero-column loop in the case k=1. The nonzero-entry assertion for the dependent block uses unconstrained stationarity and is not asserted for every constrained optimizer.

For fixed S, write F_k(S)=P_{k,k-1,S}(1) for k>=2. Adding an exact orthogonal singleton shows F_{k+1}<=F_k. The block at a one-excess optimum must itself minimize its k-feature unrestricted loss (else replace it). If F_{n+1}<F_n, every optimizer has full circuit size n+1. If F_{n+1}=F_n, padding a minimum-coherence optimizer for F_n gives c*(n+1,n,S)<=c*(n,n-1,S). More generally one can compute the minimum-coherence unrestricted optimum over the single-circuit problems of sizes 2,...,n+1, ignoring all charts with zero off-diagonal entries inside the circuit.

## 3. General-S quadratic comparison certificate for the remaining one-excess searches

Let e=b+u G 1-u 1 be the centered bias. Before output clipping, the affine risk is v||I-G||_F^2+||e||^2. The exact clipping gain is
C(G,e)=sum_i E[(Z_i)_-^2+2 X_i (Z_i)_-],
which is convex in G,e because X_i>=0. Consequently L is this explicit quadratic minus a convex function. This observation is also used in the earlier dense [stationary comparison](DENSE-OUTSIDE-BALANCED.md); the following form uses the rank-one stress rather than a dense-regime estimate.

At a global optimum e_i=E[Z_i]-u=-E[(Z_i)_-]-E[X_i 1_{Z_i<=0}]<=0 by r_i=0. For a one-excess unrestricted optimizer (G,e) and ANY positive semidefinite test center H with centered bias f, convexity of C and the quadratic identity give
L(G,e) >= L(H,f) + 2 L_act z^T H z - v||H-G||_F^2 - ||f-e||^2.
Here L(H,f) is the loss with raw bias f+u1-uH1. The proof differentiates at the optimizer; the centered-bias derivative is zero and the symmetric Gram derivative is R+R^T because r=0. Since Gz=0, the linear term is exactly -2 L_act z^T H z in the upper bound for L(H,f)-L(G,e).

In particular the positive kernel term may be discarded. This yields a quadratic-deficit lower bound at every sparsity for boxes containing an unrestricted optimizer, not an ordinary bound for every arbitrary parameter point. The center need not have rank <=n. It is suitable for certified global exclusion at the critical cap without first resolving the constrained frontier.

## 4. A new explicit dense-side exclusion: every one-excess circuit needs at least four features

For 0<S<=1/40000 and every n>=3, m=n+1, every unrestricted optimizer has k>=4 in the preceding corollary. In particular at (m,n)=(4,3) it has full circuit support, and every pair of its columns has nonzero inner product. This result uses the earlier dense three-feature global theorem [DENSE-OUTSIDE-BALANCED.md](DENSE-OUTSIDE-BALANCED.md) as a premise; the new strict numerical comparison below is exact and independently replayable.

At S=0 let G_4=I_4-11^T/4 and b_i=1/2. This is the rank-three centered orthogonal projector, with normalized off-diagonal correlation -1/3. The affine loss is 1/12. Conditional on the other three inputs, a=3/4 and intercept Z_0=1/2-(X_j+X_k+X_l)/4 are the own-coordinate slope and intercept. Here Z_0>-a. The integrated clipping gain for a negative intercept is (a+1)(-Z_0)^3/(3a^2) (split the uniform own input at -Z_0/a). Reflect the three other uniforms. The third moment of the negative intercept is
E[(-Z_0)_+^3] = 3!/(6! 4^3)=1/7680.
Summing the four rows yields
L_4(0) = 1/12-7/12960 = 1073/12960.

For the dense symmetric triangle the earlier theorem reduces the unrestricted loss to the optimum of q-3 C(beta)^2/H(beta) at q=1, where H=E[(X-(Y+Z)/2+beta)_+^2] and C=E[X(X-(Y+Z)/2+beta)_+]. The formulas on [0,1/2] and [1/2,1] respectively are
H=-beta^5/15+beta^3/3+beta^2/2+7beta/24+1/16,
C=beta^5/30-beta^3/6+beta^2/4+17beta/48+11/96;
H=beta^5/15-beta^4/3+2beta^3/3+beta^2/3+beta/3+7/120,
C=-beta^5/30+beta^4/6-beta^3/3+beta^2/3+beta/3+7/60.
The [exact verifier](verify_dense_circuit.py) obtains these from cube truncated powers and verifies strict positivity of B H-C^2, with B=(1-311/3750)/3, on three rational Bernstein intervals covering [0,1].

For completeness the outside offsets cannot increase the maximum beyond that interval. For beta<=-1 the score is dead. For -1<beta<=0 the active score d=X-(Y+Z)/2 is positive. Its conditional target mean m(d)=d+E[V|V<=1-d], V=(Y+Z)/2, has m(d)/(d+beta) strictly decreasing in d because the conditional mean term is nonincreasing and positive. With probability proportional to (d+beta) times the active score measure, its covariance with d+beta is strictly negative. Expanding the covariance gives H C'-C H'/2>0, hence the gain increases up to beta=0. For beta>=1 the score is affine throughout the cube, H=(3/2)v+beta^2 and C=v+u beta at S=0. The derivative of C^2/H has the sign of (3/2)u-beta<0. This proves F_3(0)>=311/3750. Sign-equivalent dense triangle orientations have the same value as established in the earlier theorem.

Therefore the four-column trial beats F_3(0) by at least 227/1620000. The positive-S transfer can avoid any continuity estimate. Keep G_4 and b=1/2 fixed. Its pointwise loss on the entire cube is <=1: before clipping every row residual is the common sample mean minus 1/2, and clipping only decreases error. Retaining the all-active support gives F_3(S)>=q^3 F_3(0). The four-column trial satisfies L_4(S)<=L_4(0)+4S by the [Lean-checked all-active transfer bounds](../Formal/MAISSparseUniform.lean). Hence
F_3(S)-L_4(S) >= 227/1620000 - (4+3*(311/3750)) S
>=137309/4050000000 >0
through S=1/40000. Pad the four-column trial with n-3 exact orthogonal singletons. If an unrestricted one-excess optimizer had circuit size k<=3, its block loss would be at least F_3(S) by padding smaller blocks, contradiction. This proves the stated uniform claim, which does not identify the full tetrahedral optimum or claim c*=1/3.

### Larger circuit lower bounds

For \(0\le S\le1/80000\), every unrestricted optimizer with \(m=n+1\), \(n\ge4\), has circuit size at least five. For \(n\ge5\) the size is at least six. In particular the circuit has full support at \((m,n)=(5,4)\) and \((6,5)\).

For \(k=5,6\), compare the optimal \((k-1,k-2)\) block with a regular \(k\)-column trial. Every dense row of the smaller block has at most four nuisance variables. Its gain is at most \(1/4+(1/12+23/100000)p_i\); a zero row has \(p_i=0\) and gain at most \(1/4\). The sum of efficiencies is at most \(k-2\) by the rank inequality. Thus \(F_{k-1}(0)\ge B_k:=1/12-(23/100000)(k-2)\). [Dense row envelope](DENSE-PENTAGON-CAP.md#1-four-nuisance-row-envelopes) · [Lean rank inequality](../Formal/MAISO4RowEfficiency.lean#L272)

Take \(G=\tau(I_k-\mathbf 1\mathbf 1^\top/k)\), \(\tau=127/125\), with raw bias \(1/2+e\) on each row and \(e=-1/500\). Write \(a=\tau(k-1)/k\), \(g=\tau/k\) and \(d=a-1/2-e\). The negative partner offset is distributed as \(d-g\sum_{j=1}^{k-1}U_j\) for independent unit uniforms. Its maximum \(d\) is below \(a\), so the own-coordinate clipping formula applies on the whole cube. With \(J_3\) the cubic moment of its positive part,
\[
L_k(0)=\frac1{12}+\frac{k-1}{12}(\tau-1)^2+ke^2-\frac{k(a+1)}{3a^2}J_3,\qquad
J_3=\frac{6}{(k+2)!\,g^{k-1}}\sum_{j=0}^{k-1}(-1)^j\binom{k-1}{j}(d-jg)_+^{k+2}.
\]
The sum comes from successive uniform integrations. Exact rational evaluation gives \(B_5-L_5(0)>0.0001802\) and \(B_6-L_6(0)>0.0001226\).

The pre-clipping residual in each trial row decreases in each input because \(a<1\) and the off coefficients are negative. Since \(G\mathbf1=0\), its endpoint values are \(1/2+e\) and \(-1/2+e\). Clipping reduces squared error for nonnegative targets, so the trial loss is bounded pointwise by \(M_k=k(1/2-e)^2\). Applying the all-active component and its complement gives
\[
F_{k-1}(S)\ge[1-(k-1)S]B_k,\qquad
L_k(S)\le L_k(0)+kSM_k .
\]
At \(S=1/80000\) the separation margins exceed \(0.0000973\) and \(0.00000413\), respectively. Padding the trial with exact orthogonal singletons beats all circuits with fewer than \(k\) columns. [Exact circuit replay](verify_dense_circuit.py) · [Lean all-active bounds](../Formal/MAISSparseUniform.lean)

For \(k=7\), the smaller block has at most five nuisances per row. The [five-nuisance envelope](DENSE-PENTAGON-CAP.md#a-five-nuisance-envelope-for-one-excess-circuits) bounds the dense gain excess by \(185/10^6\) per row, so \(F_6(0)\ge1/12-6(185/10^6)\). The same trial and all-active transfer give \(F_6(S)-L_7(S)>399/10^8\) for \(0\le S\le1/300000\). Thus every unrestricted one-excess optimizer with \(n\ge6\) has a circuit of at least seven columns in that interval, including full circuit support at \((m,n)=(7,6)\).

## 5. Explicit finite stationary-root method for the general critical cap

This section gives a root-defined answer for arbitrary fixed integers m>n>=2 and algebraic 0<S<1. It is more constructive than simply stating semialgebraicity, although it still uses exact real-algebraic feasibility for the secondary comparison. No arbitrary-dimensional CAD or Gröbner run is claimed.

### 5.1. Remove orthogonal gauge and global scale

By Theorem 1 every unrestricted optimum has rank n. Let r be the number of active columns, n<=r<=m. Relabel the iid features so that active columns come first and the first n are independent. A normalized active Gram is
H=Q^T A Q, Q=[I_n B], A symmetric positive definite, A_11=1,
where B is n by (r-n), with all active diagonals positive. This parametrizes every full-rank active Gram after removing a positive scale sigma=G_11. The lost columns have optimal bias u and contribute (m-r)v. The other biases are sigma beta. There is no orthogonal-gauge redundancy in this chart. For F_i=(H_i X+beta_i)_+, let T=sum_i E[F_i^2] and M=sum_i E[X_i F_i]. Then the full loss is exactly
C_r-2 sigma M+sigma^2 T, C_r=(m-r)v+r q/3.
Every competitive positive-scale optimum has T,M>0. Minimizing the scale yields sigma=M/T and
F=C_r-M^2/T.
Coherence is independent of sigma. This removes an additional variable from the Gram chart.

For one excess it is sufficient to run the single-circuit charts of sizes 2,...,m and pad with exact orthogonal columns. Theorem 2 removes every off-diagonal-zero pattern inside such a chart; all coordinates of the null vector must be nonzero. The reduction is independent of sparsity.

### 5.2. Exact generator of rational pieces

For a row, temporarily let a_j be independent coefficients and b its offset, and let J range over subsets of the nonzero coefficient indices I. Define
T_i(a,b)=sum_{J subset I} S^{|I|-|J|} q^{|J|} *
  2/( (|J|+2)! prod_{j in J} a_j ) *
  sum_{K subset J} (-1)^{|J|-|K|} (b+sum_{j in K}a_j)_+^{|J|+2}.
The empty products and subsets give the all-zero term. This is just repeated integration of the square positive part, valid also for negative coefficients; zero coefficients are omitted since their variables integrate to one. For an active own coefficient a_i>0,
M_i=E[X_i (a dot X+b)_+]=(1/2) partial_{a_i} T_i.
Differentiate before substituting the tied Gram. Every coefficient pattern and all signs of the finitely many vertex levels give a rational chart: replace each positive part by its indicated power or zero and impose the corresponding weak sign guards, equality to zero for each omitted coefficient, and the nonzero-denominator guards. At a tie either sign piece agrees. In the terms contributing to M_i the own variable belongs to J, so the exponent is at least three; hence the first derivatives of M_i agree on these tie levels as well. The square moments are C^1. If a nuisance coefficient is zero its derivatives in the actual row loss equal u times the bias derivative by independence (also follows by conditioning). At a bias-stationary point these omitted derivatives vanish.

Sum the resulting T_i and M_i, substitute the normalized Gram chart and the bias offsets, and form F=C_r-M^2/T=N/D as a rational function of the free real chart variables x (independent entries of A other than A_11, entries of B, and beta). At every actual unrestricted optimum in this chart, its ambient rational derivative vanishes: the scale is minimized, and the envelope derivative equals that of the unprofiled loss at the optimal scale. Omitted zero-coefficient derivatives vanish by bias stationarity, and at any vertex tie the retained derivatives match. Thus even a maximally degenerate feasible zero-pattern or clipping boundary introduces no missing candidate from lack of differentiability. Inactive columns are included by r and do not require differentiating an own moment at zero slope. Require the original exact chart guards, positive definiteness, T,M>0, and active diagonals.

### 5.3. A finite list of loss values, even on positive-dimensional stationary sets

For each specialized chart form the polynomial ideal in (x,z,w)
<N-zD, partial_j N-z partial_j D for all j, wD-1>.
There is always a nonzero univariate elimination polynomial in z (possibly the constant 1 if infeasible). Indeed over an algebraically closed coefficient field of characteristic zero, restrict the equations to the function field of any irreducible component. D is invertible. Differentiating N=zD with respect to field differentials gives D dz=dN-z dD=0 by the derivative equations. Thus z is constant on that component: a transcendental z would be part of a transcendence basis and admit a derivation with derivative one, extended across the separable algebraic extension. Finitely many components imply a nonzero polynomial annihilating all such z values; a power lies in the ideal. The elimination statement descends to the input field by Gröbner basis extension. In particular this does not assume isolated stationary points.

For exact algebraic S specialize first (before eliminating, to handle degree drops), compute a lexicographic Gröbner basis eliminating x,w, and isolate the real roots of the univariate elimination polynomials. Retain only roots admitting a real solution of all equations and original chart guards. Every retained root is a genuine feasible loss, since sigma=M/T is positive. Conversely every unrestricted optimum is represented by some chart and is stationary as proved above. Thus the smallest retained value over the finitely many r and charts is exactly L_*=P(1). This is a finite root rule for the first optimization, with explicit polynomial input and no uncomputed population integral. No generic resultant nonvanishing is assumed.

### 5.4. Exact selection of the critical cap, with zero columns and all ties

Only retain stationary systems at z=L_*. Add 0<=h<=1 and
H_ij^2<=h H_ii H_jj for every distinct active pair.
Project the resulting finite real semialgebraic union onto the h-line using exact real quantifier elimination. Its image is precisely the set of squared caps attaining L_*, since the optimized scale leaves coherence invariant and inactive columns cost v. By compact attainment and closed cap constraints, the image is [h_*,1]. (Individual chart images need not be closed.) From the resulting univariate sign formula, isolate all real roots of its nonzero polynomials in [0,1], include 0 and 1, and test membership in that formula. The smallest feasible candidate is h_*. The answer to O4(3) is c*=sqrt(h_*). This procedure computes the secondary value only on the winning stationary set, without evaluating P(c) for other budgets or guessing the global minimizing geometry. It handles coincident loss values and boundary geometries via exact existential feasibility, not by choosing an arbitrary numerical minimizer. For a uniform answer in \(S\), let \(\mathcal E(S,z,h)\) be feasibility in the union of the guarded stationary charts with loss \(z\) and squared cap \(h\). Require \(0\le h\le1\) and keep the same Gram inequalities even at \(h=1\). The graph of the critical squared cap is exactly the set of \((S,h)\) satisfying
\[
0<S<1,\qquad
\exists z\ \bigl[
\mathcal E(S,z,h)
\ \wedge\ \neg\exists z'<z\ \mathcal E(S,z',1)
\ \wedge\ \neg\exists h'<h\ \mathcal E(S,z,h')
\bigr].
\]
All rational equalities and inequalities here can be cleared with positive squares of the guarded denominators. For fixed \(m,n\), real quantifier elimination over the rationals therefore produces a sign formula in \(S,h\) that is valid at every real \(S\in(0,1)\), including transcendental values. The specialized stationary-root procedure above is an effective alternative for algebraic inputs and avoids constructing the entire uniform graph.

## 6. Replay and scope

Run the two companion Python/SymPy scripts in this directory. verify_stationary_gram.py reconstructs the rational row charts and checks 20 exact cases (loss and four partial derivatives, 100 comparisons) by an independent clipped polygon calculation after analytically integrating the own coordinate. It checks an exact corank-one stress elimination identity and isolates the symmetric equilateral stationary bias root at q=1/4. verify_dense_circuit.py checks the exact tetrahedral witness, triangle gain bound with three rational Bernstein cells, and the explicit S=1/40000 strict margin. The proofs of the structural theorems and the full root-selector correctness are classical, not consequences of finite testing. The earlier dense triangle theorem is used explicitly in the tetrahedral comparison, not independently rerun here.

The root method specifies a full-domain constructive answer to part (3) in the algorithmic sense. It does not yet evaluate the general root lists, provide explicit finite-sparsity formulas in arbitrary dimensions, or complete part (1). Do not treat the new four-feature theorem as proof of global tetrahedral symmetry. No external acceptance or end-to-end Lean verification is claimed. The existing O4, O6 and other research branches are unchanged.
