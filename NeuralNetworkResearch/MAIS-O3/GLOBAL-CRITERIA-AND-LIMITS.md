# O3: global activity dichotomy, exact full-law criteria, and sharp limitations

Independent AI-assisted continuation, 2026-12-11. Parent 113ea5c0b3e53816bc5e3a43042f1d52fd45b308. Original [MAIS-O3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O3.md) and [A3, Problem 4.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A3/MAIS-A3.tex#L227). This note adds an activity theorem eliminating the liveness issue at population optima, explicit necessary-and-sufficient full-law tests, finite algebraic decision rules, and stronger impossibility results for the noise limit and sample complexity. The earlier [summary-indistinguishable counterexamples and quantitative recovery theorem](IDENTIFIABILITY-OBSTRUCTIONS.md) remain in force.

We use the actual A3 model: unit true columns Phi=(v_i)_{i=1}^m, independent positive amplitudes conditional on the support S~pi with common law nu of finite second moment, and independent Gaussian noise of variance sigma^2 per coordinate. Dictionary size M=m; lambda>0. Write Y for the observed vector and Y0=Phi X for the noiseless vector. All statements about full-law criteria use the complete signed geometry and support law, not just the summaries. No external acceptance or Lean verification is claimed.

## 1. The activity dichotomy

For a unit-column dictionary U, let

ell(y,U)=min_{z>=0} [||y-Uz||^2/2+lambda 1^T z],
g(r)=r^2/2-(r-lambda)_+^2/2,
B=E g(||Y||).

Existence and continuity of F(U)=E ell(Y,U) follow from compactness of the dictionary domain, the pointwise bound ||z||_1<=||y||^2/(2lambda) on optimal codes, and dominated convergence. Section 1 of the earlier note proves ell(y,U)>=g(||y||), with equality at ||y||>lambda iff U contains the unit direction y/||y||. At ||y||<=lambda the unique optimal code is zero (if y has norm exactly lambda, the positive quadratic term excludes any positive code mass). We use the following stronger form of the equality test.

The residual r_U(y)=y-Uz is the same for all minimizing codes: strict convexity in the fitted vector forces a common fitted vector, and equality of the objective forces a common coefficient mass. KKT gives

u_j^T r_U<=lambda, and z_j>0 implies u_j^T r_U=lambda.

Therefore ||r_U(y)||<=lambda iff ell(y,U)=g(||y||). Indeed, if z=0 and ||r_U||<=lambda then ||y||<=lambda. Otherwise any used unit column must be exactly r_U/lambda by equality in Cauchy--Schwarz, and y is a positive multiple of that column. The converse follows by using the radial optimal code, with residual of norm min(||y||,lambda).

Call an atom removable if deleting it preserves F. This is stronger than merely allowing deletion of an atom dead under A3's definition: a removable atom may be live in some optimal codes but avoided in others.

**Theorem 1 (activity dichotomy).** Define A as the essential collection of unit directions of Y on the event ||Y||>lambda: precisely, A is finite when this subprobability distribution on the sphere is concentrated on finitely many points, and in that case take all its positive-mass points. Otherwise say A has infinite cardinality.

(a) min F=B iff |A|<=m. In that case every minimizing dictionary contains all rays in A and its other columns are arbitrary; its live atoms are exactly the columns belonging to A (including duplicates of such rays).

(b) If min F>B, then every minimizing dictionary has distinct columns and no removable atom. In particular all m atoms are live. More strongly, for each atom j there is positive probability that every minimizing code uses j.

Proof. Part (a) follows by the pointwise radial equality test and attainment. A finite dictionary containing all high-amplitude rays makes the bound an equality. Conversely equality in the expectation of a nonnegative difference implies equality almost everywhere. In the radial case, on a positive high-amplitude ray every optimal code consists solely of atoms equal to that ray, and some such code uses each of its duplicates. On the other data there is no positive code mass.

For (b), suppose U is global optimal and j removable, and let U_-j denote the reduced dictionary. Its pointwise cost is >=ell(y,U), so equality of the expectations implies equality almost everywhere. The optimal fitted vectors and residuals coincide almost everywhere. Since F(U)>B, the set of y for which ||r_U(y)||>lambda has positive probability. A countable dense set of unit directions covers this set by the open inequalities <w,r_U(y)>>lambda. Some fixed w has this inequality on a positive-probability event. Replace j by w. At every y the new dictionary can realize the reduced optimum, so the cost does not increase relative to U almost everywhere. On the positive-probability event, starting at a minimizing reduced code, adding a small coefficient t>0 of w changes the objective by

t(lambda-<w,r_U(y)>)+t^2/2<0

for sufficiently small t. This strictly decreases F, contradiction. Duplicate columns are removable by transferring all coefficient mass to the duplicate. Finally, failure of equality of the two pointwise costs is equivalent to the absence of a minimizing code omitting j, by existence of a minimum in the reduced problem. Nonremovability therefore proves the last assertion. Measurability of this event follows directly from the continuous pointwise costs. This proof also covers n=1 and a reduced empty dictionary.

In particular for sigma>0 and n>=2 the law of Y has positive density everywhere, so A is infinite and all population minimizers are fully active. No such assertion is needed for n=1, where the two sphere directions can be treated by (a).

Theorem 1 avoids the nonclosedness of liveness as a function of the dictionary. A global merging criterion can now use continuous geometry alone in the nonradial case.

## 2. Exact classification in the radial regime

Fix a tolerance 0<=epsilon<1 and let beta=1-epsilon. For each subset I of the m true features define

C_I={u on the unit sphere: <u,v_i>>=beta for at least one i in I}.

For a finite high-amplitude ray set A, let a_I=|A intersect C_I|, counting each distinct ray once. Let h=m-|A|. Then every global minimizer epsilon-recovers iff for every I subset [m],

a_I + h * 1_{C_I equals the sphere} >= |I|.             (2.1)

Indeed Hall's marriage theorem applies to the bipartite graph between the true features and the m columns, with edges at inner product >=beta. Every radial minimizing dictionary contains one copy of each ray in A. If C_I is the whole sphere, all h other columns are neighbors of I. Otherwise those h columns can be placed at a common point outside C_I, simultaneously attaining the minimum possible neighbor count for that I. Thus (2.1) is necessary and sufficient for Hall's inequalities in every padding. This includes arbitrary duplicate true atoms and n=1. When n>=2 and epsilon<(1-mu)/4 with mu<1, the feature caps are pairwise disjoint: any common point would give <v_i,v_j>>=1-4epsilon>mu. A finite union of these disjoint proper closed caps cannot cover the connected sphere. In that regime (2.1) simply requires one ray from A for each feature, with the injection automatic.

For a pair i<i' and a prescribed delta>0 define the closed set

C_{ii'}(delta)=delta(v_i+v_{i'})+cone(v_i,v_{i'}).

It is closed: for independent vectors the linear map on their span has bounded inverse, and for dependent unit vectors the cone is a ray or a line. Define the continuous geometric violation
q_{ii'}(u)=max{dist(u,C_{ii'}(delta))-epsilon, <u,v_i>-(1-delta), <u,v_{i'}>-(1-delta)}.
An atom satisfies the geometric merge definition exactly when q_{ii'}<=0. All positive coefficients at least delta are represented by the translated cone; in particular this handles antipodal pairs without a coefficient truncation. One may use pair-specific positive delta values instead. The distance is computed by projecting onto the translated cone (two rays in the independent case; enumerate the vertex, boundary rays and interior of their planar sector). Each q is 1-Lipschitz in u.

In the radial regime, every global minimizer contains a live (epsilon,delta)-merge iff some w in A satisfies q_{ii'}(w)<=0 for a pair. This is both necessary and sufficient, because every dictionary contains A and its live atoms are exactly columns in A. In particular arbitrary dead padding cannot create a live merge.

## 3. Explicit pointwise coding formula in all dimensions

For any unit dictionary U and any datum y, some optimal code has linearly independent positive support J, of size <=n. To prove this, choose a minimizing code of least support size. If its positive columns are dependent, there is a nonzero d supported there with U d=0. Small steps in either sign are feasible. If 1^T d is nonzero, one sign strictly lowers the coefficient penalty while preserving the fit, impossible. Otherwise extend one of the directions to a first zero coefficient, preserving the optimum and decreasing support, again impossible.

For each J with independent columns put G_J=U_J^T U_J, b_J=U_J^T y-lambda 1. The following finite formula is exact:
- enumerate J of size <=min(m,n), including empty;
- keep an independent J with z_J=G_J^{-1} b_J >=0 and U^T(y-U_J z_J)<=lambda 1;
- return ell(y,U)=(||y||^2-b_J^T G_J^{-1}b_J)/2.

For empty J the subtracted term is zero. At least one J passes by the independent support argument and KKT. Every passing J has the same cost. With a fixed priority order, their feasibility chambers form a disjoint polyhedral partition in y (for fixed U); the cost is quadratic in y on each piece. This is an explicit moment formula for F: integrate the quadratic polynomials over those finitely many polyhedral cells under the full law. It eliminates the infinite family of inner optimization problems.

The loss has the equivalent dual expression

ell(y,U)=max_{r: U^T r<=lambda 1} [<y,r>-||r||^2/2].

For each feasible r, the nonnegative code objective is at least this expression by completing the square and the linear inequalities. The residual of any optimal code attains equality by KKT. The dual maximizer is the Euclidean projection of y onto this closed convex set containing zero, so its norm is <=||y||. It follows immediately that
|ell(y,U)-ell(y',U)|<=max(||y||,||y'||) ||y-y'||.
Both formulas include dependent dictionaries, repeated columns, and all ties.

## 4. Necessary and sufficient full-law bounds for O3(1) and O3(2)

For each dictionary define its recovery alignment score
R(U)=max over permutations tau of min_i <u_{tau(i)},v_i>.
Equivalently it is the largest threshold for which the corresponding bipartite graph has a perfect matching. Hence it is computable by sorting the finitely many inner products and applying bipartite matching; no factorial enumeration is required. Put
s_rec(U)=1-epsilon-R(U).
Recovery is equivalent to s_rec<=0.

For m>=2 define the geometric merge violation
s_merge(U)=min_{j,i<i'} q_{ii'}(u_j)
with q from Section 2. If m<2 no merge is possible. In the nonradial regime Theorem 1 makes the live-merge condition exactly s_merge<=0 at every population optimum. Both real-valued scores are 1-Lipschitz in the dictionary metric max_j ||u_j-u'_j||. This follows from the 1-Lipschitz property of the inner products and distances and preservation of a common Lipschitz bound by finite min/max.

The following explicit sequence of finite computations gives necessary AND sufficient bounds for either score. It works for any fixed full law with finite second moment. The equality cases are included, not just strict recovery margins.

For l=1,2,... put tau_l=2^(-l). Select B_l>=1 with
E[(||Y||^2/2) 1_{||Y||>B_l}]<=tau_l/2.
A bound depending on n,k,nu,sigma is obtained by replacing ||Y|| with Z=sum_{i=1}^k A_i+sigma||G|| for iid A_i~nu and an independent standard Gaussian G in R^n. Conditional on the support size one can couple the active amplitudes to the first |S| of these k variables; hence ||Y||<=Z, whose second moment is finite. This yields a permissible B_l from the tail moment of Z.

Replace data beyond B_l by zero, and round every retained data point to a finite rectangular lattice with Euclidean rounding error <=h_l, where h_l<=min(1,tau_l/[2(B_l+1)]). The lattice mesh can be 2h_l/sqrt(n). Denote the resulting finitely supported law by P_l and its coding expectation by F_l. Its weights are the probabilities of explicit cells under the original model, computed from pi,nu,sigma,Phi; ties in rounding can be assigned by a deterministic ordering. The dual Lipschitz estimate and the tail bound give

sup_U |F(U)-F_l(U)|<=tau_l.                             (4.1)

This statement allows arbitrary real cell probabilities; for computation one may use certified approximations with additional error budget. No computability or algebraicity of an arbitrary coefficient law is presumed.

Let T_l=B_l+1 and choose
rho_l=min{2^(-l), lambda tau_l/T_l^3, 2lambda sqrt(tau_l)/T_l^2}.
Use an explicit rho_l-net of the unit sphere: take every nonzero integer vector in [-K_l,K_l]^n with K_l=ceil(sqrt(n)/rho_l), normalize it, and remove duplicates if desired. Rounding K_l u to integers changes u by at most rho_l/2 before normalization; normalization costs at most another rho_l/2. The product grid D_l is finite.

For any two dictionaries within rho_l and any data point of norm <=T_l, a minimizing code of either dictionary has mass <=T_l^2/(2lambda) and residual norm <=T_l. Evaluating that code in the other dictionary bounds the absolute cost difference by
T_l^3 rho_l/(2lambda)+T_l^4 rho_l^2/(8lambda^2)<=tau_l.
Thus, for every U, some V in D_l within rho_l satisfies |F(U)-F_l(V)|<=2tau_l.

Compute L_l=min_{V in D_l} F_l(V), using the explicit pointwise formula of Section 3 on the finite support of P_l. Then
L_l-2tau_l <= F_* <= L_l+tau_l,                         (4.2)
where F_*=min F. This includes an explicit two-sided estimate of the global objective. In particular L_l->F_*.

For a chosen score s and positive integer j define
A_{j,l} = min { F_l(V): V in D_l, s(V)>=1/j-rho_l } - 2tau_l,
with min of the empty set +infinity. Then

EVERY POPULATION GLOBAL MINIMIZER HAS s<=0
iff
for every integer j>=1 there exists integer l>=1 such that
A_{j,l}>L_l+tau_l.                                       (4.3)

Proof of sufficiency. A dictionary with s>=1/j is within rho_l of a grid point whose score is at least 1/j-rho_l. Therefore its cost is >=A_{j,l}. The strict inequality in (4.3) and (4.2) exclude any optimal dictionary with s>=1/j. Excluding all positive margins excludes all s>0.

Proof of necessity. If every optimum has s<=0, the compact set of dictionaries with s>=1/j is disjoint from the minimizing set. It is either empty or has a strictly positive risk gap above F_*. For any subsequence of grid points with s>=1/j-rho_l along l->infinity, a limit point has s>=1/j by continuity; by (4.1) its limiting cost cannot be below the minimum on that compact set. If the set is empty, the grid condition is eventually empty. Otherwise liminf A_{j,l} is at least that minimum. In both cases (4.2) yields the required strict certificate at sufficiently large l. This proves the equivalence, including cases with optimal s exactly zero.

For an alternative explicit value of the worst-case optimum score, retain the finite near-winner grid set W_l={V in D_l: F_l(V)<=L_l+4tau_l}. Set U_l=max_{V in W_l} s(V)+rho_l. Every optimal dictionary has a nearby point in W_l by (4.1)-(4.2), so U_l upper-bounds the maximum score over all optima. Conversely every sequence V_l in W_l has cost tending to F_* and all its limit points minimize F. Thus
max_{U in argmin F} s(U)=inf_l U_l=lim_l U_l.
A monotone upper sequence can be formed by running minima. In particular use s=-R to evaluate the smallest alignment among all global optima; the smallest guaranteed recovery tolerance is 1+inf_l U_l for that score (possibly >=1, outside the agenda's recovery range). For merging use the actual score s_merge, but only in the nonradial case; use Section 2 when F_*=B.

Equations (2.1), (4.2) and (4.3) together give exact full-law recovery and live-merging criteria without an unknown continuous global optimization in any individual test. They work for any chosen epsilon, including an explicit vanishing schedule such as min(1/4,(lambda+sigma)^(1/4)); whether its recovery tests hold is a property of the full model. They also work with pair-specific delta thresholds. This is a countable necessary-and-sufficient characterization, not a claim that the equality cases can always be decided by a finite computation with arbitrary real-valued distributions. Its finite-algebraic specialization is next.

## 5. Finite exact algebraic decision when the input distribution is finite

Suppose sigma=0, nu has finitely many positive atoms with explicit real-algebraic values and weights, and Phi, pi and lambda are specified by real-algebraic data. Enumerating supports and amplitude choices gives the finite observed distribution. The same argument applies directly to any explicitly given finite observed distribution, including an empirical dataset.

For each datum enumerate the independent KKT supports from Section 3, encode invertibility of G_J by det G_J>0, and clear its positive determinant in the formulas. The chamber guards and costs are polynomial relations with algebraic coefficients. Their finite disjunction describes the entire objective graph, even on singular dictionary configurations. Alternatively use auxiliary code variables z>=0 with KKT inequalities and complementarity, and an equality defining the objective; this includes all tied codes, since their costs agree. Impose the unit-column polynomial equations. A recovery matching is a finite disjunction of conjunctions of polynomial alignment inequalities. A geometric merge is expressed by existential alpha,beta>=delta and the squared distance inequality in A3's definition. On a finite distribution liveness itself can also be tested directly: at a positive-probability datum, some feasible KKT code has z_j>0. This handles both radial and nonradial cases without needing to branch on F_*=B.

Project the objective graph to its scalar cost coordinate by real quantifier elimination. Its compact nonempty image has a smallest endpoint F_*, which can be extracted by univariate sign decomposition and exact real-root isolation. Retain exactly the dictionaries at that cost. Quantifier elimination on the semialgebraic relation "U has cost F_* and violates the requested predicate" then decides whether every minimizing dictionary recovers or contains a live merge. Equivalently project the alignment and geometric scores on the minimizing set and isolate their extremal values. Full-law finite-support parameter regions are semialgebraic for a fixed support/amplitude count: keep the input parameters free in the same elimination. This is a finite exact algorithm on explicitly represented algebraic data, with no assumed genericity or isolated minima. We do not claim to have executed a general CAD of these regions.

The argument does not extend to an arbitrary nu by asserting that expectation integration is algebraic. For general laws Section 4 is the exact limiting criterion and Section 9 proves why a universal finite decision algorithm on approximation-oracle inputs is impossible.

## 6. A sufficient live-merging inequality in a general correlated model

For a pair with angle theta in (0,pi), put c=cos(theta/2)>0 and w=(v_i+v_j)/(2c). Let 0<epsilon<=min(1/2,(1-c)/2). Set delta=(1-c)/2. Choose a>0 and h>0 with h<=c epsilon/4, and let
p_E=pi({i,j}) nu([a,a(1+h)])^2>0,
r_0=2ac.
The noiseless datum on this event is within angle-distance epsilon/2 of w in unit-vector Euclidean distance: its difference from a(v_i+v_j) has norm <=2ah, and the standard normalization bound gives distance <=2h/c<=epsilon/2. Its norm is >=r_0 by taking its inner product with w. Assume lambda<=r_0/4.

For any chosen feasible comparator dictionary V define D_V=E ell(Y0,V)-E g(||Y0||). If

D_V+n sigma^2/2 < p_E lambda r_0 epsilon^2/16,           (6.1)

then every population minimizer has a live (epsilon,delta)-merge of this pair. This criterion uses actual pair-only support probability and can be evaluated with the explicit full-law cost formula; any upper bound on D_V suffices. The value delta is explicitly bounded away from zero for a fixed positive angle (independent of the event probability once the inequality holds). It can be reduced to any positive pair-specific lower bound not exceeding delta.

Proof. In the noiseless coding problem on the indicated event, any atom at distance >=epsilon from w is at distance >=epsilon/2 from the unit data direction, so its alignment is <=d=1-epsilon^2/8. A minimizing code using only such atoms has cost at least g_{lambda/d}(||Y0||), whose excess over g_lambda is at least lambda r_0 epsilon^2/16 by the directional forcing inequality of the earlier note, since d>=1/2 and lambda<=r_0/4. With sigma=0, if no near-w atom is live, this inequality holds almost everywhere on the event for all optimal codes, contradicting (6.1). With sigma>0, conditional Jensen and testing a noiseless optimal code in the noisy loss give F^0(U)<=F^sigma(U)<=F^0(U)+n sigma^2/2, as in the earlier note. Thus any noisy optimum lacking a near-w atom would also contradict (6.1) by the same noiseless excess. Because a noncollinear pair requires n>=2, Theorem 1 ensures all atoms of the noisy optimum are live. In both cases a live atom satisfies ||u-w||<epsilon. Now w=(v_i+v_j)/(2c), with both coefficients >=1/2>=delta, and <u,v_i>,<u,v_j><=c+epsilon<=1-delta. This is precisely A3's merge predicate. The inequality does not assert that every co-occurring pair merges or supply a universal epsilon rate without the stated gap.

The earlier note supplies complementary sufficient global recovery bounds (arbitrary-dimensional radial-excess recovery and full-column-rank correlated recovery). This section gives an explicit positive merging bound, beyond mere counterexamples.

## 7. Sample complexity: full-law gap certificate and exact finite-ray law

If the population score satisfies max_{argmin F}s_rec<0, apply the grid exclusion of Section 4 with margin 0 in place of 1/j. There is a finite l with
g_l=min_{V in D_l, s_rec(V)>=-rho_l} F_l(V)-2tau_l-(L_l+tau_l)>0.
It gives F(U)>=F_*+g_l for every dictionary failing epsilon-recovery. If the grid subset is empty, recovery holds for all dictionaries and samples are not needed for the stated predicate. More generally if all population minimizers epsilon0-recover for epsilon0<epsilon, strict margin follows automatically. There is no need to assume a gap at an exact boundary tolerance; the relaxed target with arbitrary positive slack has a gap.

Here is an explicit sample bound for a finite positive certified gap g. Choose B>=1 with E[(||Y||^2/2)1_{||Y||>B}]<=eta g/64 and set rho=min{1,2lambda/B,g lambda/(12B^3)}. As in the earlier proof, a product rho-net of the unit spheres has at most (1+2/rho)^(nm) elements by the elementary packing argument. On ||y||<=B, the optimal-code mass/residual comparison bounds the coding cost difference between neighboring dictionaries by 3B^3 rho/(4lambda)<=g/16. For each net dictionary, the truncated loss is between zero and B^2/2. Hoeffding plus the union bound gives a net deviation <=g/8 except with probability <=eta/4 provided

N >= (8 B^4/g^2) [nm log(1+2/rho)+log(8/eta)].          (7.1)

The net interpolation adds at most g/8. Markov bounds the empirical omitted tail uniformly by g/16 except with probability eta/4; the population tail is <=g/64. Thus sup_U |F_N(U)-F(U)|<=21g/64<g/2 with probability >=1-eta. Every empirical global minimizer then recovers, by comparing it to a population optimum. B can be chosen using the full amplitude tail bound Z from Section 4. This is finite for any fixed positive-gap model with finite second moment, without bounded coefficients. Polynomiality requires quantitative control of B, inverse gap and dimension; the marginal rates alone do not give it.

In the radial regime there is an exact sample probability, with no gap slack necessary. Let A={w_1,...,w_r}, r<=m, with masses p_i=Pr(||Y||>lambda, Y/||Y||=w_i)>0 and p_0=1-sum_i p_i. The empirical high-amplitude ray set is the observed subset J of A. Empirical optima attain the radial bound and contain every observed ray, with arbitrary other columns. Let Good(J) mean (2.1) with J in place of A. Inclusion--exclusion gives

Pr(every empirical global minimizer recovers)
= sum_{J: Good(J)} sum_{K subset J} (-1)^(|J|-|K|) (p_0+sum_{i in K}p_i)^N.     (7.2)

This exactly characterizes the necessary and sufficient sample size at confidence 1-eta. The probability is nondecreasing in N, since adding observed rays only restricts possible radial minimizers. If Good(A), N>=log(r/eta)/min_i p_i suffices for r>0 by observing all rays. If removing ray i makes Good fail, absence of that ray forces failure, so N>=log(1/eta)/[-log(1-p_i)] is necessary (when p_i=1, one observation suffices). This separates activation frequency from identifying-ray frequency.

For an arbitrary finite empirical dataset (not necessarily radial), Section 5 gives an explicit first-order polynomial formula in the sample coordinates, model geometry, epsilon and lambda for the event that every empirical minimizer recovers. Namely use the unit equations and KKT relations for each datum, require there be no alternative dictionary and KKT codes of smaller total cost, and exclude a recovery matching. Eliminate the code and dictionary variables and negate the resulting failure formula. This gives a semialgebraic success set in R^(nN), valid including all equalities. Integrating its indicator against the N-fold observed law gives the exact success probability for any N in terms of the full law; it is not presumed algebraic for arbitrary nu. For finite algebraic observed support, enumerate the multinomial counts of its points, decide success for each count vector by the finite method, and sum their explicit multinomial probabilities. This is an exact finite computation for each N. Equation (7.1) gives a finite stopping upper bound in the strict recovery region. We do not assert the existence of a finite sample guarantee at every sharp population boundary tolerance without a gap.

## 8. Two stronger negative results

### 8.1. Rare identifying events even when co-occurrence tends to zero

For arbitrary integers t,k>=2, take n=1+t(k-1), m=1+tk. In R^n choose an orthonormal basis e_0 and e_{g,j}, 1<=g<=t, 1<=j<=k-1. Add the t unit vectors

w_g=(e_0+sum_j e_{g,j})/sqrt(k).

These m true columns have coherence mu=1/sqrt(k) (basis--sum inner products are 1/sqrt(k), between two distinct w_g the inner product is 1/k). Use nu=delta_1, sigma=0, lambda=1/2. Put
a=2^(-m-3), b=1/[4t^2(k-1)], s=(t-1)b,
c=(1-a-tb-t(k-1)s)/t.
The support law gives probability a to the solo e_0 event, probability b to each joint support {e_0,e_{g,1},...,e_{g,k-1}}, probability s to each of the t(k-1) basis partner solo events, and probability c to each w_g solo event. Here c>0 since tb+t(k-1)s<=1/4. This is k-sparse. The marginal of e_0 is tb+a, each partner tb, and each w_g c; all are >=1/(4m). The largest conditional co-occurrence ratio is exactly 1/t: for e_0 it is b/(tb+a)<1/t, for any partner conditioning on it gives ratio b/(tb)=1/t with e_0 and the other same-group partners, and the w_g never co-occur. All solo probabilities are positive.

Every noiseless datum has norm >lambda, and is on a true ray: a joint support gives sqrt(k)w_g, the others give their named unit rays. All m rays have positive mass, so every population optimum exactly recovers by Theorem 1. If no solo e_0 observation occurs in N samples, the observed rays can be stored and all unused columns padded by w_1. This is an empirical optimum, whose best alignment with e_0 is at most 1/sqrt(k). For any fixed epsilon<1-1/sqrt(k), such as 1/10, it fails recovery. The required success probability forces

N >= log(1/eta)/[-log(1-a)]
  >= (2^(m+3)-1) log(1/eta).

Conversely observing every ray suffices; the union bound gives N>=a^(-1) log(m/eta) because every other ray has mass >=a. (For partners, s>=[8t(k-1)]^(-1)>a, and c is still larger.) Thus the uniform polynomial question in O3(3) is negative even with r=1/t tending to zero and arbitrarily small fixed coherence by choosing fixed sufficiently large k. This does not refute polynomial sample bounds under an additional polynomial lower bound on the relevant identifying events or on the population risk gap.

### 8.2. A noise/penalty joint-limit obstruction even at zero coherence

Take n=m=2, k=1, Phi=(e_1,e_2), each feature firing alone with probability 1/2, nu=delta_1, and Gaussian noise with 0<sigma<=1/20. Thus mu=r=0 and each solo-firing rate is one. We prove that for all
0<lambda<=exp[-1/(8 sigma^2)]
every global optimum fails epsilon_0-recovery for epsilon_0=1/200. This is a fixed true dictionary and fixed latent distribution; lambda and sigma may jointly decrease to zero.

A recovering dictionary, after permutation, has ||u_i-e_i||<=1/10 and <u_i,e_i>>=199/200. Both its columns lie in the closed half-space H={y:y_2+y_1/8>=0}; for the first this follows from -1/10+(199/200)/8>0 and for the second from 199/200-1/80>0. Its entire positive cone lies in H. Consider the event feature 1 fires and the noise is within the disk of radius 1/24 centered at (0,-1/3). The data then obey
Y_2+Y_1/8 <= -5/24+(9/8)/24=-31/192,
where the norm of the linear functional is <9/8. The distance from H is >1/8. Every nonnegative code for a recovering dictionary therefore has objective >=1/128 on this event. The noise disk lies within norm 3/8, and its probability is at least (1/24)^2/(2 sigma^2) exp[-9/(128 sigma^2)] by its area times the minimum Gaussian density there. Including the feature probability 1/2 gives the lower bound

F(U) >= [1/(294912 sigma^2)] exp[-9/(128 sigma^2)].       (8.3)

For a comparator use the two unit columns (sqrt(3)/2,-1/2), (-1/2,sqrt(3)/2), whose positive cone has opening 150 degrees. The entire Euclidean disk of radius 1/2 about either true feature lies inside the cone (the two bounding lines have distances 1/2 and sqrt(3)/2 from each center). The smallest singular value of the comparator matrix is sqrt(1-sqrt(3)/2)>1/3. Thus its exact positive code for y inside the cone has mass <=sqrt(2)*3||y||<5||y||. On the event ||noise||<=1/2 use that code; elsewhere the zero code. For sigma<=1/20, E||Y||<=1+sqrt(2)sigma<3. The two-dimensional Gaussian radial tail gives Pr(||noise||>a)=exp[-a^2/(2sigma^2)] and E[||noise||^2 1_{||noise||>a}]=(a^2+2sigma^2)exp[-a^2/(2sigma^2)], by integrating the exponential density of the squared radius. Since ||Y||^2/2<=(1+||noise||)^2/2<=1+||noise||^2,
F(comparator)<=15lambda+(5/4+2sigma^2)exp[-1/(8sigma^2)]<19 exp[-1/(8sigma^2)].

The last expression is strictly smaller than (8.3), since
exp[7/(128 sigma^2)] > 2^21 > 19*294912/400 >= 19*294912 sigma^2.
Here 7*400/128>21 and exp(1)>2. This proves the claim. All constants are replayed by exact rational arithmetic, apart from the analytic Gaussian integral explicitly derived above.

In particular even k=1, mu=0, marginal and solo rates bounded below by constants do not guarantee vanishing recovery error along unrestricted (lambda,sigma)->(0,0). The penalty must not be too weak relative to noise. The sufficient bounds of the earlier note use the condition sigma^2/lambda->0; this counterexample establishes a necessary limitation on unconditional joint-limit statements, not optimal noise scaling.

## 9. Why finite decision is impossible for arbitrary coefficient-law oracles

The A3 model permits any positive coefficient law of finite second moment. Even allowing only computable real amplitudes, no uniform total exact decision algorithm can handle all such laws if represented by approximation oracles (as opposed to exact algebraic expressions).

Indeed given a Turing machine, let a=1 if it never halts, and a=1+2^(-h) if it halts after h>=1 steps. This is a uniformly computable real: to precision 2^(-l), simulate l steps, use the exact dyadic value if halted, otherwise return 1. A later halt changes the answer by <2^(-l). Use the orthogonal two-feature, solo-only noiseless model of Section 8.2 with lambda=1 and nu=delta_a. If the machine halts then a>lambda, so every population optimum exactly recovers by radial attainment of both rays. Otherwise the data have norm lambda and every dictionary minimizes the objective, so not every optimum epsilon-recovers for any fixed epsilon<1. A total uniform decision procedure would solve the halting problem.

There is the analogous live-merge obstruction. Use Phi=(e_1,e_2), support always {1,2}, sigma=0, lambda=1 and amplitude a=1/sqrt(2) plus 2^(-h) if the machine halts (zero added otherwise). The law is again uniformly computable by the same oracle construction. If there is no halt the joint datum is subthreshold at equality and no atom is live. If it halts, every population optimum has the active bisector, an exact merge at delta=1/4 (and any epsilon>0). Hence exact merging is also undecidable on arbitrary computable-law approximation inputs.

These examples do not contradict the finite algebraic procedure in Section 5, which assumes explicitly supplied exact algebraic values and weights with effective equality tests. They show why one cannot promote the countable full-law tests into a universal finite-step decision algorithm under A3's unrestricted assumption on nu.

## 10. O3 scope ledger

- Original summary-only necessary-and-sufficient recovery and merging classification: impossible by the exact same-summary counterexamples in the earlier note. Separate informative sufficient or necessary bounds are not ruled out.
- Full-law recovery: necessary and sufficient inequalities (2.1) and (4.3) for any tolerance; exact worst-optimum alignment value by the finite-grid limit; finite exact algebraic decision for finite algebraic distributions. Earlier quantitative sufficient recovery theorems retained. Section 8.2 rules out unconditional joint-noise-and-penalty convergence even at zero coherence.
- Full-law merging: activity dichotomy removes the liveness issue, radial test and (4.3) give necessary and sufficient criteria, Section 6 gives an explicit pair-specific positive sufficient bound, and Section 5 gives finite algebraic decision for finite laws.
- Sample complexity: certified finite upper bound (7.1) for positive-gap recovery, exact radial probability (7.2), exact semialgebraic finite-sample success event and finite-distribution multinomial evaluation. The polynomial question under marginal-rate assumptions alone is strictly negative, even with vanishing co-occurrence. Slack at a population boundary is explicitly distinguished from a finite-sample guarantee at exactly that tolerance.
- Arbitrary law: exact countable tests, not finite universal CAD, and a proof of the computational obstruction for general approximation-oracle representations. No compact explicit low-dimensional phase formula for arbitrary correlated models is claimed. This is a full-domain candidate answer in the exact-criteria/impossibility sense, not a resolution of O36 or O38 and not a claim that the original scalar-summary specification can be met.

Replay: verify_o3_global_criteria.py compares the active-set cost and residual against an independent exact planar dual projection on 2,025 rational cases, including duplicates, antipodes, ties and the empty reduced dictionary. It checks the rare-ray family in six parameter pairs, the noise counterexample constants, and the radial occupancy probability identity. The general theorems are proved above; finite testing is not being substituted for their proofs.
