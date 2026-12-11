# O3: identifiability obstructions, quantitative recovery, and sample complexity

Independent AI-assisted candidate results, 2026-12-11. Base ed55297e50c529af12bd9d83631a5f0da5b35166. [Original O3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O3.md); [A3 definitions and Problem 4.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A3/MAIS-A3.tex). The model here is the nonnegative penalized coding objective with M=m unit atoms, conditionally iid positive amplitudes of law nu (finite second moment), and independent Gaussian noise. All counterexamples have nu=delta_1 and sigma=0. This note establishes an obstruction to necessary-and-sufficient classification by the listed scalar summaries, not impossibility of all separate necessary or sufficient bounds. It also supplies such sufficient recovery bounds and a finite-sample theorem. The complete phase diagram with full signed Gram and full support law remains open. Classical proofs, not end-to-end Lean verification.

## 1. Radial cost and a directional forcing lemma

For lambda>0, put g_lambda(r)=r^2/2-(r-lambda)_+^2/2. For any unit-column dictionary U and any y with norm r, the coding loss ell_lambda(y,U) is at least g_lambda(r). Indeed, for t=||z||_1, ||Uz||<=t, so minimize (r-t)_+^2/2+lambda t over t>=0. If r<=lambda every dictionary attains the bound by z=0. If r>lambda, equality requires and is attained by an atom equal to w=y/r: equality in the triangle and projection inequalities forces all positive code coefficients to use atoms on that ray. The minimizing mass is r-lambda>0. This extends the radial observation in A3's positive-penalty nesting proposition.

More quantitatively, if a minimizing code for y=rw uses only atoms with <u_j,w><=d for some 0<d<1, then ||y-Uz||>=(r-d t)_+. Hence its cost is at least g_{lambda/d}(r). For lambda<dr the excess over the radial bound is

g_{lambda/d}(r)-g_lambda(r) =
lambda (1/d-1) [r-lambda(1+1/d)/2].

If a global minimizer has objective strictly less than the radial expectation plus the probability of this event times that excess, every minimizing code on that event must use some atom with inner product >d with w. In a finite distribution this is a live atom under the agenda's exact definition. Its distance to w is <sqrt(2(1-d)). In the comparison it is also enough to lower bound the other losses by zero or by their respective radial costs.

For a finite-ray noiseless distribution, if the number of distinct positive-probability rays on which ||y||>lambda is at most M, the population radial expectation is attained. Every global minimizer contains every such ray, and arbitrary remaining unit atoms are allowed. This is an exact characterization for this class, including zero data and low-amplitude data. For distinct m true directions with M=m, exact recovery of every global minimizer in this class holds iff all m directions are among the above-threshold rays (assuming n>=2, so missing directions can be avoided by arbitrary padding). The empirical version holds with the observed above-threshold rays in place of the population rays.

Existence of all minimizers used below follows from compactness of the product of unit spheres. For each fixed y, any optimal code has mass <=||y||^2/(2lambda) by comparison with zero. The minimum on this common compact code set is continuous in U. Since 0<=ell<=||y||^2/2 and y has finite second moment, population continuity follows by dominated convergence.

## 2. The absolute Gram and even the full support law do not determine recovery

Set n=2,m=3,k=2; a=1/1000; singleton probabilities a each; joint {1,2} probability 1-3a. Let v1=(3/5,4/5), v2=(3/5,-4/5), v3=(1,0). Model A has dictionary (v1,v2,v3); model B has dictionary (v1,-v2,v3). The support law, nu, sigma, every marginal, every conditional solo probability, the co-occurrence ratio and all entries of the absolute Gram matrix agree. Both have coherence 3/5 and all solo probabilities are positive.

For every 0<lambda<=1/2, model A attains the radial expectation using the true dictionary: the joint datum is (6/5)v3 and the three singleton data have norm one. All three rays must occur among the three atoms. Thus every population minimizer exactly recovers.

In B the joint datum is (8/5)w, w=(0,1). The comparator dictionary (v3,-v2,w) has radial joint cost and singleton costs at most lambda times 1,1,7/5, respectively, since v1=(3/5)v3+(4/5)w. Thus F_lambda<= (1-3a)g_lambda(8/5)+(17/5)a lambda. Put d=199/200. The joint-event excess per lambda, for a code using only atoms with <u,w><=d, is at least

(1/d-1)[8/5-(1+1/d)/4] = 4373/792020.

Multiplying by 1-3a and subtracting (17/5)a gives the strictly positive rational margin 1667013/792020000. Therefore a live atom u with <u,w>>d is forced at every optimum. Its distance to w is <1/10. Its inner product with each of the first two true atoms is <4/5+1/10=9/10 and with v3 is <1/10. Consequently no optimum 0.1-recovers (an injection from three features to three atoms is a bijection).

Moreover write u=alpha v1+beta(-v2). Solving the two linear equations gives alpha=(u_y/(4/5)+u_x/(3/5))/2 and beta=(u_y/(4/5)-u_x/(3/5))/2. Both exceed 517/960>1/10. Thus u is in the exact positive span of the pair and is an (epsilon,1/10)-merge for every epsilon>0, however small. This obstruction persists as lambda decreases to zero with every other parameter fixed.

A subtlety: the original merge and recovery predicates are not mutually exclusive. In model A the true v3 itself is a live positive-span merge of v1,v2 under the agenda's definition (both coefficients 5/6 and both inner products 3/5). Thus the preceding theorem separates recovery, not presence versus absence of a merge. Sections 4 and 5 give genuine merge/nonmerge separations.

## 3. Even the signed Gram and all scalar support summaries together do not decide recovery

Use n=4,m=6. Embed two copies of the model A triangle in orthogonal planes. Label v1,v2 in the first plane, v3,v4 in the second plane; let v5 and v6 be their corresponding horizontal bisectors. The coherence is 3/5. All six singleton probabilities are a=1/10000. Let b=(1-6a)/2. In model C give probability b each to {1,2},{3,4}. In model D instead give probability b each to {1,3},{2,4}. The dictionary itself is unchanged, so the entire signed Gram is unchanged. The two laws have identical marginal vectors (first four a+b, last two a), identical solo-rate vectors, identical co-occurrence ratio b/(a+b), and k=2.

For C all data rays are true rays, so every minimizer exactly recovers for 0<lambda<=1/2. For D write w13=(v1+v3)/sqrt(2), w24=(v2+v4)/sqrt(2). Each joint datum has norm sqrt(2). A comparator dictionary stores v1,v2,v3,v4,w13,w24. Both joint costs attain the radial bound. Its singleton coefficient masses are at most 1 for the first four and 5/3 for each bisector (v5=(5/6)(v1+v2), likewise v6). The total singleton loss is at most (22/3)a lambda.

Put d=99/100. If either joint event uses only atoms with inner products <=d with its direction, its excess cost is at least lambda (1/d-1)[7/5-(1+1/d)/4], since sqrt(2)>7/5. Multiplying by b and subtracting (22/3)a gives 7442189/1960200000>0. Hence on each joint event some live atom has distance <sqrt(1/50)<3/20 from the joint direction. The joint direction's inner product with any true atom is <=1/sqrt(2)<3/4. The live atom's inner product with every true atom is therefore <9/10, excluding 0.1-recovery. This proves that even signed geometry cannot repair the loss of information about the support law if only the listed support summaries are retained. It is not a claim that full pi and full signed Gram together are insufficient.

## 4. Merge/nonmerge with identical signed Gram and identical scalar support summaries

Here n=2,m=4,k=2, with v1=e1,v2=-e1,v3=e2,v4=-e2 (coherence 1). All singleton probabilities a=1/10000, joint event probabilities b=(1-4a)/2. In E choose joint supports {1,2},{3,4}; in F choose {1,3},{2,4}. Marginal, solo and maximum conditional co-occurrence probabilities agree, as does the entire dictionary.

In E each joint datum is zero. For every 0<lambda<=1/2, the unique minimizing atom set is the four true rays by radial attainment. There is no (epsilon,delta)-merge for any 0<epsilon<1, delta>0: if a true atom u satisfies the two upper inner-product bounds with delta>0, neither target feature equals u. Thus both inner products are <=0, and the projection of u-alpha v_i-beta v_j onto u is >=1 for all nonnegative alpha,beta.

In F the joint rays are w=(e1+e2)/sqrt(2) and -w with radius sqrt(2). Use the comparator (e1,-e1,w,-w); the e2 and -e2 solo data have exact positive codes of mass sqrt(2)+1<5/2, the other two mass one. Total singleton loss <7a lambda; joint cost radial. With d=199/200 and r>=7/5, the forcing margin b(1/d-1)[7/5-(1+1/d)/4]-7a is 6166853/3960100000>0. Each joint event forces a live atom within 1/10 of its ray. Near w both coordinates are >1/sqrt(2)-1/10>1/10 and <1/sqrt(2)+1/10<9/10. Hence the atom is an exact positive-span merge of e1,e2 with delta=1/10; similarly near -w. Such atoms cannot match any of the four true rays at tolerance 1/10. This is a merge/no-merge separation at arbitrarily small positive penalty, using the allowed antipodal case.

## 5. Merge/nonmerge without antipodal atoms or coherence one

Use n=m=k=2 and the common support law with singleton probabilities a=1/100000 each and joint probability 1-2a; lambda=4/5. Compare the dictionaries ((12/13,5/13),(12/13,-5/13)) and ((12/13,5/13),(-12/13,5/13)). They have the same absolute Gram (coherence 119/169<1), all support summaries, and full pi. In the second model the joint norm 10/13 is below lambda, so its optimal joint cost is independent of the dictionary; both solo rays must be stored exactly. With only two true atoms there is no merge for any delta>0. In the first model the joint norm is 24/13 on w=e1; store w and any other atom and ignore the singleton data for a comparator with loss <=(1-2a)g_lambda(24/13)+a. Put d=4999/5000. The strict joint forcing margin, after subtracting a, is 127837930427/812175032500000>0. So a live atom is within 1/50 of w. Its inner products with either true feature are <12/13+1/50<19/20. Expressing it as a positive combination of the true rays gives coefficients (u_x/(12/13) +/- u_y/(5/13))/2, both >1/20. Hence a live (epsilon,1/20)-merge exists for every epsilon>0. This removes the coherence-one restriction of Section 4, but the example here is at a fixed positive lambda rather than a fixed-model lambda->0 statement.

## 6. Quantitative sufficient recovery regions

The negative results above concern exact classification by summaries. They do not preclude positive sufficient criteria.

### 6.1 A radial-excess certificate for arbitrary dimensions

Let Y0=Phi X, Y=Y0+xi. Put A=E||X||_1, and let
D=E[ell_lambda(Y0,Phi)-g_lambda(||Y0||)]>=0.
D=0 in the radial-attainment class with a true dictionary containing all above-threshold rays (in particular for k=1). A bound only using the listed parameters is
D <= E[1_{|S|>=2}(lambda ||X||_1-g_lambda(||Y0||))]
<= lambda E_nu[X] sum_i Pr(i in S, |S|>=2).
The last bound drops the nonnegative radial cost; the first is exact on the zero and solo events. The identity ell_lambda(Y0,Phi)=g_lambda(||Y0||) on a solo event holds by storing its true unit ray.

For each U, ell_lambda(y,U) is convex in y by joint convexity and minimization over z>=0. Jensen conditional on X gives F_lambda^0(U)<=F_lambda^sigma(U). Conversely evaluating an optimal code for Y0 at Y adds n sigma^2/2 in expectation (cross term zero), so F_lambda^sigma(U)<=F_lambda^0(U)+n sigma^2/2. No bounded amplitude assumption is needed.

Choose a>0 with tau=Pr_nu(X>=a)>0, gamma=min_i pi({i})tau>0, mu<1 and 0<epsilon<min(1/2,(1-mu)/4). Suppose lambda<=a/4. If U misses all atoms with inner product >=1-epsilon for some true feature, the solo samples with X_i>=a incur at least lambda epsilon a/2 excess over the radial cost. This follows from Section 1 with d=1-epsilon>=1/2: lambda(1/d-1)[r-lambda(1+1/d)/2]>=lambda epsilon a/2. Thus a population minimizer must have an atom for each feature whenever

D+n sigma^2/2 < gamma lambda epsilon a/2.

The selected atoms are distinct: if one atom met the required alignment with both v_i,v_j, their distance would be at most 2 sqrt(2epsilon), hence their inner product at least 1-4epsilon>mu. Thus every optimum epsilon-recovers. There is a quantitative risk gap of at least g=gamma lambda epsilon a/2-D-n sigma^2/2>0 between any nonrecovering dictionary and Phi, including with Gaussian noise. For k=1 or D=0 this gives an explicit vanishing epsilon along sigma^2/lambda->0, by taking epsilon strictly above n sigma^2/(gamma lambda a) and a vanishing additional slack. It is not asserted for arbitrary paths in (lambda,sigma) without a signal/noise condition.

### 6.2 Full-column-rank recovery with arbitrary fixed correlations

Suppose Phi has full column rank m<=n, with smallest singular value >=s>0 (e.g. s=sqrt(1-(m-1)mu) if (m-1)mu<1). All marginals p_i and all singleton probabilities are positive. Put A=E_nu[X] sum_i p_i, A_min=E_nu[X] min_i p_i>0. Choose a>0 and gamma=min_i pi({i})Pr_nu(X>=a)>0. Consider any U with noisy population cost <= F_lambda^sigma(Phi)+g0, where g0>=0. Let
B=A+(n sigma^2/2+g0)/lambda,
e=2 sqrt(lambda B/gamma)/a,
h=2B/(a gamma).
Assume sqrt(m)e<=s/2 and e<1. Define
D0=(2m h/s)(e A+sqrt(2lambda B)),
Delta=(B-A+D0+A e)/A_min,
epsilon0=1-(1-e)/(1+Delta).

Every such U epsilon0-recovers if epsilon0<(1-mu)/4. Proof: by the preceding noise comparison, noiseless risk is <=lambda B. On each solo event with amplitude >=a choose a realization t_i v_i with coding cost <=2lambda B/gamma. Such a point exists by the conditional expectation bound (B>0). Divide an optimal nonnegative code by t_i to obtain a column b_i with ||b_i||_1<=h and ||v_i-U b_i||<=e. Let C=[b_1,...,b_m] and E=Phi-U C. Then ||E||_op<=sqrt(m)e. The matrix UC has smallest singular value >=s/2; hence C is invertible and U has full column rank. Its left pseudoinverse has norm <=||C||_op||(UC)^+||_op<=2sqrt(m)h/s. For any input X choose an optimal noiseless code z; the identity U(z-CX)=E X-(Y0-Uz) gives
|1^T(z-CX)| <= (2m h/s)(e||X||_1+||Y0-Uz||).
Integrate using E||Y0-Uz||^2<=2lambda B to obtain E||z||_1 >= sum_i p_i E_nu[X]||b_i||_1-D0. But E||z||_1<=B. Since each ||b_i||_1>=||U b_i||>=1-e, rearranging yields ||b_i||_1<=1+Delta for every i. Taking inner product with v_i gives some atom with alignment >=(1-e)/(1+Delta), and the injection follows as above. This argument uses a measurable code selection, available for the continuous compact-minimum problem (alternatively the estimates hold for every minimizing code and can be integrated using its minimum-norm selection).

For fixed full-rank noiseless model, g0=0 yields an explicit O(sqrt(lambda)) bound, regardless of the strength of the fixed co-occurrence correlations. With noise the bound tends to zero for lambda->0 and sigma^2/lambda->0; with near-optimality also require g0/lambda->0. Thus it is a genuinely global, correlated recovery theorem, not a local-minimum existence result. It does not cover the overcomplete regime or arbitrary noise/penalty paths.

### 6.3 Finite samples whenever there is a positive population risk gap

Suppose for a known comparator U0 every dictionary failing the target recovery tolerance satisfies F(U)>=F(U0)+g, g>0. Section 6.1 gives such a g, and Section 6.2 gives one by choosing a positive slack g0 for which all near-optimal dictionaries meet the target. The following bound needs only E||Y||^2<infty and the supplied tail law.

For 0<eta<1 choose B0>0 so that E[(||Y||^2/2) 1_{||Y||>B0}]<=eta g/64. Set
rho=min(1,2lambda/B0,g lambda/(12 B0^3)).
Use a rho-net of each unit sphere in Euclidean distance, with at most (1+2/rho)^n points; the product net has size at most (1+2/rho)^(nm), in maximum column distance. At ||y||<=B0 the minimizing code mass is at most B0^2/(2lambda), and its residual norm <=B0. Evaluating it in the other dictionary gives a symmetric loss difference bounded by
B0^3 rho/(2lambda)+B0^4 rho^2/(8lambda^2)<=3 B0^3 rho/(4lambda)<=g/16.
Apply Hoeffding to ell_lambda(Y,U)1_{||Y||<=B0} on the product net. For
N >= (8 B0^4/g^2)[nm log(1+2/rho)+log(8/eta)]
the net population/empirical deviations are at most g/8 with probability >=1-eta/4. The two net approximation errors add at most g/8. By Markov the empirical omitted tail is <=g/16 with probability >=1-eta/4, uniformly in U since ell<=||Y||^2/2. The population omitted tail is <=g/64. Thus the uniform deviation of the full objective is <=21g/64<g/2 with probability >=1-eta (in fact >=1-eta/2). Every empirical minimizer then meets the required recovery tolerance by comparison with U0.

This gives polynomial complexity if dimension, a suitable tail cutoff, inverse risk gap and logarithmic net factors are polynomially controlled. A finite second moment alone does not give a uniform polynomial tail cutoff over all possible nu, and the marginal rates alone cannot bound the risk gap.

## 7. Exponential lower bound despite inverse-polynomial marginals in the exact recovery region

For each m>=3 let n=m-1, k=2. Take the first triangle of Section 2 (model A) in the first two dimensions, and the remaining m-3 distinct orthogonal coordinate directions in the other m-3 dimensions. Then mu=3/5 for all m. Fix nu=delta_1, sigma=0, lambda=1/2. Assign joint support {1,2} probability 1/2, solos {1},{2} probability a_m=2^(-m-3) each, and each of the remaining m-2 singleton supports probability b_m=(1/2-2a_m)/(m-2). Every feature marginal is >=1/(3m). All solo probabilities are strictly positive. All data rays are among the m true rays and all have norm >lambda. Hence every population minimizer exactly recovers by Section 1.

With probability (1-a_m)^N no solo sample of feature 1 is seen. The joint event points along feature 3, not feature 1. On this event store the observed above-threshold data rays and pad all unused atoms by v3. This is an empirical global minimizer by radial attainment, but every atom has inner product <=3/5 with v1. Thus it fails epsilon-recovery for any epsilon<2/5. The requirement that EVERY empirical minimizer recover with probability at least 1-eta forces

N >= log(1/eta)/[-log(1-a_m)]
  >= (1-a_m)/a_m * log(1/eta).

Conversely observing every data ray suffices for exact recovery of every empirical minimizer, and the union bound gives N>=a_m^(-1) log(m/eta) as a sufficient bound. In particular even at fixed epsilon=1/10 and fixed eta=1/4, with fixed mu,k,nu,sigma,lambda and marginal rates >=1/(3m), the necessary sample size grows exponentially in m. It is the rare identifying solo event, not the marginal activation, that controls this example. There is no contradiction with a sample bound depending on the solo rates or the full recovery margin: those quantities deteriorate exponentially here. This answers the uniform-polynomial question negatively under the stated marginal-only hypothesis.

## 8. Scope and replay

The rational checks in verify_o3_obstructions.py independently check the exact unit geometry, equality of the statistics, all strict comparison constants, and the sample-family identities at several orders. The proofs in this note establish their all-parameter assertions. No optimization search is being counted as proof, and no external acceptance or Lean verification is claimed.

Parts (1) and (2): a necessary-and-sufficient classification based solely on the specified scalar statistics is impossible (even with all solos positive and mu=3/5 for recovery); the signed Gram and support law can each carry indispensable information. This is a negative answer to a summary-only exact-classification reading, not a blanket disproof of the request for informative necessary and sufficient bounds. We supply global sufficient recovery regions and strong merge/nonmerge witnesses. Part (3): explicit finite-sample sufficient bound under a recovery gap, and a rigorous exponential lower bound refuting polynomial dependence on m under only the marginal-rate hypothesis. Full-law sharp recovery/merging classification, overcomplete global recovery for general correlated distributions, optimal noisy rates and gap bounds remain open. This note does not claim that O36 or O38 is solved.
