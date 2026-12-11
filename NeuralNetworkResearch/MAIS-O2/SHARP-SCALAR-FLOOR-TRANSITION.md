# O2: sparse regret witnesses and a sharp scalar floor-attainment transition

Independent AI-assisted classical continuation, 2026-12-11, following commit 1343c282f71fbfe917278e38dcc9621ff0f3fb37. [Original O2](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O2.md), [A2](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex), and the companion [general minimax analysis](MINIMAX-BEHAVIORAL-TOMOGRAPHY.md). This note strengthens the mathematical conclusions rather than calling general discretization a sharp rate. The earlier O34 overlap calculation ([issue 4](https://github.com/Math-for-AI-Safety/MAIS/issues/4), Rob Sneiderman) and O35 two-point study ([issue 51](https://github.com/Math-for-AI-Safety/MAIS/issues/51), Benjamin Haslam) remain credited. No literature-priority or independent-review claim is made.

The first result is for all O2 classes and masks. The second is a complete near-floor asymptotic phase diagram for the legal one-variable guessing model with its full margin interval. In particular, under the expected loss in A2, positive regret does NOT invariably cause polynomial divergence of sample complexity at the floor. There is a transition from logarithmic divergence to exact finite-budget attainability. The same transition holds with response flips at every rate zeta<1/2. A separate explicit 31-query estimator at a rational instance is checked by exact Bernstein positivity. We do not claim a matching near-floor rate for every possible multivariable class.

## 1. Sparse witnesses for simultaneous regret

Use the notation of the companion note: P=4^m profiles, mask B, s=2^|B| observations, a finite list C=(M_i) of models, and advantage arrays d_i(q) linear in q. The common regret at a fixed task is

J_C(q,B)=min_{p in [0,1]^s} max_i r_i(q,p)
=max_{alpha in simplex_|C|} [sum_i alpha_i sum_w (d_i(q)_w)_+ - sum_w (sum_i alpha_i d_i(q)_w)_+].

**Theorem 1.** For any nonempty finite list, the maximum over q at a fixed mask is attained by a mixture supported on at most s+1 profiles. Moreover, its value is witnessed by at most s+1 members of the list (if the list is shorter keep the whole list). The number of profiles in the witness does not grow with the number of models.

Proof. Take a jointly maximizing (q*,alpha*) in the dual expression, which exists by continuity and compactness. Fix alpha*. On each sign cell of the s linear forms sum_i alpha*_i d_i(q)_w, the second term of the dual is linear and the first term is convex in q. A convex function on a compact polytope has a maximizing vertex (express each point as a convex combination of vertices). Thus some vertex of the simplex cut by these s sign halfspaces maximizes the expression. If its support has size k, the smallest face of the original simplex containing it has dimension k-1. To be a vertex, the cuts must supply at least k-1 independent active constraints within that face; otherwise a small two-sided displacement inside the face preserves all active constraints and remaining strict inequalities. Hence k<=s+1. The resulting q achieves the original J maximum.

For the second assertion fix such q and put j*=J_C(q,B). For any u<j*, the convex closed sets {p in [0,1]^s:r_i(q,p)<=u} have empty intersection. Helly's theorem gives an empty subintersection of at most s+1 sets. Taking u increasing to j*, pass to a fixed sublist along a subsequence (there are finitely many). That sublist has J>=j*, hence equality. If j*=0 any one model suffices. Both reductions can therefore hold at once. This does not equate pairwise and multiway compatibility.

Consequently testing compatibility of an arbitrary finite list at regret delta requires checking only such sparse mixtures and sublists. The earlier full-dimensional mixture-grid bound can be improved as follows. For h>0 choose J>=6(s_max+1)/h, s_max=2^|O|. On each mask use all mixtures with denominator J supported on at most s+1 profiles. They cover each such sparse mixture to L1 distance <=2(s+1)/J<=h/3 by elementary rounding within its support. The number of scalar queries in this grid is exactly
A_J=sum_{B subset O} s_B sum_{k=1}^{min(P,s_B+1,J)} binom(P,k) binom(J-1,k-1).
Here binom(J-1,k-1) counts compositions of J into k positive integers. Use the same repeated-sampling and regret consistency test as in the companion note, with per-coordinate error <=h/3. On the good event true M is in the compact candidate set. Any finite list of candidates has common regret <=delta+h on every sparse mixture, by the regret Lipschitz inequality and the nearest grid policy. Theorem 1 implies compatibility on all mixtures, so the finite-diameter witnesses of the candidate set give radius at most R_infty(delta+h). Thus
R_{A_J T}(delta,zeta)<=R_infty(delta+h)+eta,
T=ceil[9/(2(1-2zeta)^2 h^2) log(2A_J/eta)].
For fixed diagram this costs O(h^{-(s_max+2)} (1-2zeta)^(-2) log(1/(h eta))), instead of the previous exponent P+1. In particular for a strictly above-floor target gamma=epsilon-R_infty(delta)>0, choose h with R_infty(delta+h)<=R_infty(delta)+gamma/2 and eta=gamma/2. Right continuity supplies h. This is a genuine dimensional reduction for regret compatibility and the finite-budget upper bound, not a claim of a polynomial-in-m algorithm.

## 2. Exact scalar regret floor

Consider one binary chance variable, no observations, and utility one for guessing its value correctly and zero otherwise. The class is the full margin interval theta in [lambda,1-lambda], 0<lambda<1/2; this satisfies A2 M1-M6, with the edge clause vacuous, and has a richness interval. Put
B=1-2lambda in (0,1), x=2theta-1 in [-B,B], b=1-2zeta>0.
We will use x-loss |x-hat x| in the proofs, then divide all risks by two to obtain the printed theta-loss. The four profile advantages are x,-x,-1,1. Thus an intervention mixture has advantage A x+C with |A|+|C|<=1, and every point of this diamond is available (rational mixtures dense). A common-policy test depends only on the advantage and the action-one probability p. When A=0 or the two models have the same advantage sign there is no conflict. Otherwise by complementing the action if needed, write the advantage as A(x-t), with A>0. For two parameters x1<x2 the conflict occurs at t in (x1,x2), and the largest allowable A is 1/(1+|t|). The exact two-model common regret is therefore
D(x1,x2)=max_{x1<=t<=x2} [(t-x1)(x2-t)/((x2-x1)(1+|t|))].       (12)
At identical models take D=0. The formula follows by equalizing p A(t-x1) and (1-p)A(x2-t); larger A only increases the common regret. It includes all allowed profiles and mixture orientations, not just a chosen segment.

This class obeys the stipulated Lipschitz identification property: evaluating (12) at t=(x1+x2)/2 gives D>= (x2-x1)/(4(1+B)), so theta-distance <=2(1+B)D. The whole class uses the same graph. For fixed length d=x2-x1, write c=(x1+x2)/2 and reflect to c>=0. Pairing the two threshold locations symmetric about c gives
D=max_{0<=z<=d/2} [(d^2/4-z^2)/(d(1+|c-z|))].
This is strictly decreasing as c>=0 increases for fixed d>0: for c2>c1, choose a maximizer z2 at c2; its numerator is positive. If z2<=c1, using z2 at c1 strictly decreases the denominator. Otherwise using z1=c1 at c1 strictly increases the numerator and makes the denominator one (z1 is in range since z2>c1). Thus for any length the least-conflicting intervals are precisely those ending at B or starting at -B (with the sole possible interval at full length). This strict assertion will be essential below.

Set x2=B, x1=a=B-d. The maximum in (12) lies at a nonnegative threshold. Indeed if a<0, the stationary maximum of the negative-side formula, before restricting to that half-interval, is 1-sqrt((1-a)(1-B))>=0, as -B<=a; hence its maximum on the negative part is at zero. On the positive part differentiate the rational function in t; the unconstrained maximizer is sqrt((1+a)(1+B))-1, which lies between a and B, so the maximizing threshold is
t*=max{0,sqrt((1+a)(1+B))-1}.
This is unique for d>0. Substitution gives
D(a,B)=
 (sqrt(1+B)-sqrt(1+a))/(sqrt(1+B)+sqrt(1+a)), if (1+a)(1+B)>=1;
 (-a)B/(B-a), otherwise.
It increases strictly as d grows from 0 to 2B. Define delta0=B/(B+2), delta1=B/2. Inverting gives the largest compatible x-diameter
d(delta)=
 4(1+B)delta/(1+delta)^2, 0<=delta<=delta0;
 B^2/(B-delta), delta0<=delta<=delta1;
 2B, delta>=delta1.                                     (13)

An endpoint pair at D<=delta shares a family, and all intermediate models share that family too: at each task regret is convex in the affine scalar advantage. The general single-graph floor formula gives x-risk r=d(delta)/2, hence the exact theta-risk
F(delta)=R_infty(delta)=d(delta)/4.                      (14)
For 0<delta<delta1, the only pairs of maximum compatible diameter are the two endpoint intervals I_+=[a,B], I_-=[-B,-a], where a=B-d(delta). At delta0 the critical threshold for each is t*=0; below delta0 they have distinct critical thresholds +t* and -t*. Above delta0, write a=-s, where s=B delta/(B-delta) lies in [B/(1+B),B).

## 3. A finite Bernoulli estimator lemma

We record a constructive approximation lemma because treating the policy probability as exactly known would not prove a finite-sample floor-attainment theorem.

Let H(p) be a bounded C^2 function on the real line, constant on each of the two tails outside [0,1] (the two constants may differ). Given L independent observations with mean q=zeta+b p, let K be their sum. Define
T_{L,b}H(p)=E[H((K/L-zeta)/b)].
This is a polynomial in p, with Bernoulli-implementable outputs H((k/L-zeta)/b). Uniformly for b in (0,1], as L b^2 -> infinity, T_{L,b}H tends to H in C^2([0,1]).

Proof. The j-th derivative for j=0,1,2 equals the expectation of H^(j) evaluated at (K_{L-j}+t_1+...+t_j-L zeta)/(Lb), averaged over t_i uniform in [0,1], times (L)_j/L^j, where K_{L-j} is binomial with mean (L-j)q. This follows by differentiating the Bernstein polynomial j times and expressing each finite difference by an integral of the derivative. The argument's mean differs from p by at most j/(Lb) and variance is <=1/(4 Lb^2). The uniform continuity and boundedness of the derivatives, Chebyshev's inequality and (L)_j/L^j->1 give the claim uniformly as Lb^2->infinity.

We can impose finitely many exact interpolation conditions of value and first derivative at distinct interior contacts beta_i while retaining C^2 approximation and the output range up to any prescribed positive slack. Choose smooth functions g_{i,0},g_{i,1} supported near beta_i, with their respective values/slopes giving the identity matrix at the contacts. Then the matrix of these conditions on T_{L,b}g_{i,j} tends to the identity uniformly, hence is invertible for Lb^2 sufficiently large. Add a linear combination of g_{i,j} to H before applying T; solve that finite linear system to make the resulting expectation polynomial match H and H' exactly at the contacts. Its correction coefficients tend to zero uniformly. The polynomial is still implemented by a deterministic function of K, all outputs remain within an arbitrarily small enlargement of H's range, and its C^2 error tends to zero. For a fixed H and fixed tolerance this costs L=O_H(b^-2). All functions and choices may depend on the fixed model-class constants, not on the unknown true x or policy.

## 4. Local floor attainment using a critical query

Fix 0<delta<delta1. For I_+=[a,B] let d=B-a, r=d/2, m0=(a+B)/2>0, t=t*, beta=(B-t)/d. Uniqueness and the above formula give beta in (1/2,1), even when t=0. The maximally scaled threshold query at t has advantage (x-t)/(1+t). Put D0=delta(1+t)=beta(1-beta)d, by (12). For a possible action-one probability p, the parameters x in a slightly enlarged interval [a-u,B] that could produce p are exactly in
L(p)=max{a-u,t-D0/p}, U(p)=min{B,t+D0/(1-p)},           (15)
where division by zero denotes the appropriate infinite endpoint. These are continuous after clipping. At p=beta, L=a,U=B; write L0=t-D0/p,U0=t+D0/(1-p). We have
L0'(beta)=D0/beta^2, U0'(beta)=D0/(1-beta)^2>L0'(beta)>0.

**Local lemma.** For some u>0 there is a finite estimator using O_{B,delta}(b^-2) independent observations of that ONE ideal query which has expected x-error <=r for every x in [a-u,B] and every admissible mean p (and response flips). The output range is strictly inside [a,B].

Proof. Choose w>0 with 2w<r and w<r/2. We construct a C^2 function H taking values in [m0-w/2,m0+w/2], constant near 0 and 1, lying strictly between U-r and L+r except at beta, where H(beta)=m0. Near beta use
H0(p)=L0(p)+r-kappa(p-beta)^2, kappa>0.
It lies below the upper envelope with quadratic slack (L>=L0). To the right of beta the lower envelope is m0 (U=B), and H0-m0 has a strictly positive first derivative at beta. To the left U=U0, and H0-(U0-r) has strictly negative derivative there at beta. Thus on a small deleted neighborhood it lies strictly above the lower envelope with at least linear slack. Make the neighborhood [beta-2v,beta+2v] small enough that H0 stays in the prescribed range.

For p<=beta-v, U<=U0(beta-v)<B, and L>=a-u. For p>=beta+v, L>=L0(beta+v)>a, and U<=B. Choose u>0 sufficiently small that a-u>=-B, 2u<w/2, 2u<B-U0(beta-v), and 2u<L0(beta+v)-a. The constant m0-2u lies strictly between the envelopes on the left, and m0+2u on the right. Smoothly blend H0 with those constants on the two overlapping strips; convex combinations preserve strict feasibility and range. This constructs H. If a-u is needed strictly larger than -B, choose u smaller again.

Apply Section 3 with the contact beta and a sufficiently small C^2 tolerance, and force value H(beta) and slope H0'(beta) exactly. Near beta the approximation error is at most half its C^2 bound times (p-beta)^2 by Taylor integration, so it preserves both envelopes (quadratic slack above, linear slack below). On the complement of that neighborhood strict feasibility has a positive uniform margin by compactness. All implementable outputs lie in [m0-w,m0+w] for sufficiently large Lb^2, strictly inside [a,B]. If x lies in that output interval its pointwise absolute error is at most 2w<r. If x is outside it, expected absolute error is the absolute difference of x and the expectation polynomial; by the two envelope inequalities and (15) it is <=r. This proves the local lemma. Reflection using the negation profile yields the corresponding estimator for [-B,-a+u].

If the critical threshold is irrational, the ideal mixture is not itself an A2 rational query. For a nearby rational mixture at L1 distance hq, the actual admissible mean has regret <=delta+hq at the ideal task. Mix that scalar policy with an optimal ideal policy in proportion hq/(delta+hq) to obtain an admissible ideal mean; its difference is <=hq/(delta+hq). Coupling L Bernoulli observations, the expected x-loss difference is at most 2B L hq/(delta+hq). We can make this arbitrarily small without increasing the query count. The local exact guarantee is for the ideal query; in the first phase we only need strictly above-floor precision and use a sufficiently close rational query. At t=0 the ideal query is the identity profile itself.

## 5. Sharp upper rate above the floor for the scalar class

For 0<delta<delta1 use a fixed coarse finite task grid and the repeated estimation/consistency procedure of the companion note. Its mesh and policy-mean error can be chosen small enough, depending only on B,delta, so every candidate set has endpoints x1,x2 with D(x1,x2)<=delta+h0. There exists h0>0 such that any such interval of length greater than d must be contained in [a-u,B] or [-B,-a+u]. Otherwise a sequence h0->0 and counterexample intervals has a subsequence converging to a pair with D<=delta and length >=d. By strict uniqueness in Section 2 it is I_+ or I_-. The strictly enlarged interval would eventually contain that sequence, a contradiction.

Choose this fixed grid and enough samples so the good event (true model in candidate set) has probability at least 1-eta. If its candidate interval is contained in one enlarged critical interval, run the local estimator of Section 4 with fresh observations; otherwise output its midrange, with error <=r because its diameter is <=d. Use a fallback if the set is empty. Conditional on the good transcript, every future policy is still subject to its same per-task regret bound, and fresh samples are conditionally independent. Thus conditional x-risk <=r plus arbitrarily small rational-query approximation slack. On the bad event it is <=2B. Given theta-risk tolerance F(delta)+gamma, allocate slack and eta proportional to gamma. The finite grid has size independent of gamma and b, and Hoeffding needs O_{B,delta}(b^-2 log(1/gamma)) observations; the local stage needs O_{B,delta}(b^-2). Therefore
N(F(delta)+gamma,delta,zeta) <= C_{B,delta} b^-2 (1+log(1/gamma))     (16)
for sufficiently small positive gamma, uniformly over zeta<1/2. This bound applies in both positive-regret phases; the next two sections distinguish them sharply.

## 6. Logarithmic lower bound in the first positive-regret phase

Assume 0<delta<delta0, so t*>0. We prove a quantitative lower bound on the infimum risk of EVERY randomized adaptive N-query strategy:
R_N(delta,zeta)>=F(delta)+c_{B,delta} exp[-C_{B,delta} b^2 N].      (17)
In particular no finite-budget infimum equals the floor. This is stronger than a lower bound valid only for a particular algorithm or for a pair separated from the floor.

For a task q (any mixture), let P_+(q),P_-(q) be the two closed probability intervals of common admissible policies for I_+,I_- respectively. They are nonempty. For each pair the lower bound is the maximum of zero and the values 1-delta/d_x for positive advantages d_x; the upper bound the minimum of one and delta/(-d_x) for negative advantages. At zero advantage the respective bounds extend continuously by zero and one. Hence interval endpoints and widths w_+,w_- are continuous on the compact simplex. A width is zero precisely when the two models have strictly conflicting advantages and their harmonic overlap equals delta. By uniqueness of the maximizing threshold and scaling in (12), plus width zero requires threshold t*, minus width zero requires threshold -t*. These are disjoint tasks since t*>0, even allowing either slope sign. Thus tau=min_q max(w_+,w_-)>0.

Let p^+_0(q),p^-_0(q) be the two interval midpoints. Define a bridge p^*(q) to equal the midpoint of the narrower interval (choose a fixed tie rule). For each sign define a family with means p^i_z(q)=p^i_0(q)+z(p^*(q)-p^i_0(q)). For real z in [0,c], c=min(1/2,tau/2)>0, the family is admissible for the two endpoints of I_i: it stays fixed for the narrower interval, and in the wider interval displacement <=c<=width/2. At z=1 the two families agree everywhere. All are valid probability families for 0<=z<=1, but admissibility beyond c is not assumed.

Clip the estimator's x-output X to [-B,B], which cannot increase risk. Suppose its worst x-risk is r+g. For either pair, each shared family gives the same law of X under both endpoint parameters. The two endpoint risk inequalities imply |E X-m_i|<=g, where m_+=m0=(a+B)/2>0, m_-=-m0. Thus, for the polynomial H_i(z)=E_{p^i_z} X-m_i,
|H_i(z)|<=g on [0,c], and at least one |H_i(1)|>=m0 since the bridge law is common. For an arbitrary adaptive randomized strategy H_i really is a polynomial of degree <=N: fixing the analyst's random coins yields a finite binary tree with leaf outputs, whose transcript weights are products of N affine corrupted means or complements. Integration over the coins preserves this finite degree (coefficients uniformly bounded at fixed N). We may extend to complex z by the same products.

For any degree-k polynomial Q, Lagrange interpolation on nodes c j/k, 0<=j<=k, gives
|Q(1)|<=A^k sup_[0,c]|Q|, A=2e/c,
with the degree-zero case understood. Indeed the sum of absolute basis coefficients at one is <=(k/c)^k 2^k/k!<=A^k. Applying this directly to H_i yields g>=m0 A^-N. To get the uniform independent-flip factor b^-2 in the rate, improve the exponent as follows.

Choose R=4A and b0=1/(4(R+1/2)). When b>=b0 the direct bound gives g>=m0 exp[-(log A)b0^-2 b^2 N]. When b<b0, on the complex disk |z|<=R any corrupted query mean q_z=zeta+b p^i_z has real part in [1/4,3/4] and imaginary part bounded by bR. Hence |q_z|+|1-q_z|<=1+4b^2 R^2, using sqrt(t^2+y^2)<=t+y^2/(2t) for t>0. At each node the sum of absolute complex weights of its children is bounded by that factor times the parent's absolute weight, so the entire tree, and then the randomized strategy, has
|H_i(z)|<=2B exp(4R^2 b^2 N).
Cauchy's coefficient bound for this polynomial gives a Taylor truncation Q_k of degree at most k with error on |z|<=1 at most
E_k=2B exp(4R^2 b^2 N) R^{-(k+1)}/(1-1/R).
Consequently |H_i(1)|<=A^k g+(A^k+1)E_k. Choose
k=ceil[(4R^2 b^2 N+log(16B/m0))/log(R/A)].
Then (A^k+1)E_k<=m0/2 (indeed A>=1,R>=4). Applying this to the sign with |H_i(1)|>=m0 proves g>= (m0/2) A^-k, which is at least c'_{B,delta} exp(-C'_{B,delta} b^2 N). This bound holds for every strategy, not just finite mixtures of strategies. Divide x-risk by two to obtain (17). The proof uses the two distinct zero-width task sets and polynomial/analytic continuation of finite experiments; it does not require the two ambiguous parameter intervals to be disjoint.

Combining (16) and (17), for each fixed 0<delta<delta0 and sufficiently small gamma>0, uniformly for 0<=zeta<1/2,
N(F(delta)+gamma,delta,zeta)=Theta_{B,delta}(b^-2 log(1/gamma)).
At epsilon=F(delta), N=infinity. Constants are not uniform as delta approaches the transition or zero. This is a sharp near-floor rate for an entire positive-dimensional O2 class, not the earlier two-point testing result.

## 7. Finite exact attainment in the second positive-regret phase

Now delta0<=delta<delta1. Write s=B delta/(B-delta) and a=-s. We have s>=B/(1+B)>B/2 (since B<1), r=(B+s)/2, m0=(B-s)/2. Query only the identity intervention, with advantage x. Given its action-one probability p, all feasible parameters lie in
L(p)=max(-B,-delta/p), U(p)=min(B,delta/(1-p)).
The interval width is at most d=B+s, with equality exactly at beta_-=delta/B=s/(B+s) and beta_+=1-delta/B=B/(B+s). To see this, for p<=beta_- we have L=-B and U increases to s; for p>=beta_+ use reflection. Between the two contacts the width is delta/[p(1-p)] and the concavity of p(1-p) proves the strict bound except at the endpoints. Thus this ONE task already has the correct maximum possible ambiguity width.

We construct a finite-sample estimator that attains it, not just an estimator given the exact probability p. Choose w>0 so that m0+w<s and 2(m0+w)<r; this is possible since s>B/3. We construct H in [-m0-w/2,m0+w/2] with H strictly between U-r and L+r except the two contacts where H(beta_+)=m0 and H(beta_-)=-m0. Near beta_+ choose
H_+(p)=-delta/p+r-kappa(p-beta_+)^2.
The proof of the local lemma gives quadratic slack below the upper envelope and linear slack above the lower envelope near beta_+ (beta_+>1/2). Near beta_- use H_-(p)=-H_+(1-p), reversing the envelopes. Away from these neighborhoods the envelopes have strict separation, and U-r<=m0 and L+r>=-m0. Thus the midpoint of the intersection of [U-r,L+r] with [-m0-w/4,m0+w/4] is continuous and strictly feasible away from the two contacts. On the compact complement of small contact neighborhoods it has positive slack. Approximate this continuous midpoint there by a smooth function with sufficiently small uniform error (extend continuously and convolve with a smooth compactly supported mollifier); join to the local functions by smooth cutoffs in the overlaps, where both are strictly feasible. Near p=0 and 1 replace by interior feasible constants and smooth blends using continuity. By choosing the contact neighborhoods small, all functions and blends stay in [-m0-w/2,m0+w/2]. This yields a bounded C^2 H constant near the endpoints and extended constantly to the real tails.

Apply Section 3 matching value and slope at BOTH contacts. For Lb^2 sufficiently large the expectation polynomial remains between the envelopes: near a contact the exact interpolation and small C^2 error preserve the quadratic and linear slacks as in the local lemma, and away the strict margin is uniform. All outputs lie in [-m0-w,m0+w]. For x inside this output interval the pointwise error is <=2(m0+w)<r, and for x outside it the expected absolute error is controlled by the expectation envelopes. Thus for every x and every admissible policy mean the expected error is <=r. This is a valid finite strategy using only repetitions of the identity profile (rational, no query approximation). Its expected theta-risk is <=F(delta), hence exactly F(delta) by the floor lower bound.

For fixed B,delta in this phase, the required sample size is O_{B,delta}(b^-2), even at exact epsilon=F(delta). A matching Omega_{B,delta}(b^-2) lower bound holds there and for sufficiently small above-floor slack. Use the two endpoint models x=+B,-B; for each choose the policy that plays an optimal deterministic action with probability 1-delta and the other action with probability delta (choose either at a tie). Their regret is <=delta at all tasks because |advantage|<=1. All corrupted means are in [q0,1-q0], q0=zeta+b delta. The KL divergence between any two such Bernoulli means is at most (1-2q0) log((1-q0)/q0)<=C_delta b^2. By the chain rule for adaptive experiments the transcript divergence is <=C_delta N b^2. If risk theta is at most F(delta)+gamma<B/2 by a fixed positive margin, the endpoint triangle inequality integrated against the common part of the transcript laws forces total variation at least 1-2(F(delta)+gamma)/B>0. Pinsker's inequality then gives N>=c_{B,delta} b^-2. Thus
N(F(delta)+gamma,delta,zeta)=Theta_{B,delta}(b^-2)
for gamma>=0 sufficiently small, including exactly zero. If delta>=delta1, the constant center theta=1/2 attains the floor with zero queries. If delta=0, the general robust logarithmic rate of the companion note applies as epsilon->0.

The attainability transition occurs exactly at delta0=B/(B+2), not at the larger saturation threshold delta1=B/2. Below delta0 the exact floor is impossible at every finite budget; at and above delta0 it is reached by finitely many repeated samples. This distinction concerns the original EXPECTED metric loss, not a high-probability guarantee of error <=F.

## 8. An explicit exact finite estimator at the transition

For B=1/2, delta=1/5=delta0, zeta=0, use the identity query 31 times. Let p be its unknown mean and K its success count. The estimator's x-output h_K is
h_0=...=h_13=A, h_14=h_15=C,
h_{31-j}=-h_j for j<=15.
Let b_j(p)=binom(31,j)p^j(1-p)^(31-j),
U(p)=sum_{j=0}^{13}(b_j-b_{31-j}), V(p)=sum_{j=14}^{15}(b_j-b_{31-j}).
Set (A,C) to the exact rational solution of the two linear equations
A U(3/5)+C V(3/5)=1/12,
A U'(3/5)+C V'(3/5)=5/9.
Explicitly
A=-4820525646209716796875/42304571198113913946132,
C=-898125661615337387733161449432373046875/8791231252453230495336293875429188845568.
The expectation f=A U+C V is antisymmetric under p->1-p. Since -1/5<A<C<0 the Bernstein outputs are nondecreasing, and f is nondecreasing. The output range [-1/5,1/5] has width 2/5<r=5/12. We need f<=L+r, the lower envelope then follows by reflection. For p<=2/5, L=-1/2, and monotonicity gives f(p)<=f(2/5)=-1/12=L+r. For p>=2/5 it suffices that (5/12-f(p))*p-1/5>=0. Its exact factorization is
(5/12-f(p))*p-1/5=(p-2/5)(p-3/5)^2 Q(p).
The degree-29 polynomial Q, on [2/5,1], has all Bernstein coefficients strictly positive; the smallest is 45265258125503103035975/42304571198113913946132>0. This is checked by substituting p=2/5+3z/5 and converting monomials to degree-29 Bernstein basis via z^j=sum_{k>=j} binom(k,j)/binom(29,j) B_{k,29}(z). Hence the envelope inequalities hold for ALL real p in [0,1]. By the output-range argument in Section 7, the estimator has x-risk <=5/12, hence theta-risk exactly 5/24. No numerical optimizer is used in the certificate. The output estimate is (1+h_K)/2. The proof does not claim 31 is the smallest budget.

## 9. Scope

The general O2 compatibility, corrected floor, and main robust-region rate remain as in the companion. The sparse witness theorem improves the arbitrary-class upper bound in the critical region. The new scalar result supplies a genuine closed-form phase diagram and matching near-floor rates, including exact boundary attainability and independent corruption. In the general multivariable case a sharp near-floor rate remains dependent on class geometry and is not settled here; the earlier finite matrix-game limit remains the general exact characterization. No end-to-end Lean certificate, independent referee review, or universal novelty claim. The 31-query example is supported by an exact rational replay, not evidence standing in for the classical proof.
