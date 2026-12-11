# O2: sampled causal tomography, exact minimax floor, and finite-budget risk

Independent AI-assisted classical candidate, 2026-12-11. Base 237b63f2b450aa5d2ede93666bc26e4337ce94e4. [Original MAIS-O2](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O2.md), [A2 definitions and Problems 4.3, 4.5](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex). We use the printed worst-case EXPECTED error, allow randomized estimators and adaptive rational intervention mixtures, and take the compact semialgebraic class N of Problem 4.3 as input. N satisfies the assumed identification modulus for small regret, and includes a full-dimensional parameter box of side rho for at least one graph. We do not assume the separate, problematic uniform polynomial-margin statement O24; see [issues 7 and 31](https://github.com/Math-for-AI-Safety/MAIS/issues/31). The existing O34 overlap calculation by Rob Sneiderman [issue 4](https://github.com/Math-for-AI-Safety/MAIS/issues/4) and the O35 two-point study by Benjamin Haslam [issue 51](https://github.com/Math-for-AI-Safety/MAIS/issues/51) are credited. We extend the overlap approach to arbitrary masks, multiple candidate models and actual randomized minimax risk.

Main results: (i) the printed identified-set diameter is not generally the impossibility threshold; we give the exact unlimited-query risk, a finite-tuple formula and a counterexample to the printed implication; (ii) matching logarithmic sample complexity at zero regret and throughout an explicit robust region, with matching dependence on independent response flips; (iii) a finite upper bound for every accuracy strictly above the exact regret floor, including the transition regime; (iv) a constructive exact limiting formula for the risk at EVERY finite budget, with computable two-sided error bounds at positive regret by finite matrix games on explicit algebraic data. The last formula is not a claim of an expanded closed-form rate near every possible floor boundary, and finite stopping at exact equality is not asserted. No Lean or external acceptance yet.

## 1. Setup

Write P=4^m for the number of profiles and q for their mixture in the P-simplex. A task consists of q and a mask B subset O, with vector of possible observations w. Let d_M(q,B)_w=Delta_M^B(q,w) be the A2 behavioral transform. Each is affine in q, and for any task sum_w |d_M(q,B)_w|<=1 since |g|<=1. Let p=(p_w) be the action-one probabilities of the policy at this task. Then its regret is exactly

r_M(q,B,p)=sum_w [(d_M(q,B)_w)_+ - p_w d_M(q,B)_w].     (1)

All entries of the transform at deterministic profiles are explicit polynomials in the CPT parameters for each graph. The regret is convex and piecewise affine in p. In q it is Lipschitz:
|r_M(q,B,p)-r_M(q',B,p)| <= ||q-q'||_1.
In p it is 1-Lipschitz for sup distance. For the first bound use r_M=max_{a in [0,1]^s}(a-p).d_M; the sum of absolute differences of the transform entries is bounded by ||q-q'||_1. Both estimates hold for all models, masks and tasks, including ties.

Nature chooses M in N and a precommitted admissible family of policies with regret <=delta at every task. Queries have rational weights. The Bernoulli answer means after independent flips at rate zeta are zeta+(1-2zeta)p_w. Conditional independence is exactly the A2 convention. Put b=1-2zeta>0. Define R_N(delta,zeta) as the infimum of worst-case expected error at budget N, and N(epsilon,delta,zeta)=min{N>=0:R_N(delta,zeta)<=epsilon}, with infinity for an empty set. This uses the agenda's infimum-of-risk convention (an infimum need not be achieved by a finite query strategy). A correct graph has entrywise sup-norm table error, an incorrect graph error one. Output estimates need only specify a graph and valid CPTs; the agenda does not require the estimate to lie in N. Clipping table entries to [0,1] never worsens risk. If estimates were instead constrained to N, some center formulas below would need modification.

## 2. Exact compatibility, with all observation masks and any finite number of models

For a finite list C=(M_1,...,M_t), define

J_C(q,B)=min_{p in [0,1]^{2^|B|}} max_i r_{M_i}(q,B,p),
D(C)=max_{B subset O, q in simplex} J_C(q,B).

At a fixed task this is a finite LP with a shared policy vector and one epigraph variable. Its dual, by the finite LP/minimax theorem, is

J_C(q,B)=max_{alpha in simplex_t}
  [sum_i alpha_i sum_w (d_iw)_+ - sum_w (sum_i alpha_i d_iw)_+].   (2)

Indeed max_i can be expressed as a maximum over simplex weights, interchange min and max of the bilinear form by the compact finite-dimensional minimax theorem, and minimize independently in each p_w. In particular for two models and no observations it reduces to the O34 expression |xy|/(|x|+|y|) for opposite advantages x,y, and zero for the same sign.

The list C admits a single delta-admissible policy family iff D(C)<=delta. Necessity is (1). For sufficiency choose any minimizing shared policy at each task (one may choose the unique minimum Euclidean-norm optimal p to make a definite selection). There is no cross-task regularity constraint on the family. J_C is continuous jointly in the models and mixture: it is a minimum of a jointly continuous function over a fixed compact cube. Its maximum over the compact simplex and finite masks is continuous. Thus testing rational mixtures is equivalent to testing all real mixtures, including at equality.

This reduces the infinite family quantifier to a finite algebraic relation. For algebraic utility and semialgebraic class coefficients, compatibility of a given tuple is a real quantifier-elimination test: for every mask and q in the simplex there exists p in the unit cube satisfying the t polynomial piecewise-affine regret inequalities. The max/positive parts can be encoded by finite sign cells. Alternatively, in (2) maximize over q and alpha and test D<=delta. By Caratheodory in dimension t*2^|B|, a mixture with support <=t*2^|B|+1 profiles suffices to represent its full array of advantages for the list, so larger support sizes are not needed for the compatibility check. No assertion of polynomial computational complexity in m is made.

Define the class-restricted identified-set diameter phi_N(delta)=max{e(M,M'):D(M,M')<=delta}. The printed phi uses the ambient margin class; it can be larger than the restricted quantity. Both are exact finite semialgebraic optimizations when the class data are algebraic. This generalizes the pair overlap calculation of O34 from a single observation-free two-variable model to arbitrary finite masks; the underlying two-model harmonic expression is not new.

## 3. Exact regret floor for randomized expected loss

For a nonempty compact set C of models, let G_1,...,G_s be its distinct graphs. Let d_i be the sup-norm diameter of the tables of models in C with graph G_i, and set a_i=d_i/2. Then a_i<=1/2. The exact risk of an estimator that knows only that M belongs to C and has no further informative observation is

r(C)=1-1/(sum_i 1/(1-a_i)).                            (3)

Proof. Suppose the estimate names graph G_i with probability p_i. Conditional on this graph the expectation of its output table vector is a valid vector in [0,1]^{K(G_i)}, and Jensen bounds the worst conditional expected table error below by the radius of this graph's table set. In sup norm that radius equals d_i/2: it is attained by the coordinatewise midranges of the table extrema and no smaller radius is possible by the triangle inequality on a diameter pair. Hence the maximum expected loss on graph G_i is at least 1-p_i(1-a_i). Outputting graphs not in the set cannot improve the bound. Optimizing probabilities gives p_i=(1-a_i)^(-1)/sum_j(1-a_j)^(-1); all these graph risks equal the value (3), which is achieved by those graph probabilities and deterministic midrange table estimates. This proves equality. The same proof applies to finite C, and duplicate models can be used when a_i=0.

Define

R_infty(delta)=max r(C),                               (4)

where C ranges over finite lists containing at most TWO models per graph, and D(C)<=delta. To evaluate (4), enumerate the nonempty subsets of compatible DAGs, take two models from N per chosen graph (repetitions allowed), impose compatibility from Section 2, and maximize (3) with d_i equal to that pair's distance. This is a finite semialgebraic optimization, with algebraic value for algebraic inputs, since all domains are compact and denominators 1-a_i stay positive. Pairwise compatibility alone is not used for multi-model sets: all the models must have ONE shared policy family.

To see that (4) equals the worst radius over all possible common policy families, fix a family Pi. Its compatible models in N form a compact set (intersection of closed regret conditions at each task). In each graph choose a diameter pair, which exists by compactness. The chosen list has the same value (3), and admits the same family. Conversely each list in (4) admits such a family. This proves the equivalence. Compactness of the tuple domains and continuity of D(C) show R_infty is nondecreasing and right-continuous in delta: a sequence of maximizing feasible lists at delta_j decreasing to delta has a subsequence with the same graph set and converging tables, and its limit is feasible at delta. It is semialgebraic as a function of delta under algebraic class data.

Every finite-budget risk is >=R_infty(delta). Indeed for any compatible list choose a shared family. Under all its models every transcript, including arbitrary randomized adaptive queries and response flips, has the same distribution. The estimator therefore has the same distribution under all the models, so (3) gives the lower bound.

This floor is attainable as an infimum over finite budgets, uniformly for every fixed delta and zeta<1/2. Here is an explicit finite-sample procedure. For h>0 choose integer J>=6P/h, and query every observation of every mask at every mixture with weights multiples of 1/J. Their number is
A_J=3^|O| binom(J+P-1,P-1).
The L1 mesh size of this mixture grid is <=2P/J<=h/3, by rounding the first P-1 coordinates down and giving the remainder to the last coordinate. At every query take
T>=ceil(9/(2 b^2 h^2) log(2 A_J/eta))
independent answers. Unflip the empirical mean by subtracting zeta and dividing by b, then clip to [0,1]. Hoeffding and the union bound show that all the resulting policy coordinates have error <=h/3 with probability >=1-eta. Let C_hat be the models in N whose regret at each grid task, evaluated at the estimated policy vector, is <=delta+h/3. On the good event the true model belongs to this compact set. Every model in C_hat shares the same estimated policy at the grid tasks; use the nearest grid policy on each other task. The L1 regret bound yields a common family admissible at level delta+2h/3<=delta+h. Output the randomized center (3) of C_hat, or any fallback estimate if empty. Conditional on every good transcript its risk against the actual model is <=R_infty(delta+h). The bad event costs at most one. Thus

R_{A_J T}(delta,zeta) <= R_infty(delta+h)+eta.           (5)

It follows by right continuity that lim_{N->infty} R_N(delta,zeta)=R_infty(delta), independent of the response-flip level as long as zeta<1/2. For every epsilon>R_infty(delta), choose h with R_infty(delta+h)<epsilon, and eta<epsilon-R_infty(delta+h). The explicit budget (5) suffices. For epsilon<R_infty(delta) all budgets are impossible. At exact equality, finite attainment depends on the class and is not presumed. For algebraic inputs h can be selected by testing a decreasing rational sequence via the finite formula (4); this terminates under strict inequality. The semialgebraic one-sided modulus of the floor also yields a class-dependent power bound on the needed mesh as the strict gap shrinks, not a claimed universal small exponent.

Relation to the printed diameter: always R_infty(delta)>=phi_N(delta)/2 by a compatible pair and the triangle inequality. In the absence of any compatible cross-graph pair, every compatible set has a single graph, so R_infty(delta)=phi_N(delta)/2 exactly. With compatible cross-graph pairs the diameter is one but (3) generally gives a smaller floor. Thus the printed assertion that any accuracy below phi is impossible is false under expected error and randomized estimators.

**Explicit counterexample satisfying the O2 class hypotheses.** Take m=1, no observations, utility for guessing the single binary variable correctly, lambda=3/8, N the full margin interval theta in [3/8,5/8], one graph and K=1. All six applicable margin clauses hold, and the interval supplies the richness box. The profile advantages are (2theta-1,-1,1,1-2theta). For theta_1<theta_2 write d=theta_2-theta_1. Mixing the identity profile with weight 4/5 and the hard profiles for the remaining 1/5 can set the average of the two advantages to zero (the necessary hard-anchor average is -4(theta_1+theta_2-1), in [-1,1]). The two advantages are then +/-4d/5. By the two-model overlap calculation, D>=2d/5. Thus the assumed identification and regret Lipschitz modulus holds, including on the whole margin class, with constant 5/2. Irrational weights may be approximated by rational ones by continuity.

Conversely at every task the difference of the two endpoint advantages has magnitude <=1/2. If the signs agree they share an optimal action, otherwise the harmonic overlap is <=1/8 by xy/(x+y)<=(x+y)/4 for positive x,y. Hence at delta=1/8 both endpoints admit a common family. All intermediate theta share it as well because regret at a fixed policy is convex in the scalar advantage and the advantage is affine in theta. The printed diameter is 1/4, whereas the true floor is 1/8. The constant estimate theta=1/2 achieves it with ZERO queries, for every zeta. For instance epsilon=3/16 is strictly below the printed phi yet is attainable without any observations. This is not the earlier collision on a nonidentifiable class; the example satisfies the exact identification and Lipschitz hypotheses explicitly.

## 4. Matching sample rates in the robust region

We give matching upper and lower orders including zero regret, avoiding a log-log factor from a naive union bound over binary search levels.

### 4.1. Recover the transform from bounded-error comparisons

Let A=4^m*3^|O| count all deterministic-profile transform coordinates over masks and observations. This constant is exponential in the number of chance variables; no polynomial-in-m assertion follows. Write T(M) for that finite vector.

Suppose the assumed O25/O2 Lipschitz modulus is e(M,M')<=L delta for pairs in N sharing a delta-admissible family, for 0<=delta<=delta_0, with delta_0>0. Then
e(M,M')<=L_T ||T(M)-T(M')||_infty,
L_T=2^|O| max{L,1/delta_0,1}.                         (6)

Indeed a family optimal for M gives regret for M' at most 2^|O| times the transform sup-norm difference, by (1) and the opposite-sign bound. If this is <=delta_0 apply the assumed modulus, otherwise use e<=1. If the input assumption already supplies an inverse Lipschitz transform modulus, use it directly.

Fix a profile, mask B and observation w, and write x0 in [-1,1] for its unknown advantage. By M3 there are two hard profiles compatible with w giving known advantages g_-<=-lambda and g_+>=lambda. Choose a rational alpha in [lambda/4,lambda/2]. For every desired comparison threshold x in [-1,1], mixing the original profile with weight alpha and the two hard profiles with total weight 1-alpha can set the target advantage to alpha(x0-x): the required mean of the hard profiles is -alpha x/(1-alpha) in [-lambda,lambda]. Round the internal mixing weight to a rational so that the achieved advantage differs by <=alpha h/32, where h is a desired transform precision. This uses only known utilities; weights may have large bit length but O2 counts queries, not bit cost.

Fix h<=1 with h>=128 delta/alpha (the inequality is vacuous for delta=0). At any threshold x with |x-x0|>=h/8, the actual task advantage has the desired sign and magnitude >=3 alpha h/32. Since the regret at this observation is a nonnegative term of (1), any admissible policy's probability of the wrong action is <=delta/(3 alpha h/32)<=1/12. With response flips, each answer's correct-sign probability is >=1/2+b/3. The error bound is uniform over all admissible families and over previously observed answers. Repeating a comparison
B0=ceil(9/(2b^2) log 12)
times and using majority reduces its conditional failure probability to at most 1/12 by Hoeffding (ties may be declared arbitrarily).

There can be arbitrary behavior inside the indifference region; a stochastic monotone policy is NOT assumed. To handle it, partition [-1,1] by three grids of spacing h with shifts 0,h/3,2h/3, using only cuts strictly between the endpoints. Take h rational, and truncate the outermost cells at -1 and 1. The combined cuts are separated by at least h/3. At most one of the three grids has an interior cut at distance <h/8 from x0. On each of the other two grids all comparisons have the uniform error guarantee; we call those grids good. This handles exact ties, arbitrary tie-breaking, and the adversarial stochastic band.

### 4.2. Noisy binary search by a backtracking walk

Here is an elementary proof of the required high-confidence search bound. For a good grid build a balanced binary tree whose leaves are its cells; maximum leaf depth D<=ceil(log2(ceil(2/h)+2)). Append a chain of length T+1 below each leaf. At each step verify that the target is inside the current node's interval by comparisons at its finite left and right interior boundaries (outer endpoints need no tests). If verification fails, go to the parent (stay at root if none). If verified, at an internal node compare at its splitting threshold and take the indicated child; at a leaf or its chain advance one step down the chain. All comparisons use the preceding majority block. Chains use the leaf interval for their tests. Each step uses at most 3 B0 observations. After T steps output the cell midpoint if at a leaf or its chain, any value if still at an internal node.

Let the true path be the root-to-correct-leaf path and its continuation along the chain. For a visited node define progress = 2*(depth of its deepest common ancestor with the true path) - depth of the node (on the true path use the node itself). If all at most three comparisons at a step are correct, progress increases by one: on the true path one advances, and off it at least one boundary test fails so one moves up. On every step progress decreases by at most one. Conditional probability of a good step is at least 3/4. The conditional Hoeffding bound (iterate the exponential-moment bound for Bernoulli indicators) gives probability <=exp(-T/32) of fewer than 5T/8 good steps. On the complementary event progress >=T/4. If T>=4D, progress >=D implies that the walk is at the correct leaf or its chain; no off-path node and no earlier true-path node can have that progress. Therefore
T=ceil(max{4D,32 log(1/f)})
suffices for failure probability <=f, using <=3B0 T observations.

Run this search on the three grids and take the median estimate. With probability >=1-3f the good grids both return their correct cells, hence the median error is <=h even if the third search has arbitrary behavior. The same conditional argument allows running all coordinates sequentially. This proves a robust logarithmic search without treating a near-tie probability as an exact sign.

### 4.3. Table recovery and information lower bound

For a requested 0<epsilon<1, choose rational h in [epsilon/(8L_T),epsilon/(4L_T)], and f=epsilon/(6A). The condition
epsilon >= 1024 L_T delta/alpha                       (7)
ensures h>=128 delta/alpha. Estimate all A coordinates by the preceding searches. With probability >=1-epsilon/2 all errors are <=h. Choose a model in N minimizing sup-norm distance of its transform to the estimated vector (compactness ensures attainment; approximate minimization with small extra slack also suffices). The selected model's transform error from truth is <=2h, so (6) bounds its table/graph error by epsilon/2 on the good event; the bad event costs at most one. In total expected error <=epsilon.

The explicit observation budget is at most 9 A B0 ceil(max{4D,32 log(6A/epsilon)}). In particular it is O_class((log(1/epsilon)+1)/b^2), uniformly for delta obeying (7). This treats switching-surface localization and stochastic sampling separately: depth logarithmic in transform precision, constant-error comparisons repeated with cost of order b^-2, and an unavoidable comparison band of order delta/alpha. An exact probability oracle is not presumed.

For the lower bound take the full-dimensional table box of side rho in the richness hypothesis (dimension K0>=1). For epsilon sufficiently small relative to rho, choose a packing with separation >=8epsilon and size at least (rho/(8epsilon))^{K0} (integer grid, use floor if needed). Put the uniform prior on these models and choose precommitted exact optimal deterministic families, including deterministic tie rules; these are admissible at every delta. Any estimator with expected risk <=epsilon decodes a nearest packing point with error probability <=1/4 by Markov, since an error requires distance >=4epsilon. Fano (the same packing principle as A2 Remark 3.3) gives
N >= [(3/4) log2(packing size)-1]/[1-H2(zeta)].
Adaptive queries and estimator randomization do not evade the bound: condition on the internal random seed and previous transcript; each output passes through a binary symmetric channel with capacity <=1-H2(zeta), so the chain rule gives that information ceiling per step. For 0<=zeta<1/2, 1-H2(zeta) is comparable to b^2 with absolute factors, for example b^2/(2 log 2)<=1-H2(zeta)<=b^2 by the nonnegative even-power expansion of the entropy deficit. Thus for sufficiently small epsilon, throughout (7), including all delta=0,

N(epsilon,delta,zeta)=Theta_class(log(1/epsilon)/(1-H2(zeta)))
                    =Theta_class(log(1/epsilon)/b^2).   (8)

The allowed class-dependent constants include the diagram and richness parameters. This is not a dimension-uniform polynomial K bound for O25/O26, and the near-floor transition is not reduced to (8).

## 5. Entire transition: explicit finite-budget minimax computation

We now give an exact limiting value rule, with explicit two-sided error for positive regret, rather than extrapolating the robust-region formula to the boundary. It applies to arbitrary positive delta and every integer budget N, even when epsilon equals the floor. The number of operations can be enormous; this is an information-complexity result and a constructive characterization, not an efficient query-planning implementation.

Let Q_J be the finite mixture grid of Section 3, including all masks and observation values. Its mesh bound is h_J=2P/J. Denote by R_N^J the minimax risk when all queries must be in Q_J. We claim

R_N^J - N h_J/(delta+h_J) <= R_N <= R_N^J,  delta>0.  (9)

The upper inequality is immediate by restriction. To prove the other, take ANY nature choice on the grid, with one policy vector per grid mixture and mask, satisfying the task regret bound delta. Extend it to a valid precommitted family on all rational tasks: at a task outside the grid use the policy of the nearest grid mixture for the same mask, which has regret <=delta+h_J by (1). Mix it with an exact optimal policy at the actual task with mixing proportion t=h_J/(delta+h_J) on the optimal policy. Regret is affine in the policy, so the extended policy has regret <=(1-t)(delta+h_J)=delta. At grid tasks leave the given policy unchanged. Each coordinate probability at a non-grid query differs from its nearest grid policy by at most t; after flips the difference is at most b t<=t. This is an admissible extension of every possible grid nature, not an assumption that nature's unknown original policy is continuous.

Simulate any full-query strategy internally, sending nearest grid queries and feeding their answers to the internal strategy. Couple its transcript to the full strategy against the extended family, using identical analyst randomness and conditionally coupled Bernoulli responses until the first discrepancy. Conditional discrepancy probability each step is <=t; hence the probability of any discrepancy is <=Nt. The final loss is in [0,1], so the risk difference is <=Nt, for every grid nature. Taking the infimum of the full strategy risks proves (9). This is why the arbitrary discontinuity of policies across tasks does not obstruct a uniform finite approximation when delta>0.

For any rational mesh v>0, do the following finite construction:
1. For each graph in N, use nature variables consisting of its table coordinates and all policy probabilities of all grid tasks. They lie in a compact semialgebraic set defined by N, unit boxes, and the regret inequalities (1). Partition their boxes with side at most v, separately by graph. For every nonempty intersection with the nature set, choose one exact algebraic representative by real quantifier elimination and sample-point construction.
2. Use a finite output set consisting of every graph and all valid table vectors on a grid in [0,1] with sup-norm mesh <=v. (If estimates are allowed only compatible DAGs, include all compatible ones.) Every valid estimate can be rounded with loss change <=v.
3. Enumerate every deterministic depth-N binary decision tree whose internal nodes query Q_J and whose leaves output one of those finite estimates. All adaptive query choices are included, as well as repetitions. Randomized strategies are exactly mixtures of these finite trees for this restricted output/query problem.
4. Form the finite payoff matrix between trees and nature representatives. For each pair, its entry is the sum over binary transcripts of the terminal loss times the product of Bernoulli response probabilities along the path; use means zeta+b p_w. Compute its minimax value V_{N,J,v} by the finite matrix game LP.

For explicit algebraic input data (utility, class, delta, zeta), every representative and payoff and the game value are exactly algebraic, and each operation is finite. For an arbitrary semialgebraic class with noncomputable real coefficients, this is a mathematical characterization relative to exact coefficient/feasibility data, not a claim of computability from unspecified real oracles.

The representatives suffice with a uniform approximation bound. For two nature choices within v in the same graph box, the parameter loss changes by at most v for a fixed output, and their transcripts for any fixed adaptive tree can be coupled with mismatch probability <=Nv, by conditional Bernoulli coupling. Thus the absolute payoff change for every tree, and hence every randomized strategy, is <=(N+1)v. Rounding terminal estimates costs <=v even for full randomized strategies. It follows that
V_{N,J,v}-v <= R_N^J <= V_{N,J,v}+(N+1)v.
Combining with (9),

V_{N,J,v}-v-N h_J/(delta+h_J) <= R_N(delta,zeta)
                             <= V_{N,J,v}+(N+1)v.      (10)

In particular, for positive regret this is a finite, uniform, certified arbitrary-precision evaluation of the exact minimax risk at every budget, with no guessed optimal strategy or policy regularity. It covers the regime between the floor and the robust region. For example take J=2^l and v=2^-l; then the value converges to R_N and the displayed explicit error tends to zero. The supremum of the lower bounds in (10) is exactly R_N, and the infimum of the upper bounds is exactly R_N. This gives a fully specified countable test for R_N<=epsilon, including ties, and finite certificates for either strict comparison. It does not promise termination of a finite equality test.

At delta=0 the exact same value is obtained by a right limit:
R_N(0,zeta)=lim_{d downarrow 0} R_N(d,zeta).           (11)
Proof. Monotonicity gives one inequality. To get the other, fix a randomized strategy within any prescribed positive slack of the zero-regret infimum. Round its terminal outputs to a finite mesh, with uniformly small loss increase. At fixed finite N the rational queries form a countable set, so fixing all analyst random coins expresses the rounded strategy as a probability distribution over countably many deterministic finite trees. Retain a finite subset of that distribution of mass arbitrarily close to one and substitute a fixed finite tree for the remaining mass; the uniform risk change is bounded by the discarded mass. This new strategy queries only finitely many tasks. Its worst-case risk at regret d is a maximum over the compact finite-dimensional nature set of models and their policies at those tasks. As d decreases to zero these compact sets decrease to the zero-regret set; continuity of the finite strategy payoff proves that their maxima converge. Every finite-task admissible policy assignment extends to a whole family by choosing optimal policies elsewhere, so the finite-task risk computation is exact. Let the prescribed slack tend to zero. This proves (11). No explicit uniform rate of this right limit is asserted.

Equations (10)-(11) give the exact risk function by explicit finite-game limits, and hence the exact budget as the least nonnegative integer for which that value is <=epsilon (infinity if none). More explicitly for delta>0 test each N by whether all the lower bounds in (10), with J=2^l,v=2^-l, are <=epsilon. Since their supremum equals R_N this is necessary and sufficient; for delta=0 use (11). This is stronger than simply reciting the original minimax problem: every term is a finite LP constructed from polynomial feasibility tests and finite binary trees, with a uniform error bound in positive regret. The budget formula is an exact limiting characterization, not a closed-form rate or an assertion of a finite exact comparison in every boundary case. For epsilon strictly above the floor, (5) gives a finite upper search range on the budget. If risk equals epsilon for some N, strict comparison certificates alone need not identify the smallest such N.

## 6. Scope and replay

- The ambiguity term is evaluated exactly by (2)-(4), not identified with the pairwise diameter; (5) proves that this corrected floor is the genuine limit of finite-budget risk. In particular every strictly above-floor precision is attainable, every strictly below-floor precision impossible, and the original literal phi implication has an explicit counterexample within the stipulated class.
- The switching-surface term is handled by three staggered rational grids and a noisy backtracking binary search, with matching logarithmic upper/lower order (8) at zero regret and in the explicitly stated regime (7).
- The Bernoulli sampling and independent response-corruption costs appear in the explicit budgets and in the matching channel capacity bound. The whole remaining transition is captured by the finite-game limiting characterization (10)-(11). We do not claim one universal simple rate for arbitrary N, delta and epsilon near the floor or finite exact equality decisions. No full matrix-game atlas was run.
- This work is an O2 candidate in the exact-risk-characterization sense, with genuinely matched rates in the robust region. It does not claim to settle O25's dimension-uniform polynomial subquestion, the entire ambient O27 asymptotic coefficient problem, or O35's specific unresolved adaptive phase. It uses the class N as data exactly as in O2, and the compatibility method extends (with credit) the existing O34 overlap principle. The new graph-randomized floor, uniform policy-extension estimate and robust-search proof concern the general O2 problem.
- Classical proofs, no Lean or human referee verification. Companion script verify_o2_minimax.py independently enumerates rational LP vertices in the common-regret primal and dual, checks the graph-center optimization, rational mixtures and midpoint anchors of the scalar counterexample, repair constants, and backtracking progress on finite trees. These are arithmetic and finite structural checks, not substitutes for the general analytic or minimax proofs.
