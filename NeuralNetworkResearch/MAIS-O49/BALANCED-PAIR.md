# The exact balanced-pair optimum and a high-sparsity global regime

Write q=1−S, μ=q/2, v=q(1+3S)/12. Let F₂ be the unrestricted tied one-axis, two-feature infimum. The first theorem computes the best balanced pair for every sparsity. The second establishes where this gives the unrestricted answer. The high-sparsity theorem is a new candidate analytic result awaiting an independent proof review. No numerical cutoff is asserted.

## 1. Exact optimization of the balanced pair

Take W=(√t,−√t), t≥0, with arbitrary independent output biases. Define
$$
\begin{aligned}
C(a)&=Sq/3+q^2/8+(Sq/2+q^2/3)a+q^2(a^2/4-a^3/6+a^4/24),\\
H(a)&=v+2(Sq/2+q^2/6)a+(S^2+Sq+q^2/2)a^2+qa^3/3-q^2a^4/12,\\
K(a)&=2C'(a)H(a)-C(a)H'(a).
\end{aligned}
$$
There is precisely one root a* of K in (0,1). The minimum balanced-pair loss is
$$
B_2(S)=2q/3-2C(a_*)^2/H(a_*),
$$
attained at t=C(a*)/H(a*) and b₁=b₂=t a*. In particular B₂ is strictly smaller than the balanced zero-bias optimum at every sparsity in the question.

For t>0 put D=X−Y and write the first prediction as t(D+a)₊. The second, after exchanging X,Y, has identical loss as a function of its own offset. Thus at fixed t the two offsets can always be chosen equal. Further, the joint minimum is achieved by duplicating the optimum of the single-output function of (t,a), since the shared t then agrees. For each a with H=E[(D+a)₊²]>0 put C=E[X(D+a)₊]. Quadratic minimization gives t=C/H and one-output loss q/3−C²/H. The case H=0 predicts zero. To check the formulas on [0,1], D has atom S² at zero and density ρ(u)=q(1−q|u|) elsewhere on (−1,1). For 0<u<1, the density of the first-moment measure E[X 1{D∈du}] is uρ(u)+q²(1−u)²/2 at +u and q²(1−u)²/2 at −u. These follow from the singleton and square-uniform components. Integrating gives the displayed polynomials, including the H contribution S²a² from the atom.

No exterior offset maximizes C²/H. For a≥1 the ratio is (v+μa)²/(2v+a²), strictly decreasing because its derivative has the sign of 2μ−a=q−a. Its limit at infinity corresponds to the best constant at t=0. For −1<a≤0 integrate only u>−a, put z=u+a and let m(u)=E[X | D=u]=u+q²(1−u)²/(2ρ(u)). The added term is decreasing because (1−u)²/(1−qu) is decreasing. Consequently m(u)/z=1+(m(u)−u−a)/z is strictly decreasing. With dν=ρ(u)du on this interval this gives
$$
\left(\int z^2 d\nu\right)\left(\int m d\nu\right)>
\left(\int mz d\nu\right)\left(\int z d\nu\right).
$$
Indeed the covariance of the increasing z and the decreasing m/z under probability proportional to z dν is strictly negative. The inequality makes (C²/H)' strictly positive on (−1,0); at a=0 the polynomial right derivative is positive as well. For a≤−1 the prediction is zero.

For uniqueness, K(0)=q³(4S+1)/72>0 and K(1)=−Sq(3S+1)/6<0. The coefficients in ascending degree of (1+x)^7 K(x/(1+x))/q have signs given by the following polynomials, each up to a positive factor for S∈(0,1).
$$
\begin{array}{c|l}
0 &(1-S)^2(4S+1)\\
1 &23S^3-100S^2+17S+12\\
2 &12S^3-77S^2+8S+9\\
3 &18S^3-165S^2+7S+20\\
4 &12S^3-189S^2-6S+23\\
5 &3S^3-122S^2-13S+12\\
6 &1-7S\\
7 &-S
\end{array}
$$
The five cubics are strictly concave on [0,1] and positive at zero and negative at one, so each has one zero there. In the listed order their zeros lie respectively in (47,48)/100, (41,42)/100, (37,38)/100, (33,34)/100 and (26,27)/100, by direct substitution. All exceed 1/7. At each fixed S the coefficients have exactly one sign change, ignoring zeros. Descartes' rule gives at most one positive x, hence exactly one zero of K in (0,1). This also gives uniqueness of both optimal offsets and of t. The [symbolic replay](verify_pair.py) checks the moment formulas and sign certificate.

## 2. Global optimality near S=1

**Theorem.** For each n≥1 there exists S_n<1 such that for S_n<S<1,
$$
Q_{2n,n,S}=nF_2(S)=nB_2(S).
$$
Every minimizer consists, up to coordinate permutations and row sign changes, of n opposite balanced pairs with the scale and biases above. Moreover Q_{2n,n,S}/(1−S)² tends to n/3. The proof does not provide a numerical value of S_n.

**Localization.** With m=2n, n disjoint unit antipodes give loss nq²/3. Consider the closed sublevel L≤nq²/3 in the column-1-sparse parameter set. For any sequence q↓0 and parameters in these sublevels, on the singleton event on coordinate i, every output's integrated squared error is bounded by nq/(3S^{m−1}). In particular the monotone function (A_i x+b_i)₊ converges to x in L²[0,1], with A_i=||W_i||². It converges pointwise at each interior point: bound its point value between interval averages to the left and right, take the limit and shrink the intervals. At x=1/4 and 3/4 the values are eventually strictly positive, so subtraction gives A_i→1 and then b_i→0. On a singleton i, a same-sign same-axis column j would predict (√(A_i A_j)x+b_j)₊→x uniformly, contradicting its vanishing loss. Along any sequence with such a collision one can fix i,j by taking a subsequence. For small q every column is thus nonzero and each axis supports at most one column per sign. Counting 2n columns gives precisely one of each sign on each of the n axes.

By this sequential argument the entire sublevel lies in arbitrarily small fixed neighborhoods of the specified magnitudes and biases for all sufficiently small q. In particular it is then bounded and closed, so compact; it is nonempty by the unit antipodes. The continuous loss attains its global minimum there. The pairs decouple exactly because their cross-axis Gram entries vanish.

**Strict local convexity for one opposite pair.** Use variables A=w₁², G=w₂², b₁,b₂ near p=(1,1,0,0). Their cross entry is −√(AG). Choose a fixed sufficiently small open convex box about p with compact closure in {A,G>0}. Decompose loss into the atom, singleton and square-uniform contributions.

* The all-zero loss S²[(b₁)₊²+(b₂)₊²] is convex.
* Each solo own-coordinate loss is qS times U(A,b)=∫₀¹[x−(Ax+b)₊]²dx. Near (1,0), this is a uniformly strongly convex function of (A,b). Indeed the unrectified integral has Hessian 2[[1/3,1/2],[1/2,1]], positive definite. For b≥0 no correction occurs. For b<0 the correction is the integral of 2x(Ax+b)−(Ax+b)² over [0,−b/A]; substituting x=(−b/A)u shows this is (−b)³ times a smooth function of A. Its Hessian tends uniformly to zero as b→0 and extends continuously across zero. The sum for the two own coordinates has Hessian ≥h I for a fixed h>0 before multiplication by qS.
* The other singleton outputs have integrands (b−√(AG)x)₊². Concavity of the geometric mean makes the inside convex for fixed x≥0; composition with the convex nondecreasing positive-part square preserves convexity.
* The square-uniform contribution q²T is weakly convex with a finite constant independent of q. To verify this, for the first output put z=Ax−√(AG)y+b₁. Its loss is ∫x² plus the integral of z²−2xz over x from clip((√(AG)y−b₁)/A,0,1) to 1, then over y∈[0,1]. Its gradient is the integral on the same region of 2(z−x)∇z. This follows by differentiation under the integral with the exceptional line z=0 of measure zero. On the compact box ∇z and its first derivatives are bounded, and the cutoff is uniformly Lipschitz in the parameters for each y. Comparing the overlap of two integration intervals and their symmetric difference gives a Lipschitz gradient with a uniform finite constant. The second output follows by exchange. Thus T+(M/2)||·||² is convex on the box for some M independent of q.

For q sufficiently small, qS h−q²M>0, giving strict convexity on this box. Localization puts every globally optimal pair of a 2n-column solution in this same box; the balanced minimizer for n=1 also lies there. Reflection interchanging coordinates preserves the loss and box. An unequal minimizing pair and its reflection would have a strictly better midpoint, still a feasible opposite pair for that axis. Hence each pair is balanced and the two biases agree. Section 1 gives its exact optimum. Conversely stacking those optima is feasible. Finally the event where just the two members of a particular pair are sampled continuously has probability q² S^{2n−2}. Conditional on it, this pair's error tends to the unit-antipodal square-uniform loss 2E[min(X,Y)²]=1/3 as its scales and biases converge. Summing over the n disjoint events gives the lower limit n/3. The unit-antipodal upper bound gives the matching upper limit.

The general S threshold for balanced optimality, unbalanced high-sparsity cases m>2n, global phase changes and intermediate sparsities are unresolved in this argument.
