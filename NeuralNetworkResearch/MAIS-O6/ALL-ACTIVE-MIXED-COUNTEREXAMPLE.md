# O6: a fully active, noncancelling, distinct-ray counterexample

Independent additive AI-assisted candidate proof, 2026-12-11. Base: 132fedd8daca321f849afa96777e358ac61819e7. The original [MAIS-O6](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O6.md) has already been refuted in the candidate [high-width proof](HIGH-WIDTH-COUNTEREXAMPLE.md) and, by a separate more involved argument, at [width nine](WIDTH-NINE-COUNTEREXAMPLE.md). This note does not claim priority for either. The new contribution removes the dependence of the large-width example on inactive padding, duplicate hidden functions, and cancelling groups. It also gives a shorter Gaussian proof of the high-width lower bound, using the existing rank-two geometric observation. This strengthens the counterexample even if the original activity definition is tightened to exclude cancelling groups.

## Theorem

For every odd p>=5 and H>=p^3 there is an exact fit strictly inside the prescribed ball of MAIS-O6 such that:
1. All H units are active and mixed-frequency.
2. No nonempty subset of units has identically zero aggregate contribution.
3. Their nonnegative hidden square tables are pairwise nonproportional.
4. The output map is a submersion, so the local learning coefficient is p^3/2 and the local multiplicity is one.
5. This coefficient is globally minimal, even among exact fits outside the ball.

The all-active, distinct-ray construction itself works for every H>=p^2. Global minimality is asserted here for H>=p^3 only. For p=3 it gives exact submersive fits, but the single-frequency condition is vacuous.

## 1. An explicit basis of square tables and an exact fit using it

Write e_a for a standard basis vector of R^p and 1 for the all-ones vector. For each (a,b) in Z_p^2 use one unit with input tables e_a/sqrt(2), e_b/sqrt(2). Its hidden table h_ab, indexed by inputs (x,y), is

h_ab(x,y) = [1_(x=a)+1_(y=b)+2 1_(x=a,y=b)]/2.

Let N be the p^2 by p^2 matrix having these columns in the same input-index ordering. As an operator on p by p matrices it is

N(X) = X + (row_sums(X) 1^T + 1 col_sums(X)^T)/2.

Consequently <X,NX> = ||X||_F^2+(||row_sums(X)||^2+||col_sums(X)||^2)/2, so N is symmetric positive definite with smallest eigenvalue at least one. Its eigenvalues on the zero-row-and-column-sum subspace, the two centered marginal subspaces, and the constant subspace are respectively 1, (p+2)/2 and p+1. These subspaces are orthogonal and exhaust the space; their dimensions are (p-1)^2, p-1 each, and one. Thus

det N = (p+1)((p+2)/2)^(2p-2).

Give the unit (a,b) the output vector V_ab=e_(a+b)-1/(p+1)*1. Along a fixed row or column of unit indices the sum of the V_ab equals 1/(p+1)*1. At input (x,y) the two marginal terms in the sum of h_ab V_ab therefore give 1/(p+1)*1, and the point term gives V_xy. Their sum is e_(x+y), exactly the target. In particular this is not merely a mixed perturbation of the Fourier solution. Every readout has coordinate sum 1/(p+1)>0 and norm squared 1-(p+2)/(p+1)^2. Every table contains all nonconstant real Fourier modes: the cosine and sine inner products of a point indicator at a give a nonzero pair at every frequency. For p>=5 there are at least two such frequency spaces. Hence every unit is active and mixed. Because hidden tables are nonnegative and nonzero, the strictly positive readout sums preclude cancellation of any nonempty subset. Independence of the basis implies pairwise nonproportionality.

Its squared parameter norm is

B=2p^2-p+p/(p+1)^2.

In the original Fourier construction, the squared input norm is 2p^2-3p/2 and the squared output norm is 3-2/p, by orthogonality of sine, cosine and constant tables. Thus A=||w^F||^2=2p^2-3p/2+3-2/p. For p>=3, A>=p^2 and B-A<p/2. In particular B+1 < (1+sqrt(A))^2, with a large strict margin.

## 2. Make every one of arbitrarily many extra units active and distinct

Let k=H-p^2, t=1/(10H), and for l=1,...,k set r_l=l/(2(k+1)), in (0,1/2). (If k=0 there is no modification.) Use extra tables

u'_l=t(e_0+r_l e_1)/sqrt(2), u''_l=t e_0/sqrt(2),

and output vector t V_00. Write h_l for its unscaled square table ((1_(x=0)+r_l 1_(x=1)+1_(y=0))^2)/2. Put

d=N^{-1}(t^3 sum_l h_l).

Change the p^2 base output vectors to V'_ab=V_ab-d_ab V_00 without changing their input tables. The extra units contribute t^3 sum_l h_l V_00, exactly cancelled by the *change* in base output vectors. This is not a cancelling subset of units: all modified and extra vectors have strictly positive coordinate sums, as checked below. The total function remains exactly the target.

Since ||N^{-1}||_op<=1 and ||h_l||<=2p, we have ||d||<=2pk t^3<=2p/(1000H^2)<1. In particular every modified readout has positive coordinate sum (1-d_ab)/(p+1), and every extra readout has positive sum t/(p+1). This proves all-active and no-nonempty-subset cancellation. All base units remain mixed, and each extra unit's right table alone has all nonconstant Fourier modes. For k>0 the support of each extra square is the union of two rows and one column, of size 3p-2, as compared to size 2p-1 for a base square. This excludes proportionality with a base unit. For distinct extra units, at y=1 the ratio of the square at x=1 to the square at x=0 is r_l^2, which distinguishes them. All actual square tables differ from their unscaled versions by positive factors only.

The norm increase from the p^2-unit fit is at most

2p||d|| + ||d||^2 + 3 k t^2
<= 4p^2/(1000H^2)+4p^2/(10^6 H^4)+3/(100H)<1.

Indeed the original readout matrix has Frobenius norm at most p, the correction has Frobenius norm at most ||d|| since ||V_00||<1, and each extra unit contributes less than 3t^2 to the squared norm. Therefore the prescribed radius condition holds strictly. The p^2 base hidden tables still form a basis, so the derivatives obtained by varying their p output coordinates separately span R^(p^3). This proves the submersion assertion.

The construction has no inactive units and no identical hidden rays. It does not assert that the H square tables are linearly independent (this is impossible for H>p^2). At a submersion, exact-fit and residual coordinates from the submersion theorem give local sublevel volume comparable above and below to epsilon^(p^3/2), with no logarithmic power.

## 3. Independent Gaussian check of the global lower bound

The earlier high-width proof uses uniform parameter boxes. Here we use one fixed standard Gaussian on all parameters, whose smooth positive density on any bounded parameter ball allows a global small-ball bound to imply every local volume lower bound on the coefficient. This avoids any local density assumptions about the exact-fit point.

Set M=p^3 and let F be the output vector. For one random unit with independent standard Gaussian lookup tables U=(u',u'') and output V, write xi=(E_c)_(c=1)^p as p matrix slices. Let Q_E(U)=sum_ab E_ab (u'_a+u''_b)^2. Integrating V first, the characteristic function of its output is nonnegative and equals

phi(xi)=E_U exp[-(1/2) sum_c Q_(E_c)(U)^2].

The matrix of Q_E is
A(E)=[[diag(E1),E],[E^T,diag(E^T1)]].

For clarity we rederive the rank-two geometry used in the previous note. Write D for the union of coordinate lines in R^(p^2). The two largest singular values obey s_1(A(E))>=||E||_F/p and s_2(A(E))>=b_p dist(E,D) for b_p>0. The first follows from the largest cross-block entry. A(E) has rank one for nonzero E only if E has one nonzero entry: a symmetric rank-one matrix is a scalar times vv^T, and its diagonal blocks being diagonal forces at most one nonzero coordinate in each half of v. The converse is immediate. Near a coordinate line, normalize ||E||_F=1, write E=a e_(i,j)+D' with D'_(i,j)=0, and put v=(e_i,e_j)/sqrt(2). The linear map D'->P_(v^perp) A(D') P_(v^perp) is injective: a zero compression gives A(D')=vz^T+zv^T, and within-block off-diagonal zero entries force z supported on the two chosen coordinates. Its cross block is then supported on (i,j), which is excluded. Hence the compression has norm bounded below by a constant times ||D'||_F. Relative to v and its orthogonal complement, the Schur complement differs from this compression by O(||D'||_F^2); the eliminating congruence and its inverse stay bounded, since the leading block is bounded away from zero. Thus the second singular value has the claimed linear lower bound locally. Compactness away from coordinate lines and homogeneity give it globally.

For each matrix coordinate alpha let L_alpha consist of tensors supported on that coordinate in every output slice. For R=||xi||>0 let delta=dist(xi,union_alpha L_alpha)/R. There is a matrix E equal to a slice E_c or E_c+E_d/4 with ||E||>=c_p R and dist(E,D)>=c_p R delta. Here is an explicit proof of the selection. Choose an entry of largest magnitude D0=|(E_c)_alpha|>=R/sqrt(M). Let B' be the norm of all entries outside matrix coordinate alpha. If the norm of E_c outside alpha is at least eta B', use E_c, where eta=min(1/(4sqrt(M)),1/(8sqrt(p))). Otherwise B'>0 and some other slice E_d has outside norm at least B'/sqrt(p). In E_c+E_d/4 the alpha entry has magnitude at least 3D0/4; every other entry has magnitude at most eta B'+D0/4<=D0/2. The outside norm is at least B'/(4sqrt(p))-eta B'>=B'/(8sqrt(p)). In either case the nearest coordinate line is the alpha line, and B'>=R delta. This proves selection including ties; delta=0 may be ignored for the angular integration. Both matrix statements agree with the existing high-width note.

For the selected E, Cauchy-Schwarz gives Q_E^2<=(17/16) sum_c Q_(E_c)^2 (also valid for one slice). Thus phi(xi)<=E exp(-8 Q_E^2/17). The elementary Gaussian Fourier identity expresses this as an integral against a fixed positive Gaussian kernel on the real Fourier variable v. Diagonalizing the symmetric A(E) by an orthogonal matrix, Gaussian rotational invariance and the elementary one-dimensional Gaussian integral give

|E exp(i v Q_E)|= product_j (1+4 v^2 lambda_j(A(E))^2)^(-1/4).

Retaining just the largest two singular values, and using their lower bounds s1>=cR, s2>=cR delta, gives, for R>=2 and delta>0,

phi(xi) <= C (1+log R)/(R sqrt(delta)).

Indeed the Gaussian Fourier integral on |v|<=1/R is at most C/R; outside that interval the two retained factors are at most C/(|v| R sqrt(delta)), whose integral with the Gaussian kernel is at most C(1+log R)/(R sqrt(delta)). No uniform-in-direction quadratic-band bound or local parameter conditioning is necessary.

The H unit outputs are independent and identically distributed under the standard Gaussian, so the full characteristic function is Phi=phi^H. Since |phi|<=1, keep N0=M+1 factors if H>M and N0=M if H=M. The angular integral of delta^(-N0/2) is finite: on the unit sphere the distance-z neighborhood of a p-dimensional subspace has surface measure O(z^(M-p)), by splitting the coordinates into parallel and perpendicular parts; there are only p^2 such subspaces. The inequality N0/2<M-p holds for p>=3. For H>M radial integration of R^(M-1-N0)(1+log R)^N0 converges, so Phi is integrable. At H=M one keeps the Gaussian radial cutoff below.

Let r>0. Majorize the indicator of ||F-T||<=r by exp(1/2) exp(-||F-T||^2/(2r^2)). The M-dimensional Gaussian Fourier identity and Fubini give

Pr(||F-T||<=r) <= exp(1/2)(r/sqrt(2pi))^M
  int exp(-r^2||xi||^2/2) |Phi(xi)| dxi.

For H>M this is O(r^M). At H=M the radial integral up to 1/r is O((1+log(1/r))^(M+1)); beyond 1/r substitute R=s/r to get a Gaussian-integrable tail with at most that logarithmic factor. Therefore the probability is O(r^M(1+log(1/r))^(M+1)) at H=M. On any finite parameter ball the Gaussian density has a positive minimum, so the same upper bounds, with a ball-dependent constant, hold for its unweighted Lebesgue sublevel volume. With r=p sqrt(2epsilon) this proves lambda(w)>=M/2 at *every* exact fit, including outside the prescribed ball. In combination with the explicitly submersive construction, lambda_min=M/2 for H>=M, as in the existing result. The smaller logarithmic upper bound here is not a claim about exact multiplicities at H=M.

This proof uses standard Gaussian integration, characteristic functions and the same angular geometry as the prior proof, rather than a new independent solution of the width-nine cases. It is sufficient for the original O6 and for the stronger all-active noncancelling variant.

## 4. Evidence and boundaries

The companion verify_all_live_mixed.py checks the exact hidden-basis determinant, exact target identity, distinct hidden rays, positive readout sums and strict radius bound with rational arithmetic at p=5,H=125 and several other widths and orders. The analytic lower bound, all-dimension argument and Fourier membership use the proofs above, not the finite tests. No end-to-end Lean certificate or external mathematical acceptance is claimed. The prior numerical width-nine work of Iris Shi and Jess Hunt-Yates ([issue 21](https://github.com/Math-for-AI-Safety/MAIS/issues/21)), Mitchell Owen's exact O62 construction ([issue 2](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666)), the cslib-frontier problem formalization ([PR 8874](https://github.com/cslib-community/cslib-frontier/pull/8874)), and the existing Codex proofs are credited. This branch does not change the main O6 or O4 research branches or the user's public submissions.
