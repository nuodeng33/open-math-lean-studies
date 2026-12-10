# O45: adjacent-sector gain and exact all-width algebraic decision procedure

Independent candidate mathematical theorem, 2026-12-10. Additive to the earlier O45 files. Uses the original antipodal source h=(X1-X2,X3-X4), q=1-S, tau=alpha/2. The original transfer part has separate explicit witnesses in PROOF.md and OVERCOMPLETE-TRANSFER.md. This note gives an effective exact determination of REC for every fixed integer width d>=4 and every algebraic input parameter triple (S,alpha,epsilon), and a finite symbolic semialgebraic partition construction for arbitrary real parameters. It does not enumerate the expanded parameter regions or claim a simple closed-form phase boundary. No full quantifier-elimination run or end-to-end Lean formalization is claimed.

## 1. Reduction to distinct unit directions

For a dictionary D with columns of norm at most one, define the pointwise gain

G_D(h)=max_(z>=0) [2 h dot Dz-||Dz||^2-2 tau sum_j z_j].

The code maximum exists, and for tau>0 the original zero-code comparison gives a uniform bound sum z_j<=||h||^2/(2 tau). Hence on the compact dictionary domain the expected gain is continuous and attains its maximum. Also, for every dictionary,

G_D(h)<=(||h||-tau)_+^2.

Indeed ||Dz||<=sum z_j, and replacing the inner product by ||h|| ||Dz|| and maximizing in ||Dz|| proves the inequality. When ||h||>tau, equality requires that the nonzero represented vector is a positive multiple of h and that equality holds in the triangle inequality with every positive code atom of unit length. In particular some atom equals h/||h||. Conversely that atom attains the bound.

If tau>=sqrt(2), every input has norm <=tau, all gains vanish, the zero dictionary globally minimizes the original loss and REC=0. Thus assume 0<tau<sqrt(2). For any finite dictionary there is an interior input of the square with norm >tau and a unit direction omitted by the dictionary. Adding that direction strictly improves gain at the input and, by continuity, on an open set. The off-axis population density is positive on the interior, hence the expected improvement is strict. It follows that the optimal gain strictly increases with every finite width increment. Every atom of a globally optimal dictionary is therefore indispensable. Zero and duplicate atoms cannot be indispensable. An indispensable nonunit atom can be normalized and its code coefficient reduced by its old norm, keeping the represented vector and strictly lowering the positive penalty wherever its deletion causes a strict loss. This contradicts global optimality. Consequently every globally optimal dictionary at positive finite width consists of distinct unit directions. Restricting to this class retains an attained global maximum.

## 2. Adjacent-sector theorem for every penalty

**Theorem.** For any finite tuple of at least two distinct planar unit directions, order them cyclically as u_1,...,u_d and set u_(d+1)=u_1. If a nonzero input h lies in the closed counterclockwise angular sector from u_i to u_(i+1), then

G_D(h)=G_{ {u_i,u_(i+1)} }(h).                          (1)

At a shared boundary direction this equals the singleton gain of that boundary atom. The theorem covers gaps of at least pi as well as dense angular configurations, every tau>0, and arbitrary h. In particular the full population objective is a sum of d adjacent-pair kernels.

Proof. For any optimal code let y=h-Dz be its residual. The necessary and sufficient KKT conditions are u_j dot y<=tau for every j, with equality on the positive support. The optimal represented vector is unique by strict concavity in that vector at fixed optimal penalty (equivalently strict convexity of the squared reconstruction term). Two distinct unit directions on the line u dot y=tau must be independent unless opposite, and opposite directions cannot both be tight for tau>0. This line meets the unit circle in at most two points. Thus each optimal code has at most two positive entries; the tight columns determine its code uniquely. The KKT conditions alone suffice for the following proof.

For consecutive directions u,v, denote their CCW angular gap by g, and the input's CCW angle from u by theta in [0,g]. A direction y lying in that same closed gap has the nearest unit normal, in angular distance around the circle, among u,v: any path from y to an atom outside the gap crosses one of its boundary rays. Therefore if u dot y and v dot y are both <=tau, all other constraints hold as well.

First suppose 0<g<pi. Compute an optimal code for the two directions alone. If neither is used then y=h is in the gap and satisfies both constraints. If only u is used, u dot h>tau and theta<pi/2. Write y=tau u+l u_perp, where u_perp is the counterclockwise perpendicular and l>=0. The other constraint is tau cos g+l sin g<=tau, hence l<=tau tan(g/2). Thus y lies between u and the angular bisector of the gap. The analogous argument for only v puts its residual between the bisector and v. If both are used, their two tight constraints give y=tau(u+v)/(1+u dot v), in the bisector direction. In all cases y satisfies every other dictionary constraint by the nearest-normal observation, so this two-direction code is globally optimal.

Now suppose pi<=g<2pi. If theta and g-theta are both >=pi/2, every direction outside the gap has nonpositive dot product with h, as do both endpoints, and the zero code satisfies KKT. Otherwise exactly one endpoint is within pi/2 measured along the gap; assume it is u, so theta<pi/2. It is a nearest dictionary direction. If u dot h<=tau the zero code suffices. If u dot h>tau, its singleton code has residual tau u+l u_perp with l>=0 and angle from u in [0,pi/2). In this direction u is again nearest among all dictionary atoms, since the distance along the remaining gap to v is at least pi/2. All constraints hold. The reflected argument handles v. This includes the antipodal gap g=pi. At h along a boundary normal, that normal is nearest both before and after its singleton shrinkage; its singleton code attains the oracle bound. This proves (1) on both neighboring sectors. At h=0 all gains are zero.

This argument is purely geometric, not a conjectural nearest-neighbor approximation. In particular it does not assume the two coactive atoms have a nonnegative inner product.

## 3. Explicit exact local kernel with algebraic parameters

The activation law has an atom at the origin, four axial half-lines with density q S^2 (1-q t) dt for 0<t<1, and off-axis density q^2 (1-q |x|)(1-q |y|) on [-1,1]^2. The origin contributes zero. Define K_(q,tau)(u,v) to be the integral of the pair gain over the counterclockwise sector from u to v, including its start ray and excluding its end ray (so that axial boundary mass is counted exactly once). Then (1) proves

E G_D(h) = sum_(i=1)^d K_(q,tau)(u_i,u_(i+1)).          (2)

Here is a finite, explicit procedure for constructing the graph of K by rational formulas and polynomial sign decisions. It is independent of d.

For distinct unit directions u,v, put rho=u dot v, P=u dot h-tau, R=v dot h-tau. If rho=-1, the pair cannot coactivate; use the two singleton chambers. Otherwise det=1-rho^2>0. The nonzero coding chambers are

* singleton u: P>=0, R-rho P<=0; gain P^2;
* singleton v: R>=0, P-rho R<=0; gain R^2;
* both: P-rho R>=0, R-rho P>=0; gain (P^2-2rho P R+R^2)/det.

For rho=-1 the same singleton guards work. These are the exact two-variable KKT solutions; outside the nonzero chambers the gain is zero. The guards are linear in h. On each 2D quadrant of the input square, integrate its quadratic gain times the polynomial density q^2(1-q sign(x) x)(1-q sign(y) y).

The sector geometry uses cross(a,b)=a_1 b_2-a_2 b_1. If cross(u,v)>=0 (distinct normals, so the zero case is antipodal), its closed sector is the intersection of cross(u,h)>=0 and cross(h,v)>=0. If cross(u,v)<0 the major sector is the union of these two halfplanes; use inclusion-exclusion for its area integral. Boundaries have area zero. For each signed coordinate axis e, check whether e lies in that closed sector and e!=v. If so substitute h=t e in the two-ray KKT inequalities and integrate the resulting gain against q S^2(1-q t) dt on the permitted subinterval of [0,1]. Each inequality clips one endpoint by rational arithmetic, or tests a constant. Any overlap of nonzero-support chambers on a ray has measure zero: along t e the affine singleton coefficient has nonzero constant term -tau, and each two-support coefficient has constant term -tau/(1+rho), also nonzero. Thus a zero support coefficient cannot persist along an interval. Distinct positive supports cannot both describe the unique optimal code.

For the 2D integral start with the rationally described quadrant square, clip by the sector and chamber halfplanes one at a time. The elementary polygon algorithm retains inside vertices and at a strict edge crossing inserts the point

p + [L(p)/(L(p)-L(r))](r-p)

for the affine clipping inequality L>=0 and edge endpoints p,r. A sign crossing makes its denominator nonzero. Keep boundary endpoints once (repeated vertices are harmless). This gives an ordered convex polygon even in degenerate zero-area cases. Triangulate from its first vertex, ignoring degenerate triangles. For triangle vertices p,r,s substitute h=p+(r-p) x+(s-p)y, multiply by |cross(r-p,s-p)|, expand the polynomial integrand, and integrate monomials on x>=0,y>=0,x+y<=1 by

integral x^i y^j dxdy=i!j!/(i+j+2)!.

The absolute determinant is chosen by one sign test. For the axial integral use ordinary polynomial antiderivatives between the rationally clipped endpoints. All density, KKT, sector and clipping coefficients are rational functions of q,tau and the coordinates of u,v. The number of vertices and branches of the algorithm is uniformly finite, since each local integral clips a square by a fixed bounded number of lines. Symbolically enumerate the outcomes of each sign decision, storing its polynomial guard (clear denominators by a positive squared denominator where needed). The union of the resulting guarded rational equalities is a semialgebraic graph K(q,tau,u,v,k) for the exact real value k. No trigonometric functions, integrals or numerical approximations remain in this graph. Divisions are made only on nonzero-denominator branches; equality cases, including clipped zero-area chambers and antipodal gaps, are included as above.

The local Python script verify_adjacent_kernel.py gives a rational implementation of this construction. It independently enumerates all singleton and pair KKT supports of the full dictionary and compares their exact integrals with (2). The executed run passed 248 pointwise rational comparisons and 14 full rational population gain comparisons, with large gaps, antipodal gaps and axial boundary mass explicitly included. Those checks are not the proof of (1) or of real quantifier elimination.

## 4. Fixed-size recursive algebraic optimization at arbitrary width

This is an effective exact parameter decision, not a prescription to repeatedly run a numerical nonconvex dictionary optimizer. Treat q,tau as free real variables and form the local semialgebraic graph in §3 by the finite branch procedure. The cyclic ordering itself is algebraic: let half(u)=0 when u_2>0 or (u_2=0 and u_1>0), and half(u)=1 otherwise. The strict angular order u<v from the positive x-axis holds if half(u)<half(v), or if equal halves and cross(u,v)>0. This covers all distinct unit directions. Use a canonical first direction given by the smallest angle.

Let R_j(u,v,g) be the relation that an increasing angular chain of j distinct unit directions, with first direction u and last v, has sum g of kernels over its j-1 internal edges. All these relations retain q,tau as free parameters. They are computed recursively by quantifier elimination (QE) in the following finite formulas:

R_1(u,v,g) iff ||u||=1, v=u, g=0.
R_(j+1)(u,w,g) iff ||w||=1 and
 exists v,h,k [ R_j(u,v,h) and v<w and K(q,tau,v,w,k) and g=h+k ].

At each stage apply real closed field quantifier elimination to the indicated relation, leaving only its endpoint coordinates, parameters and cumulative scalar value free. This uses a fixed number of newly eliminated real variables at each stage, independently of width. The formula for R_j may of course grow with j. This is a semialgebraic dynamic programming recurrence, not an assertion of polynomial-time complexity.

Close the cycle by computing the attainable-value predicate

Att_d(q,tau,z) iff exists u,v,h,k [
 R_d(u,v,h) and K(q,tau,v,u,k) and z=h+k ].

Since d>=4, u!=v automatically. By (2), Att_d is exactly the set of gains of distinct unit d-atom dictionaries. Its largest element exists by §1 for 0<tau<sqrt(2). For given algebraic inputs, QE followed by one-dimensional real-root isolation and sign tests on the resulting polynomial list computes that largest element z_* exactly, including membership of an endpoint. One may use any correct real closed field elimination algorithm, or the sign-invariant projection/lifting construction in the O51 GLOBAL-STRUCTURE.md root-selector note, with coefficients and all relevant Sylvester minors to handle degree drops and root coincidences. For general real parameters the same operations may be left symbolic, giving a semialgebraic parameter partition rather than relying on a real-number oracle for arbitrary noncomputable inputs.

## 5. All-minimizer recovery, including overlapping caps and exact ties

There are exactly four source directions E={e_1,-e_1,e_2,-e_2}. A unit dictionary atom u is eligible for source e if e dot u>=1-epsilon. Do not assume disjoint caps: the allowed epsilon range includes overlapping caps. By Hall's matching theorem, a dictionary fails injective recovery if and only if some nonempty subset A of E has at most |A|-1 neighboring dictionary atoms. For a fixed A define b_A(u)=1 if at least one e in A has e dot u>=1-epsilon, and b_A(u)=0 otherwise. This is a two-case semialgebraic indicator. There are only fifteen nonempty source subsets.

Compute a version R^A_(j,n) of the chain recurrence, carrying an integer counter n for how many of its directions satisfy b_A=1. The base is R^A_(1,n) with n=b_A(u). The inductive formula is the previous R recurrence, summing over the two cases b_A(w)=0 or 1 and adding that increment to the counter. Retain counters only up to |A|-1 (higher counters can never decrease). Keep epsilon as a free parameter. Close each cycle as before and union the resulting attainable-value predicates over n<=|A|-1 and all nonempty A. Call this predicate BadAtt_d(q,tau,epsilon,z). By Hall's theorem and the exact sector objective it describes exactly the attainable gains of nonrecovering distinct unit dictionaries.

For the original domains d>=4, 0<S<1, alpha>0, 0<epsilon<1/2, the answer is

* if tau=alpha/2>=sqrt(2), REC=0;
* otherwise compute z_* from Att_d, and REC=1 exactly when BadAtt_d(q,tau,epsilon,z_*) is false.

It is important to test actual attainment of z_*, not equality of suprema: the bad condition contains strict inequalities, and a bad dictionary may approach but not attain the global maximum. The above procedure tests exactly the all-minimizer quantifier, including ties and overlapping caps. Alternatively leave the three input parameters free and apply QE to

0<tau<sqrt(2) and exists z [
 Att_d(q,tau,z) and not exists z' (Att_d(q,tau,z') and z'>z)
 and not BadAtt_d(q,tau,epsilon,z)].

This produces a quantifier-free semialgebraic description of the full successful-recovery set for each integer d, with an explicit recursive generator of every polynomial input. This is a complete effective characterization of the set in O45(1), as an algebraic decision procedure, conditional on the geometric theorem above; it is not the expanded partition or closed-form threshold requested by the more restrictive analytic reading of the problem. Part (2) is addressed independently by the earlier transfer witnesses.

## Scope and replay

The exact rational arithmetic implementation was executed locally; it verifies selected cases of the local integrals and compares the independent full-support and adjacent-sector computations. The symbolic QE recurrence is specified constructively but a full decomposition for a chosen arbitrary d has not been implemented or executed here. Its mathematical correctness follows from real closed field QE and the explicit semialgebraic kernels, not from the numerical tests. No claim of a practical runtime, external MAIS acceptance or end-to-end Lean proof. All preceding exact asymptotic and finite-width results are preserved. Other research lanes are unchanged.
