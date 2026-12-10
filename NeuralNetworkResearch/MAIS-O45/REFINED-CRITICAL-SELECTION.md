# O45: refined critical selection through the third penalty coefficient

Independent candidate proof, 2026-12-10. Extends CRITICAL-PENALTY-SCALE.md and uses the uniform local-axis estimate from EXACT-FOUR-ATOM-RECOVERY.md. Width d=4, original signed-coordinate activation model, q=1-S, s=q^(1/3), tau=alpha/2, Delta=1-tau. All statements concern sufficiently small positive q on the indicated fixed rays.

## Theorem

Put w=sqrt(2)-1 and

eta_*=(w^4/2)^(1/3), C=2 w^3/3,
nu_*=C/eta_*, rho_*=w^2.

The three critical coefficients are approximately 0.24506940008919479, 0.19332703808148385, and 0.17157287525380990.

For Delta=eta_* s+nu s^2+rho s^3 with fixed real nu,rho:

* If nu<nu_* (or nu=nu_* and rho<rho_*), every globally optimal dictionary is exactly the four signed unit quadrant diagonals, up to permutation.
* If nu>nu_* (or nu=nu_* and rho>rho_*), every globally optimal dictionary is exactly the four signed unit coordinate axes, up to permutation.

In particular at the original leading critical coefficient Delta=eta_* s, the global optima are exactly the diagonal dictionary, not an arbitrary mixture of axes and diagonals. At the next equality Delta=eta_* s+nu_* s^2 the global optima are still exactly the diagonal dictionary. The remaining equality at rho=rho_* is not decided here. The same exact-geometry upgrade applies to the strict fixed leading rays Delta=eta s for 0<=eta<eta_* and eta>eta_*.

For any fixed positive recovery tolerance below 1-1/sqrt(2), the diagonal case fails recovery and the axis case recovers exactly. No assertion of a single finite-q transition or of a complete phase diagram is made.

## 1. Compactness and sharp leading localization

The gain and common compact code set are those in CRITICAL-PENALTY-SCALE.md. Let D_q be any sequence of global optima as q->0. Unit norms and distinct columns at each q follow from strict improvement with each width and normalization of indispensable atoms. Pass to a subsequence converging to D_*.

At Delta/s->eta_*, the leading argument of CRITICAL-PENALTY-SCALE.md applies unchanged (its axial integral limit depends only on Delta/s). The limiting dictionary consists of k distinct signed axes and 4-k distinct signed quadrant diagonals. There are no duplicate directions: duplicate axes cannot attain the sum of distinct-axis gains and duplicate diagonals cannot attain their summed singleton integral. Each limiting axis half-line must individually attain its leading maximal normalized gain M=w^4/6, since all four contributions sum to 4M and each individual upper bound is M.

For an axis e present in D_*, let u be the uniquely matching nearby atom, theta its small angular deviation, p=cos(theta)=max_j <e,D_j>. Define Delta_e=(1-tau/p)_+. The exact axial gain on this half-line, divided by q^2, is bounded above by Delta_e^3/(3q), by the scalar projection bound and the density q S^2(1-qx). Since Delta^3/(3q)->M and that half-line attains M, Delta_e/Delta->1. Thus for sufficiently small q it is positive and

Delta-Delta_e=tau(1/p-1)>=tau(1-p).
 
It follows that theta^2=o(s). More precisely, Delta_e>=Delta/2 eventually, and the difference of cubes implies

axial normalized gain <= Delta^3/(3q)-c_0 theta^2/s                 (1)

with a fixed c_0>0 along the sequence. Indeed Delta^3-Delta_e^3 >= Delta^2(Delta-Delta_e), Delta is comparable to s, q=s^3, and 1-cos(theta)>=theta^2/4 for small angles. Half-lines without a limiting axis have identically zero gain for all sufficiently small q, as their maximal projections stay bounded below 1 while tau->1.

## 2. Off-axis estimate with the axial deficit retained

Write z for any pointwise optimal code and y=h-Dz. The KKT conditions give u_j dot y=tau for active atoms and ||y||<=||h||<=sqrt(2). For any co-active pair, resolving the two unit atoms into their components along y and its perpendicular yields

u_i dot u_j >= 2 (tau/||y||)^2-1 >= tau^2-1 = -O(s).

Expansion of the gain at an optimum, followed by maximizing each singleton quadratic, gives

G_D(h) <= sum_j (u_j dot h-tau)_+^2
              + 2 sum_{i<j: u_i dot u_j<0} |u_i dot u_j| z_i z_j.   (2)

Only co-active pairs contribute to the second term. In the finite set of limiting directions, any negative limiting dot product is bounded away from zero; such a pair cannot be co-active for small q by the preceding KKT bound. Axis/diagonal pairs have limiting dot products +/-1/sqrt(2), so only nearly perpendicular pairs of the same kind need consideration.

No pair of distinct limiting perpendicular diagonals can be co-active for sufficiently small q along the sequence. Otherwise take a convergent subsequence of inputs h and bounded optimal codes z for which both constraints are equalities. At the limit tau=1, the perpendicular unit diagonal constraints force y=u_i+u_j, an axis vector of length sqrt(2). Since ||h||<=sqrt(2) and y dot Dz>=0, equality of norms forces Dz=0 and h=y. But y is outside [-1,1]^2. This is impossible even if one or both coefficients tend to zero.

Thus a negative cross term in (2) can only come from two nearby perpendicular axes. For an active axis atom u_i the KKT equality gives

z_i=u_i dot h-tau-sum_{j!=i}(u_i dot u_j)z_j
    <= Delta+|theta_i|+O(s)||z||_1
    <= C_1(s+|theta_i|),

where nonnegative cross terms can be dropped, negative active cross terms have magnitude O(s), and ||z||_1 is uniformly bounded. Therefore the cross correction in (2), uniformly for h in the square, is at most

C_2(s^3+s sum_axes theta_i^2).                                    (3)

For an axis atom at small angle theta from a signed axis, integrate its singleton gain over the square. After reflection its components are cos(theta), sin(theta). At each second coordinate the gain is bounded above by (cos(theta)x+|sin(theta)|-tau)_+^2. Its integral over x in [-1,1] is bounded by (Delta+|theta|)^3/(3 cos(theta)); integration over the second coordinate adds a factor two. Hence the singleton integral is O(s^3+|theta|^3).

For a nearby diagonal, reflect into the positive quadrant, set p=u_1+u_2 and a=u_1,b=u_2. For small q, p-tau>0 and p-tau<min(a,b), and positive singleton gain is confined to that quadrant. The corner-triangle integral over the full square is exactly

J_tau(p)=(p-tau)^4/[6(p^2-1)].

At p near sqrt(2) and tau near 1 its derivative with respect to p is strictly positive by continuity and the positive derivative at tau=1. Thus J_tau(p)<=J_tau(sqrt(2))=(sqrt(2)-tau)^4/6.

The off-axis density after dividing by q^2 is (1-q|h_1|)(1-q|h_2|)<=1. Applying (2)-(3) and the singleton bounds, and absorbing C_3 sum_axes(|theta|^3+s theta^2) into the negative axial deficits in (1) (since s->0 and the angles are bounded), yields the crucial uniform comparison along the localized sequence:

V(q,tau)/q^2 <= k Delta^3/(3q)+(4-k)(w+Delta)^4/6+O(s^3).       (4)

The estimate does not require an assumed expansion for the directions themselves. If k=0 there are no angular deficits or active negative pairs. Constants can be chosen on fixed sufficiently small neighborhoods of the finitely many limiting selections, once the individual Delta_e>=Delta/2 has been established.

## 3. Comparison of the two pure dictionaries

The exact axial singleton contribution of the fixed signed-axis dictionary gives a lower bound 4 Delta^3/(3q)-O(s^3) after normalization (the density factor differs from 1 by O(q)=O(s^3)). Its off-axis gain is nonnegative. The fixed diagonal dictionary has disjoint positive singleton regions, one in each quadrant, and achieves normalized gain at least 4(w+Delta)^4/6-O(s^3), by the corner integral and the density factor. Thus

V(q,tau)/q^2 >= 4 max{Delta^3/(3q),(w+Delta)^4/6}-O(s^3).        (5)

Equations (4)-(5) imply that if the difference of the two terms has a nonzero coefficient at order s or s^2, then every subsequential limiting selection is entirely of the winning kind. A losing column would cause an order-s or order-s^2 deficit that cannot be absorbed by the order-s^3 remainder.

To compute the coefficients, put Delta=eta_* s+nu s^2+rho s^3. The two terms expand as

Delta^3/(3q)=eta_*^3/3+eta_*^2 nu s+(eta_*^2 rho+eta_* nu^2)s^2+O(s^3),
(w+Delta)^4/6=w^4/6+C eta_* s+(C nu+w^2 eta_*^2)s^2+O(s^3).

The constant terms agree. The s coefficient of axis minus diagonal is eta_*^2(nu-nu_*). At nu=nu_*, the s^2 coefficient is eta_*^2(rho-w^2), since eta_* nu_*^2=C nu_*. The strict lexicographic comparison gives the asserted limiting geometry. The fixed leading strict rays instead use the leading comparison directly.

## 4. From limiting geometry to exact global geometry

### All axes

On an all-axis winning subsequence every axis must attain its full leading gain, as in Section 1 (on a strict leading ray, M is replaced by eta^3/3). The projection bound gives theta_i^2=o(Delta). The angular radius required for the local comparison in EXACT-FOUR-ATOM-RECOVERY.md is

delta_0=min(1/10,tau/4,sqrt(Delta/(1+3 tau))).

All angles lie in that radius eventually. Its Sections 1-2 apply uniformly to any already localized dictionary: the proof of the off-axis Taylor bound uses only that radius, and the axis advantage exceeds the possible off-axis loss whenever

q<3 S^3 tau Delta^2/8704.

Here Delta is asymptotic to a positive constant times q^(1/3), so the inequality holds for sufficiently small q. The gain is strictly lower than the exact-axis dictionary unless every theta_i=0. Since our sequence consists of global optima, all angles vanish eventually. The compact subsequence contradiction proves exact-axis uniqueness up to permutation over the entire sufficiently-small-q range on the ray. This invokes the local comparison, not its older sufficient global localization inequality.

### All diagonals

Near the four distinct diagonal limits, no two atoms can be co-active for small q: opposite limiting diagonal pairs are impossible by the KKT dot-product bound; perpendicular limiting pairs are impossible by the norm/corner contradiction in Section 2. This argument applies uniformly in h by compactness. Thus the actual gain is exactly the maximum of four singleton gains (including zero). For small q each positive singleton region belongs to its own open quadrant, because if one coordinate has the wrong sign the signed dot product is at most max(a,b)<tau. There is no axial contribution for any such atom. The expectation is therefore the sum of four independent weighted quadrant integrals.

For a reflected unit direction (a,b) near (1/sqrt(2),1/sqrt(2)), set p=a+b, k=ab=(p^2-1)/2 and L=p-tau. In corner deficit coordinates v,w', the density divided by q^2 is (S+qv)(S+qw'). The triangle av+bw'<L lies within the square. Direct integration, as in PLANAR-RECOVERY.md, gives the singleton expectation divided by q^2:

S^2 L^4/(12k)+S q p L^5/(60 k^2)+q^2 L^6/(360 k^2).

This is a smooth function of p near sqrt(2) with derivative strictly positive at q=0,tau=1 (equal to J_1'(p)). Its derivative remains positive in a fixed small neighborhood for sufficiently small q and tau close to 1. Each of the four atoms individually maximizes its contribution exactly at p=sqrt(2), hence exactly at the diagonal direction. Any deviation strictly decreases the total. The exact diagonal dictionary is a feasible competitor, proving exact global geometry for all sufficiently small q on each indicated ray.

## Scope and verification

This is a three-coefficient asymptotic selection theorem, plus exact geometry on the strict rays. It leaves open the next layer at simultaneous equality, the full finite-S and finite-width recovery boundary, and widths beyond four. The algebraic constants, previous profile and selected integral identities are checked by the executed companion verify_boundary_refinement.py. Compactness, KKT and the uniform comparison are classical candidate arguments, not end-to-end Lean formalization or independently reviewed results. Other problems and research branches remain untouched.
