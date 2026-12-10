# O45: sharp critical penalty scale for the four-atom signed-axis problem

Independent candidate theorem, 2026-12-10. Additive to PROOF.md, PLANAR-RECOVERY.md and EXACT-FOUR-ATOM-RECOVERY.md. No change to O4, MF-25, or other research lanes.

Use exactly the signed-axis warm-up W*=(e1,-e1,e2,-e2), width d=4, nonnegative codes, unit-ball atoms, q=1-S, and tau=alpha/2. The activation h=(X1-X2,X3-X4) has independent coordinates, each with an atom S^2 at zero and density q(1-q|x|) on (-1,1). Define the pointwise improvement over the zero code by

G_{D,tau}(h)=max_{z>=0} [2<h,Dz>-||Dz||^2-2 tau ||z||_1].

Write V(q,tau)=max_D E G_{D,tau}(h), so maximizing V is equivalent to minimizing the original population loss.

## Theorem

Fix eta>=0 and take tau(q)=1-eta q^(1/3), for sufficiently small positive q. Define

M=(sqrt(2)-1)^4/6,
eta_*=(3M)^(1/3)=((sqrt(2)-1)^4/2)^(1/3).

Then

lim_{q->0} V(q,tau(q))/q^2 = 4 max{eta^3/3,M}.

The critical coefficient is approximately 0.2450694000891948. More precisely:

* eta>eta_*: every sequence of globally optimal dictionaries approaches the four distinct unit signed coordinate axes, modulo column permutations. Consequently for every fixed recovery tolerance epsilon>0 in the original domain, every optimum recovers at sufficiently high sparsity along this ray.
* 0<=eta<eta_*: every sequence of globally optimal dictionaries approaches the four distinct unit quadrant diagonals, modulo column permutations. Consequently for every fixed 0<epsilon<1-1/sqrt(2), every optimum fails recovery at sufficiently high sparsity along this ray.
* eta=eta_*: every subsequential limit of optimal dictionaries consists of a selection of distinct signed axes and distinct quadrant diagonals, with four atoms total. Every such fixed dictionary has the same optimal leading q^2 coefficient. This does not decide which choices actually win at finite q or the order of the next correction.

The statements concern asymptotic recovery at fixed positive tolerance; they do not assert exactly axis-aligned atoms at each finite q on the high-eta side. Nor do they establish a complete finite-S phase diagram or uniqueness of a finite-q transition cap.

## 1. Uniform compactness and two disjoint input contributions

For tau in any fixed positive compact interval, every maximizing code lies in a common compact set: its original squared loss plus 2 tau ||z||_1 is no larger than ||h||^2<=2, by the zero-code comparison. The gain is consequently jointly continuous in D,tau,h by compact maximization, uniformly on compact parameter sets. Dictionary maximizers exist by compactness. At tau<sqrt(2) each globally optimal atom is a distinct unit atom, by the strict-width improvement and normalization argument in PLANAR-RECOVERY.md §1: a finite dictionary misses some interior square direction with norm above tau, and adding its unit direction gives strictly positive extra gain on a set of positive density; a nonunit indispensable atom can be normalized to strictly reduce code penalty. These facts apply to every q>0 considered here. We may therefore take limits of optimizers among tuples of four unit directions (limits may initially have duplicates).

Separate the origin (zero gain), the four signed open half-axes, and the off-axis part. On h=xe for 0<x<1 and signed unit axis e, let p_e=max_j <e,D_j>. If p_e<=0 then the gain is zero. Otherwise the scalar projection argument from PROOF.md gives

0<=G_{D,tau}(xe)<=(x-tau/p_e)_+^2<=(x-tau)_+^2.

The last inequality uses p_e<=1. The density on each signed half-axis is q S^2 (1-qx) dx. If tau<=1,

q S^2 integral_0^1 (1-qx)(x-tau)_+^2 dx
= q S^2 [ (1-q tau)(1-tau)^3/3 - q(1-tau)^4/4 ].

With tau=1-eta q^(1/3), this divided by q^2 tends to eta^3/3, including eta=0. When e itself is an atom, equality holds in the bound: the single coordinate-axis code attains it, and no dictionary can improve it further.

Consider now a sequence of dictionaries converging to D*. If e is not among the limiting unit atoms then max_j <e,D*_j><1. Thus p_e stays strictly below 1, and tau(q)>p_e eventually. That half-axis gain is identically zero from then on. If e is a limiting atom, the preceding upper bound applies regardless of the speed of approach to e. Let k be the number of distinct signed axes present in D*. The limsup of the total axial contribution divided by q^2 is at most k eta^3/3.

The joint off-axis density is q^2(1-q|x|)(1-q|y|) on (-1,1)^2 away from the axes. Uniform continuity of G, boundedness by ||h||^2 and tau(q)->1 give convergence of the normalized off-axis gain to the Lebesgue integral of G_{D*,1} over the square. No uniform expansion of support boundaries is needed.

## 2. A sharp upper bound for the limiting off-axis integral

At tau=1, for any optimal code of any unit dictionary, put y=h-Dz. The KKT conditions give <u_j,y>=1 for positive coefficients, and <u_j,y><=1 otherwise. In particular <y,Dz>=||z||_1>=0 and ||y||<=||h||<=sqrt(2). Any two used atoms form angles at most pi/4 with y and hence have nonnegative inner product. Expanding the gain and discarding the nonpositive cross terms on the positive support proves

G_{D,1}(h)<=sum_j (<u_j,h>-1)_+^2.

This bound holds with repeated atoms as well. An axis atom has singleton gain zero everywhere on the square, and cannot be used with a strictly positive coefficient: if it were, <u_j,h>=1+<u_j,Dz>>=1+z_j>1, impossible.

For a non-axis unit atom, reflections of coordinates reduce its singleton integral to u=(a,b), a,b>0, a^2+b^2=1. It is positive only in the positive quadrant. Let p=a+b and L=p-1. Because a,b<=1, one has 0<L<=min(a,b). Changing to deficit coordinates v=1-x,w=1-y and integrating over av+bw<L gives

J(u)= integral_square (<u,h>-1)_+^2 dh
= L^4/(12ab) = (p-1)^4/[6(p^2-1)].

The substitution s=av,t=bw reduces the integral to integral_{s,t>=0,s+t<L}(L-s-t)^2 ds dt=L^4/12. For p>1, the derivative of the last expression is (p-1)^2(p+2)/(3(p+1)^2)>0. It is zero at the axis limit p=1. Thus J(u)<=M with equality exactly at the four unit diagonals, since p<=sqrt(2) with equality iff a=b.

If D* has k distinct signed axes, it has at least k axis slots; the remaining at most 4-k non-axis slots each contribute at most M. Therefore

integral_square G_{D*,1} <= (4-k) M.

For equality, there can be no extra duplicate axis slots when M>0, and every non-axis slot must be a diagonal. Duplicate diagonals cannot attain equality in this sum: repeated identical atoms can be merged without changing attainable represented vectors or l1 penalty, whereas the sum counts their strictly positive singleton integral more than once. Conversely, when the non-axis atoms are distinct diagonals, each belongs to a separate quadrant. A singleton diagonal can be used only for h in that open quadrant, since in every other quadrant its dot product with h is at most 1. Thus the pointwise upper bound is attained by the singleton with positive gain when there is one. Axis atoms are inactive at tau=1. Such a mixed selection attains exactly (4-k)M.

## 3. Comparing the limits and recovery

Take any q sequence tending to zero and any optimizers. Pass to a convergent subsequence of unit dictionaries. The first two sections imply

limsup V/q^2 <= k eta^3/3+(4-k)M <=4 max{eta^3/3,M}.

For the fixed dictionary of four signed axes the axial contribution tends to 4 eta^3/3 and its limiting off-axis gain is zero. For the fixed dictionary of four distinct diagonals the axial contribution is eventually zero and the normalized off-axis gain tends to 4M. These two competitors give a matching liminf, so the optimal value limit exists. If eta^3/3>M equality forces k=4; if eta^3/3<M it forces k=0 and the singleton bound must be sharp, hence the four distinct diagonals. At equality the same sharpness condition gives the selection stated in the theorem. Every fixed such selection attains its indicated axial bound and its indicated off-axis integral, so is leading-order optimal.

The limiting classifications hold uniformly over the set of global optima in the sense of distance to the specified finite sets: otherwise compactness would supply a countersequence. On the high side, for every fixed positive tolerance, small disjoint neighborhoods of the four axes give the required injective match for every optimizer. On the low side, every limiting diagonal has largest signed-axis dot product 1/sqrt(2); for epsilon<1-1/sqrt(2) the strict margin prevents any match for sufficiently small q. These arguments establish the recovery assertions with the original all-minimizer quantifier.

The companion verify_transition_layers.py checks the triangle integral, derivative and a rational isolating bracket for eta_* (0.2450<eta_*<0.2451). Classical compactness and limiting arguments are not end-to-end Lean formalized or externally reviewed.

## Remaining obligations

Full finite-S and finite-width recovery boundary; the exact threshold at eta=eta_* and next-order selection; arbitrary width including allocating multiple atoms per quadrant; uniform-in-eta finite error constants. This result is a new asymptotic boundary, not a solution of all O45.
