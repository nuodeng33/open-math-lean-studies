# O45: exact finite-sparsity transition in the four-atom critical window

Independent candidate proof, 2026-12-10. This resolves the entire critical window, not merely another isolated coefficient, in the four signed-coordinate source at width d=4. It builds on CRITICAL-PENALTY-SCALE.md, REFINED-CRITICAL-SELECTION.md and the local exact-axis estimate of EXACT-FOUR-ATOM-RECOVERY.md. It does not claim the original all-width, all-sparsity O45.

Let q=1-S, s=q^(1/3), tau=alpha/2, Delta=1-tau, w=sqrt(2)-1 and eta_*=(w^4/2)^(1/3). Write D_A for the four unit signed coordinate axes and D_D for the four unit quadrant diagonals. Dictionary permutations are immaterial. Define the normalized expected gain per atom of these two fixed dictionaries:
    
A(q,Delta)= (1-q) Delta^3/(3q)+Delta^4/12,
D(q,Delta)= (1-q)^2 (w+Delta)^4/6
           +(1-q) q sqrt(2) (w+Delta)^5/15
           +q^2 (w+Delta)^6/90.

## Theorem

For any fixed closed interval [l,h] with 0<l<eta_*<h<infinity, for sufficiently small q>0, uniformly for l<=Delta/s<=h, every global optimum is exactly D_A or D_D. The optimal expected gain is 4q^2 max(A,D). There is a unique transition Delta_c(q) in that interval characterized by A(q,Delta_c)=D(q,Delta_c). Below it only D_D minimizes the original loss, above it only D_A does, and at equality both and no other dictionaries minimize. In particular at equality a hybrid selection of axes and diagonals is NOT optimal.

The transition is analytic in s near zero and has expansion

Delta_c = eta_* s + nu_* s^2 + rho_* s^3 + sigma_* s^4 + O(s^5),
nu_* = (2w^3/3)/eta_*,
rho_* = w^2,
sigma_* = (9128 sqrt(2)/405 - 25813/810)/eta_*^2
         = 0.10037031076436171233... >0.

This settles the previous triple-equality ray Delta=eta_* s+nu_* s^2+rho_* s^3: it is strictly on the diagonal side for all sufficiently small q.

For the original all-minimizer REC criterion with 0<epsilon<1-1/sqrt(2), REC=1 exactly above Delta_c and REC=0 at or below it throughout this window. At the equality point, the diagonal optimizer fails even though the axis optimizer succeeds. For larger tolerance epsilon>=1-1/sqrt(2) both dictionaries satisfy recovery.

## 1. Sharper localization at the leading tie

As in the preceding notes, unit norms and distinct atoms hold at each positive q. Suppose q->0 and optimal dictionaries converge (after a subsequence) with Delta/s->eta_*. The leading theorem forces their limit to consist of k distinct axes and 4-k distinct diagonals. Write theta_i for the signed angular deviations of the axis atoms from their matched axes, phi_j for deviations of diagonal atoms. Each limiting axial half-line must attain its leading upper bound eta_*^3/3 after dividing the total expected gain by q^2. Consequently theta_i^2=o(s) and the normalized half-axis contribution is at most

Delta^3/(3q)-c theta_i^2/s

with some c>0, exactly as in REFINED-CRITICAL-SELECTION.md §1. Half-axes without a matching limiting axis are inactive. This uses the projection bound and the exact density q S^2 (1-qx), and the inequality Delta_e>=Delta/2 proved in that section.

We retain an additional angular deficit in the off-axis comparison. For a near-diagonal atom the unweighted singleton integral is J_tau(p)=(p-tau)^4/[6(p^2-1)] with p=sqrt(2) cos(phi_j); its derivative in p is bounded below by a positive constant near p=sqrt(2),tau=1. Hence it is at most (w+Delta)^4/6-c' phi_j^2. For the axis singleton the unweighted off-axis integral is O(s^3+|theta_i|^3). The negative-cross KKT bound from the preceding note is O(s^3+s sum_i theta_i^2). The latter bound follows from u_i dot u_j >= tau^2-1 for coactive pairs and z_i<=C(s+|theta_i|) for axis atoms; negative limiting dot products and all perpendicular limiting diagonal pairs cannot be coactive. The latter exclusion uses y at the limit being an axis vector of norm sqrt(2) outside the input square, as in the preceding proof. The terms |theta_i|^3 and s theta_i^2 can be absorbed into half the strictly negative c theta_i^2/s term.

Since the off-axis density divided by q^2 is <=1, the nonnegative singleton and cross terms give

V/q^2 <= k A_0+(4-k) D_0 - c_1 sum_i theta_i^2/s
                           - c_2 sum_j phi_j^2 + O(s^3),
A_0=Delta^3/(3q), D_0=(w+Delta)^4/6.

The two exact fixed competitors give V/q^2>=4 max(A_0,D_0)-O(s^3): their density factors differ from 1 by O(q)=O(s^3), and their nonnegative extra gains can only help. Since k A_0+(4-k)D_0<=4 max(A_0,D_0), we obtain the uniform rates along this sequence

theta_i=O(s^2), phi_j=O(s^(3/2)).                         (1)

There is no assumed analytic expansion of the optimizing atom angles.

## 2. Sharp upper bound by the exact singleton totals

For a unit dictionary, optimal codes z have nonnegative coordinates, and KKT gives u_i dot y=tau on their positive support, y=h-Dz. Expanding the gain and maximizing each individual quadratic yields

G_D(h) <= sum_i (u_i dot h-tau)_+^2 + 2 sum_{i<j} (-u_i dot u_j)_+ z_i z_j.    (2)

As in §1, only nearly perpendicular axis pairs can contribute to the negative-cross term, since any negative limiting dot product and any distinct perpendicular diagonal pair are excluded from coactivity. For these axis pairs (1) gives |u_i dot u_j|=O(s^2); their coefficients z_i,z_j are O(s) by the KKT bound of the preceding note. Thus the correction is O(s^4) uniformly in h and has expectation O(s^4) after dividing the off-axis measure by q^2.

We estimate the axial and off-axis contributions separately. On every signed half-axis with a matching axis atom the scalar projection bound gives a contribution no larger than that of the exact axis atom, including the exact density; every other half-axis has zero gain for small q. The resulting normalized total equals at most k times the axial part of A.

For the off-axis integral of each near-axis singleton, compare to the exact matched axis direction. By (1), throughout the square the two linear projections differ by O(s^2). Both positive parts are at most O(s) and can be positive only in a strip of width O(s) near the corresponding side x=1 (after a signed coordinate symmetry): cos(theta)x+sin(theta)y>tau or x>tau requires x>=1-O(s). The squared positive parts therefore differ pointwise by O(s^3) on a set of area O(s), giving an integral difference O(s^4), also with the bounded density factor. Each near-diagonal singleton has positive region in its own quadrant and no axial gain. Its normalized weighted singleton integral is

S^2 L^4/(12 k_0)+S q p L^5/(60 k_0^2)+q^2 L^6/(360 k_0^2),
L=p-tau, k_0=(p^2-1)/2.

This follows by integrating (L-av-bu)^2(S+qv)(S+qu) over the corner triangle, a^2+b^2=1. Its derivative in p remains strictly positive near p=sqrt(2),tau=1,q=0 by continuity, so it is bounded above by the exact diagonal value D.

Combining the axial upper bound and the off-axis sum with the O(s^4) correction in (2) yields

V/q^2 <= k A+(4-k)D+O(s^4).                              (3)

Here A includes both axial and off-axis mass for each exact axis singleton, since the other coordinate has total probability one. The coordinate marginal density gives exactly q times the integral of (1-qx)(x-tau)^2 over [tau,1]; division by q^2 and simplification yield A as stated. In D_A the four singleton gains sum pointwise, since the two coordinates decouple and opposite axes cannot both contribute. In D_D the positive singleton regions are disjoint and no coactive pair occurs for tau sufficiently near 1; therefore its gain also equals the sum, giving D exactly.

## 3. Any mixed limiting selection has a strict order-s^3 loss

The eight possible limiting directions alternate axis and diagonal around a cycle. A selection of four distinct directions containing both kinds must contain an adjacent axis-diagonal pair. Indeed, avoiding all adjacencies would require the four cyclic gaps to be >=2, so all gaps equal 2 and the selection is all axes or all diagonals.

By square symmetry assume an adjacent pair tends to e=(1,0) and v=(1,1)/sqrt(2). Consider the off-axis patch

1-Delta/2 <= x <= 1, 4/5 <= y <= 9/10.

On this patch the single near-diagonal atom v_q alone attains the full dictionary gain for sufficiently small q. To see this, its singleton coefficient v_q dot h-tau is positive with a uniform positive margin. At the limiting patch x=1,tau=1 and v_q=v, the singleton residual is

r=(1,y)-v[((1+y)/sqrt(2))-1].

Its coordinates are r_1=(1-y)/2+1/sqrt(2), r_2=(y-1)/2+1/sqrt(2). Both are positive and uniformly less than 1 for the displayed y interval. Their sum is sqrt(2), and their absolute difference is 1-y<=1/5. Therefore the scalar product of r with each of the other seven unit directions is strictly less than 1 with a uniform margin. The perturbed singleton residual retains all the other KKT inequalities strictly by compactness and continuity. It is thus optimal for the entire dictionary. The limiting e atom is distinct from the selected v; its singleton gain nevertheless satisfies

(u_e dot h-tau)_+^2 >= Delta^2/16

on the patch for small q: by (1), u_e dot h=x+O(s^2), so u_e dot h-tau>=Delta/2-O(s^2)>=Delta/4. The patch has area Delta/20 and density after normalization (1-qx)(1-qy)>=1/2 eventually. Since the full gain there is the diagonal singleton alone, the singleton sum overestimates by at least Delta^2/16 pointwise, irrespective of the other singleton gains. We may replace (2) on this patch by the stronger bound with that axis singleton subtracted. On the complement the previous O(s^4) correction still applies. Thus (3) improves to

V/q^2 <= k A+(4-k)D-c_3 s^3+O(s^4)

with a fixed c_3>0, since Delta/s->eta_*>0. This contradicts the feasible lower bound V/q^2>=4 max(A,D). Hence no globally optimal sequence has a hybrid limiting selection.

## 4. Exact finite-q classification

Every sequence with Delta/s in [l,h] has a subsequence with a limiting ratio. If the ratio is not eta_*, the leading theorem selects one pure kind. At eta_* Sections 1-3 show the limit is one of the two pure kinds. On an all-axis subsequence, every axial half-line attains its leading bound and theta_i^2=o(Delta); the uniform localized comparison in EXACT-FOUR-ATOM-RECOVERY.md then applies since q/Delta^2->0. It strictly prefers the exact signed axes to every other already localized dictionary. On an all-diagonal subsequence the no-coactivity compactness argument of REFINED-CRITICAL-SELECTION.md §4 applies to all pairs, and the exact weighted singleton derivative in §2 strictly prefers the exact diagonals. Thus each convergent subsequence of optimal dictionaries of either limiting kind is eventually exactly that kind. The subsequence contradiction proves the claimed uniform classification for sufficiently small positive q in the fixed compact interval, not just along a fixed ray.

Because both pure dictionaries are feasible and global attainment holds, the value is exactly 4q^2 max(A,D). If A=D both attain the global value and there are no other optima, apart from permutation.

## 5. Exact transition and higher coefficient

For Delta/s in [l,h], A_Delta=(1-q)Delta^2/q+Delta^3/3 is of order 1/s, uniformly bounded below by a positive multiple of 1/s. D_Delta is bounded. Therefore A-D is strictly increasing there for small q. At the endpoints its limiting signs are opposite by the leading comparison l^3/3 versus h^3/3 and w^4/6. The unique crossing follows by continuity.

Substitute q=s^3, Delta=s z. The equation A-D=0 is analytic in s,z near (0,eta_*), since Delta^3/q=z^3; its z derivative there is eta_*^2>0. The implicit function theorem supplies an analytic z(s). The previous coefficients eta_*,nu_*,rho_* agree with REFINED-CRITICAL-SELECTION.md. At Delta=eta_* s+nu_* s^2+rho_* s^3+sigma s^4, the s^3 coefficient of A-D is eta_*^2 sigma + C_A-C_D, where

C_A=2 eta_* nu_* rho_*+nu_*^3/3-eta_*^3/3,
C_D=2 w^3 rho_*/3+2 w^2 eta_* nu_*+2 w eta_*^3/3-w^4/3+sqrt(2)w^5/15.

Substituting the lower coefficients gives C_A-C_D=25813/810-9128 sqrt(2)/405<0. The sign follows, for example, by exact rational bounds on sqrt(2). Thus the fourth coefficient is sigma_* stated in the theorem, strictly positive. All higher coefficients, if desired, are obtained from the single exact scalar root equation rather than further angular classifications.

## Scope

Classical candidate proof of an exact finite-q transition uniformly in the full compact scaled critical window at width four. The proof uses the prior leading localization and local exact-geometry estimates and has not been independently refereed or end-to-end Lean formalized. This is not a classification of arbitrary finite sparsity, arbitrary width or the full original O45. The companion verify_exact_windows.py checks the exact integrals, coefficients and strict fourth-coefficient sign. Other research lanes are untouched.
