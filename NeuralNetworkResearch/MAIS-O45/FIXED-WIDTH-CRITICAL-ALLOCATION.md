# O45: critical-scale allocation for every fixed width, with explicit stages at widths five through eight

Independent classical candidate theorem, 2026-12-10. Extends CRITICAL-PENALTY-SCALE.md and EXACT-CRITICAL-WINDOW.md beyond width four. It concerns the original four signed-coordinate source, unit-ball atoms, nonnegative codes and all-minimizer recovery criterion. Set q=1-S, tau=alpha/2=1-eta q^(1/3) with fixed eta>=0, and let d>=4 be fixed. The result is a leading critical-scale theorem, not a finite-q exact geometry theorem at widths greater than four.

For n>=0 define C_n as the maximal integral of G_{D,1}(h) over [-1,1]^2 with Lebesgue measure and n unit-ball atoms. In particular C_0=0. The quadrant coding problem on [0,1]^2 with n atoms restricted to that quadrant has optimum H_n (H_0=0). Set

M=H_1=(sqrt(2)-1)^4/6, delta=H_2-M, B=eta^3/3.

The exact results include

0<110/21609-M<=delta<M.

The second threshold eta_2=(3 delta)^(1/3) is an unevaluated variational constant, distinct from eta_1=(3 M)^(1/3). Its explicit rigorous lower bound is (3(110/21609-M))^(1/3), approximately 0.0820703801318; eta_1 is approximately 0.2450694000892. No assertion that the rational trial attains H_2 is made.

## 1. Arbitrary fixed-width leading allocation

Let V_d(q,tau) denote maximal expected gain. Then

lim_(q->0) V_d(q,tau)/q^2 = max_(0<=k<=4) { k B+C_(d-k) }.        (1)

Here k counts distinct signed coordinate axes in a limiting optimal dictionary. Every subsequential limit of globally optimal dictionaries has exactly k such axes for some maximizing integer in (1), with the remaining d-k atoms attaining C_(d-k). No duplicate slots can occur in such a limit. If the maximum in (1) has a unique maximizing k, this count and the optimal remaining-direction characterization hold for every subsequential limit. For each maximizing k, a fixed dictionary formed from any k distinct signed axes and a C_(d-k) optimizer attains the optimal leading coefficient. This last statement is leading-order attainment, not finite-q optimality or a claim that all leading ties persist.

Proof: at positive q,tau<sqrt(2), every global atom is distinct and unit, by the strict improvement with each added width and indispensable-atom normalization of PLANAR-RECOVERY.md §1. Compactness therefore allows limits of optimizing d-tuples. On a signed half-axis the scalar projection bound in CRITICAL-PENALTY-SCALE.md gives normalized gain at most B+o(1), and it is identically zero eventually if no limiting atom equals that signed unit axis. Thus a limit containing k distinct axes has normalized axial limsup at most k B. The normalized off-axis density converges uniformly to one, and compactness of codes for tau bounded away from zero implies convergence of the off-axis normalized gain to the Lebesgue integral for the limiting dictionary at tau=1. At tau=1 every active pair of atoms has nonnegative dot product by the KKT residual bound; in particular a signed axis cannot be active, since an active unit atom u must have u dot h >=1+z_u>1. Thus the off-axis limit is at most C_(d-k), even if axes are repeated.

For the lower bound, choose any k distinct axes and an optimizer for C_(d-k). At tau=1 all non-axis slots in that optimizer are indispensable, unit and distinct, and no axis is indispensable. These facts follow from strict width improvement for the uniform square: any finite dictionary omits an interior direction of norm >1, and adding that unit direction improves the gain strictly on an open set of positive measure. The improvement uses the same oracle equality condition as PLANAR-RECOVERY.md §1 and applies also from n=0 to n=1. Such an optimizer exists by compactness. Adding the k axes cannot affect its tau=1 off-axis gain. Each included axis exactly attains its maximal scalar half-axis gain at all small q, and each omitted half-axis has no gain eventually. This realizes the leading value k B+C_(d-k). Taking the maximum proves (1).

For an optimizing limit every inequality must be equality. In particular its k must maximize (1) and its remaining directions must attain C_(d-k). A duplicated axis slot or duplicate non-axis slot would reduce the number of effective non-axis slots, strictly reducing C_(d-k) by the strict width improvement (if d-k=0 there are exactly four distinct axes and no other slots). This proves the characterization. The q-dependent compactness argument is over fixed finite d only.

## 2. Exact quadrant allocation and a bound on marginal gains

At tau=1 the quadrant-separation proof in PLANAR-RECOVERY.md applies to uniform Lebesgue measure: an active unit atom satisfies u dot h>1, impossible unless atom and input lie in the same open quadrant. Axis atoms are inactive everywhere. Consequently

C_n=max_(n_1+n_2+n_3+n_4=n) sum_i H_(n_i),

where all n_i are nonnegative integers. Each H_n is attained and strictly increasing by the same interior-direction argument within the positive quadrant.

For one unit direction u=(a,b), a,b>0 and p=a+b, the exact quadrant singleton integral is J(p)=(p-1)^4/[6(p^2-1)]. It is strictly increasing in p>1; hence only the diagonal maximizes it and H_1=M. Every quadrant gain is bounded above by the sum of its singleton gains, by the nonnegative-active-cross-term argument. This proves C_n=nM for n<=4 (distinct quadrant diagonals attain the upper bound). It also proves H_2<2M, since equality would require both atoms exactly the same diagonal and their combined gain would be just M. Compactness and strict H_2>H_1 imply 0<delta<M.

The following occupancy facts from PLANAR-RECOVERY.md §§2–4 hold with unweighted uniform density, without taking a limit of a strict inequality established only for positive q. The original proof uses positivity of the quadrant density in the interior, reflection symmetry, the strict singleton maximum and its angular monotonicity. Each is valid for uniform density by the preceding integral. Here are the deletion and transfer arguments explicitly for this case.

If n>=4, an optimal quadrant allocation cannot have an empty quadrant: if empty, some other quadrant has at least two indispensable directions. Choose a nondiagonal direction there. Its deletion costs at most its singleton integral J<M by the nonnegative cross products. Insert a diagonal into the empty quadrant, gaining M, a strict improvement.

A fitted quadrant with at least two atoms has extreme directions strictly straddling the diagonal. The proof of PLANAR-RECOVERY.md §3 compares the rotation derivative of an extreme atom to its singleton derivative: when the input is to the right of the rightmost ray, the singleton residual satisfies all other quadrant constraints; for input to the left, the full code coefficient is no larger than its singleton coefficient, and the residual perpendicular component is no smaller than the input perpendicular component. The resulting derivative is no smaller than the singleton derivative, including when the atom is unused. Reflection gives the leftmost result. Thus an extreme strictly on the wrong side of the diagonal can move towards it with strictly positive integrated derivative. The extreme angles cannot equal the diagonal in a fitted multi-atom quadrant: if the rightmost ray equals the diagonal, it alone codes in a neighborhood of the corner (1,1), whereas another indispensable atom is used somewhere in the interior. Along a segment joining the latter input to a point in the corner neighborhood which is coordinatewise larger, that other ray's dot product remains >1. The optimal code is continuous (the two active unit rays are independent, and the active KKT line meets the unit circle in at most two points). Therefore some open patch has both the diagonal and another ray active. On that patch the rotation derivative comparison is strict: the other ray has negative perpendicular component relative to the diagonal, and the residual has strictly negative perpendicular component. Since the singleton derivative at the diagonal integrates to zero, rotation of the rightmost ray further right strictly improves the fitted quadrant. Reflection handles the leftmost ray. These arguments also apply to an isolated H_2 optimum. The rotations are justified by bounded codes and evaluating the old optimal code under the rotated dictionary, or the continuous-code envelope derivative on distinct-ray configurations.

For any fitted quadrant of m>=3 atoms, strict straddling ensures that after possible reflection the two leftmost rays have angles u<v<=pi/4. The cost of deleting the extreme u is exactly the two-ray increment Delta(u|v)=integral(G_{u,v}-G_v). For input angle <=v, after deletion the singleton v suffices (its residual satisfies all constraints to its right, or no remaining ray qualifies); with u present it can only be used alone or together with its neighbor v, because an intervening ray would violate KKT at a two-ray residual. For input angle >v, u cannot be used with v (the resulting h lies in their cone), nor with a farther ray (intervening constraint), nor alone (v's constraint would be violated). This proves the deletion identity. Rotate v toward the diagonal t while holding u fixed. The extreme derivative comparison just described, applied to the two-ray dictionary, shows Delta(u|v)<=Delta(u|t). The two-ray dictionary {u,t} cannot be optimal for H_2 by strict straddling, whereas its singleton t attains M. Thus

Delta(u|v)<=Delta(u|t)<H_2-M=delta.

These are precisely the transfer lemmas of the earlier proof, now justified for uniform density. They show that in a globally fitted allocation, a singleton quadrant and a quadrant with >=3 atoms cannot coexist: removing that extreme and refitting the singleton quadrant with two atoms gains delta and loses strictly less than delta.

For 4<=n<=8, since all four quadrants are occupied and a singleton cannot coexist with three or more rays in another quadrant, the only possible occupancies are n-4 doubletons and 8-n singletons. This includes n=8, where every quadrant must have exactly two. Therefore

C_n=4M+(n-4)delta   (4<=n<=8).                           (2)

Moreover for all n>=5, some quadrant has at least two atoms. If a chosen multi-atom quadrant has exactly two, replace it by the singleton diagonal, losing delta. If it has >=3, delete the extreme above, losing strictly less than delta. This supplies a feasible (n-1)-atom dictionary, proving C_n-C_(n-1)<=delta. For n>=9 there is necessarily a quadrant with >=3, so the inequality is strict. Together with C_n=nM for n<=4 this also bounds every one-step increase by M.

## 3. Explicit stages for d=5,6,7,8

For these widths all the terms in (1) are given by (2) or C_n=nM. The increment in the allocation value on increasing k by one is B-(C_(d-k)-C_(d-k-1)). This is B-delta while d-k>4, and B-M thereafter. Since delta<M, the maximizing counts at strict inequalities are:

B<delta: k=0; four quadrants filled, with d-4 optimally fitted doubletons and the rest diagonals.

delta<B<M: k=d-4; the remaining four atoms are exactly the four diagonals in the limit.

B>M: k=4; the remaining d-4 atoms are distinct quadrant diagonals in the limit.

At d=8 the two latter regimes both have k=4 and the remaining four atoms are the four diagonals. At B=delta the leading maximizing counts are k=0,...,d-4; at B=M they are k=d-4,...,4. These equalities are not finite-q selections.

For widths d=5,6,7, in the middle regime the recovery of all four signed source axes fails for every fixed tolerance epsilon<1-1/sqrt(2), eventually for all global optima: at least one signed axis is missing in every limiting configuration, and the non-axis slots are diagonals. In the high regime recovery holds for all fixed positive tolerances by compactness and the four distinct limiting axes. In the low regime the C_d optimizers have no signed-axis atoms; their compact optimizer set has a strictly positive minimum angular separation of any atom from any signed axis. This gives a common sufficiently small positive tolerance for which recovery fails eventually for all global optima. The low-regime statement is not a classification at arbitrary prescribed tolerance. At d=8 recovery holds throughout the middle and high regimes at every fixed positive tolerance.

For every fixed d>=8, even beyond the explicit n<=8 allocation formula, B>delta is sufficient for k=4 uniquely in (1): each C_(d-k)-C_(d-4) is at most (4-k)delta by the marginal bound, so adding all four axes strictly wins. Thus the critical-scale sufficient recovery threshold for all fixed widths >=8 is no larger than eta_2, strictly below the four-atom threshold eta_1. At d=8 eta_2 is sharp at the level of limiting axis count and sufficiently small fixed recovery tolerances. This does not classify every width >8 below eta_2.

## 4. Exact positive lower bound for the second threshold

The two unit directions u=(4/5,3/5), v=(3/5,4/5) give an exact rational lower bound on H_2 at tau=1. Let rho=u dot v=24/25, p=u dot h-1, r=v dot h-1. On the positive unit square there are three nonzero coding chambers (plus zero). The singleton-u chamber is p>=0, r-rho p<=0 with gain p^2, and the singleton-v chamber is its reflected counterpart. The two-ray chamber is p-rho r>=0 and r-rho p>=0, with gain (p^2-2rho pr+r^2)/(1-rho^2). This follows by solving the positive-support normal equations and checking KKT; the chambers overlap only on boundaries or with a zero coefficient, where the formulas agree.

Intersecting each pair of rational half-planes with the square and integrating the quadratic over the resulting polygons (triangulating and using integral_(unit simplex) x^i y^j dxdy=i! j!/(i+j+2)!) gives exactly

integral G_{u,v,1} = 110/21609.

The companion local script verify_o45_o51_next.py performs this calculation using exact rational polygon clipping and symbolic triangle integration. It certifies this rational value is larger than M by a rational upper bound on sqrt(2); the observed numerical difference is about 0.00018426297563153. Hence delta>=110/21609-M>0, and compactness gives delta<M as above. The trial is NOT asserted optimal, and no decimal estimate of the actual unknown H_2 is substituted for its variational definition.

## Scope and remaining obligations

This gives a general fixed-width limiting allocation principle, exact leading stages for widths five through eight, and a strict earlier sufficient recovery scale for every fixed width at least eight. It does not evaluate H_2 exactly, solve all C_n for n>8, resolve finite-q leading ties or characterize arbitrary finite sparsity. The classical allocation and compactness arguments reuse the stated earlier rotation/deletion proof, which is not end-to-end Lean formalized or externally refereed. The local exact integral is independently executed but does not verify the full analytical proof. Other research lanes are unchanged.
