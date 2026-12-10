# O51: finite algebraic-root phase diagram and exact global threshold

Independent candidate theorem, 2026-12-10. Additive to GLOBAL-STRUCTURE.md and the exact lower/upper critical-window results. It addresses the full original parameter domain I>0, 0<S<1, lambda>0. The diagram is specified by finite algebraic root comparisons, not by enumerating an expanded cylindrical decomposition of the three-dimensional octant. The result relies on the earlier opposite-sign theorem, whose row comparison is recalled below, and the verified local quadratic expansion. External review and Lean formalization are pending.

## 1. Statement and conventions

Let q=1-S, mu=q/2, v=q/3-q^2/4, C=(1+I)q/3, B=min(1,I)v, K=C-B>0. A best pure model stores the more important feature with squared magnitude 1 and bias 0, predicting the dropped feature by mu. For I=1 both pure choices minimize within the pure class.

The original description of three geometries is not exhaustive. Besides pure storage of either feature and equal-magnitude opposite signs, unequal-magnitude opposite signs are possible. The following exact root diagram distinguishes all of these and every coexistence. It also distinguishes the disappearance of all opposite-sign superposition from the literal equal-magnitude branch; the latter is absent for I!=1.

For each of the 32 explicitly defined closed clipping chambers below, construct polynomials P,Q in t,h,k (coefficients in the input field). For rational functions N/D, define a finite set of positive real stationary values by the following rule:

  N-zD=0,
  N_t-z D_t=0, N_h-z D_h=0, N_k-z D_k=0,              (R)
  D>0, t>0, P>0, h>-1, k>-t,
  the chamber inequalities.

Values are retained only if a real solution satisfies every displayed guard. This is a finite-root definition, not a minimization over the continuum. Section 4 gives a constructive univariate polynomial for the finite value list, also on degenerate specializations. Strict or weak additional algebraic guards may be used to select particular geometries.

For the phase diagram put

  N=P^2, D=24t(Q+48 lambda t^3).

Let Z_<, Z_=, Z_> be the unions of stationary values from (R), respectively restricted to t<1, t=1, t>1, and in each case z>=K. Write z_<, z_=, z_> for their largest members, or -infinity for an empty list. Define

  Z=max(K,z_<,z_=,z_>).

The exact phase partition, allowing ties, is:

* Pure feature 1 belongs iff Z=K and I<=1.
* Pure feature 2 belongs iff Z=K and I>=1.
* Opposite-sign unequal weights with |w_2|<|w_1| belong iff Z=z_<.
* Opposite-sign equal weights belong iff Z=z_=.
* Opposite-sign unequal weights with |w_2|>|w_1| belong iff Z=z_>.

An empty-list -infinity cannot equal Z. In particular these are simultaneous membership tests rather than a priority rule that drops ties. When I!=1 the equality branch never wins, by the earlier balance theorem. No claim that a particular tilt direction must win for all I is needed.

The minimum regularized objective is C-Z. All mixed minimizers are recovered from the retained stationary solutions with z=Z by

  s=P/(Q+48 lambda t^3),
  (w_1,w_2)=+/- (sqrt(s),-t sqrt(s)),
  (b_1,b_2)=(s h,s t k),
  R=2s^2t^2,
  L=C-Z-2 lambda s^2t^2.

Thus the formula returns task losses as well as regularized energy and geometry. If there are multiple winning solutions it gives every one, not just a single selected minimizer.

For the exact disappearance threshold of all mixed storage, use a different pair of polynomials in the SAME chambers:

  N_c=P^2-24 K t Q, D_c=1152 K t^4.

Let U be the union of their strictly positive stationary values from (R). Set u_stat=max(U union {0}). Put J=max(1,I), let z0 be the unique root in (0,q/2) of

  S q z0^2+(q/2+2 S^2)z0-q^2/4=0,

and define

  H=q v+q(z0-q/2)^2/4+S^2 z0^2+S q z0^3/3,
  u_loc=(B-J H)/2.

Then the exact critical surface is

  Lambda(I,S)=max(0,u_loc,u_stat).                    (T)

For 0<lambda<Lambda every global optimizer is mixed; for lambda>Lambda only best pure storage minimizes. If Lambda>0, at lambda=Lambda pure minimizes, and mixed minimizers coexist exactly when Lambda belongs to U. Thus (T) also gives the following complete transition-order test at every positive threshold:

* Lambda in U: a discontinuous disappearance with positive interference jump; the left derivative of the optimal energy with respect to lambda equals the largest R among threshold minimizers, and the right derivative is zero.
* Lambda not in U: Lambda=u_loc, every mixed minimizing sequence from below tends to best pure storage (modulo its finite symmetries), R tends to zero and both one-sided derivatives of the optimal energy are zero.

This is an exact root-defined partition and threshold for every parameter point, including specialization, nonisolated stationary sets, pure/mixed ties and the open tilt boundary. It is not a tabulation of all connected parameter cells or a simplified elementary formula for the surface.

## 2. Row structure and the bias uniqueness reduction

For a mixed optimum the previous sign theorem implies w_1 w_2<0. Here is the additional useful row result. For a>0, c>0 define F_a(z)=E[(X-(aX+z)_+)^2] for a single sparse-uniform X. It has derivative

  F'_a(z)=0                                  for z<=-a,
          q(1-u)[a-1-(a+1)u], u=-z/a           for -a<z<0,
          2z+q(a-1)                          for z>=0.

It is flat to the left of -a, strictly decreasing from -a to its unique minimum m, and strictly increasing thereafter. Here

  m=(1-a)mu if a<=1, and m=-a(a-1)/(a+1) if a>1.

Also F'_a is convex on [-a,infinity) and F''_a>=0 on [m,infinity) where defined. These statements follow directly from the displayed derivative. At a>1, for example, the minimum is the nontrivial zero of the middle quadratic, and its second derivative is positive there.

The opposite-sign row risk at bias b is

  J_-(b)=S F_a(b)+(q/c) integral_(b-c)^b F_a(z) dz.

Its derivative is S F'_a(b)+(q/c)[F_a(b)-F_a(b-c)]. For b<=m it is nonpositive, strictly negative after the dead plateau and at m. For b>=m+c it is strictly positive. On (m,m+c), F'_a(b)>0, F'_a(b-c)<=0 and F'_a(b) is nondecreasing, so the derivative of J_- is strictly increasing (this also follows directly from monotonicity without requiring a second derivative at a knot). It changes sign between the two endpoints. Consequently the unique optimal bias b_*(a,c) lies strictly in (m,m+c). It is the unique zero of the displayed derivative there, a piecewise polynomial of degree at most three in b, with knots -a,0,c-a,c. Thus the biases of every mixed optimum are individually uniquely determined by its two slopes and cross magnitude, including at clipping ties.

The profiled row risk ell(a,c)=J_-(b_*(a,c)) is C1 for a,c>0. Uniqueness, the local boundedness of b_*, and continuity imply continuity of b_* by the compact subsequence argument. Differentiating the optimal value by the two fixed-bias comparisons (envelope argument) is justified by continuous derivatives of J_- in a,c,b. Moreover,

  ell_c=(q/c)[F_a(b_*-c)-(1/c) integral_(b_*-c)^b_* F_a(z) dz]>0.

Indeed stationarity gives F_a(b_*-c)>F_a(b_*) because F'_a(b_*)>0; unimodality bounds the integral average strictly below the left endpoint value. At any mixed global optimum, a=w_1^2,d=w_2^2,c=sqrt(ad). Vary a,d inversely with c fixed, and then scale a,d,c together. Stationarity yields

  a ell_a(a,c)=I d ell_a(d,c),
  a ell_a(a,c)+I d ell_a(d,c)+c[ell_c(a,c)+I ell_c(d,c)]+4 lambda c^2=0.

Hence each own-slope derivative is strictly negative at any mixed global optimum. These additional pruning conditions are not needed for completeness of the finite-root diagram.

For clarity, the prior sign theorem compares J_+ at its bias minimum to J_- with the same a,c. If F_a(b+c)<F_a(b), reverse the integration interval and the atom improves. Equality of these endpoints at a stationary bias can only occur on the left dead plateau, and moving the reversed endpoint strictly improves. If F_a(b+c)>F_a(b), stationarity puts b in (-a,m); let r>m with F_a(r)=F_a(b). Convexity of F'_a on [-a,infinity) implies F'_a(b)+F'_a(r)>=0 by the trapezoid bound on its integral, strictly when b<0. Monotonicity of F'' on this interval, and the constant dead tail, imply F_a(r+x)>=F_a(b-x) for x>=0. Comparing the overhangs of [r-c,r] and [b,b+c] proves the row inequality, strict for negative bias. If both original positive-cross biases are nonnegative, the network is affine rank one on the support and its weighted loss is at least B before positive regularization. Thus no positive-cross mixed global optimum remains. This recapitulates GLOBAL-STRUCTURE.md §1, rather than assuming a negative cross as an optimization ansatz.

## 3. Explicit polynomials on 32 closed chambers

Parameterize mixed opposite-sign weights by t=|w_2/w_1|>0, s=w_1^2, normalized biases h=b_1/s, k=b_2/(s t). Put H=(X-tY+h)_+, J_0=(tY-X+k)_+. Define

  M=E[XH]+I t E[Y J_0],
  D_0=E[H^2]+I t^2 E[J_0^2].

The energy is C-2s M+s^2(D_0+2 lambda t^2). At any competitive mixed point M>0, so its unique optimal s is M/(D_0+2 lambda t^2).

Here is a generator of every required polynomial (no integrations left). For a>0, g<0 and b real put levels l_0=b, l_1=b+a, l_2=b+g, l_3=b+a+g. On a closed chamber mark the active levels, writing p_i^j=l_i^j if marked, zero otherwise. Define

  T_num=12 a g S^2 p_0^2
        +4 S q [g(p_1^3-p_0^3)+a(p_2^3-p_0^3)]
        +q^2(p_3^4-p_1^4-p_2^4+p_0^4),
  U_num=a (partial_a T_num)-T_num.

Differentiate before substituting a,g,b, with the active level selection fixed. The exact moments are T=E[(aX+gY+b)_+^2]=T_num/(12 a g) and U=E[X(aX+gY+b)_+]=U_num/(24 a^2 g). This follows by integrating positive-part powers twice or by differentiating T in a at fixed g,b. The origin, the two uniform edges and the uniform square are all included.

For each of the two rows the descending level order is (1,3,0,2) when a>=-g and (1,0,3,2) when a<=-g. Take the first j+1 levels of the order active for j=0,1,2,3. Require its last active level >=0, and the next level <=0 if present. Exclude the completely dead row: its weighted loss alone is strictly greater than B, since q/3>v. For the first row use (a,g,b)=(1,-t,h), for the second (t,-1,k), with the reversed choice of orders. Split t<=1 and t>=1. Their two closed tilt sides and 4*4 bias choices make 32 chamber pairs. Include t>0,h>-1,k>-t. At t=1 or a vanishing level several closed chambers can coincide; their polynomials and first derivatives agree there.

Finally set

  P=-(U_num1+I U_num2),
  Q=-2(T_num1+I t^2 T_num2).

Then P=24t M and Q=24t D_0, with degrees at most 4 and 6 respectively in t,h,k. At fixed positive lambda the profiled gain C-E is P^2/[24t(Q+48 lambda t^3)]. The unprofiled moments are continuously differentiable on t>0: for T this follows from the square of the positive part; for U the switching set on the own-uniform component has measure zero since a>0, and the own-zero component multiplies X=0. This makes ambient gradient stationarity necessary even exactly on every knot. The executed symbolic checker also verifies the explicit matching values and all first derivatives on the chamber boundaries (512 identities). Thus (R) covers those boundaries without extra tangent-face assumptions.

At positive lambda no competitive solution has both rows fully affine, since a rank-one affine reconstruction has weighted risk at least B. That pair of chambers may be omitted in implementations, although retaining it with the competitive filters is harmless.

## 4. Why the stationary VALUE lists are finite, and how to generate them

This is the main difference from a black-box full octant projection or an unevaluated supremum. For EACH specialized input (I,S,lambda), take the explicit pair N,D from §1 in a chamber. Introduce one auxiliary variable w and the polynomial ideal

  <N-zD, N_t-z D_t, N_h-z D_h, N_k-z D_k, wD-1>.

The last equation saturates the rational denominator. Work over the coefficient field of the given inputs, or its algebraic closure. This ideal has a nonzero elimination polynomial in z, even if its spatial stationary set is positive-dimensional. Proof: on any irreducible component over an algebraically closed characteristic-zero field, in its function field one has N=zD with D invertible. Differentiating gives D dz=dN-z dD=0 because all three partial derivative equations hold. Therefore dz=0. A nonconstant z would be transcendental over the algebraically closed coefficient field, could be extended to a transcendence basis, and would admit a derivation taking dz to 1 (derivations extend over the separable algebraic extension in characteristic zero). Contradiction. Thus z is constant on each irreducible component. There are finitely many components, so their finitely many z values give a nonzero elimination polynomial. The same conclusion for the original coefficient field follows by extension of a Groebner basis to the algebraic closure.

A concrete procedure is: specialize the input parameters FIRST; compute a lex Groebner basis eliminating w,t,h,k before z; select the nonzero univariate members (constant 1 means no roots). Isolate their common real roots. For each positive root test the explicit real polynomial equations (R) and chamber inequalities with that root fixed. Discard infeasible roots; select geometry by adding t<1,=1,>1 as appropriate. Real-root feasibility over algebraic numbers is a finite real-algebraic calculation, for example by exact sign-invariant cylindrical algebraic decomposition; no optimization or unknown physical integral is part of this rule. One may instead enumerate only successively larger attainable stationary values with exact feasibility queries, which terminates by the finite-value lemma. The implementation permits time limits and reports unknown if a solver cannot finish; that is a resource limitation of the implementation, not an additional root branch.

This specializes before elimination and therefore includes vanishing leading coefficients, repeated roots and nonisolated critical sets. It avoids assuming a generic resultant remains nonzero at exceptional parameters. All initial polynomial equations of the saturated system have total degree at most eight, for both the gain and threshold systems. This gives a fixed finite polynomial construction per chamber, independent of any three-dimensional parameter-space CAD. Effectiveness on arbitrary noncomputable real coefficients is understood in the mathematical ordered-field sense; ordinary algorithmic evaluation uses algebraic inputs. The comparison formulas define the phase sets for every real input in the original domain.

## 5. Completeness of the phase comparison and the threshold formula

Attainment for lambda>0: on any minimizing sequence of value <=B+o(1), the product c=|w_1w_2| is bounded. If one squared slope escapes to infinity the other tends to zero. Bounded cross magnitude and bounded energy force the escaping row to be dead on own inputs X<=1-epsilon, uniformly in the nuisance input, for every fixed epsilon>0 eventually: a positive preactivation there would force unbounded output on a fixed positive-measure interval near X=1. Its limiting risk is at least q/3. The other row has risk at least v(1-d)_+^2 by the earlier independent-copy conditional variance bound, so its limiting risk is at least v. The weighted total exceeds B. Thus weights are bounded. The origin bounds positive biases and no row may be completely dead at energy <=B+o(1); a sufficiently negative bias would kill the row on the full compact support. Hence biases also are bounded. The same compactness is uniform on any closed positive-penalty interval. Continuity proves attainment.

By the sign theorem and scale profiling every mixed global optimum has a feasible stationary solution with z>=K. Conversely every retained stationary value is the energy gain of an actual feasible mixed network (take the positive optimized scale), and cannot exceed the global maximum. Including K from pure proves the finite phase comparisons in §1. It also proves that reconstructing all stationary solutions with winning value gives precisely all mixed global optimizers.

For the threshold, a normalized mixed ray can beat B at a positive penalty exactly when lambda is less than

  T(t,h,k) = (M^2/K-D_0)/(2t^2)
           = (P^2-24KtQ)/(1152Kt^4).

In particular every positive stationary value u of T is the penalty at which a feasible mixed network ties pure, and that network strictly beats pure at any slightly smaller positive penalty. Thus every u in U is <=Lambda, where Lambda denotes the supremum of positive penalties admitting a strict improvement below B (or zero if none). The variance bound of WEIGHTED-BOUNDARY.md gives Lambda<=B. The local quadratic calculation at the best pure point gives u_loc as above, and if u_loc>0, for every positive lambda<u_loc the best pure network is not even a local minimum, so Lambda>=u_loc.

For completeness the local calculation uses a small second weight, large-weight change and two bias changes. Minimizing its uniform directional quadratic form gives the positive-cross coefficient H_plus=q(4+10S-9S^2)/48 and negative-cross coefficient H_minus=H from §1. For S<=1/2 the trial z=1/2-S in the unminimized negative coefficient yields H_plus-H_minus(trial)=S^3(3-2S-4S^2)/12>0; for S>=1/2 the trial z=0 gives q(8S-3)/48>0. Thus H_minus is always the smaller coefficient. If the stored feature has importance J and the dropped feature m=min(1,I), the optimized cross quadratic coefficient is 2lambda-m v+J H. All other directions have positive quadratic cost. The uniform expansion in PROOF.md then gives strict local minimality at every lambda>u_loc and a decreasing feasible direction when lambda<u_loc. For I=1 both pure points have the same coefficient. The conclusion needs no decision at equality of the local expansion.

If Lambda>0, take lambda_j increasing to Lambda from below, with global mixed optimizers. Compactness on positive penalties gives a convergent subsequence. At Lambda no network can strictly beat B (strict improvement would persist at a slightly larger penalty). Its limiting energy is therefore B. If its weights are mixed, the normalized point attains T=Lambda and all positive T values are <=Lambda. Its gradient vanishes, including on clipping boundaries, and hence Lambda belongs to U.

If instead the limit is pure, Lambda cannot strictly exceed u_loc: choose a positive lambda0 strictly between max(0,u_loc) and Lambda. At lambda0 the finitely many best pure points are strict local minima by the uniform quadratic bound, with objective B and a fixed neighborhood excluding all other points of value <=B. The same exclusion holds for all penalties >=lambda0 by the nonnegative penalty. This contradicts the optimizing sequence approaching pure. Thus whenever there is no mixed limit, Lambda=u_loc>0. These possibilities, plus Lambda=0, prove (T). At positive Lambda a mixed tie is necessarily a stationary value of T, and a retained root Lambda in U itself gives a feasible tie; this proves both directions of the coexistence rule.

Let V(lambda) denote the optimal regularized value. At a positive threshold without mixed tie, any sequence of optima from below has subsequences converging only to best pure, hence R tends to zero. In general the threshold optimizer set is compact, let R_max be its maximum interference. For each delta>0 small, a threshold optimizer with R_max gives

  V(Lambda-delta)<=B-delta R_max.

On the other hand an optimizer at Lambda-delta has E_Lambda>=B, giving (B-V(Lambda-delta))/delta<=R(optimizer). By compactness all its limiting points at the threshold are global optimizers, so limsup R<=R_max. Squeezing gives the left derivative R_max, while V is constant above Lambda. If R_max>0, all sufficiently near-threshold mixed optimizers have R>=R_max, so disappearance has a strictly positive jump. If R_max=0 the derivatives vanish and disappearance is continuous. This covers all positive thresholds, not merely the sparse and dense ranges previously established.

## 6. Global shape of the threshold as importance varies

For 0<I<=1 and fixed S, the same threshold can be expressed for this argument as the supremum of zero and the affine lines in I

  [I(v-L_2)-L_1]/R,  R>0,

over all mixed networks, including either sign. This equality uses attainment and the sign theorem only to identify strict improvements with mixed global optimizers. Hence Lambda is convex, nonnegative and finite (<=Iv), and nondecreasing: any line that is positive somewhere on I>0 has strictly positive slope because L_1>=0. More quantitatively Lambda(I_2)>=I_2 Lambda(I_1)/I_1 for 0<I_1<I_2<=1, by taking the supremum of the same affine trials. It is strictly increasing wherever the smaller value is positive and is continuous on (0,1], including the endpoint by approximating the supremum at I=1 by an individual line. Label exchange gives Lambda(I,S)=I Lambda(1/I,S) for I>=1. Thus the normalized importance formulation reduces the domain by symmetry and gives a convex epigraph for the pure region (with boundary ties separately tested).

There is a nonempty low-importance zero-threshold interval by the explicit bound in GLOBAL-STRUCTURE.md; and Lambda(1,S)>0 for each 0<S<1 by its centered projection and strict clipping trial. Therefore for each fixed S and normalized penalty strictly between zero and Lambda(1,S), the importance crossing is unique. The formulas in §1 and (T) determine it exactly by root comparisons.

One additional explicit all-sparsity-slice theorem follows without a solver. For I=1 and S>=2/3 the global disappearance is first-order. Indeed H>=qv implies u_loc<=Sv/2. At lambda=Sv/2 consider opposite equal squared magnitudes a and zero biases. Its exact energy is

  2qS(1-a)^2/3 + q^2(a^2-3a+4)/6 + 2lambda a^2
  = A a^2+B_1 a+C_1,

where A=2qS/3+q^2/6+Sv>0, B_1=-4qS/3-q^2/2<0, C_1=2qS/3+2q^2/3. The minimizing a is positive and the exact identity

  4A(C_1-v)-B_1^2=-(1-S)^2(9S^3+25S^2-13S-5)/36

is strictly negative throughout 2/3<=S<1: the cubic is positive at 2/3 and its derivative is positive thereafter. Thus Lambda>Sv/2>=u_loc. Formula (T) forces a mixed tie and the positive-jump conclusion. This extends the previously proved high-sparsity first-order subregion.

## 7. Verification and limitations

The executed verify_stationary_selector.py regenerates the 32 polynomials, verifies degrees 4 and 6, 512 cross-knot C1 identities, 219 rational moment comparisons using independent antiderivatives, the exact threshold quotient, local sign comparison and the cubic first-order certificate. It additionally isolates a genuine full ambient stationary threshold value for I=1,S=9/10: on t=1,h=k in (0,1), the stationary bias is the unique root of

  h^7-7h^6+21h^5+115h^4-328h^3-993h^2-19760h+971=0

in (49/1000,1/20). All three ambient stationary equations are verified as multiples of that derivative. Its threshold value is about 0.02551881510747, certified strictly above 1/40 by a rational trial; this is a lower bound for the global threshold, NOT a certificate that this root wins the full list.

The optional resource-limited feasibility implementation is a prototype: some full stationary-system queries and even an algebraic restricted query returned unknown in the available solver time. No complete three-dimensional CAD or full root-list enumeration of all parameter cells has been executed. The mathematical candidate result is the exact finite-root formula and all-parameter partition defined above, with a complete elimination/root-feasibility construction; it does not pretend to be an expanded explicit table of connected phase cells, or an independently verified closed form. The preceding analytic critical-window proofs are preserved; other research problems and branches are untouched.
