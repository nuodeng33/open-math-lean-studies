# O51: exact analytic lower critical window

Independent candidate proof, 2026-12-10, additive to LOWER-ENDPOINT-FRACTIONAL-LAYER.md. Equal importance I=1, q=1-S, r=q^(1/3), lambda=q(1-kappa q)/3, kappa=9/4+gamma r. Write x0=6^(1/3), gamma0=3 x0/16=(81/2048)^(1/3).

**Theorem.** There is a fixed open neighborhood of gamma0 and a real analytic function gamma_c(r) near r=0 such that for all sufficiently small positive r throughout that neighborhood, all global minimizers are pure if gamma<gamma_c(r), mixed if gamma>gamma_c(r), and both types (and no additional geometry) occur at equality. The mixed optimal squared magnitudes and biases are unique modulo label exchange and simultaneous weight sign reversal. In particular,

gamma_c(r)=gamma0+[5/(2 x0)] r+O(r^2),

lambda_pure=q/3-3q^2/4-(gamma0/3)q^(7/3)-[5/(6 x0)]q^(8/3)+O(q^3).

The former equality ray gamma=gamma0 is strictly pure. This closes the lower onset window, not O51 at general importance or sparsity. The proof below depends on the preceding sign, attainment and singular-localization results.

## Exact analytic mixed branch

The prior lower-endpoint proof, allowing gamma to vary on bounded intervals, localizes every mixed global minimizing sequence near gamma0 to t=r x, x near x0, a+d=s near 1, where a>=d are squared magnitudes and c=sqrt(ad). In detail, the prior uniform exclusions give t/r bounded above and bounded away from zero; along subsequences the limiting x must minimize f_gamma(x)=1/4+x^3/12-2 gamma x^2/3 among positive x and compete with pure energy zero. When gamma is near gamma0 this forces x near x0, by continuity and the unique positive minimizer x=16 gamma/3. The large and small row biases are positive, O(q), b_i<c, and the small row satisfies d+b_2<c. The large row has b_1-c>-a.

Set t=r x, a=s/(1+t^2), d=a t^2, c=a t, b_i=r^3 xi_i. For P_a(z)=(a-1)^2/3+(a-1)z+z^2, the exact averaged own-uniform two-active risks in these chambers are

Phi_L(a,c,b)=P_a(b)-(a-1)c/2-bc+c^2/3-(a+1)(c-b)^4/(12 a^2 c),
Phi_S(d,c,b)=1/3+[d(d^2-3d)/12+((d-1)^2/3-1/3)b+(d-1)b^2/2+b^3/3]/c.

The second integrates the saturated interval below -d, the middle clipped cubic, and the nonnegative interval. Both are analytic in (r,s,x,xi) across r=0 after substitution: c=r times a nonvanishing analytic function, all divided numerators have at least one factor r, and a stays positive. In particular the expression for Phi_S has no division by the vanishing own slope d.

For row i the exact energy is

L_i=q(a_i-1)^2/3+q^2[-(a_i-1)^2/3+(1-q)(xi_i^2+(a_i-1)xi_i)+q^2(1-q)xi_i^3/(3c)+Phi_i].

Add the penalty. The energy is q[1+(s-1)^2]/3+q^2 R with R analytic in all variables, including gamma. At r=0 the bias Hessian of R is 2 times the identity; the stationary xi_i=(1-a_i)/2. The analytic implicit function theorem yields unique local solutions in xi around (0,1/2) when s near 1 and x near x0. Positive Hessian on a small box gives uniqueness of bias minimizers there. All actual mixed optimum biases are in the box: from their stationarity equations xi_i=(1-a_i)/2+o(1), using b_i=O(q), c~r and the displayed formula. Eliminate xi to obtain F(r,s,x,gamma). The scale equation 2(s-1)/3+q F_s=0 has nonzero s derivative 2/3 at r=0, hence a unique analytic solution s=1+O(r^4). The sharper order follows from F(0,s,x,gamma)=-1/4-(s-1)^2/4, so F_s(0,1,x,gamma)=0. The scale Hessian is positive near the branch. The stationary biases obey xi_i=(1-a_i)/2+O(r^4) at the profiled s, by the exact bias stationarity equations: the Phi_b derivatives are O(r) (for the large row use a-1=O(r^2); for the small row use [P_d(b)-1/3]/c=O(r)). The nuisance cubic derivative in R is O(r^5). Thus xi_large~r^2 x^2/2>0 and xi_small~1/2, so the analytic candidates actually satisfy all stated clipping chambers for sufficiently small r. These estimates hold uniformly on fixed small x and gamma neighborhoods.

## Profile and exact switching

Let E_m(r,x,gamma) denote the analytic profiled mixed energy. The analytic difference E_m-v is divisible by r^9. Indeed the bias-completed segment identity of the preceding note, the analytic regularity just proved, and s-1=O(r^4) give

(E_m-v)/r^9=f_gamma(x)+r h(x)+O(r^2),
f_gamma(x)=1/4+x^3/12-2 gamma x^2/3,
h(x)=x^4/3-x/3.

To verify the next coefficient, changing s from 1 to its optimal value affects energy by O(r^11) (the gradient in s at 1 is q^2 O(r), the curvature is order q). Changing xi from (1-a_i)/2 affects energy by O(q^2 r^8). The segment coefficient from q^2*2t^2[K(t)-kappa]/[3(1+t^2)^2] is r^9(x^3/12-2 gamma x^2/3)+r^10 x^4/3. The completed bias term contributes r^9/4+O(r^11). The large-row Phi bias correction is O(r^5) before q^2, the small-row correction is -r^4 x/3+O(r^5) before q^2, and the nuisance-only cubic is O(r^11) in the energy. These identities are checked by verify_lower_window.py. Because the full profiled expression is analytic, the expansion and derivatives hold on a neighborhood; no differentiating a merely pointwise little-o bound is used.

At (r,x,gamma)=(0,x0,gamma0), f=f_x=0, f_xx=x0/4>0, and f_gamma=-2x0^2/3<0. Apply the implicit function theorem first to stationarity in x: there is a unique analytic x_m(r,gamma) near x0, with positive second derivative on a sufficiently small neighborhood. All mixed global optima for gamma in a fixed sufficiently small neighborhood and r small lie in that neighborhood by the prior localization, hence are this unique stationary branch. This step uses the uniform subsequence argument: otherwise pass to a limit gamma near gamma0 and a positive limiting x outside the neighborhood, contradicting the limiting f comparison. The branch is feasible, whether or not it wins against pure. Existence of global optima and the classification then imply the exact global energy is min(v,E_m(r,x_m(r,gamma),gamma)).

The normalized mixed-minus-pure energy at x_m is analytic and has gamma derivative -2x0^2/3 at the base point. A second implicit function application gives a unique analytic zero gamma_c(r), with strict negative derivative in gamma uniformly nearby. This proves the exact all-minimizer classification, including ties. Differentiating the zero at r=0 eliminates x_m' because f_x=0, yielding

gamma_c'(0)=-h(x0)/f_gamma(x0)=5/(2 x0)>0,

since x0^3=6. Substitution into lambda gives the stated q^(8/3) term. The monotone pure-threshold definition and earlier strict-ray squeeze identify this crossing with lambda_pure. The fixed ray gamma=gamma0 lies below it and hence is pure.

## Scope

Classical analytic candidate theorem, with local exact SymPy replay of integrals and coefficients. The earlier localization/sign arguments and analytic IFT proof have not been independently reviewed or end-to-end Lean formalized. The finer upper-endpoint transition and the full O51 phase surface are still open. No changes to other research lanes.
