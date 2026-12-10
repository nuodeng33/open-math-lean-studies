# O51: the equal-importance high-sparsity critical profile

Independent candidate proof, 2026-12-10. Additive to HIGH-SPARSITY-UNIQUENESS.md, SPARSE-PHASE-LIMIT.md, WEIGHTED-BOUNDARY.md and GLOBAL-STRUCTURE.md. Uses the same freely biased tied population model at I=1. In particular no change is made to any O4 or MF-25 lane.

Write q=1-S, v=q/3-q^2/4, and take lambda=q(1-kappa q)/3 with fixed real kappa and sufficiently small positive q. Define V_q as the global minimum of E=L_1+L_2+2 lambda w_1^2 w_2^2. Pure storage has value v. For a mixed opposite-sign network, let a=w_1^2, d=w_2^2, c=sqrt(ad), and use the label-invariant ratio t=sqrt(min(a,d)/max(a,d)).

## Theorem

Put

K(t)=(18+t+4t^2-3t^3)/8,
H_kappa(t)=2t^2(kappa-K(t))/(3(1+t^2)^2), 0<=t<=1,
T(t)=(3t^4+3t^3+19t^2+39t+36)/(16(1+t)).

Then (v-V_q)/q^2 tends to max_{0<=t<=1} H_kappa(t), which is nonnegative (H_kappa(0)=0).

* For kappa<=9/4 this limit is zero. Every globally optimal sequence has capped squared magnitudes approaching the pure axes. This does NOT establish that the exact optimizer is pure throughout this region at finite q.
* For 9/4<kappa<25/8 there is a unique t_* in (0,1) satisfying T(t_*)=kappa. Every global optimizer for sufficiently small positive q is mixed, has opposite signs and unequal magnitudes. The squared-magnitude pair, up to exchange, tends to (1/(1+t_*^2),t_*^2/(1+t_*^2)). Moreover there is exactly one squared-magnitude and bias configuration per label ordering, so only label exchange and simultaneous sign reversal give distinct global weight/bias tuples.
* For kappa>25/8, every global optimizer is mixed with opposite signs, equal squared magnitudes and equal biases for sufficiently small positive q. The squared magnitudes tend to (1/2,1/2), and the solution is unique modulo simultaneous sign reversal.
* At kappa=25/8, the optimizer is mixed and the ratio tends to one, but the argument does not decide exact equality of the finite-q weights at this endpoint.

All small-q assertions can depend on the fixed kappa. This is a critical-layer classification, not an evaluation of the exact finite-q transition surface. The full interval of asymmetric mixed geometry above extends the simpler explicit interval (9/4,5/2) certified without asymptotic optimization in §6.

## 1. Uniform localization or a vanishing product

By the sign theorem of GLOBAL-STRUCTURE.md, every mixed global minimizer has opposite signs. Attainment is as in SPARSE-PHASE-LIMIT.md; a best pure network is always feasible. Let A=min(a,1), D=min(d,1). Conditional on the other feature, the own-input prediction is monotone with Lipschitz constant a or d. By the independent-copy variance identity the variance of the residual is at least v(1-A)^2 or v(1-D)^2, respectively (when the corresponding slope is >=1 the lower bound is simply zero). Thus

E-v >= v[(A+D-1)^2+2(ad-AD)] - 2(v-lambda)ad.     (1)

Here v-lambda=q^2(kappa/3-1/4). A global optimizer has E<=v, and the nonnegative penalty bounds ad<=v/(2lambda)=O(1). If kappa<=3/4, (1) gives v-V_q=0; for equality at lambda=v the strict rigidity statement in WEIGHTED-BOUNDARY.md applies. For kappa>3/4, (1) gives

(A+D-1)^2+2(ad-AD)=O(q).

Consequently A+D tends to one and ad-AD tends to zero. A sequence whose improvement over pure is at least gamma q^2, with fixed gamma>0, must have ad bounded below by a positive constant from (1). In that case A,D are bounded away from zero and one, and eventually a=A,d=D lie in a compact subinterval of (0,1). The same interior localization applies along any subsequence for which ad does not tend to zero, regardless of whether the improvement has a positive q^2 limit. When the product tends to zero, (1) instead bounds the improvement by o(q^2).

## 2. Uniformly profiling the biases on interior compact sets

For opposite signs the row loss with own slope a and bias b is, for 0<b<c,

L(a,c,b)=qS(a-1)^2/3+S b^2+qS(a-1)b+qS b^3/(3c)+q^2 Phi(a,c,b),

where

Phi(a,c,b)=integral_0^1 phi_a(b-cy)dy,
phi_a(z)=P_a(z) for z>=0,
phi_a(z)=P_a(z)+(a+1)z^3/(3a^2) for -a<z<0,
phi_a(z)=1/3 for z<=-a,
P_a(z)=(a-1)^2/3+(a-1)z+z^2.

On a compact interior rectangle of a,d in (0,1), both c and a,d are bounded away from zero. Each row bias can be optimized independently. The optimum is positive and O(q), uniformly there. Indeed for b<0, the row prediction is between zero and its target on the whole square, and raising b toward zero strictly improves the own-only event. At b=0 the origin and nuisance-only bias derivatives vanish, the own-only derivative qS(a-1) is strictly negative with size bounded below by a positive multiple of q, and the two-active derivative is bounded times q^2. A row bias optimum therefore has b>0. Comparison with the b=0 row shows from the origin term that b=O(sqrt(q)); then stationarity and bounded derivatives of all other events give b=O(q). This reasoning applies uniformly also when the weights are not globally optimal but lie in the fixed interior rectangle. The compact code here is simply the scalar bias minimization: the row loss is continuous, grows for b->+infinity, and no negative bias can minimize in this rectangle.

Put b=q xi. Exactly,

L=q(a-1)^2/3+q^2 R_q(a,d,xi),
R_q=-(a-1)^2/3+S[xi^2+(a-1)xi]+q^2 S xi^3/(3c)+Phi(a,c,q xi).

On the rectangle and any fixed bounded xi interval containing the positive optima, R_q converges in C^2 to R_0. To justify the claimed regularity of Phi, phi is C^1 for a>0; its piecewise Hessians on the three displayed chambers are bounded on compact sets with a bounded away from zero. When differentiating the y integral, each boundary z=-a or z=0 is attained for at most one y because c>0. Differentiation of the first derivatives uses bounded difference quotients, and dominated convergence of the a.e. second derivatives gives a continuous Hessian in (a,c,b). This proves Phi is C^2, including where a chamber boundary reaches an integration endpoint. Its composition with c=sqrt(ad) is C^2 on the rectangle. All convergences used here are uniform on compact sets by continuity.

The limiting bias minimizer is xi_0=(1-a)/2 and the xi Hessian is uniformly positive for small q. Thus there is a unique row bias minimizer, xi_q=xi_0+O(q), by its exact stationary equation and the uniform Hessian bound. The minimized R_q converges in C^2 as a function of a,d to

Phi(a,c,0)-7(1-a)^2/12.

For clarity, the first derivatives of the minimized function are the parameter derivatives of R_q at xi_q; its Hessian is the Schur complement R_xx-R_xxi R_xixi^{-1} R_xix. These converge uniformly, since R_q is C^2, its xi curvature is uniformly positive, and xi_q converges uniformly. The value error is O(q) by bounded first derivatives of Phi and the stationary estimate. These formulas avoid relying on an unjustified analytic expansion across a clipping boundary.

Adding the two rows and the penalty gives the profiled energy exactly as

E_prof=q[1+(a+d-1)^2]/3+q^2 F_q(a,d),

with F_q converging in C^2 on such compact rectangles to

F(a,d)=Phi(a,c,0)+Phi(d,c,0)-7[(1-a)^2+(1-d)^2]/12-2 kappa ad/3,

and value error O(q).

## 3. The second-order profile on the segment

For interior magnitudes on a+d=1, order them by a>=d and write a=1/(1+t^2), d=t^2/(1+t^2), c=at. Integrating the clipped row formulas gives

Phi(a,c,0)=(a-1)^2/3-(a-1)c/2+c^2/3-(a+1)c^3/(12a^2),
Phi(d,c,0)=1/3+t*d*(d-3)/12.

The first formula integrates z from -c to 0 entirely in the middle clipping chamber. In the second, c>=d, so the saturated interval contributes 1/3 and the remaining fraction t of the integration interval has average (d^2-3d+4)/12. Both agree with the balanced formula when t=1. Substitution gives the exact identity

F(a,d)+1/4 = -H_kappa(t).

For each fixed t>0 the trial with a+d=1 and biases q(1-a)/2, q(1-d)/2 therefore gives improvement q^2 H_kappa(t)+O(q^3). If kappa>9/4, K(0)=9/4 and K is continuous, so some fixed t>0 has strictly positive H_kappa(t). This forces every global optimizer into an interior compact rectangle by §1.

To see that no q-dependent choice of slopes or biases improves the limiting coefficient, write s=a+d and u=log sqrt(d/a). On an interior rectangle containing the optimizer sequence, s->1 and u is bounded. Set a=s/(1+exp(2u)), d=s exp(2u)/(1+exp(2u)). The normalized magnitudes at s=1 remain in a compact interior rectangle. The objective there has the same profiled form with bounded derivatives of F_q in s,u. Replacing s by 1 at the same u gives a feasible competitor. Global minimality implies q(s-1)^2/3<=C q^2 |s-1|, hence |s-1|<=3Cq. Thus at an interior global optimum

(v-E_prof)/q^2 = H_kappa(exp(-|u|))+O(q).

If kappa<=9/4 and kappa>3/4, any subsequence with ad bounded below would force an interior t bounded away from zero and have H_kappa(t)<0 (K(t)>K(0) for t>0), a contradiction with feasibility of pure storage. Therefore ad tends to zero, (1) shows the improvement is o(q^2), and the capped magnitudes approach the pure axes. For kappa<=3/4 the same conclusions follow directly from (1) and strict rigidity at equality. For kappa>9/4 every sequence is interior; combining the last display with the fixed-t trials proves the asserted optimal value limit and confines all limit ratios to the maximizers of H.

## 4. Solving the one-dimensional profile

The relevant exact derivatives are

K'(t)=(1-t)(9t+1)/8,
H'_kappa(t)=4t(1-t)(1+t)(kappa-T(t))/(3(1+t^2)^3),
T'(t)=(9t^4+18t^3+28t^2+38t+3)/(16(1+t)^2)>0.

T(0)=9/4, T(1)=25/8. Thus for 9/4<kappa<25/8, H increases up to t_* and decreases afterwards. At that point its second derivative is strictly negative, since T'>0. For kappa>=25/8 it strictly increases on (0,1), with unique maximizer 1. At t=1, H''=(25/8-kappa)/3, strictly negative for kappa>25/8. When kappa<=9/4 the maximum is zero at t=0.

This completes the asymptotic energy and ratio classification. In particular the entire open interval (9/4,25/8), rather than only (9/4,5/2), has symmetry-breaking mixed optima for sufficiently small q.

## 5. Finite-q uniqueness away from the second endpoint

The C^2 control from §2 gives a further exact conclusion at each fixed kappa>9/4 other than 25/8. In the (s,u) coordinates, E_prof=q[1+(s-1)^2]/3+q^2 F_q(s,u). At s=1, F(1,u)+1/4=-H_kappa(exp(-|u|)). For asymmetric t_*, the two candidate minima in signed u have strictly positive u-curvature, from the strict negative curvature of H at t_*. For kappa>25/8 the only candidate is u=0. The same curvature there follows from H'(1)=0 and H''(1)<0; equivalently F is C^2 by §2, so the one-sided computation extends through zero.

Choose small disjoint convex boxes around the respective limiting points (1,u_*), (1,-u_*), or just (1,0). Continuity gives a positive lower bound on F_{uu} in each box. Uniform C^2 convergence then gives (E_prof)_{ss}=2q/3+O(q^2), (E_prof)_{su}=O(q^2), and (E_prof)_{uu}>=gamma q^2, gamma>0. The Hessian is positive definite for sufficiently small q by its positive determinant and leading diagonal entry. The exact profiled objective is strictly convex on each box. All global optimizers lie in their interiors by the localization and unique limiting ratio in §§1–4, so each box contains at most one global optimizer. Label exchange acts by u->-u and preserves the objective; existence gives one optimizer in each of the two boxes in the asymmetric case, or exactly one fixed under exchange in the balanced case. The independently optimized row biases are unique by §2 and exchange with the slopes. Opposite signs leave only the simultaneous sign reversal of both weights. At kappa=25/8 the limiting curvature vanishes and this convexity argument does not apply.

## 6. A finite rational witness independently of the asymptotic comparison

There is a direct certificate at q=1/10000, kappa=19/8, t=1/3, a=9/10,d=1/10,c=3/10, with trial biases q/20 and 9q/20. It shows every global optimum mixed and asymmetric without requiring an explicit sufficiently-small-q bound from §§1–5.

For balanced opposite-sign weights with squared magnitudes A>1 the penalty alone exceeds v since 2 lambda>v at these parameters. For 0<=A<=1, negative bias cannot improve over zero bias, as the prediction is bounded above by the target and monotone in bias there. For any b>=0, phi_A(z+b)>=phi_A(z)-b: the derivative of the pointwise squared error in z is at least -2x wherever it exists, so integration over uniform x and then over the intercept gives the claim, including A=0. The balanced zero-bias two-active risk is (A^2-3A+4)/12, continuously extended to A=0. Dropping the nuisance-only term and keeping the other three events gives

L_row >= S b^2+qS(A-1)b+qS(A-1)^2/3+q^2(A^2-3A+4)/12-q^2 b.

Minimizing the quadratic in b over the whole real line gives

R_lb(A)=qS(1-A)^2/3+q^2(A^2-3A+4)/12-q^2[S(1-A)+q]^2/(4S).

This bound applies independently to both biases, so the balanced energy is >= L(A)=2R_lb(A)+2lambda A^2. At the specified rational parameters L has positive quadratic coefficient and its minimum over all real A is strictly above v. The exact trial integral over the clipped intervals, and the exact quadratic minimization, give

v-E_trial = 116203773657601920019/4665600000000000000000000000000 > 0,
min L-v = 8209057037/39494568814800000000 > 0.

The companion script checks both fractions, positivity, the integral identity for the profile, all derivative formulas, and the endpoint constants. This witness also rules out all balanced optima even when unequal biases are allowed. At these parameters the trial beats every pure model, the sign theorem excludes same-sign mixed global optima, and the bound excludes all balanced opposite-sign mixed optima. The asymptotic version of this simpler balanced lower bound yields min L-v=q^2(5/12-kappa/6)+O(q^3), which also gives an independent proof of the smaller open asymmetric interval (9/4,5/2) without optimizing the full critical profile.

## Scope

Classical candidate proof with exact symbolic and rational replay. No full Lean build or independent external mathematical review. The exact global onset of mixed storage when kappa approaches 9/4 (possibly a finer q-dependent boundary layer), finite-q displacement near 25/8, all general sparsities and importances, and end-to-end formalization remain open. No official MAIS acceptance is claimed.
