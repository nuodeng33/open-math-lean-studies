# O51: exact balance at the upper critical endpoint and the next symmetry-breaking layer

Independent candidate proof, 2026-12-10. Additive to TRANSITION-LAYER-PROFILE.md and SHARP-PURE-ONSET.md. Use the original equal-importance tied two-feature model, with q=1-S, v=q/3-q^2/4, and lambda=q(1-kappa q)/3. Global mixed optima have opposite signs by GLOBAL-STRUCTURE.md.

For positive squared magnitudes a,d, write c=sqrt(ad), s=a+d, m=(a-d)/(a+d), so a=s(1+m)/2, d=s(1-m)/2, c=s sqrt(1-m^2)/2. The sign of m simply exchanges labels. Put

kappa_*=25/8, zeta_*=-423/64, kappa(q)=kappa_*+zeta q,

with fixed real zeta.

## Theorem

For sufficiently small positive q:

* If zeta>zeta_*, every global optimizer is balanced mixed storage, unique up to simultaneous sign reversal. In particular this includes the former open endpoint kappa=25/8 exactly.
* If zeta<zeta_*, every global optimizer is asymmetric mixed storage. In this finer layer the normalized magnitude imbalance satisfies |m|/q -> x_*, where x_*>1/2 is the unique solution of

  (x_*-1/2)^2 = -4 C x_*,    C=141/128+zeta/6<0.

  The global energy improvement relative to the best balanced model, divided by q^5, tends to -min_{x>=0}[C x^2+(x-1/2)_+^3/6]>0.
* If zeta=zeta_*, the second-order inner comparison only shows that every limit of |m|/q is in [0,1/2]. It does not decide exact balance or the next shift.

In particular the leading displacement of the local balanced/asymmetric global transition on this scale is zeta_*; we do not claim the entire finite-q global phase surface or monotonicity of balance outside this window.

## 1. Uniform interior localization and profiling

Let q tend to zero with kappa(q)->kappa_*. The localization argument of TRANSITION-LAYER-PROFILE.md applies also to these varying kappa: the variance bound in its §1 uses only boundedness of kappa and the existence of a fixed interior trial whose leading q^2 improvement is positive at kappa_*. The same fixed trial continues to beat pure by a uniform positive multiple of q^2 for all sufficiently small q. Thus all global optima have a,d in a common compact interior rectangle in (0,1), s->1, and positive biases b_i=O(q). The profile convergence in that note is uniform on this compact rectangle and in bounded kappa, since kappa appears linearly in the explicit penalty. The limiting one-variable profile at kappa_* has a unique maximizer at equal magnitudes. The fixed-ratio comparison therefore gives a,d->1/2 for every global optimum. In particular m->0. The exact bias stationarity equation in that note gives b_i/q=(1-a_i)/2+O(q) uniformly on this rectangle. Consequently b_i/q->1/4. These facts also apply to the balanced restricted minimizer near this point. The explicit balanced local candidate below is feasible and has positive q^2 improvement, so no pure optimum can compete.

For one row define the own-uniform risk phi_a(z) as in the preceding notes:
    
P_a(z)=(a-1)^2/3+(a-1)z+z^2,
phi_a(z)=P_a(z) for z>=0,
phi_a(z)=P_a(z)+(a+1)z^3/(3a^2) for -a<z<0,
phi_a(z)=1/3 for z<=-a.

Let Phi(a,c,b)=integral_0^1 phi_a(b-cy)dy. In our neighborhood a,c stay positive, 0<b<c. Introduce the analytic expression obtained by continuing the middle cubic below -a instead of saturating there:

Phi_ext(a,c,b)=(a-1)^2/3+(a-1)(b-c/2)+b^2-bc+c^2/3
               -(a+1)(c-b)^4/(12 a^2 c).

This formula integrates the ordinary quadratic on the whole y interval and the cubic correction on y>b/c. Its difference from the actual Phi is nonnegative and explicit:

Phi-Phi_ext = (c-a-b)_+^3/(3 a c)
                +(a+1)(c-a-b)_+^4/(12 a^2 c).          (1)

Indeed for z=-a-h with h>=0, the constant 1/3 exceeds the continued cubic by h^2/a+(a+1)h^3/(3a^2). Integrating over the tail gives (1). This positivity is essential; ignoring the saturation would give a negative quartic at the limiting transition and an incorrect global conclusion.

Set b_i=q xi_i and S=1-q. The exact row expression on 0<b_i<c is

L_i=q(a_i-1)^2/3+q^2 R_q(a_i,c,xi_i),
R_q=-(a_i-1)^2/3+S[xi_i^2+(a_i-1)xi_i]+q^2 S xi_i^3/(3c)+Phi(a_i,c,q xi_i).

Define the analytic extended energy E_ext by replacing Phi with Phi_ext. Then

E_ext=q[1+(s-1)^2]/3+q^2 R_ext(q,s,m,xi_1,xi_2,kappa),

where R_ext sums the two extended rows and subtracts 2 kappa ad/3. Its xi Hessian at q=0 is 2 times the identity and its stationary xi values there are (1-a_i)/2. By the analytic implicit function theorem there are unique local stationary xi_i(q,s,m,kappa); the Hessian remains positive in a fixed small box near the base point (s,m,xi_i,kappa)=(1,0,1/4,kappa_*). These stationary values minimize there. After eliminating the biases the extended energy is

q[1+(s-1)^2]/3+q^2 F_ext(q,s,m,kappa).

The s equation is 2(s-1)/3+q (F_ext)_s=0. It has a unique analytic solution s_ext(q,m,kappa)=1+O(q) by its derivative 2/3 at q=0. The s Hessian of the extended energy is 2q/3+O(q^2)>0 on a fixed small rectangle, so this solution is its local minimum after bias profiling. In particular every actual global optimum, which is in this neighborhood by localization, has extended energy at least the extended profiled value at its own m. The implicit solutions for q>0 have 0<q xi_i<c, so they are also feasible actual model parameters.

Write E_ext,prof=q/3+q^2 P(q,m,kappa). The function P is analytic across q=0: s_ext-1 is divisible by q as an analytic function, hence (s_ext-1)^2/(3q) extends. By exchange symmetry P is even in m. At m=0 both squared magnitudes coincide, c=a=d, and the positive biases imply (1) is zero. Thus the exact balanced model at the extended minimum m=0 attains energy E_bal=q/3+q^2 P(q,0,kappa). All global balanced candidates near this point have at least this value. Any global balanced optimizer is localized here; moreover the balanced restricted optimum is localized here by the same variance and fixed balanced trial comparison: its limiting geometry has both squared magnitudes 1/2. The balance restriction excludes same-sign candidates below pure by the affine/sign comparison of GLOBAL-STRUCTURE.md (alternatively the fixed balanced subcritical sign localization gives the sign at this ray). Thus E_bal is the best balanced mixed value for the small-q comparison.

## 2. Exact analytic coefficient of the balanced tilt

Let F_0(s,m,kappa)=F_ext(0,s,m,kappa). Define J(s,m)=partial_q F_ext(0,s,m,kappa); the penalty correction is independent of q. Since the xi derivatives vanish at q=0, J is found by differentiating the unprofiled expression at xi_i=(1-a_i)/2. Explicitly define two single-row expressions

g(a,c)=Phi_ext(a,c,0)-7(1-a)^2/12,
j(a,c)=(1-a)^2/4+partial_b Phi_ext(a,c,0)*(1-a)/2.

Then F_0=g(a,c)+g(d,c)-2 kappa ad/3 and J=j(a,c)+j(d,c). Let a subscript [m^2] denote the Taylor coefficient at m=0, with s,kappa fixed. Exact elementary differentiation gives

F_0(s,0,kappa)=-(2 kappa s^2+3 s^2-11 s+6)/12,
[m^2] F_0= s(8 kappa s-7s-18)/48,
[m^2] J=-(2 s^2-3 s-8)/12.

These identities are independently reproduced in verify_exact_windows.py. In particular at s=1,

[m^2] F_0= kappa/6-25/48.

The profiling equation gives s_ext=1-(3/2)q (F_0)_s(1,m,kappa)+O(q^2). Substitution yields the analytic expansion

P(q,m,kappa)=F_0(1,m,kappa)
 +q [J(1,m)-(3/4)((F_0)_s(1,m,kappa))^2]+O(q^2).

All errors here are analytic in m,kappa in a fixed neighborhood, so Taylor coefficients are controlled as well. At kappa=kappa_*, (F_0)_s(1,0,kappa_*)=-5/8 and [m^2](F_0)_s=3/8. Also [m^2]J(1,m)=3/4. Thus the q coefficient in [m^2]P is

3/4-(3/2)(-5/8)(3/8)=141/128.

For kappa(q)=kappa_*+zeta q, evenness and analyticity now give

P(q,m,kappa(q))-P(q,0,kappa(q))
  = (C q+O(q^2)) m^2+O(m^4),
C=141/128+zeta/6.                                      (2)

All constants in the bounds may depend on the fixed zeta, not on small m and q. In particular the sign change of C is at zeta_*=-423/64. At the older endpoint kappa=kappa_* the sign is strictly positive.

## 3. Global exclusion of imbalance on the positive side

At an actual global optimizer, let a_min=s(1-|m|)/2 and b_min denote its bias. Its saturation correction (1) in E divided by q^2 is nonnegative. We have s->1 and b_min<=C_b q along any optimizing sequence, by §1. For small |m|,

c-a_min = s/2 [sqrt(1-m^2)-1+|m|] >= |m|/4

for s sufficiently near one and m sufficiently small (shrink the neighborhoods slightly if necessary). Thus for |m|>=L q with fixed sufficiently large L, c-a_min-b_min >= |m|/8, and (1) gives a lower bound c_0 |m|^3 for some c_0>0. This bound is uniform for such sequences. The other row correction is always nonnegative.

Use E>=q/3+q^2 P(q,m,kappa)+the nonnegative saturation corrections. For C>0, if 0<|m|<=L q, (2) alone is strictly positive relative to E_bal after division by q^2: the O(m^4) error is O(q^2 m^2), smaller than C q m^2. If |m|>=L q, (2) and the retained correction give a lower bound

(C q+O(q^2)) m^2 - C_1 m^4+c_0 |m|^3>0

for small q,m, since the cubic dominates the quartic. Every hypothetical nonzero-m globally optimizing sequence is excluded. Hence all global optima are exactly balanced for sufficiently small q. At balance the saturation is zero and the unique extended bias/scale minimizers give unique squared magnitudes and biases; the original sign theorem leaves simultaneous weight reversal. This establishes the finite-q endpoint claim, not just a curvature statement.

## 4. The negative side and a sharp inner profile

For any fixed zeta (including C=0), a global optimum has E<=E_bal. For |m|>=Lq the preceding estimates imply

(E-E_bal)/q^2 >= -C_2 q m^2-C_1 m^4+c_0 |m|^3.

Since m->0, this excludes |m|/q tending to infinity. Thus |m|=O(q) for all global optima along each fixed zeta ray.

Set |m|=q x with bounded x>=0. At an actual global optimum the smaller-slope row has

(c-a_min-b_min)/q = x/2-1/4+o(1),

using s->1 and b_min/q->1/4. The larger-slope row has c<=a_max, so its correction is zero. Also a_min,c->1/2. Thus (1) divided by q^3 tends to (x-1/2)_+^3/6. The fourth power term is O(q^4). Equation (2) divided by q^3 gives C x^2+o(1). These are uniform along bounded-x optimizing sequences, yielding the lower limit for (E-E_bal)/q^5 at least f(x)=C x^2+(x-1/2)_+^3/6 for each subsequential x limit.

Conversely for any fixed x>=0, take m=q x and the extended profiled parameters s_ext,xi_i from §1. They are feasible for small q. They have s_ext->1, xi_i->1/4, and the same saturation correction limit. Their exact objective thus satisfies (E-E_bal)/q^5->f(x). Comparison with these feasible trials proves convergence of the global value to min_{x>=0} f(x) and confinement of all subsequential optimizer ratios to its minimizing set. This comparison does not assume that the actual biases equal the extended biases when the tail activates.

If C<0, f decreases strictly on (0,1/2]. Above 1/2 its derivative is 2Cx+(x-1/2)^2/2. The equation (x-1/2)^2/x=-4C has exactly one root x_*>1/2: the left side increases strictly from zero to infinity on that interval. Hence f decreases then increases and has a unique negative minimum at x_*. In particular all global optima are asymmetric for sufficiently small q and |m|/q->x_*. If C=0, the minimizing set is [0,1/2], which leaves the finer equality layer unresolved. The positive case was established exactly rather than only asymptotically in §3.

## Scope

This is a classical candidate endpoint theorem and a next-order global asymptotic profile, not a full finite-q phase diagram. The previously open kappa=25/8 ray is now exactly balanced; the next transition displacement -423/64 is certified in the strict scaled rays. The equality zeta=zeta_* and the lower pure-onset endpoint kappa=9/4 are not resolved here. The companion verify_exact_windows.py checks the clipped integral, tail identity, analytic coefficients and the inner scaling algebra. Full Lean formalization and independent external review remain pending. No other research lanes are changed.
