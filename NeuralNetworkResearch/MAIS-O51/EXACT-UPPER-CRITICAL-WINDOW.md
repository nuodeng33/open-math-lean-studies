# O51: exact upper symmetry-breaking window and coexistence

Independent candidate proof, 2026-12-10. Extends UPPER-ENDPOINT-INNER-PROFILE.md; relies on its sign theorem, interior localization, analytic extended profile, and the first critical-layer analysis. This closes the finer upper window, not the general finite-S, arbitrary-I phase diagram. I=1, q=1-S, lambda=q(1-kappa q)/3. Write

kappa = 25/8 - (423/64) q + chi q^2,
e=sqrt(q),
chi_0=13213/768, B=-19/192, A(chi)=-13099/4608+chi/6.

For ordered squared magnitudes a>=d use s=a+d, m=(a-d)/(a+d), c=s sqrt(1-m^2)/2. Simultaneous sign reversal and feature exchange are understood.

## Result

There is a fixed neighborhood of chi_0 and a real analytic function chi_c(e) near zero, such that for sufficiently small q>0 throughout this neighborhood every global minimizer is exactly balanced and mixed if chi>chi_c(e), exactly asymmetric and mixed if chi<chi_c(e), and precisely these two geometries coexist at equality. The balanced and asymmetric configurations are each unique modulo the stated symmetries. No pure competitor wins here. In particular,

chi_c(e)=13213/768 + (19 sqrt(114)/2304)e + O(e^2).

The asymmetric geometry at the transition has

m=q/2 + (sqrt(114)/48) q^(3/2) + O(q^2).

Thus this fine symmetry transition is first order at each sufficiently small positive q (the imbalance jump vanishes as q->0). The previous fixed equality ray kappa=25/8-(423/64)q, corresponding to chi=0, is asymmetric for sufficiently small q. The proof of the latter uses the strict comparison in §3, which holds at any fixed chi<chi_0, not uniqueness away from the local window. These claims are classical candidate results; only the explicit coefficient calculations are verified by the accompanying executed script.

## 1. Analytic extended profile through the next coefficient

Use the notation of UPPER-ENDPOINT-INNER-PROFILE.md. Its analytic extended two-active row integral and the nonnegative exact correction are

Phi(a,c,b) = (a-1)^2/3+(a-1)(b-c/2)+b^2-bc+c^2/3
             -(a+1)(c-b)^4/(12a^2 c),
T(a,c,b) = (c-a-b)_+^3/(3ac)+(a+1)(c-a-b)_+^4/(12a^2 c).

Here Phi denotes the analytic continuation of the middle clipping formula, not the actual integral on the saturated tail. In the whole local neighborhood a,d,c stay bounded away from zero and both biases b_i=q xi_i are positive and less than c. The exact energy is q[1+(s-1)^2]/3+q^2 R, where

R_ext=sum_i [-(a_i-1)^2/3+(1-q)(xi_i^2+(a_i-1)xi_i)
              +q^2(1-q)xi_i^3/(3c)+Phi(a_i,c,q xi_i)]-2 kappa ad/3,
R=R_ext+T(a,c,b_1)+T(d,c,b_2).

Let F_ext be R_ext after minimizing the two bias variables locally, and let P(q,m,kappa) be the analytic extended energy profile after also minimizing s, with the constant q/3 subtracted and then division by q^2. The previous IFT argument gives this analytic profile. Its local stationary s,xi are unique in a fixed box, and the Hessian positivity in the successive minimizations gives a lower bound for every actual optimum localized in this box. The profile is even in m. At m=0 the tail is absent, so its value is the actual balanced optimum E_bal=q/3+q^2 P(q,0,kappa).

For an individual row write xi_0=(1-a)/2 and define

g=Phi(a,c,0)-7(1-a)^2/12,
j=(1-a)^2/4+Phi_b(a,c,0) xi_0,
l=Phi_bb(a,c,0) xi_0^2/2+xi_0^3/(3c)-Phi_b(a,c,0)^2/4.

The last term in l is the order-q^2 improvement from minimizing the bias: at q=0 its quadratic Hessian is 2, and the order-q bias derivative of R_ext at xi_0 equals Phi_b. Therefore

F_ext=F_0+q J+q^2 L+O(q^3),
F_0=g(a,c)+g(d,c)-2 kappa ad/3,
J=j(a,c)+j(d,c), L=l(a,c)+l(d,c).

The exact stationary scale equation is 2(s-1)/3+q (F_ext)_s=0. Expanding at s=1 and completing its quadratic gives

P= F_0 + q[J-3(F_0)_s^2/4]
   +q^2[L-3(F_0)_s J_s/2+9(F_0)_s^2(F_0)_{ss}/8]+O(q^3),

with all terms on the right evaluated at s=1. This follows by substituting s=1+q s_1+q^2 s_2+..., s_1=-3(F_0)_s/2; the coefficient involving s_2 cancels by stationarity. The expansion is analytic in m,kappa.

The exact symbolic checker upper_calc.py verifies the following coefficients before the scale substitution (brackets denote Taylor coefficients at m=0):

F_0(s,0,kappa)=-(2 kappa s^2+3s^2-11s+6)/12,
[m^2]F_0=s(8 kappa s-7s-18)/48,
[m^4]F_0=s(7s-26)/192,
J(s,0)=(s-2)(s+2)/24,
[m^2]J=-(2s^2-3s-8)/12,
L(s,0)=(s-3)(s^2-2s+4)/(36s),
[m^2]L=-(s^3-29s^2-16s+84)/(72s).

In particular the m^2 coefficients in the order-q and order-q^2 terms of P are respectively

V_2(kappa)=(4 kappa^2-13 kappa+28)/24,
W_2(kappa)=(1152 kappa^3-2640 kappa^2-1152 kappa-1517)/9216.

Substituting kappa=25/8-(423/64)q+chi q^2 cancels the constant and order-q tilt coefficient. Its order-q^2 coefficient is

A(chi)=chi/6 + W_2(25/8)-(423/64) V_2'(25/8)
      =chi/6-13099/4608.

The order-zero quartic is B=-19/192. Analyticity and evenness give, uniformly on compact chi intervals near the transition,

P(q,m,kappa)-P(q,0,kappa)
 =(q^2 A+O(q^3))m^2+(B+O(q))m^4+O(m^6).               (1)

The same expansion may be differentiated in m, because it is an analytic Taylor expansion on a fixed neighborhood, not a pointwise asymptotic estimate.

## 2. The global inner comparison at the former unresolved tie

The compact-interior and O(q) imbalance arguments in UPPER-ENDPOINT-INNER-PROFILE.md remain valid for bounded chi: all global optima are opposite-sign mixed, a,d->1/2, s->1, xi_i->1/4 and |m|=O(q). In its previous inner limit C=0; all subsequential x=|m|/q limits belong to [0,1/2]. To spell out the uniformity, kappa remains bounded and tends to 25/8, so the fixed mixed trial beats pure by a fixed positive multiple of q^2. The earlier variance and interior-profile estimates apply along arbitrary convergent parameter subsequences. The retained nonnegative tail gives the cubic lower bound for m much larger than q, excluding those sequences, and then the q^5 comparison excludes every limiting x>1/2.

Use (1) and nonnegativity of the exact tails. Along any sequence of actual optima with x->xbar in [0,1/2], the liminf of (E-E_bal)/q^6 is at least

f_chi(xbar)=A xbar^2+B xbar^4.

Conversely for every fixed x in [0,1/2] take m=q x and the extended profiled s,xi. These are feasible weights and biases. If x<1/2 the tail is absent eventually, and if x=1/2 its positive excess is O(q^2), because the analytic extended s=1+O(q), xi_i=1/4+O(q). Its correction divided by q^4 is then o(1). The resulting trial attains f_chi(x) as its normalized limit. Thus the global limiting coefficient equals the minimum of f_chi on [0,1/2], and all limiting x must minimize it. This holds also with chi converging along sequences.

Since B<0, the function is strictly concave in x^2 on [0,1/4]. Its minimum is attained only at one or both endpoints. The endpoint x=1/2 has coefficient A/4+B/16, zero exactly at chi_0=13213/768. Consequently for any fixed chi<chi_0 all sufficiently small-q global optimizers are asymmetric and |m|/q->1/2. For chi>chi_0 every optimizer has |m|/q->0; since A>0 there, (1) strictly excludes a nonzero imbalance of order o(q), even before adding the tails. The global optimizers are exactly balanced. Near chi_0, all optimizing sequences have their x limits among {0,1/2}. Since A is strictly positive on a sufficiently small fixed neighborhood of chi_0, the same lower bound excludes nonzero m=o(q) uniformly there. Hence actual global optima near this window are either exactly balanced or have |m|/q->1/2 along subsequences. No intermediate inner geometry can minimize.

## 3. The active-tail asymmetric branch

Work with ordered m>0 near x=1/2. At a hypothetical asymmetric global minimizing sequence, the smaller-slope row's signed tail excess is

H=c-d-b_2 = o(q),   H=m/2-q/4+O(q^2).

The second estimate follows once s=1+O(q), xi_2=1/4+O(q), as follows from the local stationarity and bounded derivatives below. The larger-slope row never saturates at its lower tail since c<=a and b_1>0. The only tail correction is T_+=H_+^3/(3dc)+(d+1)H_+^4/(12d^2c).

Let z=(s,xi_1,xi_2). At fixed m the actual stationary equations are the extended equations

Psi_ext(z)=(2(s-1)/3+q (R_ext)_s, (R_ext)_{xi_1}, (R_ext)_{xi_2})

perturbed by (q T_s,T_{xi_1},T_{xi_2}). The Jacobian of Psi_ext in z at the base point q=m=0,s=1,xi_i=1/4 is invertible: first row (2/3,0,0), and bias block 2 times identity. Thus on a sufficiently small fixed box it is uniformly locally invertible, with a uniform Lipschitz estimate to its unique extended zero (use the mean-value integral matrix, uniformly near the invertible base matrix). Here m=O(q), H=o(q), and H_s=O(m)=O(q), H_{xi_2}=-q. The tail derivatives in these equations are O(q H_+^2); the derivative of the smooth denominator multiplies O(H_+^3), which is smaller. Consequently actual z differs from the extended stationary z_ext by O(q H_+^2). This also justifies s=1+O(q), xi_i=1/4+O(q) used above.

At m/q->1/2, the extended m-derivative of the normalized energy is, by (1),

P_m=q^3(A+B/2+o(1)).

For chi in a sufficiently small fixed neighborhood of chi_0, A+B/2 is uniformly negative (at chi_0 it equals B/4). If H<=0 the actual m stationarity cannot hold, because the correction and its derivative vanish and the extended zero is unique. For H>0 the derivative at fixed z satisfies (T_+)_m=(2+o(1))H^2: H_m->1/2 and dc->1/4. The effect of shifting z on (R_ext)_m is O(q H^2)=o(H^2). Actual m stationarity now forces

H^2/q^3 -> -(A+B/2)/2

along convergent chi subsequences. Hence m=q/2+q^(3/2)y with y tending to the positive root y_0(chi)=sqrt(-2(A+B/2)).

To obtain a genuine analytic branch, replace the positive parts in T_+ by ordinary powers of H, and set q=e^2, m=e^2/2+e^3 y. In a neighborhood of the positive limiting y root the ordinary-power continuation is analytic. Apply the IFT to Psi including this analytic tail: the z Jacobian at e=0 is unchanged and invertible, yielding a unique analytic stationary z(e,y,chi). It is feasible for positive small e: H=e^3 y/2+O(e^4)>0, both biases positive, and the larger row has no saturated tail. The extended-to-active shift satisfies the same O(q H^2)=O(e^8) estimate. The m stationary equation evaluated at this z is analytic after division by e^6, because its leading terms are

A+B/2+y^2/2+O(e).

All lower powers vanish by (1) and the tail estimates; analyticity ensures divisibility, including as a function of y,chi. Its derivative in y at e=0 is the positive y_0. A further IFT yields a unique analytic y(e,chi). Every asymmetric global optimizer in the sufficiently small window must be on this branch by the preceding localization and rate, and the branch itself is feasible. The positive-sign geometry is excluded by the previous global sign theorem. The balanced branch is unique by the previous scale and bias argument. This proves the needed exact candidate exhaustion, without assuming global convexity of the objective.

## 4. Unique exact switching curve and first-order jump

Evaluate E_mix at the active-tail stationary branch. Its difference from E_bal is analytic in e and chi; it is divisible by e^12. Specifically, using m=e^2/2+e^3 y and (1),

(E_mix-E_bal)/e^12 = A/4+B/16
                     +e[(A+B/2)y_0+y_0^3/6]+O(e^2)
                   = A/4+B/16-e y_0^3/3+O(e^2).

The order-e contribution of the tail is H^3/(3dc)=e^9 y^3/6+O(e^10) in the q^2-normalized energy; its quartic is higher order. Replacing z_ext by the active z changes the extended value by a quadratic error O(e^14) or smaller in that normalized energy, since the variables shift by O(e^8) and the largest normalized scale Hessian is O(e^-2); thus it does not affect either coefficient. The value comparison uses actual feasible branches; no branch with a negative continued tail is used as a competitor.

The derivative of the normalized difference in chi at (0,chi_0) is 1/24. It follows by the IFT that it has a unique analytic zero chi_c(e) near chi_0, strictly increasing as a function of chi in the local comparison. Global attainment and §3 imply the global value is the minimum of the two actual branch values. This proves the exact all-minimizer classification and coexistence at equality.

At chi_0, y_0=sqrt(-B/2)=sqrt(114)/48. Differentiating the zero gives chi_c'(0)=8 y_0^3=19 sqrt(114)/2304. The nonzero imbalance at coexistence is as stated. The previous fixed tie chi=0 is on the asymmetric side by §2; the new fixed tie chi=chi_0 is also asymmetric because chi_c'(0)>0. The exact analytic curve removes the need to resolve successive isolated equality rays inside this window.

## Verification scope

The script upper_calc.py was executed in local Python/SymPy. It verifies the row continuation identity, the profile Taylor coefficients, A,B, chi_0, the positive root and chi_c'(0). It does not machine-prove the compactness or implicit-function steps. These are presented as classical candidate proofs building on the earlier notes. No external acceptance, complete finite-S/unequal-I diagram, or end-to-end Lean proof is claimed. All other research lanes are untouched.
