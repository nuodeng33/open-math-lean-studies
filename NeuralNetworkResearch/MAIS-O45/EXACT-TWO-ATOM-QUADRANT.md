# O45: exact two-atom quadrant optimum

Independent classical/computational candidate proof, 2026-12-10. Additive to FIXED-WIDTH-CRITICAL-ALLOCATION.md. The exact two-atom problem at tau=1 is solved here; full O45 at arbitrary width and sparsity is not claimed.

## Result

There is exactly one optimal two-atom dictionary on the uniform positive unit square, modulo exchange, with unit directions

u=((1-p^2)/(1+p^2),2p/(1+p^2)), v=(u_2,u_1),

where p is the unique real root in (3589/10000,3591/10000) of

P=p^8-6p^7+22p^6+110p^5+76p^4-114p^3-70p^2+26p+3.

Its exact gain is H_2=Q(p), where

Q(p)=-4p^3(p-1)^3(p^4-8p^3-6p^2+8p+1)/(3(p+1)(p^2-2p-1)^4).

Numerically p=0.35897372184950982447..., H_2=0.00514661356710639940694..., the two angles are 39.4936085359 and 50.5063914641 degrees, and eta_2=(3[H_2-(sqrt(2)-1)^4/6])^(1/3)=0.08967847991075644709.... These decimals are evaluations of an isolated algebraic root, not the basis of certification.

## Global stationary-box certificate

Compactness, strict width improvement and normalization of indispensable atoms follow from the oracle equality condition in the earlier allocation proof. Every optimal dictionary has two distinct unit atoms in the open quadrant (axes cannot activate at tau=1). Parameterize u=(a,b)=((1-p^2)/(1+p^2),2p/(1+p^2)), v=(c,d)=(2r/(1+r^2),(1-r^2)/(1+r^2)), p,r in [0,1]. Label ordering gives p+r+pr<=1, and coordinate reflection followed by exchange permits p<=r. No symmetry or straddling assumption is made in the global search.

Fix the optimal code z(h) of a global optimum. The distinct unit atoms are linearly independent, so the code is unique and measurable. KKT gives ||z||_1=<h,Dz>-||Dz||^2<=||h||^2/4<=1/2. Its nonzero support has area at most 1-pi/4<1/4, since the oracle gain vanishes for ||h||<=1. Rotate the atoms through changes of absolute angles <=delta and keep the old codes fixed. The integrated fixed-code objective has first derivative zero at the optimum, because it attains the global optimum there and is bounded above by it under all nearby rotations. Its second derivative pointwise on the nonzero support is

-2||D'z||^2+2<h-Dz,D''z> >= -5 delta^2/2,

using ||D'z||<=delta/2, ||D''z||<=delta^2/2, ||h-Dz||<=sqrt(2)+1/2<2. Outside the support it vanishes. Taylor integration therefore bounds the deficit by 5 delta^2/16. On a parameter square of side h, its midpoint angle differs from any point by <=h because (2 arctan)'<=2. Thus any box containing a global maximum has maximum value <= center gain+5h^2/16. This bound is for boxes containing a global optimum, not for all arbitrary parameter points.

The exact center gain is computed by rational polygon clipping. Let rho=u dot v, p0=u dot h-1, r0=v dot h-1. The singleton-u chamber has p0>=0, r0-rho p0<=0 and gain p0^2; the reflected chamber uses r0^2. The coactive chamber has both p0-rho r0>=0 and r0-rho p0>=0 and gain p0^2+(r0-rho p0)^2/(1-rho^2). These follow from the KKT equations, with rho=1 handled as the duplicate singleton. For a triangle with twice area det and vertex values f0,f1,f2 of a linear function, its integrated square is det*((f0+f1+f2)^2+f0^2+f1^2+f2^2)/24. This permits exact fraction integration, without approximate quadrature.

The dyadic search on [0,1]^2 uses feasible lower bound at p=r=14359/40000, eliminates squares entirely on the disallowed side of label ordering or reflected domain, and eliminates any square with stationary upper bound strictly below the feasible lower bound. Remaining terminal squares must lie inside [3589/10000,3591/10000]^2. The actual exact run visited 1541 boxes, excluded 1121 (including label-order exclusions), retained 23 within the small square; other visited boxes were split. No depth-limit failure occurred. A separate rational enclosure run proved 0.089678<eta_2<0.089679.

## Local uniqueness and algebraic isolation

On the retained square the intersection of u dot h=v dot h=1 is (X,Y), with L=1-X=2p(1-r)/(1+p+r-pr), K=1-Y=2r(1-p)/(1+p+r-pr), m=b/a, n=c/d. Exact interval checking gives 0<L,K<1, a>b>0, d>c>0, K-mL>0, L-nK>0. The singleton-u chamber is the triangle from (X,Y) to (1,p) to (1,Y+mL); the singleton-v chamber is its exchanged counterpart. The coactive chamber is the quadrilateral with offsets (0,0),(L,mL),(L,K),(nK,K) from the common residual (X,Y). The exact objective by the triangle formula is

H=L^4/(12a^3 b)+K^4/(12d^3 c)
+[L(K-mL)(3L^2+(mL)^2+K^2+mLK)
+K(L-nK)(L^2+3K^2+(nK)^2+LnK)]/12.

Rational interval propagation through the value, gradient and Hessian verifies the following approximate enclosures (actual arithmetic uses exact fractions):
H_pp in [-0.052133,-0.044697],
H_pr in [-0.038425,-0.032349],
H_rr in [-0.052116,-0.044714].
Both diagonal upper bounds are negative and their product exceeds the squared maximum off-diagonal absolute bound. Strict concavity holds throughout the square, so localization and existence imply uniqueness there. Reflection exchanges p,r, forcing p=r. On the diagonal H=Q(p), with

Q'=-4p^2(p-1)^2 P/[3(p+1)^2(p^2-2p-1)^5].

Exact root counting gives one root in the isolation interval. The companion exact checker reproduces the rational formula, derivative, root count, localization and Hessian test; separate checks against rational polygon integration are sanity checks.

## Scope

This is a classical proof plus executed exact rational certificate for the uniform two-atom optimization. It evaluates eta_2 in the earlier width 5--8 allocation theorem. All-width finite-sparsity classification and finite-q ties at larger widths remain open. No end-to-end Lean or external peer review is claimed. Other research lanes remain untouched.
