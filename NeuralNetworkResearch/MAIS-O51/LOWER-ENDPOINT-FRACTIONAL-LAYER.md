# O51: fractional-order lower critical layer and first-order onset

Independent classical candidate proof, 2026-12-10. Extends SHARP-PURE-ONSET.md and TRANSITION-LAYER-PROFILE.md. Original equal-importance tied population model, q=1-S, v=q/3-q^2/4. Let

lambda=q(1-kappa q)/3, kappa=9/4+gamma q^(1/3), gamma_*=(81/2048)^(1/3).

The results below rely on the prior attainment, sign theorem and critical-profile localization. All limits are for q->0 through positive values.

## Theorem

For any fixed gamma<gamma_*, all global optima are exactly best pure storage for sufficiently small q. For any fixed gamma>gamma_*, every global optimum is mixed with opposite signs and unequal magnitudes. If t=|w_min|/|w_max|, then

t/q^(1/3) -> 16 gamma/3,
(v-V_q)/q^3 -> 512 gamma^3/81-1/4.

The sharp pure-storage threshold therefore satisfies

lambda_pure(1,1-q) = q/3-3q^2/4-(gamma_*/3)q^(7/3)+o(q^(7/3)).

In particular the old fixed lower endpoint kappa=9/4 is exactly pure. On the fixed ray gamma=gamma_* the normalized improvement tends to zero; any mixed global minimizing sequence has t/q^(1/3)->16 gamma_*/3. This does not classify whether the fixed equality ray itself is pure or mixed at each finite q.

At the actual threshold lambda_pure, for sufficiently small q, there is a nonzero mixed global optimizer tying best pure storage. All such mixed ties have t/q^(1/3)->16 gamma_*/3 as q->0. Thus the onset at finite q is discontinuous in the magnitude ratio, though the jump tends to zero as q->0.

## 1. Near-pure localization and exclusion of the smallest product rates

Allow gamma to vary over a bounded interval (the arguments and limits below also apply to convergent gamma sequences). Suppose E<=v at mixed global minimizers and q->0. By the critical-profile proof at limiting kappa=9/4, the capped squared magnitudes approach the pure axes and the product tends to zero. That proof applies with varying kappa because its variance inequality and compact-interior expansion are uniform for bounded kappa and its limiting interior profile is strictly above pure at every positive fixed t. By label exchange write a=w_large^2>=d=w_small^2>0, c=sqrt(ad), A=min(a,1); then d->0, A->1, c->0. The large-row own-only loss tending to zero shows a->1 and its bias tends to zero, as in SHARP-PURE-ONSET.md §1. In particular d~c^2. Both signs are opposite.

The variance inequality used there gives

(A+d-1)^2+2(c^2-Ad)=O(q c^2).

For c/q bounded along a subsequence, the conditional-mean variance lower bound of SHARP-PURE-ONSET.md §4 remains valid for bounded kappa and gives E>v, a contradiction. For c/q->infinity but c/sqrt(q) bounded, its §3 gives

E-v >= [3/2-2 kappa/3-o(1)] q^2 c^2 + [1/4-o(1)]q^3.

The first term is o(q^3) when kappa->9/4 and c^2=O(q). Again E>v. These arguments are subsequential and cover even c decreasing arbitrarily fast. Thus any remaining mixed optimizing sequence must satisfy c/sqrt(q)->infinity (otherwise pass to an excluded subsequence).

## 2. A uniform expansion in the remaining singular region

Because d~c^2 and sqrt(q)c=o(d), the variance bound now gives A+d-1=o(d), hence A<1, a=A<1. Both own slopes are strictly less than one. For each row the bias minimizes its own risk. Negative bias cannot minimize, since the opposite-sign predictor with nonpositive bias lies below its target and raising bias toward zero strictly improves the own-only event. The derivative at zero is negative by the same event. For positive bias the zero-zero event and the bound -2X on the other pointwise derivatives give

0<b_i<=q/(2S^2)=O(q).

Consequently b_i<c and d+b_small<c eventually, since c/sqrt(q)->infinity, d/c->0. For the larger row, b_large-c>-a. Both rows have the exact risk formula

L_i=qS(1-a_i)^2/3+S b_i^2+qS(a_i-1)b_i+qS b_i^3/(3c)+q^2 Phi(a_i,c,b_i),

where Phi(a,c,b)=c^(-1) integral_(b-c)^b phi_a(z) dz and phi_a is the three-piece clipped own-uniform risk of TRANSITION-LAYER-PROFILE.md.

The zero-bias two-active risks in this region are exactly

Phi(a,c,0)=(a-1)^2/3-(a-1)c/2+c^2/3-(a+1)c^3/(12a^2),
Phi(d,c,0)=1/3+(d/c)(d^2-3d)/12.

The large-row formula integrates the middle cubic throughout; the small-row formula uses its saturated interval z<=-d. Crucially, replacing the biases in the Phi terms by zero has total cost o(q^3) in the energy. For the large row, the derivative of phi_a on [-c,O(q)] is O(|a-1|+c+q)=o(1) uniformly, since a->1 and a is bounded away from zero; the averaged Phi derivative has the same bound. For the small row, throughout 0<=b<=O(q), b-c<-d. Thus its Phi derivative is [phi_d(b)-1/3]/c, of magnitude O((d+b)/c), by the positive-intercept quadratic formula. Its integrated change is O(q d/c+q^2/c)=o(q). Both row changes in Phi are therefore o(q); after the q^2 factor they are o(q^3).

Complete the square in the bias quadratic and discard the nonnegative square and nuisance-only cubic. With s=a+d and t=sqrt(d/a), write

a=s/(1+t^2), d=s t^2/(1+t^2), c=s t/(1+t^2).
F(s,t,kappa)=Phi(a,c,0)+Phi(d,c,0)-7[(1-a)^2+(1-d)^2]/12-2 kappa ad/3.

The exact identity qS(1-a)^2/3-S q^2(1-a)^2/4
= q(1-a)^2/3-7q^2(1-a)^2/12+q^3(1-a)^2/4 gives

E-v >= q(s-1)^2/3 + q^2[F(s,t,kappa)+1/4] + q^3(1/4-o(1)).       (1)

Here [(1-a)^2+(1-d)^2]->1. The zero-bias formulas make F analytic in (s,t,kappa) near (1,0,9/4), despite the original shrinking small-row slope; the c^3/a^2 and d/c terms are explicitly regular in these coordinates. In fact F(s,0,kappa)=-1/4-(s-1)^2/4. Thus |F_s|<=C(|s-1|+t) locally for bounded kappa. The error in replacing s by 1 in (1) is at most C q^2[(s-1)^2+t|s-1|], absorbed by the positive q(s-1)^2/3 term at a cost O(q^3 t^2)=o(q^3) by completing the square. The exact segment identity from the critical-profile note gives the uniform lower bound

E-v >= q^2 * 2t^2/(3(1+t^2)^2) * [K(t)-kappa] + q^3(1/4-o(1)),    (2)
K(t)=(18+t+4t^2-3t^3)/8.

Every error term is controlled along the hypothetical optimizing sequence in this region. In particular (2) does not extrapolate the old compact-interior O(q^3) remainder to a vanishing slope.

## 3. Inner scale, recovery of a matching upper bound

Let r=q^(1/3). For a mixed global optimum satisfying (2), t/r cannot tend to infinity: K(t)-kappa=t/8+O(t^2)-gamma r would then be positive. It cannot tend to zero either: the first term in (2) would be o(q^3), leaving the strictly positive q^3/4 term. Thus along mixed optimizing sequences t/r is bounded and bounded away from zero. Passing to a subsequence with t/r->x>0 and gamma->g, (2) yields

liminf (E-v)/q^3 >= f_g(x)=1/4+x^3/12-2g x^2/3.

For the matching feasible trial at any fixed x>0, set t=r x, s=1 and b_i=q(1-a_i)/2. The biases are positive and O(q), c~r x, d~r^2 x^2, so all exact risk formulas and estimates of §2 apply. The discarded bias squares now vanish and the nuisance-only cubic contributes O(q^4/c)=o(q^3). Therefore equality in the leading expression is attained:

(E_trial-v)/q^3 -> f_g(x).

The pure model of course has E-v=0 and is a separate competitor. It must not be represented by x=0 in f_g, whose 1/4 offset comes from loss of nuisance-present small-row bias mass when c/q->infinity.

If g<=0 then f_g(x)>0 for every x>0. If g>0 its unique positive minimum occurs at x=16g/3, since f'_g=x(x/4-4g/3). Its value is 1/4-512g^3/81. Hence the global value coefficient is min(0,1/4-512g^3/81) for g>0, and zero for g<=0. Strict positive gap excludes all mixed minimizers below gamma_*. Strict negative trial beats pure above gamma_* and confines every optimizer to the unique positive minimizer of f_gamma. At equality the only possible positive limiting ratio is 16 gamma_*/3. This proves all strict-ray statements and the zero improvement at equality.

## 4. Threshold and the finite-q mixed tie

Monotonicity in lambda follows directly from the nonnegative penalty; a fixed mixed network has strictly increasing energy with lambda. The threshold is the supremum of penalties for which some mixed energy is strictly less than v. The two strict rays gamma_* +/- any fixed epsilon squeeze it to the stated q^(7/3) asymptotic formula.

For completeness the preceding sequential estimates give a uniform separation in a closed gamma interval containing gamma_* in its interior: for sufficiently small q every mixed global optimum with gamma in that interval has t/r bounded above and below by positive constants, and a near 1, d near 0. Otherwise a contradicting sequence with a convergent gamma subsequence would violate §§1–3. Biases of these optima are in [0,q/(2S^2)], and a,d lie in bounded sets. At fixed sufficiently small q take penalties increasing to lambda_pure from below (inside that interval under the equivalent gamma parameter); choose global mixed optima at those penalties. They have t bounded below by a positive multiple of r at this fixed q. A convergent subsequence yields a mixed feasible limit of energy <=v at the threshold by continuity. No energy can be strictly below v at the threshold, since it would remain below for a slightly larger penalty. Pure is feasible, so this limit is a mixed global tie. Every mixed tie along q->0 has gamma->gamma_* by the threshold squeeze and must satisfy the equality-ray positive ratio conclusion of §3. This proves the jump assertion without resolving the still finer displacement of the threshold.

## Audit

The companion verify_o45_o51_next.py was actually executed in the local Python/SymPy environment. It checks the clipped integrals, the analytic segment identity and endpoint derivative, the bias completion identity, the limiting polynomial, its minimizing point and the exact gamma_* coefficient. The singular uniform bounds and compactness argument are classical candidate proof, not certified by that arithmetic checker or externally reviewed. Full Lean formalization, the next correction at gamma=gamma_*, the upper-endpoint finer tie, and general finite sparsity/importance remain open. No other research branch is modified.
