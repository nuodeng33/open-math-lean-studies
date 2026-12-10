# O51: sharp second-order pure-storage onset at equal importance

Independent candidate proof, 2026-12-10. This closes the vanishing-product gap in TRANSITION-LAYER-PROFILE.md, without claiming the full finite-sparsity phase diagram. Use the original tied biased population objective with I=1, q=1-S, v=q/3-q^2/4, and lambda=q(1-kappa q)/3 for fixed real kappa. The best pure energy is v.

## Theorem

For every fixed kappa<9/4, all global minimizers are exactly best pure storage for sufficiently small q>0. For every fixed kappa>9/4 there is a mixed network strictly beating v, by the fixed-ratio trial in TRANSITION-LAYER-PROFILE.md. In particular, with the global threshold defined as the supremum of penalties admitting energy strictly below v,

lambda_pure(1,1-q)=q/3-3 q^2/4+o(q^2).

This strengthens the earlier zero second-order improvement and asymptotic pure geometry on the strict lower side. It does not settle the actual geometry at kappa=9/4, the finite-q correction to the coefficient 3/4, or other importances.

## 1. Localization and an exact variance bound

Use the sign theorem in GLOBAL-STRUCTURE.md: every mixed global minimizer has opposite signs. Suppose for contradiction that mixed global minimizers exist along a sequence q->0 at a fixed kappa<9/4. Write their squared magnitudes as a>=d>0, c=sqrt(ad), and A=min(a,1). The previous critical profile shows their capped magnitudes approach the pure axes, so d->0 and A->1, and ad-AD->0 with D=min(d,1). In particular c->0. This earlier localization is only used after the proof of that profile; the present argument does not assume a uniform expansion from the interior down to d=0.

For an opposite-sign row with own slope a, bias b and nuisance magnitude c, define f(X,Y)=(aX+b-cY)_+. The residual X-f(X,Y), as a function of X at fixed Y, has slope at least 1-A in the sense of increments. By the independent-copy variance identity,

L_large >= v(1-A)^2,    L_small >= v(1-d)^2

for d<=1, with no sign restriction on biases. These same increment bounds hold for the conditional-mean residual as a function of X (condition on X and average over Y). The second inequality and E<=v give L_large <= v[1-(1-d)^2]=o(q). The event Y=0, X uniform has weight qS. Hence integral_0^1 [x-(ax+b_large)_+]^2 dx ->0. This implies a->1, b_large->0: choose points in two disjoint fixed positive intervals separated by a positive gap where the squared error tends to zero (possible by the integral bound). At both points the output is eventually positive, subtract the two affine approximation identities to obtain a->1, and then b_large->0. Consequently d/c^2=1/a->1.

For uniform x above max(0,(c-b_large)/a), all Y in [0,1] give active gates. This threshold tends to zero. At those x the conditional variance of the residual given X=x is exactly c^2 v. The law of total variance, retaining the variance of the conditional-mean residual as well as this conditional variance, gives the strengthened large-row bound

L_large >= v(1-A)^2 + q(1-o(1)) c^2 v
        = v(1-A)^2 + (1/3-o(1)) q^2 c^2.        (1)

All little-o statements here and below concern the hypothetical minimizing sequence.

For later use, for any d<=1 the exact identity

v[(1-A)^2+(1-d)^2]+2 lambda c^2-v
 = v[(A+d-1)^2+2(c^2-Ad)]-2(v-lambda)c^2
 >= -2(v-lambda)c^2                                   (2)

uses c^2=ad>=Ad. In our scaling, -2(v-lambda)=(1/2-2 kappa/3)q^2.

## 2. A uniform small-row bias bound

Let b denote the bias of the small row (slope d). At a global optimum it minimizes this row's risk at fixed slopes. Since 0<d<1 eventually and the cross sign is negative, a negative bias can be improved by raising it to zero: on the whole square the output stays below its target, and the own-only event has a strict improvement. At zero the derivative in b is strictly negative, from the own-only event while other residuals are nonpositive in output-minus-target convention. Thus b>0. The risk is differentiable at b>0: the origin is active and the continuous components have switching sets of zero measure because d,c>0. Every pointwise bias derivative is bounded below by -2X, and the zero-zero event contributes 2 S^2 b. At an optimum stationarity therefore implies

0<b<=q/(2 S^2)=O(q).                                    (3)

This bound is independent of the ratio c/q.

## 3. Case c/q -> infinity: keep the missing-nuisance-event cost

Here d/c->0 and b/c->0, so d+b<c eventually. Condition the small row on the nuisance Y. At Y=0 (probability S), the predictor is dX+b, and completing the square gives exactly

L_small,Y=0 weighted = S[v(1-d)^2+(b-q(1-d)/2)^2].

At uniform Y (probability q), conditional on own X=x, the positive gate is confined to 0<=y<(dx+b)/c. Its integrated prediction is (dx+b)^2/(2c). Dropping the nonnegative prediction-square cost bounds the improvement over the zero prediction by

2 E_X [X (dX+b)^2/(2c)]
 = q/c [d^2/4+2db/3+b^2/2].

Multiplying by the nuisance event weight q, the resulting uniform lower bound is

L_small >= S v(1-d)^2 + q^2/3
             - (q^2/c)(d^2/4+2db/3+b^2/2).             (4)

Since d=c^2/a, a->1, b=O(q), and q/c->0, the three error terms have respective orders O(q^2 c^3), O(q^3 c), O(q^4/c). The first two are o(q^2 c^2); the last is o(q^3). Exactly,

S v(1-d)^2+q^2/3
 = v(1-d)^2+q^2[(2d-d^2)/3+q(1-d)^2/4].

Thus (4) is at least

v(1-d)^2+(2/3-o(1))q^2 c^2+(1/4-o(1))q^3.

Adding (1), the penalty, and using (2) yields

E-v >= [3/2-2 kappa/3-o(1)] q^2 c^2
          +[1/4-o(1)]q^3 >0

for kappa<9/4, contradicting global optimality. In particular, one must retain the positive q^3 contribution of missing nuisance events: treating all bias errors as merely O(q^3) would not be uniform when c^2 is small.

## 4. Case c/q bounded: conditional-mean variance

Along a subsequence c<=Cq for some fixed C>=1, d=O(q^2). In the small row, the derivative of the contribution from Y=0 is exactly S[2b+q(d-1)] because b>0. The remaining contribution from uniform Y has derivative O(q^2): its positive derivative is bounded by 2q(d+b)=O(q^2), and its negative derivative in absolute value by 2q E X=q^2. Stationarity yields b=q(1-d)/2+O(q^2), hence b>=q/4 for small q.

Let h=min(1,1/(8C))>0 and g(y)=E_X (dX+b-cy)_+. For y<=h every gate is active, so g(0)-g(y)=cy. For all y in [0,1], monotonicity then gives g(0)-g(y)>=c min(y,h). The variance of the mixture S delta_0+q Unif[0,1] is at least the between-component variance, whence

Var_Y g(Y)>=S q [g(0)-E_U g(U)]^2
            >= S q c^2 (h-h^2/2)^2 >= S q c^2 h^2/4.

Condition the residual on Y. The conditional residual variance contributes at least v(1-d)^2 by the increment inequality. Retaining the conditional-mean variance gives

L_small >= v(1-d)^2 + S q c^2 h^2/4.

Together with the ordinary large-row variance bound and (2), this proves E-v >= c^2[S q h^2/4-2(v-lambda)]>0 eventually. This contradiction is valid even when c/q tends to zero arbitrarily fast.

## 5. Exhaustion and threshold squeeze

Any sequence of positive ratios c/q has a subsequence that is bounded or tends to infinity. Sections 3 and 4 exclude both possibilities. Thus no mixed global minimizer exists for all sufficiently small positive q at fixed kappa<9/4. Attainment is known and the best pure models achieve v, proving exact pure storage. Conversely, for fixed kappa>9/4 the earlier interior trial has energy strictly below v. The gain-below-v set is monotone in the penalty (the energy of each mixed network increases with lambda). Squeezing its supremum between the two scaled rays with kappa=9/4 +/- any fixed positive epsilon proves the stated asymptotic threshold.

## Verification scope

The companion verify_boundary_refinement.py was executed with SymPy and checks the previous critical-profile identities, previous finite rational witness, new completed square, uniform bound integrals and threshold algebra. The sequence/variance argument is a classical candidate proof, not an end-to-end Lean theorem or independently externally reviewed result. Do not count the two endpoint cases or the full O51 as closed. Other research lanes are untouched.
