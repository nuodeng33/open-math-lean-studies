# A quantitative separation from the equilateral cap

For three features in two hidden dimensions,
\[
c^*(3,2,1-q)>\frac12 \qquad\left(0<q\le\frac{13}{25}\right).
\]
At these activations an isolated antipodal pair and an orthogonal unit singleton beat the exact equilateral value, using the explicit scales and biases below. This comparison gives a lower bound on the critical cap even where the global optimizer's coherence is unknown.

The [optimized balanced-pair comparison](#exact-crossing-of-the-balanced-pair-trial) below extends the strict separation to all \(0<q<q_{\rm pair}\), where \(q_{\rm pair}\in(.5218,.5219)\) is an isolated algebraic root.

Let \(H,C\) be the [equilateral row moments](EQUILATERAL-ALL-SPARSITIES.md) on the lower offset chamber \(0\le b\le1/2\). At the first cap, the [all-sparsity theorem](RECIPROCAL-Q-SLABS.md) gives
\[
P_{3,2,1-q}(1/2)=q-\frac{3C(b_*)^2}{H(b_*)},
\]
where \(b_*\) uniquely maximizes \(C^2/H\). The first inequality verified below shows \(b_*<q^2\) throughout the stated range. Thus it suffices to evaluate the lower-chamber polynomials, since \(q^2\le(13/25)^2<1/2\).

Use a unit singleton orthogonal to the pair and give both antipodal columns squared length \(a=1-q/8\). Their common normalized bias is \(b_p=2q^2/5\), so the physical pair bias is \(a b_p\). Write \(C_2,H_2\) for the [balanced two-feature moments](../MAIS-O49/BALANCED-PAIR.md#1-exact-optimization-of-the-balanced-pair). In the \(q\) convention these are
\[
\begin{aligned}
C_2(b)&=(1-q)q/3+q^2/8+((1-q)q/2+q^2/3)b
       +q^2(b^2/4-b^3/6+b^4/24),\\
H_2(b)&=q/3-q^2/4+2((1-q)q/2+q^2/6)b
       +((1-q)^2+(1-q)q+q^2/2)b^2+qb^3/3-q^2b^4/12.
\end{aligned}
\]
The total loss of the trial is the polynomial \(L_P=2q/3-4a C_2(b_p)+2a^2 H_2(b_p)\), since the singleton has zero loss.

## Exact polynomial comparisons

The two polynomials checked are
\[
\begin{aligned}
R(q)&=-\big[2C_b H-C H_b\big]_{b=q^2}/q^3,\\
Q(q,z)&=\big[(q-L_P)H-3C^2\big]_{b=zq^2}/q^3 .
\end{aligned}
\]
In each expression \(q^3\) divides the numerator polynomial before evaluation. The lower-chamber moments are obtained by the exact cube integration in the [equilateral profile checker](verify_equilateral_profile.py), using its lower-chamber moment function with midpoint \(1/4\).

The following rational Bernstein covers prove \(R>0\) and \(Q>0\) for the indicated activation slabs and \(0\le z\le1\).

| Activation slab | Positive leaves for \(R\) | Positive leaves for \(Q\) | Maximum depth for \(Q\) |
| --- | ---: | ---: | ---: |
| \([0,1/5]\) | 1 | 1 | 0 |
| \([1/5,2/5]\) | 1 | 1 | 0 |
| \([2/5,49/100]\) | 1 | 1 | 0 |
| \([49/100,51/100]\) | 1 | 3 | 2 |
| \([51/100,519/1000]\) | 1 | 6 | 4 |
| \([519/1000,13/25]\) | 1 | 17 | 8 |

To replay, substitute \(q=l+(h-l)x\) on each slab \([l,h]\). Convert the power polynomial \(\sum_{k,\ell} a_{k\ell} x^k z^\ell\) of bidegree \((n,m)\) to the coefficient array
\[
B_{ij}=\sum_{k\le i,\ \ell\le j}
 a_{k\ell}\frac{\binom{i}{k}\binom{j}{\ell}}{\binom{n}{k}\binom{m}{\ell}} .
\]
All entries are rational. Accept an array when all coefficients are positive. Otherwise bisect at \(1/2\) with de Casteljau averages, along the activation axis at even depth and the \(z\) axis at odd depth. This produces the table starting from depth zero. All the \(R\) coefficient arrays are positive before subdivision.

By \(R>0\), the equilateral gain derivative is negative at \(b=q^2\). The unique-root and endpoint signs of the equilateral profile imply \(b_*<q^2\). By \(Q>0\) at \(z=b_*/q^2\), the antipodal trial has \(L_P<P_{3,2,1-q}(1/2)\). Since the unconstrained optimum is at most \(L_P\), the first-cap loss is strictly greater than the unconstrained value. [Joint compact attainment](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain) makes the set of caps attaining the unconstrained value closed, so its minimum is strictly greater than \(1/2\).

## Exact crossing of the balanced-pair trial

Write \(B_2(q)\) for the [optimized balanced-pair risk](../MAIS-O49/BALANCED-PAIR.md#1-exact-optimization-of-the-balanced-pair) and \(E(q)=P_{3,2,1-q}(1/2)\) for the optimal equilateral risk. On \([.52,.525]\), \(B_2-E\) is strictly increasing with derivative greater than \(1/20\). Its unique zero \(q_{\rm pair}\) in this interval lies in \((.5218,.5219)\). Both gains have rational support moments and a unique simple stationary bias on the applicable chamber. Thus the restricted graphs are semialgebraic over the rationals, so \(q_{\rm pair}\) is algebraic.

For each profile the exact checker sandwiches the stationary bias inside a narrow tube about a rational affine function of \(q\). It uses the signs of \(2C_bH-CH_b\) at the tube endpoints and its strictly negative bias derivative on the tube. At the stationary bias, the derivative of the profiled loss for \(k\) rows is
\[
k\left(\frac13-\frac{2CC_qH-C^2H_q}{H^2}\right).
\]
The checker encloses the difference of the two derivatives on 16 rational activation slabs. Bisection of the stationary biases at the two rational endpoints verifies the signs of \(B_2-E\). The optimized balanced pair plus an exact singleton is feasible for the unrestricted three-feature problem. Therefore \(q<q_{\rm pair}\) in the comparison interval implies \(P_{3,2,1-q}(1)<E(q)\) and \(c^*(3,2,1-q)>1/2\). The earlier explicit trial covers \(0<q\le.52\).

This is the only crossing of these two profiles on \(0<q<1\). For \(q\ge.525\), use the piecewise rational equilateral trial bias in the checker and profile its amplitude. If \(H_E,C_E\) are its moments and \(H_B,C_B\) those of a balanced antipodal pair, the exact polynomial comparison is
\[
\left(3C_E^2-\frac q3 H_E\right)H_B-2C_B^2H_E>0.
\]
Positive Bernstein coefficients verify it on 16 covering rectangles in \((q,b)\), where \(0\le b\le1\) is the normalized antipodal bias. The balanced-pair theorem reduces the optimum to this bias interval. Hence the equilateral trial beats the entire balanced antipodal family above \(q_{\rm pair}\). This compares the two stated profiles; evaluating the global critical cap above the crossing also requires the other three-feature configurations.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_first_cap_pair_crossing.py
~~~

## A separated first departure from the balanced pair

For \(0<q\le.53\), the optimized balanced antipodal pair plus an exact orthogonal singleton is a strict local minimum of the unrestricted three-feature loss, modulo ambient orthogonal transformations. In particular it remains locally minimizing for \(q\in(q_{\rm pair},.53]\), where its loss exceeds the equilateral value.

First keep the pair collinear. Let its normalized row moments \(C(r,b),H(r,b)\) use the score \(X-rY+b\) and write the columns as \(\sqrt{\sigma}u,-r\sqrt{\sigma}u\) for a unit vector \(u\). Optimize the common scale with the two normalized biases \(b_1,b_2\) fixed. The precise tied profile is
\[
2q/3-U^2/V,\qquad
U=C(r,b_1)+r^2 C(1/r,b_2),\qquad
V=H(r,b_1)+r^4 H(1/r,b_2).
\]
The excess at another scale is \(V(\sigma-U/V)^2\). The row moment chambers are open at the reference \(r=1,\ b_1=b_2=b_*(q)\), where \(0<b_*<1\). The profiled gradient at that point vanishes by interchange symmetry and bias stationarity.

Set \(b_1=b_*+y+z,\ b_2=b_*+y-z\). At the reference, the Hessian entries joining \(y\) to \(r\) or \(z\) vanish by symmetry. With \(a=C/H\) and derivatives evaluated at \((1,b_*)\), the remaining entries are
\[
\begin{aligned}
L_{zz}&=2a^2H_{bb}-4aC_{bb},&
L_{yy}&=L_{zz}-4(C_b-aH_b)^2/H,\\
L_{rr}&=4a(C_r-C_{rr})+a^2(2H_{rr}+4H-6H_r),&
L_{rz}&=-4a(C_{rb}-C_b)+2a^2(H_{rb}-2H_b).
\end{aligned}
\]
The certificate brackets the unique balanced root by exact opposite signs of the bias equation throughout each of 166 activation slabs. It verifies the bounds down to the sparse endpoint after substituting \(b=q^2\beta\) and dividing out the explicit factors of \(q\). It checks \(L_{yy}>0\), \(L_{rr}>0\) and \(L_{rr}L_{zz}-L_{rz}^2>0\), giving a strict quadratic bound in the pair lengths and biases.

For independent angular perturbations, fix the singleton line and denote the two pair tilts toward the same singleton direction by \(\theta_1,\theta_2\), allowing either sign. The pair's negative Gram entry is \(-\sqrt{a_1a_2}\cos(\theta_1+\theta_2)\); its new singleton entries are \(-h_i=-\sqrt{a_i a_3}\sin\theta_i\). Center the added nuisance in each pair row by the shift \(h_iq/2\) in its bias. Relative to the collinear pair at the same lengths and the same biases before this shift, the change of the pair loss is
\[
a\left(\frac{vR_{zz}}2(\theta_1^2+\theta_2^2)
        -R_k(\theta_1+\theta_2)^2\right)+o(\|\theta\|^2).
\]
Here \(a\) is the common squared length at the reference and \(R(a,k,z)\) is one pair row's risk with magnitude \(k\) of the negative off entry and raw bias \(z\). Its derivatives are evaluated at \(k=a,\ z=ab_*\). The expansion holds uniformly as the pair lengths, singleton length and biases approach the reference. The row stays in the same integration chambers under small changes of the partner offset and the magnitude \(k\).

For the singleton, its own-active loss through second order is
\[
q\left[\frac{(a_3-1)^2}{12}
\left(b_3+\frac{a_3-1}{2}-\frac q2(h_1+h_2)\right)^2
+v(h_1^2+h_2^2)\right].
\]
Clipping changes this contribution by at most a term cubic in the size of the perturbation, since the own-active input only clips in a correspondingly short interval near zero. Its own-inactive loss is nonnegative. Now \(h_i=\sqrt a\,\theta_i+o(|\theta_i|)\) and \((\theta_1+\theta_2)^2\le2(\theta_1^2+\theta_2^2)\). The checker verifies \(v(q+R_{zz}/2)-2\max(0,R_k)>q/10000\) using the exact derivatives of the [pair-row moment formula](ONE-EXCESS-ANGULAR-INSTABILITY.md#decreasing-the-loss-by-opening-the-antipodal-pair). The length, bias, and angular estimates give local quadratic growth after fixing the singleton line. All neighborhood and growth bounds can be chosen uniformly on a sufficiently small activation interval around each reference \(q>0\).

Let \(q_{\rm exit}\) be the infimum of activations at which the unrestricted value is strictly below the optimized balanced-pair loss. The [sparse global comparison](EXPLICIT-THREE-FEATURE-CRITICAL-CAP.md#6-extension-through-activation-0005) proves that every optimizer is balanced through \(q=1/200\). By compactness, if strict improvements existed at activations decreasing to \(1/200\), their minimizers would converge along a subsequence to one of those balanced configurations. Uniform local quadratic growth precludes this. The equilateral comparison gives a strict improvement above \(q_{\rm pair}\), so
\[
1/200<q_{\rm exit}\le q_{\rm pair}.
\]
The two loss profiles are continuous and semialgebraic over the rationals, hence the first departure point \(q_{\rm exit}\) is algebraic and the two profiles agree there. [Compact attainment](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain) · [Semialgebraic frontier](PLANAR-STATIONARY-FRONTIER.md#4-uniform-selector-for-real-sc)

Take strict improvements at activations decreasing to \(q_{\rm exit}\) and pass to a convergent subsequence of minimizers. Its limit is a global minimizer at \(q_{\rm exit}\). Uniform local quadratic growth again rules out convergence to any balanced configuration, so a distinct optimizer coexists there. If \(q_{\rm exit}=q_{\rm pair}\), the equilateral configuration is a co-optimizer. If \(q_{\rm exit}<q_{\rm pair}\), the equilateral loss is strictly higher, so the other optimizer has a different shape from both trial families. The compactness implication from local growth and strict improvements to separated coexistence is verified in Lean. [Lean continuation lemma](../Formal/MAISO4Continuation.lean)

### Extension to arbitrary width with one excess feature

Add \(n-1\) exact, mutually orthogonal singletons to the balanced antipodal pair in width \(n\ge2\). The strict local comparison holds for this whole model at \(0<q\le.53\). Let \(E\) be the span of the perturbed singletons, of dimension \(n-1\) near the reference, and choose a unit normal \(u\). Write the two perturbed pair directions as
\[
\sqrt{1-\|s_1\|^2}\,u+s_1,\qquad
-\sqrt{1-\|s_2\|^2}\,u+s_2,\qquad s_1,s_2\in E .
\]
Their inner product is \(-1+\|s_1+s_2\|^2/2+O((\|s_1\|+\|s_2\|)^4)\). For the \(i\)-th pair column the sum of squared entries against the singletons is \(a\|s_i\|^2+o(\|s_i\|^2)\), since the singleton frame converges to identity on \(E\). The independent centered singleton inputs therefore add the quadratic nuisance cost \(avR_{zz}(\|s_1\|^2+\|s_2\|^2)/2\) to the pair loss. The loss reduction from changing the strong entry is at most \(2a\max(0,R_k)(\|s_1\|^2+\|s_2\|^2)\) to second order.

Each singleton's own-active affine error contributes \(qv\) times its sum of squared off entries, plus squared errors for its own slope and centered bias. Lower-end clipping alters this by only a cubic remainder, and its own-inactive loss is nonnegative. The pair-to-singleton entries add the angular term \(aqv(\|s_1\|^2+\|s_2\|^2)\). Singleton-to-singleton entries contribute a separate positive quadratic. The checked bound \(v(q+R_{zz}/2)-2\max(0,R_k)>q/10000\) thus controls all pair tilts at once.

For a fixed nearby singleton Gram, place its vectors in a fixed copy of \(\mathbb R^{n-1}\) by an orthogonal transformation, using the positive definite square root of that Gram. Its diagonal and off-diagonal entries, the singleton biases, the pair lengths and biases, and \(s_1,s_2\) account for all variations modulo ambient orthogonal transformations. The positive quadratic bounds on these variables give uniform local growth near each fixed \(q>0\).

Let \(q_{\rm exit}^{(n)}\) be the first departure of \(P_{n+1,n,1-q}(1)\) below the balanced-pair loss. The [one-excess sparse theorem](EXPLICIT-ONE-EXCESS-CRITICAL-CAP.md#extension-to-the-larger-activation-interval) and the padded equilateral trial give
\[
\frac1{2000(n+1)^2}<q_{\rm exit}^{(n)}\le q_{\rm pair}.
\]
The strict lower inequality and separated coexistence at this first departure follow from the same compactness argument. Exact support moment polynomials make the departure point algebraic. The sequence \(q_{\rm exit}^{(n)}\) is nonincreasing in \(n\), since adding an exact singleton preserves any strict improvement over the balanced pair.
