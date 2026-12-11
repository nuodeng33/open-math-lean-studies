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
