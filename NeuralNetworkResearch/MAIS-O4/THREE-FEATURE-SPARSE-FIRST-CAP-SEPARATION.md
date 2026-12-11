# A quantitative separation from the equilateral cap

For three features in two hidden dimensions,
\[
c^*(3,2,1-q)>\frac12 \qquad\left(0<q\le\frac{13}{25}\right).
\]
At these activations an isolated antipodal pair and an orthogonal unit singleton beat the exact equilateral value, using the explicit scales and biases below. This comparison gives a lower bound on the critical cap even where the global optimizer's coherence is unknown.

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
