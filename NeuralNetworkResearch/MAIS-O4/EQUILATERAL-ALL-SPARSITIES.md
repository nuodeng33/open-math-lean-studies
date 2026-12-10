# Exact symmetric equilateral trial for every sparsity

At the first planar packing cap $c=1/2$, consider the oriented equilateral frame with a common squared column length $a>0$ and common bias $a\beta$. Write $q=1-S$, $\mu=q/2$, $v=q/3-q^2/4$, and $D=X-(Y+Z)/2$ for three independent input coordinates. Set
$$
H_q(\beta)=\mathbb E(D+\beta)_+^2,\qquad
C_q(\beta)=\mathbb E[X(D+\beta)_+] .
$$
For the symmetric equilateral model, the optimal length and loss at a fixed $\beta$ with $H_q(\beta)>0$ are
$$
a=\frac{C_q(\beta)}{H_q(\beta)},\qquad
L_\triangle(q,\beta)=q-\frac{3C_q(\beta)^2}{H_q(\beta)}.
$$
There is a unique maximizing offset $\beta_*(S)\in(0,1)$ for $C_q^2/H_q$. It equals $1/2$ at exactly one sparsity $S_*\in(0.22851219,0.22851221)$, the unique root in $(0,1)$ of
$$
11S^5-1363S^4-882S^3-12294S^2-1929S+1097=0.
$$
For $S>S_*$ the offset is below $1/2$, and for $S<S_*$ it is above $1/2$. The minimizing bias in the original parametrization is $a\beta_*(S)$. This evaluates the optimum within the symmetric equilateral family for all sparsities and gives a feasible upper bound on $P_{3,2,S}(c)$ for every $c\ge1/2$. The [high-sparsity theorem](EXACT-FIRST-CAP.md), [dense plateau](DENSE-FIRST-CAP.md), and [intermediate sparsity plateaus](MIDDLE-FIRST-CAP.md) identify this family with the global cap optimizer in their respective regimes. The [full local Hessian check](EQUILATERAL-LOCAL-STABILITY.md) proves strict local minimality at every sparsity, and the [centered sign comparison](SIGN-COMPARISON.md) favors the all-negative orbit in a neighborhood of the symmetric triangle.

## Profile and exterior offsets

A stored row predicts $a(D+\beta)_+$. Expanding its square loss and minimizing over $a\ge0$ gives the displayed profile. When $\beta\le-1$ the prediction is zero. When $\beta\ge1$ the score is untruncated and the gain is
$$
\frac{(v+\mu\beta)^2}{(3/2)v+\beta^2}.
$$
Its derivative is negative because $(3/2)\mu<1$.

For $-1<\beta\le0$, only $D>0$ can contribute to the gain. Put $V=(Y+Z)/2$. On the positive score interval the density of $D$ is $q\,\Pr[V\le1-D]$, since $X$ is then sampled continuously with uniform density. Thus, given $D=d>0$, the target conditional mean is
$$
m(d)=d+\mathbb E[V\mid V\le1-d].
$$
The added term is nonincreasing and strictly positive for $d<1$. With $z=d+\beta>0$ the ratio $m(d)/z$ is strictly decreasing in $d$ and $z$ strictly increases. Under the probability measure proportional to $z$ times the score measure, their covariance is strictly negative. It follows that $(\int z^2)(\int m)>(\int mz)(\int z)$ over the active score range. This is exactly the condition for $C_q^2/H_q$ to increase. Hence the optimal offset lies in $(0,1)$.

## Exact chamber selection

Condition on which subset of the three coordinates is continuously sampled. The only interior vertex breakpoint of $(D+\beta)_+$ on $0<\beta<1$ is $1/2$. On $(0,1/2)$ and $(1/2,1)$ both moments are polynomials in $\beta$ with polynomial coefficients in $q$. The [verifier](verify_equilateral_profile.py) obtains them from the conditional truncated-power integrals, differentiating the squared moment in the own coefficient to get $2C_q$. It also verifies that both moments and their first derivatives agree at the shared endpoint.

On each chamber the gain derivative has the sign of
$$
K_q(\beta)=2C'_q(\beta)H_q(\beta)-C_q(\beta)H'_q(\beta).
$$
For a chamber $(l,u)$ substitute $\beta=(l+ux)/(1+x)$ and multiply $K_q/q$ by $(1+x)^9$. The following table gives the roots of its coefficients as functions of $S$, in ascending order of degree in $x$. Each listed interval is divided by $100$. Each of these coefficients is positive before its root and negative afterward. The stated fixed signs also hold for $0<S<1$.

| Chamber | Coefficient degrees | Root brackets or fixed sign |
| --- | --- | --- |
| $(0,1/2)$ | $0$ | Positive |
| $(0,1/2)$ | $1$ through $9$ | $(64,65),(56,57),(51,52),(46,47),(42,43),(38,39),(33,34),(28,29),(22,23)$ |
| $(1/2,1)$ | $0$ through $4$ | $(22,23),(18,19),(13,14),(8,9),(2,3)$ |
| $(1/2,1)$ | $5$ through $9$ | Negative |

The verifier certifies each coefficient root by substituting $S=x/(1+x)$ in that coefficient and applying Descartes' rule with rational endpoint signs. The final coefficient in the lower chamber is the constant coefficient in the upper chamber, equal to the displayed polynomial in $S$ divided by $46080$. Its root is $S_*$.

For $S>S_*$, the ordered coefficient roots give exactly one sign change on the lower chamber and all negative coefficients on the upper chamber. For $S<S_*$ the lower coefficients are all positive and the upper chamber has exactly one sign change. The opposite endpoint signs in the chamber with a sign change give existence, and Descartes' rule gives uniqueness. At $S=S_*$ only the shared boundary coefficient vanishes, so the gain increases up to $1/2$ and decreases afterward. This proves the stated exact selection rule.

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_profile.py` from the repository root. The verifier also checks the conditional moment polynomials against the rational support evaluator at interior test points.
