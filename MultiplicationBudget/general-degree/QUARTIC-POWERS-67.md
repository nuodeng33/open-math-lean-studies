# A cubic remainder test for the two real density questions

Fix either $(m,n,k)=(6,32,8)$ or $(7,44,11)$ throughout.
All products are real and all degrees are ordinary polynomial degrees.
The two proofs have different end gates and independent certificates.
No discrete convexity statement or implication between budgets is used.

Let $Q$ be a real quartic. For the main calculation take it monic and
centered, $Q=X^4+aX^2+bX+c$. Use centered monic degree-$n$ targets
$Y$, with $[X^{n-1}]Y=0$. Set
$$
 E=\langle 1,X,X^2,X^4\rangle,\qquad
 \eta_Q(Y)=[X^3]\big(Y\bmod Q\big),\qquad
 r_Q(Y)=\|(Y-Q^k)\bmod E\|.
$$
The first reduction is ordinary polynomial division. The second
discards just four coordinates and uses any fixed coefficient norm.
In particular $E$ is in the kernel of $\eta_Q$ and the coefficient of
$Y_3$ in $\eta_Q(Y)$ is one.

## Result

For $Q\ne X^4$ there are positive constants $c_Q,\epsilon_Q$ such that
$$
 0<|\eta_Q(Y)|<\epsilon_Q,\qquad
 r_Q(Y)\le c_Q|\eta_Q(Y)|^{(k-1)/k}
 \quad\Longrightarrow\quad
 Y\text{ has a regular exact }m\text{-product program.}
 \tag{1}
$$
Regular means that the program has a smooth local choice of parameters
on an open neighborhood of its output, with a surjective coefficient
differential. Constants can be chosen uniformly on compact sets of
centered monic quartics avoiding $X^4$. For $Q=X^4$ the same result
holds with exponent $(n-5)/(n-3)$.

Every point of $Q^k+E$ is itself attainable. After $X^2,X^4$, one
forms powers of $Q$ with exponents $2,4,8$ at six or $2,4,8,10,11$
at seven. The extra entries of $E$ use only linear readout.
In a ball of radius $\rho$ at such a point the fraction outside the
regular exact image is bounded as follows.

| products | degree | $Q\ne X^4$ | $Q=X^4$ |
| --- | --- | --- | --- |
| six | 32 | $O_Q(\rho^{1/7})$ | $O(\rho^{2/27})$ |
| seven | 44 | $O_Q(\rho^{1/10})$ | $O(\rho^{2/39})$ |

Indeed the possible missing part lies in
$|\eta_Q|\le C_Q\rho^{k/(k-1)}$ in the first case, and
$|\eta_Q|\le C_Q\rho^{(n-3)/(n-5)}$ in the second. Integrate along
the coefficient of $X^3$. This also bounds the radius of any ball
entirely missed inside the given ball by a constant times the
corresponding slab width.

For a general real quartic before normalization, **every** direction
$P$ with $[X^3]\big(P\bmod Q\big)\ne0$ has an open neighborhood of directions
in which $Q^k+tP$ is regularly attainable for both signs of every
sufficiently small nonzero $t$. To see this, leading normalization and
translation of the input cost no products. Their differentials applied
at $Q^k$ change the perturbation, in the fixed centered coordinates,
by multiples of $Q^k$ and $Q^{k-1}Q'$. Both are divisible by $Q$.
Translating a remainder of degree at most three leaves its cubic
coefficient unchanged. Hence after normalization the remainder is
linear to first order with nonzero derivative, whereas $r_Q=O(|t|)$.
The constants are uniform on a sufficiently small closed neighborhood
of the direction. More generally, leading coefficient and centering
shift together with the centered monic polynomial form smooth local
coordinates with bounded Jacobian and inverse on small compact
neighborhoods. The volume bounds thus hold in the full coefficient
space, including at unnormalized images of $Q^k+E$. At a nonzero
added readout one should test directions after differentiating the
normalization, since translating the readout can also contribute a
cubic.

This gives explicit exponents and an explicit exceptional hyperplane
at six beyond the qualitative estimate of [the negative real
branch](NEGATIVE-A-32.md). At seven it applies even to pure powers
and perturbations involving every degree. Local volume density one
allows open missed sets of smaller relative volume. Neither maximum
is thereby determined.

## A limiting multiplication table

Suppose $(a,b,c)\ne0$. Put
$$
 |\sigma|^{-1}=\max(|a|^{1/2},|b|^{1/3},|c|^{1/4}),\qquad
 (A,B,C)=(-a\sigma^2,-b\sigma^3,-c\sigma^4).
$$
Choose the sign of $\sigma$ so that $B\ge0$. Then
$\max(|A|,B,|C|)=1$. This compact set has five closed faces.
For $\lambda\ne0$ set
$$
 U=\sigma X,\quad Z=Q/\lambda,\quad
 U^4=\mu Z+AU^2+BU+C,\qquad \mu=\sigma^4\lambda.
 \tag{2}
$$
Slot $4i+j$ is $Z^iU^j$, with $0\le j<4$. These slots are a basis
by distinct leading degrees. At $\mu=0$ use the same basis formally
over $\mathbb R[Z]$, by division by the monic relation in $U$.
The product coefficients are polynomial in $\mu,A,B,C$. This also
works at repeated roots, with no choice of real or complex roots.
The first two products make $X^2,X^4$, so $E$ is exactly the span of
$(Z,U^2,U,1)$ for physical, nonzero scales. In the limit use the latter
list as a formal readout.

**Limit lemma.** For every point of these five faces there is a
nonzero real $z$ such that at $\mu=0$ the target
$Z^k+zU^3$ modulo the four free entries has a regular solution in
the equations below. At six one may specify either sign of $z$.
At seven the splitting parameter is positive. In both cases
$hv\ne0$. Only finitely many values of $z$ are needed.

The [integer certificate](QFACE-CERTIFICATE.md) proves the lemma
for complete squares of parameters, including their edges. We give
the physical equations explicitly to identify which real maps are
certified.

## The prefix and the three upper slots

For the target $Y/\lambda^k$, denote slots $n-2,n-3,n-5$ by
$D_2,D_3,D_5$. Slot $n-1$ vanishes. Write $s=3$ at six and $s=4$
at seven. In the equations use the first five unknowns
$(x_0,x_1,x_2,x_3,x_4)=(h,b_1,j_1,k_0,v)$ and set
$$
 \begin{aligned}
 d&=(D_2-sh)/(s-1),\qquad e=(D_3-sv)/(s-1),\\
 w&=hv+\big(D_5+(s-1)de-D_2D_3\big)/s,\\
 H&=Z^2+hZU^2+vZU+wU^3,\qquad L=Z+dU^2+eU,\\
 T&=Z^3+(h+d)Z^2U^2+(v+e)Z^2U+(w+he+vd)ZU^3\\
   &\qquad +b_1ZU^2+j_1ZU+k_0U^3 .
 \end{aligned}
$$
For product three use $\alpha=(h+1)/2,\ \beta=(h-1)/2$. Direct
multiplication gives
$$
 (Z+\alpha U^2+(\alpha v-w)U)(Z+\beta U^2+(w-\beta v)U)
 \equiv H\pmod E .
$$
For product four put
$$
 \begin{aligned}
 b'&=b_1-hdA-ve+h^2d\mu,\qquad
 j'=j_1-hdB-wd\mu+hdv\mu,\\
 g&=w-he-vd+2de,\qquad
 r_0=(wdA+eb'+dj'-hd\mu w-k_0)/g .
 \end{aligned}
$$
Using (2) to reduce the term in $U^5$ as well as those in $U^4$ gives
$$
 \big(H+r_0Z+(b'+(h-d)r_0)U^2+(j'+(v-e)r_0)U\big)L
 \equiv T+(r_0+hd\mu)H\pmod E .
$$
The subtracted terms are available by linear combinations. When
$D_2=D_3=D_5=0$ the denominator is $10hv$ at six and $77hv/9$ at
seven. It remains nonzero under small perturbations.

## The separate end gates

For a list $V$ write $[i]_V=\sum_{j=0}^{|V|-1}x_{i+j}V_j$.
Use $E$ in subscripts in the order $(Z,U^2,U,1)$. The entry
$x_5=z$ fixes the right hand side of slot 3 in the limit and is
never a differentiation variable.

**Six.** Use
$$
 M=T+[6]_{(H,E)},\quad K=H+[11]_E,\quad
 N=[15]_{(H,E)},\quad F=[20]_E.
$$
The two remaining products give
$$
 \big(K(M-N)+F\big)(M+N)+x_{24}K.
$$
The 24 unknowns have indices 0 through 24 except 5. The 24 rows are
slots 28 down through 3, omitting 27 and 4.

**Seven.** Put $D=(H,Z,U^2,U)$, $V=(T,D,1)$, and
$$
 M=T+[6]_D,\qquad R=H+[10]_{(Z,U^2,U)},\qquad
 N=[13]_D,\qquad K=[17]_D,\qquad \kappa=x_{21}>0.
$$
Make the two products
$$
 \big(M+N\pm\sqrt\kappa(R+K)\big)
 \big(M-N\pm\sqrt\kappa(R-K)\big)
$$
using equal signs within each product. Their mean and their
difference divided by $4\sqrt\kappa$ give
$$
 A'=M^2-N^2+\kappa(R^2-K^2),\qquad B'=MR-NK.
$$
Use one final product to give
$$
 F=A'+x_{22}B'+[23]_V,\quad G=B'+[29]_V,\quad
 FG+x_{35}T+x_{36}H .
$$
The 36 unknowns have indices 0 through 36 except 5. The 36 rows are
slots 40 down through 3, omitting 39 and 4.

For either end, the upper coefficients at drops 2, 3 and 5 agree
with those of $HT^{s-1}$, hence with $H^s L^{s-1}$. Indeed the
lower corrections to the leading factors start at drop 4 and
have no drop 5 entry. There is no drop 1 in any leading factor.
A reduction of $U^4$ either preserves the degree via $\mu Z$
or costs at least two degrees. The earliest term requiring reduction
comes at drop 4. Thus the three coefficients are
$$
 sh+(s-1)d,\quad sv+(s-1)e,\quad
 (sh+(s-1)d)(sv+(s-1)e)+s(w-hv)-(s-1)de .
$$
They give exactly the specified upper slots. With these slots as
independent parameters the total active derivative is block triangular
with an identity block of size three. The four discarded rows are
independently adjustable in the last readout. Neither program
produces any terms above $n$.

## Lifting the limit to the original degree

Write uniquely
$$
 Y=Q^k+\sum_{i=0}^{k-1}\sum_{j=0}^3 c_{ij}Q^i X^j .
$$
Here $c_{k-1,3}=0$ and $c_{03}=\eta_Q(Y)$. For a limit solution
take a real $\lambda$ with
$$
 \lambda^k=\frac{\eta_Q(Y)}{\sigma^3 z}.
$$
At six choose the corresponding sign of $z$ and take the positive
eighth root. At seven the real eleventh root works for either sign.
In $Y/\lambda^k$ slot $4i+j$ of the difference from $Z^k$ equals
$c_{ij}\sigma^{-j}\lambda^{i-k}$. The only nonfree entry at $i=0$
is exactly $z$. The other nonfree entries have $i\ge1$, so for
$|\lambda|\le1$ their maximum is bounded by
$C_Q r_Q(Y)|\lambda|^{1-k}$. This uses the fixed linear change of
basis, which sends the discarded space to exactly the discarded slots.

In (1) the latter bound can be made as small as desired by choosing
$c_Q$ small. Also $\mu$ tends to zero with $\eta_Q$. The implicit
function theorem applied to the limit solution gives an actual
nearby solution with the same strict guards. This includes perturbation
of all three upper slots. Keep $\lambda,\sigma$ fixed when taking
a local inverse around the resulting target. Restore the free slots
and multiply the result by $\lambda^k$. The ordinary output has exact
degree $n$. Compactness of the faces gives a finite subcover of
implicit-function neighborhoods for each required sign. On compact
sets of $Q$ as stated above, both $|\sigma|$ and its reciprocal are
bounded, as are the coefficient changes. This proves uniformity.
There is no need to identify solutions on the edges of two squares.

For $Q=X^4$ use the single-budget regular solution at $X^n+X^3$
of [CUBIC-LINE](CUBIC-LINE.md), and its reflection. Let
$\tau=|\eta_Q(Y)|^{1/(n-3)}$. In $Y(\tau X)/\tau^n$ the cubic
coefficient is a sign. Discard $E$. All other variable rows have
exponent at least 5 and are bounded by $r_Q(Y)\tau^{5-n}$ up to
norm equivalence, for $\tau\le1$. The same open inverse argument
proves the stated exponent. Reflection and reversal of scaling use
real linear operations only.

The [physical replay](quartic-power-physical-replay.txt) also checks
the actual product identities with nonzero scales and both signs,
and tests the derivatives used in the two limit systems.
