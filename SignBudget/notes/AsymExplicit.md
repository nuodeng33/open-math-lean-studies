# A whole-interval bound for the asymmetric mirror pair

Let $P$ be the four-product polynomial in
[AsymRoots.md](AsymRoots.md), using the $(6,10)$ construction of
[Nima Sahraneshinsamani](https://github.com/snima/mf01-optimal-sign-budget/blob/aab84c537aafc713edabb1b67ca3ab1687d30202/mf01-sign-approximation.pdf).
The following estimates use signed remainders for the two sides
separately. This keeps the calculation in degree at most sixteen.

**Claim.** The eight-product polynomial $Q(x)=-P(-P(x))$ maps
$[-1,1]$ into itself and satisfies
$$
  0\le1-Q(x)\le C(1-x)^{60},\qquad
  0\le1+Q(x)\le C(1+x)^{60},\qquad C=5\cdot10^{19}.
$$
In particular $E_8(\delta)\le C(1-\delta)^{60}$ for every $0<\delta<1$.
The constant improves the previously reported
$5.332\cdot10^{20}$ estimate on the smaller endpoint neighborhoods.

## Bounds for the two signed remainders

Write $y=(1+x)/2$, $z=1-y$ and $w=2002/t$. The parameter interval
in the two-root certificate gives $2658\le w\le2670$. Define
$$
\begin{aligned}
 R(y)&=2002y^5+715y^4+220y^3+55y^2+10y+1,\\
 L(z)&=2002z^9+1287z^8+792z^7+462z^6+252z^5\\
     &\quad+126z^4+56z^3+21z^2+6z+1.
\end{aligned}
$$
Expanding $G$ from the Hermite family gives
$2002G(y)=-y^6 L(z)$ and $2002G(y)+1=z^{10}R(y)$.
Thus on the entire interval
$$
 1-P(x)=\frac{R(y)+wy^6}{512}(1-x)^{10},\qquad
 1+P(x)=\frac{L(z)-wz^{10}}{32}(1+x)^6.
$$
The first coefficient lies between zero and
$C_{10}=5673/512$ since $R(1)=3003$. For the second,
$2002z^9+1287z^8\ge3289z^{10}$ proves nonnegativity. To obtain the
upper estimate use the identity
$$
\begin{aligned}
 5005-L(z)-2670(1-z^{10})&=(1-z)D(z),\\
 D(z)={}&-2670z^9-668z^8+619z^7+1411z^6+1873z^5\\
       &+2125z^4+2251z^3+2307z^2+2328z+2334.
\end{aligned}
$$
For $0\le z\le1$ the first five terms of $D$ total at least
$(619+1411+1873-2670-668)z^7\ge0$. Consequently
$$
 L(z)-wz^{10}\le5005-2670+(2670-w)z^{10}\le2347 .
$$
The second coefficient is at most $C_6=2347/32$.
Nonnegativity on both sides also gives $-1\le P(x)\le1$.

## Composition and iteration

Apply the two estimates at $-P(x)$, which stays in their domain:
$$
\begin{aligned}
 1-Q(x)&=1+P(-P(x))\le C_6(1-P(x))^6
       \le C_6 C_{10}^6 (1-x)^{60},\\
 1+Q(x)&=1-P(-P(x))\le C_{10}(1+P(x))^{10}
       \le C_{10} C_6^{10}(1+x)^{60}.
\end{aligned}
$$
Both constants are smaller than $5\cdot10^{19}$ by direct rational
comparison. This proves the claim.

Let $B=54/25$. The inequality $C\le B^{59}$ implies that an input
gap $\sigma$ with $B(1-\sigma)\le1$ has error at most
$$
          B^{-1}\big(B(1-\sigma)\big)^{60^k}
$$
after $k$ mirror pairs. Indeed the scaled error $Be$ at the next
step is at most $(Be)^{60}$, so the condition persists. Any previous
$m$-product program mapping $[\delta,1]$ inside $[\sigma,1]$ and
$[-1,-\delta]$ inside $[-1,-\sigma]$ can be used first. This gives
the displayed error bound for $E_{m+8k}(\delta)$.

The Lean entry points in `AsymExplicit.lean` are
`SignBudget.Asymmetric.explicit_mirror`,
`SignBudget.Asymmetric.explicit_upper` and
`SignBudget.Asymmetric.after`. For complete initial budgets see
[Concrete.md](Concrete.md).
