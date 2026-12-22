# Attainment of the fourth-budget leading constant

Set $Z=X^2-1$ and
$$
 H_0=429X^{15}-3465X^{13}+12285X^{11}-25025X^9+
       32175X^7-27027X^5+15015X^3-6435X.
$$
The polynomial $-H_0/2048$ has contact at least eight with the sign
at both endpoints. Work first in the rescaled coordinates
$$
       p=aZ^8-H_0/429+Z^7(bX+c),
          \qquad P=(429/2048)p.
$$
All scalings of a circuit output are free. This note establishes the
attainability half of the leading constant. The global lower bound
is in [GlobalSeven.lean](../Lean/SignBudget/GlobalSeven.lean).

## The algebraic point

For a polynomial $p$ of degree 16 and leading coefficient $a$, put
$d_0=1$ and
$$
 d_j=\frac12\left(a^{j-1}[X^{16-j}]p-
                 \sum_{i=1}^{j-1}d_i d_{j-i}\right),
            \qquad 1\le j\le9,\qquad
 \mathcal F(p)=-65536d_9 .
$$
Write $F(a,b,c)=\mathcal F(p)$ for the displayed family. At $c=0$
this is even in $a$, so $F(a,b,0)=G(a^2,b)$ for a quartic $G$ in the
first variable. Let $D(b)$ be the primitive factor of degree 11 in
$\operatorname{disc}_zG(z,b)$, with positive leading coefficient.
Let $\beta$ be its unique real zero in
$$
 (0.40840006046944132719053573472177849331465454,\
  0.40840006046944132719053573472177849331465455).
$$
Use the linear subresultant of $G,G_z$ in $z$ to define a rational
function $N(b)/Q(b)$ by setting that subresultant to zero. Then
$$
  a_*=\sqrt{N(\beta)/Q(\beta)}
      \in(0.235099686411024650500842,\,0.235099686411024650500843)
$$
satisfies $G(a_*^2,\beta)=G_z(a_*^2,\beta)=0$.

The script [the exact replay](../checks/four_corner.py) checks these facts by exact
rational arithmetic. In particular it checks the real-root count,
that $Q$ is separated from zero on the isolating interval, and that
the numerator of each substituted equation vanishes modulo $D$.
It gives
$$
\begin{aligned}
 -2.45&<F_b(a_*,\beta,0)<-2.44,\\
 -2.05&<F_c(a_*,\beta,0)<-2.04,\\
 734&<F_{aa}(a_*,\beta,0)<735 .
\end{aligned}
$$
Thus the root is double in $a$ but simple in $b$.

## Realizability near the point

We use the four-product normal form of
[Nima Sahraneshinsamani](https://github.com/snima/mf01-optimal-sign-budget/blob/aab84c537aafc713edabb1b67ca3ab1687d30202/mf01-sign-approximation.pdf).
Here are the sufficient conditions, in the notation of
[AsymRoots.md](AsymRoots.md). Put $m=p/a$ and let $S$ be the monic
octic polynomial part of $\sqrt m$ at infinity. The coefficients
$[X^{8-j}]S$ are $d_j/a^j$ for $0\le j\le8$, with $d_0=1$.
In particular $\mathcal F(p)=0$ implies $[X^7](m-S^2)=0$.
Write $A=[X^7]S/2$, $M=S+K/2$, and $e_i=[X^i](m-M^2)$.
Define
$$
 u=-e_6-A^2K,\qquad v=-e_5-Au,\qquad
 B(p,K)=4K\big(A(e_4+Av)-e_3\big)+Au^2-2uv .
$$
If $\mathcal F(p)=0$ and $B(p,K)=0$ for some $K>0$, the construction
in the four-products section of [AsymRoots.md](AsymRoots.md) realizes
$m$, hence $p$. It uses $X^2$, $X^4+AX^3$, the monic octic $M$,
and one final difference of squares.

At $p_*=a_*Z^8-H_0/429+\beta XZ^7$, rational interval arithmetic gives
$$
            -16<B(p_*,1)<-15,\qquad 3<B(p_*,2)<4.
$$
Every nearby degree-16 polynomial with $\mathcal F(p)=0$ is therefore
realizable. The two signs persist by continuity and give a positive
root in $(1,2)$. No selection of the second root as a differentiable
function is needed.

For the Lean proof an even wider box is convenient. The theorem
`SignBudget.Four.rectangle_signs` proves $B(p,1)<0<B(p,4)$ on the
whole box
$
    0.2350996\le a\le0.2350998,\qquad
    0.408400060469\le b\le0.408400060470,\qquad c=0.
$
The same argument then gives a positive root in $(1,4)$.

## Uniform Chebyshev perturbation

Put $h=1-\delta$ and use the monic shifted Chebyshev polynomial
$C_7(u)=2^{-13}T_7(2u-1)$. Consider
$$
 p_{h,b}=a_*Z^8-H_0/429
           -128 b X h^7 C_7\!\left(\frac{1-X^2}{2h}\right).
$$
Upon expansion this is polynomial in $h,b,X$, of degree 16 in $X$,
and its value at $h=0$ is $a_*Z^8-H_0/429+bXZ^7$. Since
$\partial_b\mathcal F(p_{0,b})$ is nonzero at $\beta$, the implicit
function theorem gives $b(h)\to\beta$ with
$\mathcal F(p_{h,b(h)})=0$ for all sufficiently small positive $h$.
The preceding sign inequalities now give an actual four-product
program for every such $h$.

For the upper estimate one can also avoid the implicit function theorem.
Fix any $B_0>\beta$. Pick two nearby values on either side of $\beta$
in $(0,B_0)$ at which the first equation has opposite signs. By
continuity the two signs persist for all sufficiently small positive
$h$, as do the strict signs of the second equation throughout the small
rectangle. The intermediate value theorem gives some $b_h\in(0,B_0)$
simultaneously satisfying the required conditions. This is the route of
`SignBudget.Four.eventually_program`.

For $1-h\le |X|\le1$ we have $0\le(1-X^2)/(2h)\le1$. Thus
$\lvert C_7((1-X^2)/(2h))\rvert\le2^{-13}$ everywhere on both
intervals. The two other terms, after multiplication by $429/2048$,
have error $O(h^8)$ by endpoint contact and $|Z|\le2h$. Consequently
$$
 \limsup_{h\downarrow0}\frac{E_4(1-h)}{h^7}
 \le \frac{429\beta}{131072}
 \in(0.0013366975856124140118769,\,0.0013366975856124140118770).
$$
In the intermediate-value argument use $B_0$ in place of $b(h)$ in
the error bound, and then let $B_0\downarrow\beta$.
The relevant Lean files are `OptimalProgram.lean`, `UpperShape.lean`,
`UpperProfile.lean`, and `UpperSeven.lean`. The final theorem
`SignBudget.Four.seven_upper` uses a sign crossing as its hypothesis.

This proof adapts a single coefficient $b$ while keeping the leading
coefficient fixed. It works even when the original infimum is unattained.
