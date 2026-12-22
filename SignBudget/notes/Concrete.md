# Explicit error bounds with three choices of initial budget

For any $0<\delta<1$ choose the least nonnegative integers $n,L$
satisfying
$$
       (5/2)^n\delta\ge 5/32,\qquad 2^L\delta\ge1 .
$$
Define $u=\max(L-12,0)$, $b_0=\lceil\log_2\max(1,u)\rceil$,
$b=\lceil\log_2(L+1)\rceil$, and
$p=\lceil\log_2(16(4b+18)^2)\rceil$. The initial cost is the minimum
$$
\begin{aligned}
 m_0&=\min(m_{\rm direct},m_{\rm Cheb},m_{\rm lag}),\\
 m_{\rm direct}&=2n+6,\\
 m_{\rm Cheb}&=u+12b_0+\lfloor b_0^2/4\rfloor+22,\\
 m_{\rm lag}&=L+4p^2+57p+70 .
\end{aligned}
$$

**Theorem.** For every integer budget $M\ge m_0$,
$$
       E_M(\delta)
       \le \frac{25}{54}\,10^{-60^{\lfloor(M-m_0)/8\rfloor}}.
$$
The direct route is inexpensive for moderate gaps. The lagged route
gives $m_0\le L+O((\log\log L)^2)$ for small gaps. The same formula
holds for any larger choices of $n,L$ satisfying the displayed
inequalities, using the associated $m_0$.

## A cubic transition with rational scales

Let $c(v)=v(3-v^2)/2$. For $s\ge0$ the map $x\mapsto c(sx)$
is odd and uses two products. We use that
$$
    1-c(v)=(1-v)^2(2+v)/2,\qquad
    c(v)-c(u)=(v-u)(3-v^2-vu-u^2)/2.
$$
Consequently on $[a,1]$ with $a\ge0$ the output is bounded above
by one and bounded below by $\min(c(sa),c(s))$. The latter follows
by splitting at $sx=1$.

For $s=67/40$ the output gap is at least $\min(5/32,5a/2)$.
On $0\le a\le1/16$ this follows from
$$
     c(sa)\ge\frac{s}{2}(3-s^2/256)a\ge\frac52a,
     \qquad c(s)>5/32.
$$
For $a\ge1/16$ use the preceding endpoint bound on $[1/16,1]$.
Iterating gives a gap at least $\min(5/32,(5/2)^n\delta)$.

Once the gap reaches $5/32$, apply the three rescaled cubics below.
Each row is verified by substituting the two endpoints in $c$.
All entries are rational.

| Input gap | Scale $s$ | Certified output gap |
|---|---|---|
| $5/32$ | $1594/1000$ | $365/1000$ |
| $365/1000$ | $1414/1000$ | $704/1000$ |
| $704/1000$ | $1167/1000$ | $103/108$ |

## Three ways to reach the common gap

The direct route uses the $n$ initial cubics followed by the table.
For the Chebyshev route the dyadic amplifier in
`SignBudget.gap_to_constant` costs $u+12b_0+\lfloor b_0^2/4\rfloor$
and reaches gap $2^{-13}$. Eight initial cubics are then sufficient
because $(5/2)^8 2^{-13}\ge5/32$. Including the table costs an
additional $2(8+3)=22$ products.

The [lagged construction](LaggedGap.md) costs $L+4p^2+57p+54$ and
reaches gap $2^{-9}$. Now $(5/2)^5 2^{-9}\ge5/32$, so the extra cost
is $2(5+3)=16$. These three constructions give the same guaranteed
output gap $\sigma=103/108$ at the stated minimum cost.

## Final accuracy

Apply [the asymmetric mirror pair](AsymExplicit.md) exactly
$k=\lfloor(M-m_0)/8\rfloor$ times. The scaled initial error is
$(54/25)(1-103/108)=1/10$, so the final error bound follows from
the mirror iteration. The total cost $m_0+8k$ is at most $M$.

The Lean theorem `SignBudget.Concrete.concrete` gives the bound with
the minimum cost. The separate routes are `direct`, `chebyshev`,
and `lagged` in the same namespace. The guarantee is constructive
and does not assume the existence of a minimizing polynomial.
