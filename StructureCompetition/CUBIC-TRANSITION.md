# A change of approximation rate before exact coverage

Take the [matrix cubic and its exact finite menu errors](CUBIC-MENUS.md).
All asymptotics have $1\le t<\infty$ fixed, $k\to\infty$ and $k=o(n)$.
Here $k$ is the number of allowed components at a **fixed** polynomial
map for each problem size. We vary the cubic's fold height $b$ across
problem sizes. The main phenomenon, in terms of $\zeta=n^{1/t}b$, is

| Fold height | Order of the $t$-th power of the optimal error |
|---|---|
| Fixed $0<\zeta<1$ | $1/k$ |
| $\zeta=1+\alpha/k$, fixed $\alpha<1/t$ | $1/k^{t+1}$ |
| $\zeta\ge 1+1/(tk)$ | exactly zero |

The constants and limiting distributions below do not use assumptions
about uniformly spaced strategies. The proof begins with the exact
integer test for a gap of $g=q-p$ between selected counts. Error
at least $w>0$ on that gap is possible iff
$$
 (p+u)(b+w/u^{1/t})^t+(n-q+v)(b+w/v^{1/t})^t\le1,\qquad
                 u,v\in\mathbb N_{>0},\quad u+v\le g.               \tag{E}
$$
For a boundary interval of length $g$ use the single term with
coefficient $n-g+u$ and $1\le u\le g$. A gap admitting no positive
error has cost zero. We give details for the critical regime first.

## 1. Critical regime

Let $k\to\infty$, $k=o(n)$ and $b=n^{-1/t}(1+\alpha/k)$ for
fixed real $\alpha$. Define
$$
       r=t/(t+1),\quad M(x)=x^r+(1-x)^r,\quad
       A_c(x)=c^{1/(t+1)}M(x).
$$
For $c>0$ put
$$
 G_c(x)=
 \begin{cases}
      (t+1)A_c(x)+t\alpha,& A_c(x)\ge-\alpha,\\
      A_c(x)^{t+1}/(-\alpha)^t,& A_c(x)<-\alpha .
 \end{cases}                                                       \tag{2}
$$
When $\alpha<1/t$, the optimal error satisfies
$$
    k^{t+1}W_k^t\longrightarrow c,\qquad
                    \int_0^1\frac{dx}{G_c(x)}=1.                 \tag{3}
$$
There is a unique positive solution. Asymptotically optimal menus
have limiting count density $1/G_c$ after division of counts
by $n$. When $\alpha\ge1/t$, zero error already holds for every
$n,k$. Indeed $b^{-t}\le nk/(k+1)$ by Bernoulli's inequality,
and in [the exact count](CUBIC-MENUS.md) we have
$N<b^{-t}\le nk/(k+1)$, hence $N<k(n-N+1)$.

For an interior edge set
$$
    x=p/n,\quad y=1-q/n,\quad G=kg/n,\quad U=ku/n,\quad V=kv/n .
$$
Test $w^t=c/k^{t+1}$. The required mass in (E) is
$$
    (x+U/k)\left(1+\frac{\alpha+(c/U)^{1/t}}k\right)^t+
    (y+V/k)\left(1+\frac{\alpha+(c/V)^{1/t}}k\right)^t .
$$
For any sequence with $x\to x_0$ and bounded $G\to G_0$, the
limiting scaled edge error is
$$
 \begin{aligned}
 L(G_0,x_0)
   &=\frac{1}{M(x_0)^{t+1}}
       \max_{0\le s\le G_0}
          s\left(\frac{(G_0-s-t\alpha)_+}{t}\right)^t\\
   &=\frac{1}{M(x_0)^{t+1}}
       \begin{cases}
          ((G_0-t\alpha)_+/(t+1))^{t+1},&G_0\ge-\alpha,\\
          G_0(-\alpha)^t,&G_0<-\alpha .
       \end{cases}                                                \tag{4}
 \end{aligned}
$$

Indeed let $s=U+V\le G$. Bernoulli's inequality and
$x+y=1-G/k$ give the necessary condition
$$
    G-s\ \ge\ t\alpha(1-(G-s)/k)
         + t c^{1/t}\left(x U^{-1/t}+y V^{-1/t}\right).
$$
For fixed $s$ the bracket is bounded below by
$(x^r+y^r)^{1+1/t}s^{-1/t}$, with limiting equality when
$U:V=x^r:y^r$. This proves the upper estimate also for
vanishing proportions. Conversely for any $0<c<L(G_0,x_0)$
choose fixed positive $U,V$ with $U+V<G_0$ and strict slack in
the limiting inequality, approximating the optimal split if one
component vanishes. Round down on the grid $k/n$. Ordinary
first-order expansion gives (E) for all sufficiently large
indices. This proves convergence, uniformly on bounded scaled gap
ranges by the subsequence criterion. Maximizing over $s$ gives
the two cases in (4). Omitting the constraint $s\le G_0$ would
lose the second case. Endpoint gaps have the same limit with
$M=1$ by the one-sided calculation.

A bounded scaled error forces bounded scaled gaps. Otherwise
choose $u=v=\lfloor n/k\rfloor$ on a subsequence with $G\to\infty$.
For every fixed $c>0$ the left side is bounded by
$(1-(G-U-V)/k)(1+O(1/k))<1$ eventually. At an endpoint take
only one such variable. Conversely equal spacings give bounded
scaled errors by (4).

The inequality $L(G,x)\le c$ is exactly $G\le G_c(x)$.
For $\alpha<1/t$ the reciprocal integral in (3) decreases
continuously from a value above one to zero, and is strictly
decreasing. The limit at zero is $1/(t\alpha)$ when $\alpha>0$,
and infinite otherwise. For the lower bound in (3), take a
subsequence whose scaled cost is below some positive $c'$.
Every interval has reciprocal integral for $G_{c'}$ at most
$(1+o(1))/k$ by (4) and uniform continuity. There are at most
$k+1$ intervals. For the upper bound choose $c'>c$ and split
$[0,1]$ into $k+1$ equal intervals of this reciprocal integral.
Rounding the $k$ interior points to the count grid preserves
the positive margin in the gap bounds, since $k=o(n)$.
The same integral comparisons on prefixes and suffixes give
the claimed asymptotic distribution.

In particular at $\alpha=0$,
$$
       c=\left(\frac{1}{t+1}\int_0^1\frac{dx}{M(x)}\right)^{t+1}.
$$
If $I_t=\int_0^1 M(x)^{-t-1}dx$, then
$c=(-\alpha)^t I_t$ throughout $\alpha\le-2I_t$, because
$M(x)^{t+1}\le2$ and the second branch of (2) then suffices.
Here $I_1=\pi/2-1$, and $I_2=3\pi/16$ by the substitution
$u=x^{2/3}/M(x)$. As $\alpha\uparrow1/t$,
$$
 c^{1/(t+1)}
    \sim (1-t\alpha)\frac{2t+1}{2(t+1)^2},
$$
by first-order expansion in the first branch of (2), using
$\int_0^1M(x)\,dx=2(t+1)/(2t+1)$.

For $I_2$ in detail, the substitution gives
$x=u^{3/2}/(u^{3/2}+(1-u)^{3/2})$ and the transformed integral is
$(3/2)\int_0^1\sqrt{u(1-u)}\,du$. For $I_1$, set $x=(1-\cos t')/2$.
The mass comparison for (3) is also [the spacing lemma](SPACING.md)
with base threshold zero. There is no assumption about uniform
convergence of derivatives at either end of the spectrum.

## 2. Fixed fold height in spectral units

Fix $0<\zeta<1$ and let $b=\zeta n^{-1/t}$. For $0<x<1$ define
$H(x)>0$ by
$$
 \min_{0<s<1}\left[
      x\big(\zeta+(H(x)/s)^{1/t}\big)^t+
      (1-x)\big(\zeta+(H(x)/(1-s))^{1/t}\big)^t\right]=1.           \tag{5}
$$
Put $H(0)=H(1)=(1-\zeta)^t$. Then
$$
       k W_k^t\longrightarrow J_t(\zeta)=\int_0^1 H(x)\,dx .
$$
The limiting density of asymptotically optimal counts divided by $n$
is $H/J_t(\zeta)$.

For fixed $s$ the left side before minimization is continuous in
the height, strictly increasing from $\zeta^t$ to infinity. The
minimum for interior $x$ is attained inside, with endpoint divergences
locally uniform for positive height. It is continuous and strictly
increasing. Each summand's bracket is at least
$(\zeta+H^{1/t})^t$, and $s=1/2$ gives a common upper estimate.
Thus
$$
       (1-\zeta)^t/2\le H(x)\le(1-\zeta)^t .
$$
As $x\downarrow0$ take $s=\sqrt{x}$ to attain the one-sided limit,
and use reflection at one. This proves continuity everywhere.

On a bounded sequence of scaled gaps with $G\to G_0$,
$x\to x_0$, test $w^t=c/k$. The left side in (E) becomes
$$
 (x+U/k)(\zeta+(c/U)^{1/t})^t+
 (y+V/k)(\zeta+(c/V)^{1/t})^t .
$$
For $c>0$, any limiting feasible pair has nonnegative $U,V$ with
sum at most $G_0$. Positive limiting weights require strictly
positive corresponding lengths. Dropping any term of zero limiting
weight gives the necessary bound $c\le G_0 H(x_0)$ by enlarging
the lengths to use the full budget. When $G_0=0$ some weight is
positive, excluding every $c>0$. Conversely if $0<c<G_0H(x_0)$
use positive lengths with sum strictly below $G_0$, allowing a
small positive length even for a zero limiting weight. The strict
cost inequality persists after rounding. The single endpoint test
gives the same rule with $H(0)=H(1)$. This is the uniform edge law
on bounded scaled gaps. Unbounded scaled gaps force unbounded scaled
costs, since for any fixed $c$ one can choose $U,V$ both fixed and
large enough to make the brackets strictly below one. Equal spacing
suffices for a bounded upper estimate. Apply [SPACING](SPACING.md)
with $G_c(x)=c/H(x)$.

Two checks on (5) are useful. As $\zeta\downarrow0$, the integrand
tends to $(\sqrt x+\sqrt{1-x})^{-2}$, giving the constant
$\pi/2-1$ from the signed rank-one test. As $\zeta\uparrow1$,
$$
                 J_t(\zeta)\sim (1-\zeta)^t I_t .
$$
Indeed divide $H$ by $(1-\zeta)^t$. For fixed interior $x$ an
optimizer stays away from the ends by the tangent lower bound
$(\zeta+d)^t\ge\zeta^t+t\zeta^{t-1}d$ and the positive lower
bound on the divided $H$. Expanding to first order now minimizes
$x s^{-1/t}+(1-x)(1-s)^{-1/t}$, giving divided height
$M(x)^{-t-1}$. The common bounds justify integration in both
limits. These are limits of the stated constants. Section 1
establishes the separate simultaneous limit without interchanging
the two operations.
