# An exact two-dimensional exterior and two opposite real degrees at 44

Use the centered monic seven-product map $\Phi=\Phi_7$ in
[CUBIC-LINE](CUBIC-LINE.md). Coordinates of the target are ordered
from $0$ to $42$ and the source uses the printed order of the 43
parameters. In formulas with coefficient vectors we identify a
centered monic polynomial with its 43 variable entries. Let
$$
       Y(t)=X^{44}+tX^{32}+(1-t^2)X^3,\qquad -1\le t\le1 .
$$

**Theorem.** For **every** real perturbation $e$ with
$\|e\|_\infty\le 2^{-52}$ there is one real analytic choice
$z(t,e)$ on the entire closed arc, extending to a neighborhood,
such that $\Phi(z(t,e))=Y(t)+e$. Its coefficient Jacobian is
invertible with positive determinant throughout. In particular
$X^{44}-X^{32}$ and $X^{44}+X^{32}$ are connected through regular
real programs whose intermediate inputs are genuine real factors.
The solution satisfies
$$
 H_6>1/4,\qquad H_5>1/4,\qquad H_3>1/2,\qquad \kappa>1/16.
$$
The augmented coefficient map that also records the product
$N_8^2-\kappa K_8^2$ has Brouwer degrees $-1$ and $+1$ on the
two parts of the certified tube, as specified in §2.

## 1. Real coverage

For any pair $(a,b)\ne(0,0)$ define $s>0$ by
$$
                  a^2/s^{24}+|b|/s^{41}=1.                         \tag{1}
$$
There is exactly one solution by strict monotonicity. Set $t=a/s^{12}$,
so $|t|\le1$. If $b\ge0$, then
$$
              X^{44}+aX^{32}+bX^3=s^{44}Y(t)(X/s).
$$
For $b\le0$ use the reflected input $-X/s$ instead. Consequently
every centered monic degree-44 polynomial with these two coordinates
can be computed exactly by seven products whenever
$$
             |y_i|\le 2^{-52}s^{44-i}
       \qquad (5\le i\le42,\ i\ne32).                            \tag{2}
$$
The entries $0,1,2,4$ are free readouts and can be restored last.
In particular every polynomial $X^{44}+aX^{32}+bX^3$ is attainable.
At $(0,0)$ the monomial follows from the chain of degrees
$2,4,8,12,24,20,44$ with $20=12+8$.

For **every** fixed prescription of the other coefficients,
all sufficiently large pairs $(a,b)$ are therefore attained,
regardless of direction. Indeed (1) gives
$s\ge\max(|a|^{1/12},|b|^{1/41})$. This conclusion is uniform
over bounded sets of other coefficients. There is an analytic
choice on each of the two closed halves of this exterior in the
sense of extension across the adjacent part of $b=0$. The two
branches at $b=0$ use different third spaces because the signs
of $H_5$ are opposite. This proves coverage of a full exterior,
without requiring a continuous selection across the seam.

Two consequences will be useful in any degree argument. First for
every fixed real polynomial $p$ of exact degree 32,
$$
                       p(X)+cX^3+\epsilon X^{44}
$$
is exactly attainable for both signs of all sufficiently small
nonzero $\epsilon$, **uniformly in $c\in\mathbb R$**. After division
by $\epsilon$ the bound $s\ge|p_{32}/\epsilon|^{1/12}$ makes every
left side of (2), divided by its weight power, $O(|\epsilon|^{1/12})$
or smaller. No assumption on the six-product problem enters.

Second, both regular solutions at the common seam $b=0$, $a\ne0$,
have the **same** Jacobian sign. More generally the reflected lower
arc has the same sign as the upper one in the ordered chart.
Reflection changes the signs of 21 odd target coordinates. On the
source the numbers of odd coordinates on $L,H,M,R,N,K$ are
$1,3,1,1,1,1$, and the three final free lists each contribute one,
giving eleven. The determinant changes by $(-1)^{21-11}=1$.
Dilation has positive determinant on both sides. This statement
does not count other preimages and does not give a degree of the
noncompact map.

For the unresolved density question one may thus normalize only
the coordinates other than 3 and 32. In the centered slice keep all
four free entries too for the closure test. Namely set
$$
 A(y)=\max_{0\le i\le42,\ i\notin\{3,32\}} |y_i|^{1/(44-i)}.
$$
The case $A=0$ is settled above. For $A>0$ dilate to $A=1$.
Then (2) covers $s\ge2^{26}$. Consequently the remaining
test is containment in the same-degree closed image of the compact set
$$
 A(y)=1,\qquad y_{32}^2/2^{624}+|y_3|/2^{1066}\le1 .
$$
Here the first term uses $24\cdot26=624$ and the second
$41\cdot26=1066$. This does not settle the bounded region.

## 2. Real degree with an additional scalar

Let
$$
          g(z)=z_{15}^2-z_{23}z_{19}^2=N_8^2-\kappa K_8^2 .
$$
It is the product of the degree-eight coefficients of
$N+\sqrt\kappa K$ and $N-\sqrt\kappa K$, the half-differences
of the two pairs of inputs in (2) of CUBIC-LINE. The sign depends
on the ordering of the factors. Its vanishing does not.

Section 3 constructs a continuous piecewise polynomial predictor
$c(t)$ and a uniform radius $R=2^{-35}$. Use the two bounded open sets
$$
  \Omega_\pm=\{(z,t):0<\pm t<1,\quad \|z-c(t)\|_\infty<R\}.
$$
The variables and output are ordered with the scalar last.
For every permitted $e$ the map
$$
          (z,t)\longmapsto
             \big(\Phi(z)-Y(t)-e,\ g(z)\big)                     \tag{3}
$$
has degree $-1$ on $\Omega_-$ and $+1$ on $\Omega_+$ about zero.
In fact the same assertion holds with $g$ replaced by $g-\delta$
for every $|\delta|\le2^{-10}$.

Indeed the first 43 equations have exactly one solution in each
closed section of the tube and none on its lateral boundary. At
$t=-1,0,1$ the sign of $g$ on the corresponding closed sections
is $+,-,+$, respectively, with absolute value greater than $2^{-10}$.
On each half replace $g-\delta$ by the affine function of $t$ with
values $+1,-1$ or $-1,+1$ at the endpoints in increasing order,
using the straight-line homotopy. No boundary zero is possible.
There is exactly one zero at the end of this homotopy. Its Jacobian
is block triangular with positive coefficient determinant and
last diagonal entry $-2$ or $2$. This proves the two degrees.

Thus on either half a degree-eight coefficient of an input
half-difference must vanish at some point of this very branch
when $\delta=0$. The ordinary coefficient differential stays
invertible. In particular such a zero does not by itself certify
a failure of the real lift. This is a degree statement about (3)
on the specified domains, not the degree of the full unconstrained
circuit map at a monomial.

## 3. Uniform polynomial and interval certificate

Run `python -B seven_arc.py` with python-flint and assertions enabled.
[Certificate](seven_arc.py) and [replay](seven-arc-replay.txt).
The script uses Arb at 144-bit precision and
[the reverse derivative](seven_cubic_reverse.py).
It divides the arc into 27 pieces, with endpoints given as
integers divided by 256. Each piece uses the affine variable $x$
ranging from 1 to $-1$ in the direction of the computation.

At the 21 extrema $x_i=\cos(i\pi/20)$ take point proposals for the
source and the inverse Jacobian. These are only proposals, obtained
by Newton iteration and midpoint extraction. Interpolation gives a
vector $c(x)$ and a matrix $B(x)$, both of degree at most 20.
Adjacent pieces use exactly the same source value at a shared
endpoint. Both halves start with the same proposal at $t=0$.
The four strict lower bounds in the theorem are checked on the
whole tube: for each corresponding coordinate, compute the Chebyshev
coefficients of the interpolant by the discrete cosine formula at
the extrema. Subtract the sum of the absolute values of the
nonconstant coefficients from the constant term, and subtract $R$.
This is a valid lower bound because $|T_j(x)|\le1$.

Here is the sampling inequality used for the remaining estimates.
For a polynomial $P$ of degree $d<M$ with values in a finite
dimensional real normed space,
$$
       \sup_{|x|\le1}\|P(x)\|
         \le \sqrt{2d+1}\max_{0\le j<M}
                 \|P(\cos((2j+1)\pi/(2M)))\|.                    \tag{4}
$$
Apply a real linear functional of dual norm one. The scalar
Chebyshev expansion has discrete squared norm
$c_0^2+\tfrac12\sum_{i=1}^d c_i^2$ under equal weights $1/M$
at these nodes, by summing the cosine products. Cauchy–Schwarz
bounds its evaluation by $\sqrt{2d+1}$ times this norm. Taking
the supremum over the functionals proves (4) for vectors and
matrices, including the maximum row sum norm.

Use $M=208$ in (4). None of the nodes coincides with a proposal
node, and the barycentric weights of the latter are $(-1)^i$
with both endpoints halved. With $t=t(x)$ fixed by the piece,
the script checks these three bounds at every sampling node:
$$
\begin{aligned}
  \|B(x)(\Phi(c(x))-Y(t))\|_\infty &<2^{-42},\\
  \|I-B(x)D\Phi(c(x)+v)\|_\infty &<1/48
                         &&(\|v\|_\infty\le R),\\
  \|B(x)\|_\infty &<1024 .
\end{aligned}
$$
For every fixed real $v$ these are norms of polynomials of degrees
at most 200, 180 and 20, respectively. Indeed $\Phi$ has degree at
most nine by (2)–(3) in CUBIC-LINE, even though the reverse evaluator
uses the two actual real products, including the square roots.
The interval enclosure of the derivative at the sampling nodes
allows the full box of offsets at once. Apply (4) separately to
each fixed $v$. This gives uniform bounds
$21\cdot2^{-42},20/48,7\cdot1024$ throughout each piece.
In particular
$$
     21\cdot2^{-42}+7\cdot1024\cdot2^{-52}+(20/48)R<R .
$$
The Newton map with the preconditioner $B(x)$ is a strict contraction
into the section of the tube for every allowed target. Its derivative
estimate also proves invertibility of both $B(x)$ and $D\Phi$
there. The sign of the latter is constant on the connected tube
and is checked at $c(0)$ in the original parameter $t$.
Uniqueness joins the solutions at the endpoints. Since each
solution is strictly interior, the implicit function theorem
gives one real analytic choice locally across each seam and on
a neighborhood of the compact parameter set. This proves the
announced existence and degree claims.
