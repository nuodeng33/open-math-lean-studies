# Rigidity of the first two possible orders in descent

We use [TRANSLATION-ORDER](TRANSLATION-ORDER.md), including the
actual full circuit cones, the third-derivative quotient and the
moment comparison theorem. Let $r>n$ be two of $32,44,56$ and
$k=r-n$. Let $\Phi(M_r)\subseteq M_n$. Suppose its translation
order is at most $2k+1$.

**Theorem.** Either $K_n=\Pi_n$ outright, or
$$
      \pi\Phi(xx^t)\pi^t\ \in M_{\pi K_n}
                     \qquad\text{for every } x\in\Pi_r,             \tag{1}
$$
where $\pi$ removes the three free low entries of the destination.
In particular, in the comparison from 44 to 32, even allowing
orders 24 and 25 cannot transmit a positive quadratic witness
of a gap. As before this includes arbitrary mixtures of maps,
without a requirement of positivity off the source cone.

## 1. Highest coefficients after rescaling

Write $e_i=X^i$ and $\Psi=\operatorname{Ad}_{\pi}\Phi$.
Repeat the degree estimate for (4) of TRANSLATION-ORDER with
the derivative of order $a$ at an arbitrary real evaluation
point, $3\le a\le n$. The new scalar bound is
$2(n-a)+2k+1$, so for $i<a$ the output block of
$\Psi(e_ie_i^t)$ in rows and columns $\ge a$ is zero.
In detail, the argument first kills $e_0,\ldots,e_{a-2}$ on
$\Pi_{r-1}$, extends this vanishing to the top pairings and
then kills $e_{a-1}$ by the term of degree $2(r-a+1)$ on
$(X+t)^r$. The evaluation columns of the derivative span the
relevant quotient dual. Positivity gives full vanishing of
the corresponding rows of $\Psi(e_ie_i^t)$ in degrees $>i$.
In particular all the first three monomials have zero output.

For $i\le j$ the symmetric mixed input
$e_i\odot e_j=(e_i e_j^t+e_j e_i^t)/2$
gives entries of $\Psi$ whose two indices are at most $j$
and at least one of which is at most $i$. Indeed the map
is positive on all squares on the two-dimensional input span:
these spans are available by the hyperplane and binomial planes.
Apply Cauchy–Schwarz in the positive output matrix, or evaluate
its scalar quadratic form on any test supported above $i$
and then polarize. To see the bound by $j$ separately,
every diagonal entry above $j$ vanishes on that span, hence so
does its entire row.

Let $D_a(t)$ denote $f(X)\mapsto f(tX)$ on $\Pi_a$ or the
corresponding quotient. Use $t>0$ and take
$$
     \Psi^\circ=\lim_{t\to\infty}
       \operatorname{Ad}_{D_n(t)}\Psi\operatorname{Ad}_{D_r(1/t)} .
$$
The support bounds prove convergence. The surviving entries
are exactly
$$
          \Psi^\circ(e_i\odot e_j)=c_{ij} e_i\odot e_j
                            \qquad(3\le i,j\le n),                  \tag{2}
$$
all other values zero. The limiting map still takes $M_r$
into $M_{\pi K_n}$ by the genuine dilation symmetry and
closedness. It has translation order at most $2k+1$ on the
quotient. Indeed the order bound is a system of homogeneous
linear equations in the matrix entries and each scaled map
satisfies them since conjugation by dilation just scales
the translation parameter.

## 2. The surviving matrix has only one possible direction

The matrix $(c_{ij})$ is positive semidefinite: apply (2) to
the square of $\sum_{i=3}^n e_i$, which belongs to $\Pi_{r-1}$.
Take vectors $v_i$ with these inner products, extending by zero
for $n<i\le r$. In orthonormal coordinates the map in (2) is
a sum of congruences by diagonal maps with the coordinates of
$v_i$ on their diagonals. Apply its translated form to
$e_j e_j^t$. The entry at $(3,3)$ is
$$
 \binom{j}{3}^2 t^{2(j-3)}
       \left\|\sum_{i=3}^j (-1)^{i-3}
                 \binom{j-3}{i-3}v_i\right\|^2 .                  \tag{3}
$$
This follows by expanding $(X+t)^j$ and then translating the
output by $-t$. All differences of orders $k+1,\ldots,r-3$
at the initial index must vanish. By finite Newton interpolation
the list $v_3,\ldots,v_r$ is polynomial of degree at most $k$
in the index. It has the $k$ prescribed zeros $n+1,\ldots,r$.
Consequently for a single vector $v$,
$$
                v_i=\binom{r-i}k v,\qquad 3\le i\le r .             \tag{4}
$$
If $v\ne0$, the limiting map is a positive multiple of the
congruence by an onto diagonal map from the coefficient block
$3,\ldots,n$ to the receiving quotient. That entire input
block is available at the source, since it lies in $\Pi_{r-1}$.
Thus every rank-one positive matrix is in $M_{\pi K_n}$.
By rank one and the free low readouts the destination is full.

If $v=0$, the vanishing at $(3,3)$ in (2) already gives
$\Psi(e_3e_3^t)=0$ in the original map by the support bound.
The mixed terms with $e_3$ vanish by the two-dimensional
positivity tests. For any $x$ of degree $r$ take $x+t e_3$
in $K_r$ by the cubic tails. Its square has the same image
as $xx^t$. The hyperplane covers all other inputs, proving (1).

## 3. Scope and independent checks

The proof uses no equality of real and algebraic boundaries.
In the nonzero case one map actually proves full coverage at the
receiving budget independent of the source error. In the zero
case it loses the cubic and (1) holds, so generation of all test
matrices would again imply independent coverage. A comparison
using higher orders or nonlinear operations is not excluded.

The diagonal argument was derived separately via the leading
coefficient of each congruence. [The integer replay](critical-order-replay.txt)
checks the finite difference system and the surviving generator
at every pair of the three dimensions, using
[critical_order.py](critical_order.py).
