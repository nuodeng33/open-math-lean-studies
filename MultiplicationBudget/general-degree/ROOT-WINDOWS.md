# A local product window detects the entire upper error

Use the full circuit cones $K_r$ and errors $\mathcal E_r$ in
[TRANSLATION-ORDER](TRANSLATION-ORDER.md). Take
$(r,n)=(32,44),(44,56)$ or $(32,56)$, and put $k=n-r$.
All statements allow the complete list of real programs, with
exact cancellation beyond the specified degree. A *regular*
output of a history has an actual real inverse of full rank.

Write $\beta(q),\gamma(q)$ for the third and fifth descending
coefficients of a monic polynomial after centering it by its
own translation. Let $D_*$ be the monic factor of $X^n+1$
with the following $k$ roots:
$$
    \{\pm\zeta_j,\pm\bar\zeta_j:0\le j<k/4\},\qquad
              \zeta_j=\exp((2j+1)\pi i/n).
$$
Put $q_*=(X^n+1)/D_*$. Both are real and even.

**Global factorization theorem.** Let $U$ be any neighborhood
of $(D_*,q_*)$ in the two monic coefficient spaces.

* Every real polynomial $Y$ of exact degree $n$, after an
  invertible affine input change, nonzero output scaling and
  subtraction of a polynomial of degree at most one, is
  $Dq$ for some $(D,q)\in U$ with $\beta(q)=0$. The factor $q$
  therefore belongs to $K_r$ by [THIRD-DROP](THIRD-DROP.md).
* One may instead require a **true** lower-budget program.
  Unless $Y$ is even modulo a linear polynomial after centering,
  $q$ may be taken regular in every one of A, B, C at 32 or
  in the unique dominant history at 44. For centered even data
  modulo linear terms there is an exact lower program as well.
  A true factor need not be the same as the one with $\beta=0$.
* For $k=12$ the other factor $D$ is always separately
  computable in four products. In particular every degree-56
  target admits two successive divisions with linear remainders,
  genuine degree-44 and degree-32 intermediate quotients, and
  genuine degree-twelve factors, by undoing the affine changes
  separately at each step.

This is a restriction on **all** multiplication comparisons,
even ones that reselect the degrees of freedom of the two factors.
If the upper cone misses an open set, then arbitrarily close to
this *one fixed pair* there are regular lower outputs with
$Dq\notin K_n$. Thus proving that independent product gates
preserve attainability on even this window already proves upper
density **without** a lower density hypothesis. It is not enough
to know that the lower factors have inverses. They must be
implemented jointly with the remaining multiplication budget.

## 1. Product windows and free linear terms

Normalize the leading coefficient. For a large positive $t$ use
$t^{-n}Y(tX)+1+bX$, near $X^n+1+bX$.
The roots of $X^n+1$ are simple. They and the factors with
the specified root groups move real analytically for real
perturbations small enough, preserving the two conjugation-stable
groups. In the complexification the same labels are continued
holomorphically. Write $m_i$ for the sum of the $i$th powers
of the roots of $q_*$. If the coefficient of $X^j$ in the
product is varied by one unit, the derivative of a root $z$
at this center is $z^{j+1}/n$.

For a moving factor $q$ with roots $z_i$, use their arithmetic
mean $\mu$. Set $s_a(q)=\sum_i(z_i-\mu)^a$. Then
$\beta=-s_3/3$ and on $\beta=0$ one has $\gamma=-s_5/5$ by
Newton's identities. At the center
$$
     \partial_j s_a=\frac a n
       \left(m_{j+a}-m_{a-1}m_{j+1}/r\right),\qquad a=3,5 .        \tag{1}
$$
In particular
$$
        \partial_b\beta=-(m_4-m_2^2/r)/n>1/64 .                   \tag{2}
$$
Indeed the entire fourth power sum is zero and the deleted sum
is $4\sum_{j=0}^{k/4-1}\cos(4(2j+1)\pi/n)
=2\sin(2k\pi/n)/\sin(4\pi/n)>1$.
For $k=12$ each cosine is positive and the first exceeds $1/2$.
For $(k,n)=(24,56)$ the ratio of sines is
$2\cos(\pi/14)$. Thus we can solve $\beta=0$ for $b$,
with $b\to0$ as $t\to\infty$. This gives the first assertion
including exact equality of the polynomial product.

## 2. Genuine lower programs

Center $Y$ first and subtract its constant and linear terms.
If there is an odd term, let $j$ be its largest odd degree.
It lies between 3 and $n-3$. For
$A_{j,a}=r m_{j+a}-m_{a-1}m_{j+1}$ we have
$$
                A_{1,3}A_{j,5}-A_{j,3}A_{1,5}\ne0 .               \tag{3}
$$
A short exact verification for all three pairs is given below.
After solving $\beta=0$, the derivative in this odd coefficient
of $s_5$ at the binomial is nonzero by (1)–(3).
For an even perturbation of the product, $b=0$ is the unique
local solution and $s_5=0$ identically by symmetry. Thus at
$t^{-n}Y(tX)$ the first nonzero term of the solved $s_5$ is
a nonzero constant times $Y_j t^{j-n}$. This follows also by
integrating the derivative along the segment from the even
part, since all lower odd coefficients are $o(t^{j-n})$.
Consequently $\gamma(q)\ne0$ for sufficiently large $t$.
Change $b$ arbitrarily little to make $\beta$ nonzero but as
small as desired. The actual lower programs follow from
[THIRD-DROP, inequality (1)](THIRD-DROP.md) at this very same
product, still in $U$.

For even data choose $b=0$, obtaining an even $q$. At 32 use
[the exact degree-16 construction](../README.md#exact-coverage-for-even-polynomials-of-degree-32)
in $Z=X^2$. At 44 one needs six products in $Z$ for a
degree-22 polynomial $P$. Make it monic. Divide by $Z(Z-a)$
for a large real $a$. The degree-20 quotient has nonzero
residue of its formal square root, since the coefficient
at $Z^{-1}$ is polynomial in $a$ with leading term
$\binom{22}{11} a^{11}/4^{11}$. Indeed through that term
the series uses $Z^{10}(1-a/Z)^{-1/2}$ times the square
root of the normalized reversal of $P$. The remainder of the
division does not affect these entries. The residue is
translation invariant. Thus $r_1\ne0$ in
[the one-hole construction](TWO-HOLES.md#5-one-hole), because
$J^2-Y$ at degree nine there is minus twice this residue.
Five products suffice for the quotient. The first supplies
$Z^2$, so one more multiplication and a linear readout suffice
for $P$.

Finally any monic twelve $D$ can be computed with four products.
Center it and write $L=X^4+l X^2+jX$ and
$H_0=X^8+uX^6+vX^5+wX^3$ with
$u=D_{10}-l,\ v=D_9-j,\ w=D_7-uj-vl$.
One can choose $l,j$ with $h=w-uj-vl+2lj\ne0$, since the
coefficient of $lj$ in $h$ is six. An arbitrary such $H_0$ is
obtainable modulo $E=\langle 1,X,X^2,X^4\rangle$ in the third
product: use factors $X^4+aX^2+bX$ and
$X^4+(u-a)X^2+(v-b)X$, with $a\ne u/2$, then solve the
linear equation for $b$ from the cubic row. Add suitable
multiples of $X^4,X^2,X$ to $H_0$ to form $H$ with
$HL=D\bmod(E+\langle H_0\rangle)$. The three-row matrix
has determinant $-h$ by [POLAR-LIFT §1](POLAR-LIFT.md).
Thus the fourth gate suffices. All input and leading
normalizations can be undone in the separate programs.

For (3), [root_windows.py](root_windows.py) takes the two
integer power sums in $\mathbb Z[z]/(\Phi_{2n}(z))$ independently
by deletion and by the complementary set. It checks the displayed
determinant in that same ring, with no floating point root choices.
There are 20 odd rows at 44 and 26 at 56 for each factor group.
See the [local replay](root-windows-replay.txt). The use of this
small computation is to remove every restriction on the odd part
of the target, not to sample a set of attainable targets.

## 3. An explicit quantitative consequence for worst errors

For $0<\epsilon\le1$ restrict $U$ to the open product of the
two Euclidean balls of radius $\epsilon$ in monic coefficients.
Write
$$
  B_U=\sup_{(D,q)\in U,\ \beta(q)=0}
       \frac{\operatorname{dist}(Dq,K_n)}{\|D\|\,\|q\|}.
$$
Then, with $A=2^{230}/\epsilon$,
$$
 \boxed{\displaystyle
  \frac{\mathcal E_n^{(n-3)/2}}{3^n A^{n-3}}
             \le B_U\le\sqrt{k+1}\,\mathcal E_n .}                  \tag{4}
$$
The bound also holds if the condition $\beta(q)=0$ is replaced
by requiring a regular lower program, simultaneously in all three
six-product histories when $r=32$. Indeed all the $\beta=0$
members are limits of such regular outputs. The upper bound follows
from the coefficient convolution inequality
$\|Dq\|_2\le\|D\|_1\|q\|_2$.

Here is a uniform choice in §1. Change the coefficients of
$X^n+1$ below the leading one by at most $2^{-12}$ each, possibly
using complex coefficients. On each circle of radius $1/(8n)$
about an original root, the modulus of $X^n+1$ exceeds $1/10$.
Indeed its linear contribution has modulus $1/8$ and the tail
is at most $\sum_{j\ge2}8^{-j}/j!\le 1/112$.
The perturbation there is at most $n(8/7)2^{-12}<1/10$.
These disks are disjoint, so the roots are simple and
holomorphically labeled by Rouché's theorem. Their moduli
are below two. Thus $|\beta|<2^{11}$ and the coefficient norms
of the factors have product at most $3^n$.

On the smaller polydisk of radius $2^{-14}$, Cauchy's estimates
with coordinate radius $2^{-13}$ bound each first derivative
of $\beta$ by $2^{24}$ and each second derivative by $2^{38}$.
Put $\delta=2^{-120}\epsilon$. Start with any real perturbation
of maximum coefficient at most $2^{-40}\delta$, and vary
the additional linear term $bX$ with $|b|\le\delta$.
At $b=0$ the absolute value of $\beta$ is at most
$2^{-10}\delta$. By (2) the $b$ derivative remains above
$1/128$ since its change is at most $2^{44}(2\delta)$.
Hence some such $b$ gives zero. For the two coefficient
vectors Cauchy's estimates give changes of norm less than
$2^{110}\delta$ each, using $3^n<2^{90}$, at most 56
varying coordinates and the Euclidean norm of each vector.
Thus the factors are in $U$.

If $\mathcal E_n>0$, take a full unit worst target $p$ with
positive leading term $c$. By [WORST-ERROR §3](WORST-ERROR.md)
we have $c>\mathcal E_n$. Also
$$
                  |p_{n-1}|\le2^{66}\sqrt c .
$$
Otherwise all inequalities of [BOUNDARY-AXES (1)](BOUNDARY-AXES.md)
would hold, since $|p_{n-j}|\le1$ and $c^{j-1}\le c^{j/2}$
for $j\ge2$. Take $t=A/\sqrt c$. The coefficients of
$p(tX)/(ct^n)-X^n$ are bounded by
$\max(2^{66}/A,A^{-2})\le2^{-40}\delta$.
The preceding choice therefore gives a pair in $U$ with
$\beta(q)=0$ and
$$
                     p=c t^n(Dq)(X/t)\bmod\Pi_1 .
$$
Every cone $K_n$ here is invariant under dilation and under
addition of $\Pi_2$. After these free rows are dropped the norm
of the substitution $X\mapsto X/t$ is $t^{-3}$. Consequently
$$
        \mathcal E_n\le c t^{n-3} 3^n B_U
                    = c^{-(n-5)/2} A^{n-3} 3^n B_U .
$$
This proves (4), including the zero case by the upper bound.
The constants are intentionally coarse and independent of all
unknown error values.

## 4. What a solution by multiplication would have to do

Every real degree-$n$ polynomial factors into degrees $k$ and
$r$ because both are even: group conjugate pairs and pair the
remaining real roots. Thus the maps $x\mapsto Dx$ with varying
real $D$ generate all rank-one tests in the moment comparison
using arbitrary inputs. Their conditioning on unit factors is
uniform by compactness and the absence of polynomial zero
divisors. Their translation order on second moments is $2k$.

Their other required property, sending actual source moments
to actual destination moments, fails on some member in **every**
window in §3 if the upper error is positive. Indeed a rank-one
image in the destination moment cone forces its direction to
be attainable in closure. In this test even the possible failure
of the lower budget at other targets is irrelevant. The same
conclusion holds if one were to demand the pointwise estimate
$\operatorname{dist}(Dq,K_n)\le C\operatorname{dist}(q,K_r)^\alpha$
on such a window, with $\alpha>0$.
In the other direction, (4) does **not** bound $B_U$ by the lower
error. No joint budget claim follows from the separate programs.
The independent-factor test has the same answer on every
target. Deciding whether those factors can be realized within
the joint budget remains a separate question.

**Audit.** A separate calculation using centered cubic power sums
reproduced the derivative (2). The first estimate using full
coefficients loses a power $n$ after rescaling. The bound here
uses the degree-drop estimate and removes the three free rows.
The cyclotomic calculation is exact. The inverse and perturbation
arguments are classical.
