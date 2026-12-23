# One fixed polynomial correction with arbitrary input translations at degree 32

We work with six products. The proof uses ordinary degree-32
tests, [the shifted coefficient calculation](SHIFTED-COEFFICIENTS.md)
and the degree-32 [binomial family](SHIFT-BINOMIAL.md). Two further inverse tests are verified separately.

Set $n=32$, $k=8$, $d=6$. Use the regular program test of
[FULL-BOX-32-AUDIT](FULL-BOX-32-AUDIT.md), abbreviated below to
regularity. The following two facts also hold.

* For $Z^8+U^3(3Z^6+x Z^5+y Z^4+z)$ in $U^4=0$ the physical B
  equations have a simple guarded inverse whenever
  $\max(|x|,|y|,|z|)=1$. The [closed-square test](SHIFTED-LINES.md) verifies slots $(23,19,3)$.
* At every one of the seven degree-32 quartics $q$ from §2 of
  SHIFTED-COEFFICIENTS, and every real $L\ne0$, the physical target
  $q^8+L X^3$ has a regular inverse in a chart allowing addition of
  the four free slots $E=\langle1,X,X^2,X^4\rangle$.
  The [actual line test](SHIFTED-LINES.md) covers the entire real axis, including zero.

## 1. Uniform volume and a single correction curve

**Theorem.** Let $Q$ be any real monic quartic, with no coefficient bounds.
Write $Q(X+h)=q_0(X)$ with $q_0$ centered. Every center $Q^8+e$
with $e\in\Pi_4$ is attainable by forming $X^2,X^3,X^4$ and
squaring $Q$ three times. The following estimates concern the
surrounding full 33-dimensional coefficient space.

Use
$$
 J=\{3,7,11,15,19,23,27\},\quad K=J\cup\{28,29,30,31,32\},\quad
 \mathcal N_h=\{D:[X^j]D(X+h)=0\text{ for all }j\in K\}.
$$
The kernel is taken in $\Pi_{32}$. It has dimension 21 by
invertibility of translation. Every member has degree at most 26
by triangularity. At $h=0$ it is exactly the ordinary coordinate
space on the 21 unspecified coefficients in FULL-BOX-32-AUDIT.
Use only the **original** coefficient norm to bound directions.

Let $m$ be the degree of the homogeneous polynomial $H$ in
[PURE-UNIFORM-32](PURE-UNIFORM-32.md), put $p=m+1$, and set
$$
 \Phi(t)=tX^{31}+t^2 X^{32}
         +\sum_{j\in J}t^{3p^{(27-j)/4}}X^j .
$$
The polynomial $\Phi$ has integer coefficients and is independent
of all centers. For every fixed $M>0$, every $P_0$ of norm at most
$M$, every $Q,e$, all but a set of length $O_M(r^\alpha)$ in
$-1\le t\le1$ give regular programs for
$$
 \boxed{Q^8+e+r(P_0+\Phi(t)+D)
             \quad\text{for every }D\in\mathcal N_h,\ \|D\|\le M.}  \tag{1}
$$
Here $r\downarrow0$, $\alpha>0$ and the estimates are uniform.
The exceptional set has uniformly bounded component count.

Consequently the missed fraction in full ordinary coefficient
balls is $O(r^\alpha)$ uniformly, also after orthogonal projection
of the exceptional directions onto $\mathcal N_h^\perp$ and use
of the corresponding 12-dimensional unit ball as denominator.
Indeed translate the projected direction by
$-\operatorname{proj}_{\mathcal N_h^\perp}\Phi(t)$. The missing
part of the translation belongs to $\mathcal N_h$ and has bounded
norm. A fixed $M$ therefore suffices in (1) and integration in $t$
gives the claim. A uniform finite menu of corrections $r\Phi(t_j)$
with $t_j=j C r^\alpha$ follows as in FULL-BOX-32-AUDIT.
The coefficient of degree 31 has correction $O(r^{1+\alpha})$,
that of degree 32 has $O(r^{1+2\alpha})$, and the corrections
in $J$ have orders at least $1+3\alpha$.

The same statements hold on enlarging the centers to all quartics
with leading coefficient of magnitude at least a fixed $c>0$.
Divide outputs by the eighth power of that leading coefficient,
using the same directions and replacing $r$ by at most $r/c^8$.

### Size of a possible gap

In particular every point of the radius-$r$ ball is within
$O(r^{1+\alpha})$ of a regular exact output, uniformly in the center.
A ball within it entirely disjoint from regular programs therefore
has radius $O(r^{1+\alpha})$. This includes centers with arbitrary input translations. For any $a\ne0$ and any $b,e$ with
$e\in\Pi_4$, at $a(X+b)^{32}+e$ the same conclusions hold with
constants uniform for $|a|$ bounded below. For negative $a$ apply
output negation. For positive $a$ take $Q=a^{1/8}(X+b)^4$.
The constants for the volume and distance estimates scale by at
most $|a|^{-\alpha}$ when changing from a monic center to this one.

This leaves room for open gaps. Removing the lower bound on the
leading magnitude in a uniform volume estimate would be a
substantially stronger theorem. Indeed choose centers
$r^2 X^{32}$ and divide balls of radius $r$ by $r$. If some
nonempty open ball of nonzero degree-32 targets were disjoint
from the closure, a fixed smaller positive rescaling would give
such a ball strictly inside the unit ball. It would remain inside
the balls centered at $rX^{32}$ for small $r$, contradicting a
uniformly vanishing missed fraction there. Thus such a strengthened
estimate would imply $d(6)=32$.

## 2. Subsequence reduction

Take any sequence of moving centers, offsets and $r\to0$ through
positive values. Pass to a subsequence with $P_0$ convergent.
Write $P=P_0+\Phi(t)+D$. In particular $P_{31}$ and $P_{32}$
are independent of $D$. Set $S=\max(1,|h|)$ and let $\rho$ be
the weighted size of $q_0$ from PURE-UNIFORM-32. Pass to one
of three regimes and use the indicated signed scale $R$.

1. $S,\rho$ stay bounded. Take $R=1$ and $h$ convergent.
2. $\rho\to\infty$ and $S/\rho\to0$. Take $R=\rho$.
3. $|h|\to\infty$ with $\rho/S$ bounded. Take $R=h$.

After further extraction write
$$
 \begin{gathered}
 q=R^{-4}q_0(RX)=X^4+aX^2+bX+c\to q_*,\qquad \omega=h/R,\\
 \lambda=1+rP_{32},\qquad v=(P_{31}+n h P_{32})/S,\qquad
 \tau=-\frac{r S v}{n\lambda R}.
 \end{gathered}
$$
The limits of $1/S,h/S$ exist after extraction and at least one
is nonzero. Thus $v$ tends to a nonconstant polynomial in $t$.
The normalized target obtained by substituting $R(X+\tau)+h$
and dividing by $\lambda R^n$ is $q^k+W+L X^3$ modulo $E$, where
$$
 \begin{aligned}
 W&=\lambda^{-1}\left(q(X+\tau)^k+
        r\sum_{i=0}^n P_i R^{i-n}(X+\omega+\tau)^i\right)-q^k,\\
 L&=\frac{e_3+4h e_4}{\lambda R^{29}}-
          \frac{rS e_4 v}{8\lambda^2 R^{29}} .
 \end{aligned}                                                       \tag{2}
$$
Here $\deg W\le30$ and $W=O(r)$ uniformly. For each of $L$ and
$L/r$, take a limit of the two scalar coefficients multiplying
$1/\lambda,v/\lambda^2$ if bounded, or a limit after dividing the
pair by its norm if unbounded. The limit of $v$ is nonconstant,
so outside finitely many $t$ each expression tends to zero, has a
finite nonzero limit, or diverges in magnitude. These choices of
subsequence are made before fixing $t$ or $D$.

Write $\Delta=Y_{27}-(7/8)Y_{30}Y_{29}$ for the centered output.
At every finite step $\lambda^5\Delta$ is a polynomial of degree
11 in $t$ with leading coefficient $r^5/R^5$, independently of
$D$. In fact after translation by $h$ the top five coefficients
of $P$ have parameter degrees at most two, and coefficient 27
has leading term $t^3$. The contribution from degree 27 is
$r t^3\lambda^4/R^5$ up to terms of degree at most ten.
All other terms in the numerator use at most five factors of
parameter degree at most two. Excluding a countable union of
finite sets, $\Delta\ne0$ throughout the sequence.

## 3. The three regimes

**Bounded translations and quartics.** When $L/r$ is bounded
and $q_*\ne X^4$, use the open pure-power neighborhood. When
$L/r$ is bounded and $q_*=X^4$, consider the limit $z(t)$ of the
$J$ entries of $(W+LX^3)/r$. The translated perturbation $D(X+h)$
has identically zero entries there. At the monomial, leading
normalization and centering remove only degrees 32 and 31 to first
order. The last cubic adjustment contributes a polynomial in $t$
of degree at most two. Thus $z_j(t)$ is monic with degree
$3p^{(27-j)/4}$, since translation into this entry from higher
degrees involves only lower powers of $t$. Distinct monomials
in $H$ have distinct leading powers after substitution by uniqueness
of base-$p$ expansion. Hence $H(z(t))$ is nonzero as a polynomial,
and PURE-UNIFORM-32 applies for all but finitely many $t$.

When $|L|/r\to\infty$, the limit of $\Delta/r$ is a monic cubic
in $t$, since the first variation of $\Delta$ uses only the top
six entries and its coefficient on degree 27 is one. Away from
its zeros, use [FULL-BOX-32-AUDIT (4)](FULL-BOX-32-AUDIT.md).

**Dominant centered shape.** Here $\omega\to0$ and
$q_*\ne X^4$. The finite nonzero limit of $L$ is the only case
needed, by the pure-power and ordinary three-coordinate tests.
If $b_*\ne0$, then
$W/r=P_{32}(X^n-q^k)+o(1)$. The argument in §5.1 of
FULL-BOX-32-AUDIT applies since the limiting $P_{32}$ vanishes at
only finitely many parameters.

If $b_*=0$ put $\delta=|b|+r S/R$. All odd coefficients above
degree three are $O(\delta)$ and
$$
 \begin{aligned}
 Y_{29}&= kb-\frac{r S v}{nR}(n-2)ka+o(\delta),\\
 \Delta&=-\frac{r S v}{nR}\,2k(k-1)(2c-ka^2)+o(\delta).
 \end{aligned}
$$
Indeed after the preliminary shift the coefficient at drop $i$
of the perturbation before multiplication by $r$ is
$O((S/R)^i)$, and at drop one equals $(S/R)v$. Thus the error
terms in the centered formula (6) of FULL-BOX-32-AUDIT are
$O(r|b|+r(S/R)^2+r^2S/R)=o(\delta)$. Take limits of
$b/\delta$ and $(rS/R)/\delta$. Since the limiting $v$ is
nonconstant and $(a_*,c_*)\ne(0,0)$, for all but finitely many
$t$ at least one of $Y_{29},\Delta$ has magnitude comparable to
$\delta$. Apply the odd test exactly as in §5.2 there.

**Translations comparable to or larger than the shape.** Now
$\omega=1$ and
$$
 W/r=P_{32}\big((X+1)^n-q^k-(q^k)'\big)+o(1).
$$
Exclude the finitely many roots of the limiting $P_{32}$.
For $|L|\to\infty$ use the ordinary three-coordinate test.
When $q_*\ne X^4$ and $L\to0$ use the pure-power neighborhood.
When $q_*\ne X^4$ and $L$ has finite nonzero limit apply
§4 of SHIFTED-COEFFICIENTS. The two tests verified at the
start, [the cubic pairs](CUBIC-PAIRS-67.md) and the already
certified slots $(26,23,19)$ in
[QUARTIC-DENSITY-67](QUARTIC-DENSITY-67.md) cover every case.

At $q_*=X^4$, $\Delta/r$ tends to $\binom n5$ times the limiting
$P_{32}$, hence is nonzero in the limit. When $|L|/r\to\infty$
use FULL-BOX-32-AUDIT (4). Otherwise match the top three entries
of the quartic as in §4 of SHIFTED-COEFFICIENTS and normalize by
$f^3=\Delta/3$, $N=1$. All noncubic changes vanish, since they
are $O(r)$ before dividing by at most two powers of $f$.
The limiting table has $U^4=0$, and after the leading normalized
cubic entry 3 the next five entries are
$$
                3\binom{32}{5+4j}/\binom{32}5,\qquad 1\le j<6.
$$
The last cubic entry has an arbitrary finite limit. This is
precisely [the binomial test](SHIFT-BINOMIAL.md).

These arguments are uniform over bounded $D\in\mathcal N_h$.
An infinite sequence of failing choices for a retained parameter
would obey the same limits. Thus, after extraction, almost every
fixed parameter eventually works simultaneously for every such
choice. The bounded convergence and one-dimensional semialgebraic
argument of §6 of FULL-BOX-32-AUDIT gives (1).
