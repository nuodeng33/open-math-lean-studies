# All local minima of the spectral ratio for real symmetric binary tensors

**Theorem.** Let $d\ge3$. Among nonzero real homogeneous binary forms
of degree $d$, write
$$
 \mathcal R(P)=\frac{\max_{x^2+y^2=1}|P(x,y)|}{\|P\|_B},\qquad
 \left\|\sum_{j=0}^d c_jx^{d-j}y^j\right\|_B^2
                   =\sum_{j=0}^d c_j^2/\binom dj .
$$
The complete list of local minima, up to orthogonal change of
variables and nonzero scaling, is

| Representative | Degrees | $\mathcal R^2$ | Classification |
|---|---|---:|---|
| $\operatorname{Re}(x+iy)^d$ | all | $2^{1-d}$ | global |
| $(x^2+y^2)^{d/2}$ | even | $2^{-d}\binom d{d/2}$ | strict local modulo scaling, nonglobal |

For the associated real symmetric tensors on the Frobenius unit
sphere these are exactly the locally worst targets for best symmetric
rank-one approximation. The harmonic has $d$ nearest rank-one tensors
indexed by equally spaced projective directions. The radial form has
a whole projective circle of them. Distances squared are $1-\mathcal R^2$.

There is also a local rate. At each other form, a sufficiently small
perturbation of Bombieri norm at most $\delta$ can decrease the ratio
by at least $c(P)\delta^2$, except for the cubic orbit of $x^3+y^3$.
There the best decrease is of exact order $\delta^3$. The constants
are point dependent. There is **no large-degree condition**.

The global Chebyshev theorem and the contact balance are prior results
of [Agrachev, Kozhasov and Uschmajew, Theorems 1.1 and 1.11](https://arxiv.org/pdf/1904.00488).
The cyclic sign bound below is [Sylvester's rule in the binary version
of Reznick, Theorem 3.2](https://reznick.web.illinois.edu/hdfv3.pdf#page=9).
We include the needed arguments. The question here is which additional
local minima exist, and how the nonminimizing points can be improved.

## 1. Normalization and contacts

Normalize $\|P\|_\infty=1$ on the circle. Minimizing $\mathcal R$
locally is equivalent to locally maximizing $\|P\|_B$ on the spectral
unit ball, by continuous radial normalization. Write
$u_t=(\cos t,\sin t)$, $P(t)=P(u_t)$ and
$G=P'=(x\partial_y-y\partial_x)P$. Each line with $|P(t)|=1$
is a contact. A positive or negative choice of representative gives
the same power multiplied by the corresponding sign. For a unit
$u$ the pure power $(u\cdot z)^d$ has norm one and pairs with $P$
to give $P(u)$. This proves the rank-one interpretation by orthogonal
projection onto its span.

First suppose $P$ is nonconstant on the circle. Its finitely many
contacts are zeros of $G\ne0$, hence number at most $d$. At a local
maximum there is a balance
$$
 P=\sum_{i=1}^k\lambda_i\sigma_i\ell_i^d,\qquad
 \ell_i(z)=u_{t_i}\cdot z,\quad P(t_i)=\sigma_i=\pm1,\quad
 \lambda_i>0,\qquad \sum_i\lambda_i=\|P\|_B^2 .                   \tag{1}
$$
We list just the positive support, without assuming all contacts
occur. If $P$ lies outside the closed cone of signed contacts,
separate it strictly from that cone. Subtract a small multiple of
$P$ from the separating direction to make it strictly inward at all
contacts, preserving its positive inner product with $P$. A small
step is feasible by compactness and increases the norm to first order.
The last equality follows by pairing with $P$.

## 2. A second-order test forces real roots

At a local maximum $G$ must split completely over the reals. Here
are the details, including the case of degenerate critical points.
A nonreal conjugate pair would give $G=(A^2+B^2)D$ with independent
real linear forms $A,B$. Set
$$
     Q_1=(A^2-B^2)D,\qquad Q_2=2ABD,\qquad Q_i=\alpha_iG
$$
on the real circle. The multipliers are smooth and
$\alpha_1^2+\alpha_2^2=1$. Interpolate a degree-$d$ form $H_1$
with values $\alpha_1^2 P''/2$ at every contact. This is possible
at at most $d$ projective points by multiplying linear forms
vanishing at all but one, and filling the degree by a power nonzero
there. Antipodal values agree by parity. Use $H_2=P''/2-H_1$.

Each $P+\epsilon Q_i+\epsilon^2 H_i$ has spectral norm at most
$1+o(\epsilon^2)$. Indeed any limiting maximizing point is a
contact. Near that point compare to $P(t+\epsilon\alpha_i(t))$.
The linear terms agree, the second-order discrepancy tends to zero
after division by $\epsilon^2$ along the maximizing points, and
the Taylor remainder is uniform. By (1) both first variations
of the squared Bombieri norm vanish. The sum of its two quadratic
coefficients is
$$
       \|Q_1\|_B^2+\|Q_2\|_B^2-\|G\|_B^2,                          \tag{2}
$$
since rotations preserve the norm. This is strictly positive. For
independent standard complex Gaussian coordinates $Z$ of variance
one, $\mathbb E|V(Z)|^2=d!\|V\|_B^2$ by the monomial moments.
The difference of the three integrands in (2) is
$8\,\operatorname{Im}(A\overline B)^2 |D|^2$, positive on a
nonempty open set. Thus one perturbation improves the ratio to
second order, a contradiction. No simplicity assumption was used.

## 3. A sign test on a single directional derivative

We recall the binary sign rule. For nonzero
$H=\sum_{i=1}^r c_i\ell_i^h$, $r\ge2$, with nonzero coefficients
at distinct lines in increasing order on a half-turn, the number
of real projective roots with multiplicity is at most the number
$v$ of sign changes in
$$
                    c_1,\ldots,c_r,(-1)^h c_1 .
$$
If $v\ge h$ this is immediate. Otherwise $h-v$ is positive and
even. Take one real linear factor vanishing strictly between the
lines for each sign change, and let $Q$ be their product, with sign
chosen so $c_i Q(u_{t_i})>0$ at all listed points. The closing sign
convention ensures consistency. Then $Q(\partial)H$ is positive
definite, being a positive sum of even powers with at least two
distinct directions. Each nonzero directional derivative loses
at most one real projective root by Rolle's theorem with
multiplicities. In coordinates with derivative $\partial_x$,
dehomogenize at $y=1$. The multiplicity at infinity remains
unchanged unless the derivative is zero. No intermediate derivative
vanishes identically because the final one is definite. This proves
the rule.

Now suppose $k\ge3$ in (1). Use the projective closing convention
$t_{k+1}=t_1+\pi$, $\sigma_{k+1}=(-1)^d\sigma_1$. Classify each
successive pair as equal or opposite in these lifted signs.
**There cannot be both kinds.** Otherwise start immediately after
an opposite pair and before an equal pair, and rotate so that
$$
   0=t_1<t_2<\cdots<t_k<\pi,\qquad
   \sigma_2=\sigma_1,\qquad \sigma_k=(-1)^{d-1}\sigma_2 .
$$
Changing a line's representative by a half-turn changes its sign
by $(-1)^d$, as required. The directional derivative
$$
             H=\partial_y P
                 =d\sum_{j=2}^k\lambda_j\sigma_j\sin(t_j)
                                      \ell_j^{d-1}                  \tag{3}
$$
has coefficient signs $\sigma_2,\ldots,\sigma_k$ with **no** closing
sign change for degree $d-1$. At each contact the gradient is radial,
$\nabla P(u_{t_j})=d\sigma_j u_{t_j}$. Thus $H(u_{t_j})$ has just
the indicated sign for $j\ge2$, and $H(u_{t_1})=0$. In particular
$H\ne0$. Every sign change between $t_2$ and $t_k$ already forces a
root in its own open interval. The extra root at $t_1$ contradicts
the sign rule for the $k-1\ge2$ terms of (3).

If all pairs are equal, $d$ is even. After changing the overall sign,
(1) makes $P$ positive definite. With $I=(x^2+y^2)^{d/2}$ one has
$\langle P,I\rangle_B=\|P\|_B^2$ by (1). For small $\epsilon>0$,
$(P-\epsilon I)/(1-\epsilon)$ has spectral norm one and squared
Bombieri norm
$$
        \|P\|_B^2+\left(\frac{\epsilon}{1-\epsilon}\right)^2
                                                  \|P-I\|_B^2 .
$$
This strictly improves a nonconstant $P$.

## 4. Alternation forces complete saturation

It remains that every pair is opposite. Thus $d-k$ is even.
Set $m_i(z)=(-\sin t_i,\cos t_i)\cdot z$. Since
$G=-d\sum_i\lambda_i\sigma_i\ell_i^{d-1}m_i$, applying the commuting
directional derivatives $\prod_j m_j(\partial)$ gives
$$
       -(d)_k\sum_i\lambda_i\sigma_i
          \left(\prod_{j\ne i}\sin(t_i-t_j)\right)\ell_i^{d-k},
          \qquad (d)_k=d!/(d-k)! .                                 \tag{4}
$$
Indeed the $i$-th operator must hit $m_i$ on that summand. The sine
product has sign $(-1)^{k-i}$. By alternation all coefficients in
(4) have one sign. If $k<d$, this is a definite form of positive
even degree. By §2, $G$ has $d$ real projective roots counted with
multiplicity. By the same Rolle argument as above, (4) then has at
least $d-k$ real roots. The contradiction forces $k=d$.

All $d$ distinct roots are now simple and active. Each is at least
a double root of $(x^2+y^2)^d-P^2$ by stationarity. By degree this
last form is $cG^2$ with $c>0$. On the circle, differentiating gives
$P''=-P/c$ where $G\ne0$, hence everywhere. A nonconstant periodic
solution of this equation is a pure harmonic, with frequency $d$
by the number of projective critical lines and amplitude one by
normalization. This proves the necessity for $k\ge3$.

## 5. Small support, the radial exception and sharpness

For $k=1$ the form is a single signed unit power. Adding a small
orthogonal power preserves the bound and increases the squared norm
quadratically. With $k=2$, taking the tangent derivative at the first
line in (1) forces the two lines to be perpendicular (the sine is
nonzero and hence the cosine vanishes). The signed coefficients
then have magnitudes one. In suitable coordinates
$P=\pm x^d\pm y^d$. If $d\ge4$, adding $\epsilon x^2y^{d-2}$
strictly increases the squared norm and remains feasible for
$|\epsilon|\le2$, since on the unit circle
$$
              |x|^d+|y|^d+2|x|^2|y|^{d-2}\le
                     x^4+y^4+2x^2y^2=1 .
$$
In degree three the signs can be absorbed. An orthogonal change
takes $x^3+y^3$ to $(x^3+3xy^2)/\sqrt2$. The feasible family
$$
       -T_3(\sqrt s\, x)=-4s^{3/2}x^3+3\sqrt s\,x(x^2+y^2)
                 \quad\text{on the unit circle}
$$
passes through it at $s=1/2$. Its squared norm is
$s[(4s-3)^2+3]$ with derivative $12(2s-1)^2$. Increasing $s$
gives a cubic-order gain. A larger order of improvement in magnitude
is impossible by the upper bound for all tensor perturbations at
this diagonal tensor in [BINARY-MODE §5](BINARY-MODE.md). For symmetric
tensors the full and symmetric spectral norms agree by the real
Banach theorem, as recalled by [Agrachev et al., §2](https://arxiv.org/pdf/1904.00488).
Alternatively test the symmetric cubic at the normalized vectors
$e_i+v e_{3-i}$ with $v$ its corresponding one-index perturbation.
The identical three neighboring entries in the proof there give
the same bound using only symmetric tests.

For even $d$, a form constant on the circle is $\pm I$ after
normalization. For $I$ itself, the inner product with an increment
is a positive multiple of its circle average by averaging rotations.
A feasible increment is nonpositive everywhere on the circle.
Among such increments of unit Bombieri norm the negative average
is uniformly bounded away from zero by compactness. Thus the linear
loss dominates the quadratic gain in a whole punctured neighborhood.
The other sign follows by symmetry. In the unitary coordinates
$(x\pm iy)/\sqrt2$ the two squared norms of the radial and harmonic
forms are $2^d/\binom d{d/2}$ and $2^{d-1}$ respectively. In even
degree at least four the first is strictly smaller. Since a global
maximum exists by compactness, the list proves the harmonic is
globally maximizing, recovering the cited result. Its active lines
are at the angles $j\pi/d$ after rotation.

Every case outside the list gave a perturbation of size $O(\epsilon)$
with first- or second-order improvement, except the explicit cubic.
Rescaling the starting form does not affect the order. This establishes
the asserted rates.

## 6. Verification boundaries

[BINARY-BALANCE](BINARY-BALANCE.md) gives a second proof by classifying
all solutions of (1), even those which fail local optimality. It
uses the same cyclic sign rule and a comparison of two supports
instead of the Gaussian second-order test. The proof above is
independent of dimension cutoffs and numerical experiments. [BINARY-FORMS](BINARY-FORMS.md) records a second exclusion
of multiple critical roots. [BINARY-CODIM-ONE](BINARY-CODIM-ONE.md)
contains the separate one-inactive-direction analysis and the
finite arc tests. [BINARY-ASYMPTOTIC](BINARY-ASYMPTOTIC.md) and
[BINARY-EFFECTIVE](BINARY-EFFECTIVE.md) preserve the earlier
high-degree routes as independent checks of part of the conclusion.
None is a premise of the all-degree argument. The
[SymPy identities](check_binary_forms.py) and [their replay](check-binary-forms.txt)
verify selected algebraic steps. No numerical search, human referee
review or Lean verification is claimed.
