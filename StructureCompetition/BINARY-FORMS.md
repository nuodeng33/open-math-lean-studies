# At a nonconstant locally worst binary form all critical directions are real and simple

For the complete local classification see
[BINARY-CLASSIFICATION](BINARY-CLASSIFICATION.md). This note isolates
the real-root and multiplicity tests from the sign argument.

The full tensor result in [BINARY-MODE](BINARY-MODE.md) uses arbitrary
perturbations. Here we restrict the perturbations to real **symmetric**
tensors, equivalently homogeneous binary forms of degree $d\ge3$.
On $P(x,y)=\sum_j c_j x^{d-j}y^j$ put
$$
      \|P\|_B^2=\sum_j c_j^2/\binom dj,\qquad
      \|P\|_\infty=\max_{x^2+y^2=1}|P(x,y)|.
$$
These are the Frobenius and symmetric spectral norms. Normalize
$\|P\|_\infty=1$. A local minimum of the ratio
$\|P\|_\infty/\|P\|_B$ is the same as a local maximum of
$\|P\|_B$ on the spectral unit ball by radial normalization.
Write $P(\theta)=P(\cos\theta,\sin\theta)$ and
$G=P'=(x\partial_y-y\partial_x)P$. Call a projective direction
active if $|P|=1$ there.

**Theorem.** At every such local maximum with $P$ nonconstant on
the circle, the homogeneous form $G$ has exactly $d$ distinct real
projective roots. In particular **all** critical values, including
the inactive ones, are attained at nondegenerate critical directions.
If $k$ counts active projective directions then
$$
                    \lceil(d+1)/2\rceil\le k\le d .
$$
The complementary restrictions in [BINARY-CODIM-ONE](BINARY-CODIM-ONE.md)
exclude $k=d-1$ and give a growing excluded range as $d$ increases.

## 1. A second-order comparison using rotations

Rotation invariance of the Bombieri norm gives
$\langle P,P''\rangle_B=-\|G\|_B^2$ and
$\langle P',V\rangle_B=-\langle P,V'\rangle_B$ by differentiation.
One useful norm formula for complex forms of degree $d$ is
$$
       \langle U,V\rangle_B=\frac{1}{d!}\mathbb E\,
                U(Z)\overline{V(Z)} ,
$$
where $Z$ has independent standard complex normal coordinates
with $\mathbb E|Z_i|^2=1$. Circular symmetry kills unequal monomials
and the scalar $2j$-th radial moment is $j!$ by integration.

Suppose $Q,H$ are real forms of degree $d$ and near each active
direction $Q=\alpha G$ for a smooth real function $\alpha(\theta)$.
If the value of $H$ there is $\alpha^2 P''/2$, then
$$
            \|P+\epsilon Q+\epsilon^2 H\|_\infty
                        \le1+o(\epsilon^2).
$$
Indeed any limiting maximizing point as $\epsilon\to0$ is active.
There compare with $P(\theta+\epsilon\alpha(\theta))$. The difference
is $\epsilon^2(H-\alpha^2P''/2)+O(|\epsilon|^3)$ with the coefficient
of $\epsilon^2$ tending to zero. This argument is valid even if the
active point is degenerate. The conclusion for a one-sided change
also holds if at some contacts we directly bound the absolute value
by one for the chosen sign throughout a fixed neighborhood.

Consequently, for a two-sided comparison, the first variation
$\langle P,Q\rangle_B$ vanishes. If it vanishes for a one-sided
comparison as well, either kind gives the necessary inequality
$$
                 \|Q\|_B^2+2\langle P,H\rangle_B\le0.               \tag{1}
$$
Use the larger of the actual spectral norm and one to rescale into
the ball. More generally the first variation vanishes for any $Q$
vanishing on the active set. To see this, the directional derivative
of the supremum norm is zero in both signs by taking maximizing
points and using compactness, so division by $1+o(|\epsilon|)$
suffices at first order.

## 2. A pair of nonreal roots is impossible

A nonreal conjugate pair would give
$G=(A^2+B^2)D$ with $A,B$ independent real linear forms and $D$
a real degree-$(d-2)$ form. Set
$$
         Q_1=(A^2-B^2)D,\qquad Q_2=2ABD.
$$
On the real circle $Q_i=\alpha_i G$ with smooth $\alpha_i$ and
$\alpha_1^2+\alpha_2^2=1$. There are at most $d$ active projective
directions since $G\ne0$. Interpolate a degree-$d$ form $H_1$ with
values $\alpha_1^2P''/2$ at them, using one unit representative per
line. Such interpolation is possible by products of the linear forms
vanishing on the other lines and a power of a linear form nonzero
on the chosen line. Antipodal values agree with degree parity.
Take $H_2=P''/2-H_1$. Adding the two inequalities (1) gives
$$
                   \|Q_1\|_B^2+\|Q_2\|_B^2\le\|G\|_B^2 .
$$
This contradicts the complex normal formula, since at complex inputs
$$
 |A^2-B^2|^2+4|AB|^2-|A^2+B^2|^2
                        =8(\operatorname{Im}(A\overline B))^2 .
$$
After multiplication by $|D|^2$ the right side is positive on an
open set. This proves real-rootedness.

## 3. No multiple real root, even at a flat contact

Rotate a multiple root to $y=0$ and write $G=y^2D$. Define
$$
         Q=xyD,\qquad 2H=(x^2D)' .
$$
Away from $y=0$ use $\alpha=\cot\theta$. At every other active
point $2H=\alpha^2 P''$, because $x^2D=\alpha^2G$ and $G=0$
there. If the chosen root is inactive the two-sided argument applies.
If it is active use $\epsilon>0$. Locally at $\theta=0$ for some
odd $r\ge3$, $\sigma=\pm1$ and $b>0$ we have
$$
 \begin{aligned}
  G(\theta)&=-\sigma b\theta^r+O(\theta^{r+1}),\\
  Q(\theta)&=-\sigma b\theta^{r-1}+O(\theta^r),\\
  2H(\theta)&=-\sigma b(r-2)\theta^{r-3}+O(\theta^{r-2}).
 \end{aligned}
$$
Here $\sigma=P(0)$. Thus throughout a small fixed neighborhood
both corrections point weakly inward and the opposite bound stays
strict. At the antipode use parity. Since $Q$ vanishes at every
contact, its first variation vanishes. Inequality (1) would imply
$$
            \|xyD\|_B^2\le\langle y^2D,x^2D\rangle_B .
$$
The difference of the respective complex integrands, taking the
real part, is $2(\operatorname{Im}(x\overline y))^2 |D|^2$, with
strictly positive expectation. This is the required contradiction.

## 4. Contact count and scope

All active points are now nondegenerate. If $2k\le d$, take a
nonzero degree-$d$ form divisible by the squares of the $k$ active
linear factors. Perturb by either sign of a sufficiently small
multiple. The spectral bound persists because of quadratic loss
near the finitely many unit contacts and strict slack elsewhere.
At least one sign strictly increases the squared Bombieri norm.
This proves the stated count.

There is a genuine constant exception. For even $d$ the two forms
$\pm(x^2+y^2)^{d/2}$ are strict local maxima on the spectral ball.
For the positive one, its inner product with $Q$ is a positive
constant times the circle average of $Q$, by averaging over rotations.
A feasible increment is nonpositive on the circle, and on the
compact set of such increments of Bombieri norm one the average
is uniformly negative. Thus the linear loss dominates the quadratic
gain for sufficiently small increments. The opposite sign follows by
symmetry. For even $d\ge4$ these are nonglobal. The squared norm of
the positive constant is $2^d/\binom d{d/2}$, smaller than $2^{d-1}$
for the pure harmonic. Both formulas follow by using unitary linear
coordinates $(x\pm i y)/\sqrt2$.

The local statement therefore differs fundamentally from the one
for unrestricted real tensors in [BINARY-MODE](BINARY-MODE.md).
The [global binary Chebyshev theorem of Agrachev, Kozhasov and
Uschmajew, Theorem 1.1](https://arxiv.org/pdf/1904.00488) is
prior work. The count here concerns local extrema, and the
argument about the derivatives also treats inactive critical
directions.
