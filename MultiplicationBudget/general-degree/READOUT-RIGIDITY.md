# A single octic readout field determines its high parameters infinitesimally

Use the centered monic targets of degrees $n=32,44,56$ and the
[three ordered charts](POLAR-LIFT.md#1-ordered-charts) at 32 and
[the polar charts](CUBIC-LINE.md#1-the-real-programs) at 44 and 56.
The last one is **history 39**. The results at 56 concern that
history. See [the transfer theorem](READOUT-TRANSFER.md) for why
this calculation obstructs rational changes of target between budgets.

Suppress the four available readouts at $0,1,2,4$. Write the remaining
coefficients as
$$
   h=(Y_i)_{7\le i\le n-2,\ i\ne8},\qquad
   y=(Y_8,Y_6,Y_5,Y_3),\qquad r=\dim h=n-9 .
$$
Here $h$ is a list of $23,35,47$ entries, respectively. On any
regular local inverse branch the octic
$H=X^8+uX^6+vX^5+wX^3\bmod\langle 1,X,X^2,X^4\rangle$
gives the output direction
$$
                 d(h,y)=(1,u,v,w)^t,\qquad D_y d\cdot d=0.           \tag{1}
$$
Indeed one may add any multiple of the octic in the final linear
readout, keeping the same program through its last product.
This gives an entire affine line of actual outputs. Near a regular
point this motion stays on the same inverse branch by local uniqueness.

## 1. The deformation calculation

Fix a general regular point of **one** branch. Keep $h$ fixed when
testing the equation below for all nearby $y$. Take a constant
vector $\eta\in\mathbb R^r$ and a vector polynomial $V(y)$ of total
degree at most two with four components. Write $e^t=(1,0,0,0)$.

**Theorem.** On each of the five charts, the only solutions of
$$
       D_h d\,\eta+D_y d\,V=(I-de^t)\,D_yV\,d                       \tag{2}
$$
as a local identity in $y$ are scalar multiples of
$$
       \eta_i=(n-i)h_i,\qquad
       V(y)=\operatorname{diag}(n-8,n-6,n-5,n-3)y.                  \tag{3}
$$
The statement holds over both $\mathbb R$ and $\mathbb C$.
Generality excludes a proper algebraic set in the target,
simultaneously for all inverse branches. Neither a fixed choice
of branch across different targets nor a shared prefix across
budgets enters this assertion.

Equation (2) is the differential of transporting the direction by
a low coordinate change $y\mapsto y+\tau V(y)+O(\tau^2)$ while
moving the high parameters by $\tau\eta+O(\tau^2)$. The projection
on the right renormalizes the first entry to one. Dilation
$Y(X)\mapsto s^nY(X/s)$ preserves all five charts. It sends
$(u,v,w)$ to $(s^2 u,s^3 v,s^5 w)$ as well as acting on the
target. Differentiating at $s=1$ proves that (3) solves (2).

For the converse, the number of unknown coefficients in (2)
is $r+60$. The following **single curve** in each low slice
suffices to force all but the dilation. Use
$$
        y(t)=y+(t,t^3,t^7,t^{12}),\qquad h(t)=h .
$$
The input point specifies the branch of the formal inverse at
$t=0$. The coefficients of $d,D_y d,D_h d$ through order 35 along
this path are rational functions of the input point. Indeed the
constant chart differential is invertible there. Determine each
successive coefficient of the inverse by subtracting the output
with that coefficient zero and solving with the constant differential.
The inverse of the varying differential then follows by series
multiplication. These operations also work with all four suppressed
slots reinstated and held fixed. Their readouts make the extra
derivative block invertible independently.

Use the last three rows of (2), in increasing order of $t$,
then in the order $u,v,w$. Put the $V$ columns first, one
component at a time, with monomials $1$, the four coordinates,
and the ten pairs with repetition in lexicographic index order.
For each column take left side minus right side. Then put
the $\eta$ columns in increasing order of the output index.
Delete the final column, and use the first $r+59$ rows.
For each prime in the table start the full ordered chart with
the same input convention as [the prefix derivative test](CUBIC-INVARIANTS.md#3-full-ranks-and-the-nonintegrable-constraint).
Start $a_0=1$, use $a_{i+1}=48271 a_i\bmod 2147483647$, and
use $a_1,a_2,\ldots$ reduced modulo the indicated prime.

| Chart | $r$ | Minor size | Modulo 1009 | Modulo 65537 |
|---|---:|---:|---:|---:|
| Six A | 23 | 82 | 30 | 2815 |
| Six B | 23 | 82 | 232 | 61526 |
| Six C | 23 | 82 | 234 | 25846 |
| Seven | 35 | 94 | 649 | 41639 |
| Eight 39 | 47 | 106 | 821 | 25835 |

[Forward verification](readout_jets.py) uses polynomial multiplication
over the first prime. It packs $X$ in blocks of length 64, longer than
every degree. For a derivative column add the formal perturbation
$t^{72}$ to one input, subtract the entire nominal output, and read
blocks 72 to 107. Higher powers of this perturbation cannot enter.
It solves for three rows of the inverse differential.
[Independent verification](readout_reverse.py) uses both primes and
a second implementation of the charts. At each of $n-1$ distinct
scalar values of $X$ it differentiates backwards with truncated
series coefficients. It uses the full inverse of the evaluation
differential and the Vandermonde matrix. The moving coefficients
have degree at most $n-2$ in $X$, so these values suffice.
In particular the second check uses neither the packed derivative
columns nor the first code's circuit definition.

Either nonzero residue proves the indicated rational minor is nonzero
in characteristic zero. Dilation bounds the rank above by $r+59$
at a general point and therefore proves the theorem. Each chart
is generically finite with irreducible parameter space. The image of
the exceptional locus has smaller dimension, so the exclusion
may be made in target space. In particular the result at a general
target works when only a single local real inverse is retained.
The conclusion involves a local identity over low variations, not
merely the equation at a point.

## 2. The only common quadratic of the directions

At B, C, seven, and eight 39 put $k=(n+4)/12$ and set
$$
       a=Y_{n-2},\quad b=Y_{n-3},\quad c=Y_{n-5}-ab .
$$
Write $L=X^4+lX^2+jX$ for the quartic in $T=HL$.
The logarithmic drops at $2,3,5$ give
$$
      a=ku+(k-1)l,\quad b=kv+(k-1)j,\quad
      c=k(w-uv)-(k-1)lj .
$$
These are the [three head identities](CUBIC-INVARIANTS.md#2-the-three-heads-and-the-extra-linear-restriction).
Consequently
$$
  w=\alpha uv+\beta u+\gamma v+\delta,\qquad
  \alpha=\frac{2k-1}{k-1},\quad \beta=-\frac b{k-1},\quad
  \gamma=-\frac a{k-1},\quad \delta=\frac ck+\frac{ab}{k(k-1)}.       \tag{4}
$$
In particular $d$ is null for the nondegenerate split form
$$
  g_h(z)=z_0(z_3-\beta z_1-\gamma z_2-\delta z_0)-\alpha z_1z_2.   \tag{5}
$$
This extends the [rank-one readout matrix at six products](../degree32/function-field-abc/J44N/README.md).
For A the additional quartic in the fifth gate changes the head equations.

**Lemma.** At a general target of a given chart, its complex inverse
directions span four dimensions. A homogeneous quadratic that
vanishes on all its directions is proportional to (5) for
B, C, seven and eight 39. For A it is identically zero.

**Proof.** Consider a regular inverse at $X^n+X^j$ with $uvw\ne0$.
Every $(n-j)$-th root of unity $\zeta$ supplies another regular
inverse, with direction
$$
                     (1,\zeta^2u,\zeta^3v,\zeta^5w).
$$
Here the coordinates of the program are dilated over the complex
numbers. For $n-j>10$ the only repeated weight among the ten
quadratic monomials is 5. Equivalently a quadratic evaluated on
this list is a polynomial of degree at most ten in $\zeta$,
with just the two monomials $z_0z_3,z_1z_2$ of weight five.
It follows that their ratio gives the only relation. For A use
two inverses at the **same** axis with different $w/(uv)$,
which kills this relation as well. The linear span assertion
follows either directly or by squaring a linear relation.
Independence persists by continuing the regular inverses together
on an open set of nearby complex targets. On a finite unramified
open set the failure to span the indicated rank is algebraic,
as can also be seen by taking all the finitely many minors in
a splitting field. Thus the ranks hold generally. $\square$

Here are the inputs for the lemma. The regularity and nonzero tests
are repeated in [a separate exact and interval check](readout_axes.py).
It uses the first two positive [sixteen-axis seeds](../degree32/function-field-abc/J14/README.md)
for A and the [cubic seeds](../degree32/function-field-abc/J15/README.md)
for B and C, evaluating the actual product formulas with formal
derivatives packed at offset 64. For the 27 active coordinates it
checks a Newton map with a fixed real dyadic inverse approximation
on the box of radius $2^{-92}$ about the refined center.
The center displacement is less than a quarter-radius and the
derivative norm is less than $1/4$, both in maximum norm. It
also checks the nonzero reconstruction guards on the entire box.
The two A ratios lie in $(1.50,1.51)$ and $(1.28,1.29)$.
The ordered forms yield the same octic and regular charts by the
triangular changes of [J14 §2](../degree32/function-field-abc/J14/README.md)
and [POLAR-LIFT §1](POLAR-LIFT.md#1-ordered-charts).
In detail the fourth space determines $L$ from rows 10 and 9,
then the three low corrections to $H$ by the matrix in POLAR-LIFT.
For A use multiplication by the additional quartic to absorb
the other three corrections with the second guard in J14.
Remove constants from the half difference by the last readout.
For B and C the octic already agrees modulo the four readouts,
so its lower corrections are shifts of the monic octic operand.
In B, a constant shift in the inner twelve crosses with the octic
to give an old readout and the inner additive constant crosses
with the last twelve to give an old readout. In C remove constants
from the first two twelves in the same manner before taking the
mean and half difference. These changes are smooth at the checked
inputs, so the derivative factors through the chart derivative.
For seven and eight 39 the script rechecks [the dyadic boxes](CUBIC-LINE.md#4-integer-and-interval-certificates)
and the three octic entries are bounded away from zero.
The root-of-unity argument is solely an algebraic interpolation
step. It does not count the dilated complex inverses as real.

## 3. Affine planes tangent to a branch

Consider a general regular inverse at fixed high coordinates.
By a plane tangent to its readout field we mean an affine plane in
the four low coordinates, containing an open piece on which this
branch's direction is everywhere parallel to the plane.

**A.** No such plane of dimension two or three exists through
a general point. Write $z=(Y_6,Y_5,Y_3)$ and take derivatives at
fixed $Y_8$. If a plane with direction space $W$ exists, take
$U=W\cap\{dY_8=0\}$ in these three coordinates. It has dimension
one or two, since $d$ has first coordinate one. Differentiating
the tangent condition along this slice gives
$$
      B U\subset U,\qquad Q(U)\subset U,\qquad
      B=\partial_z(u,v,w),\quad
      Q(b)=\tfrac12\partial_z^2(u,v,w)[b,b].
$$
At a general point $B$ has simple spectrum, and for each of
its three complex eigenlines the vector $Q(b)$ for a nonzero
eigenvector $b$ is cyclic for $B$. In particular the three vectors
$Q(b),BQ(b),B^2Q(b)$ are independent. This contradicts the
conditions on the complexification of $U$, which contains some
eigenline.

For the check use the same initial point as in §1 modulo 1009.
The characteristic polynomial is
$$
         q(t)=t^3+509t^2+269t+957 .
$$
It is squarefree. With $\mathbf e=(1,0,0)^t$, take
$b=\operatorname{adj}(tI-B)\mathbf e$ and compute the cyclic
determinant modulo $q$. Its remainder
$884t^2+501t+148$ is coprime to $q$. This also proves $b$ is
nonzero at each eigenvalue. To evaluate $Q$ apply the full inverse
Jacobian to the indicated variation of the three output entries.
Apply the negative inverse Jacobian to the second coefficient of
the chart along the resulting straight input path, and extract
the three octic coordinates. The coprimality and discriminant
tests prove the claims generically in characteristic zero.

**B, C, seven and eight 39.** No affine two-plane totally null for
(5) can be tangent to the field through a general point.
Indeed identify a low displacement with the matrix
$$
 \begin{pmatrix}
 z_0&z_1\\z_2&(z_3-\beta z_1-\gamma z_2-\delta z_0)/\alpha
 \end{pmatrix}.
$$
The direction matrix is $(1,v)^t(1,u)$. A two-dimensional linear
space of singular matrices has either a common row direction or a
common column direction. Take two independent rank-one generators.
The sum would have rank two if both pairs of factors were independent.
Thus on such a plane either $u$ is constant or $v$ is constant.
The plane must then also contain the other elementary variation
of that factorization. Consequently at least one of
$$
   D_{(0,0,1,\gamma+\alpha u)}u,\qquad
   D_{(0,1,0,\beta+\alpha v)}v                                      \tag{6}
$$
must vanish. The respective residues at the sample from §1 are

| Chart | First derivative | Second derivative |
|---|---:|---:|
| B | 196 | 308 |
| C | 744 | 833 |
| Seven | 524 | 780 |
| Eight 39 | 122 | 729 |

The [plane check](readout_planes.py) verifies (6) and the cyclic
test. All these derivatives use complete outputs, with the other
coefficients fixed. In C there is also a second free readout on
this slice. Its plane with the octic need not be totally null.
Thus (6) does not forbid the actual two-dimensional C readout.

[Local replay of the four scripts](readout-replay.txt).
The rank and derivative tests here are classical proofs with
finite arithmetic certificates.
