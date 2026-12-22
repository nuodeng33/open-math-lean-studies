# A real circle of winding one in the joint two-correction surface at degree 44

Work with the same-degree, centered monic problem of [CUBIC-LINE](CUBIC-LINE.md). All
calculations below are in one real variable. We use a relaxation adding
two multiples of $HX$ to the polar formulas. Vanishing of both multiples
is exactly the original polar evaluation condition. The degree of the
output remains 44 throughout.

**Theorem.** For every real monic centered target $Y$ of degree 44,
the relaxation has an annular end with $H_6\to+\infty$ on which the
two corrections have winding number of magnitude one. There is such
an end at each sign of the prefix residue $h$. On every sufficiently
large level of $H_6$ in this end the normalized parameters form a
smooth embedded circle, a whole connected component of the level.
Only real positive spacings are used.

For a general target with no genuine program these two ends belong to
different connected components of the relaxed surface. In **each**
component the circle represents a primitive nonzero integral homology
class. That component must have at least one additional end with
nonzero winding. Every sufficiently remote compact cross section of
such a compensating annular end must itself meet both signs of each
one-correction family and the two actual single-mark equations.
These conclusions allow escape to infinity and to the spacing boundary.

The result supplies a global obstruction to a gap. It does not rule
out the compensating ends. Existence of another end does not make the
certified circle contractible. No assertion of full real coverage at
degree 44 follows here.

## 1. The surface and its distinguished curves

Set
$$
\begin{gathered}
 Q=X^4,\quad S=X^2,\quad
 H=X^8+uX^6+vX^5+wX^3+h_4Q+h_2S+h_1X,\quad L=Q+dS+eX,\quad T=HL,\\
 V=(T,H,Q,S,X,1),\quad U=(H,Q,S,X),\quad
 h=\operatorname{res}(H/L)=w-ue-vd+2de.
\end{gathered}
$$
The first four products are those of [CUBIC-LINE](CUBIC-LINE.md). Take
$M\in T+\langle U\rangle$, $R\in H+\langle Q,S,X\rangle$,
$N,K\in\langle U\rangle$, $\kappa>0$ and three arbitrary independent
$f,g,W$ in the span of $V$. With real $\beta,a,b$ put
$$
 \begin{aligned}
 A&=M^2-N^2+\kappa(R^2-K^2)+aHX,\\
 B&=MR-NK+bHX,\\
 F&=A+\beta B+f,\qquad G=B+g,\qquad Y=FG+W .
 \end{aligned}
$$
For fixed $Y$ these are 43 equations in 45 real parameters. We call
their solution set with $\kappa>0$ the two-correction surface. At a
general $Y$ it is smooth wherever nonempty, by generic smoothness or
the critical-value theorem and semialgebraicity. We show below that
it always has the asserted ordinary ends.

The axes $b=0$ and $a=0$ are the [D and E models](SCALAR-67.md), respectively.
Writing $t=\sqrt\kappa$ gives the genuine product directions
$$
 P_\pm=(M+N\pm t(R+K))(M-N\pm t(R-K)).
$$
In particular, modulo $\langle V\rangle$ one has
$$
           F+(-\beta\pm2t)G=P_\pm+(a\pm2tb)HX .
$$
Thus $m_\pm=a\pm2tb=0$ gives one actual mark, and $a=b=0$ gives two
distinct actual marks and the required seven-product program. The
correction formula is an identity in $V^2$, the span of products of
pairs of elements in $\langle V\rangle$. Even when the corrections
are present all outputs are weak factorizations. The $h=0$ weak
locus has target dimension at most 42 by [MARKED-CURVE](MARKED-CURVE.md) §1. In
particular no path above a general target can change the sign of $h$.
A general target has finitely many true unlabelled inverses by
[SEVEN-FLAG](SEVEN-FLAG.md), and on that target this relaxation at the origin of
the correction plane covers the entire dominant program family.

The logarithmic drops $2,3,5$ of $Y$ are $4[H]+3[L]$ throughout this
surface. In the notation
$$
 \alpha=Y_{42},\qquad \gamma=Y_{41},\qquad
 \chi=Y_{39}-Y_{42}Y_{41}
$$
one has $4u+3d=\alpha,\ 4v+3e=\gamma,\ 4(w-uv)-3de=\chi$.
In particular at the monomial and $u=1$,
$$
             d=-4/3,\qquad e=-4v/3,\qquad h=77v/9 .
$$

## 2. A uniform certificate at $u=1$

At $u=1$ put $x=(z_1,\ldots,z_{44})$. The order in the certificate is
$$
 \begin{array}{c|l}
 1,\ldots,7&v,w,h_4,h_2,h_1,d,e\\
 8,\ldots,13&W\text{ in }V\\
 14&a\\
 15,\ldots,18&M-T\text{ in }U\\
 19,\ldots,21&R-H\text{ in }(Q,S,X)\\
 22,\ldots,25&N\text{ in }U\\
 26,\ldots,29&K\text{ in }U\\
 30,31&\kappa,\beta\\
 32,\ldots,37&f\text{ in }V\\
 38,\ldots,43&g\text{ in }V\\
 44&b .
 \end{array}
$$
Let $P(x)$ be rows 0 through 42 of the resulting output.
Rows 44 and 43 are identically one and zero. The loop is certified for
**all** $\|y\|_\infty\le 2^{-116}$ in $P(x)=y$, using the same real
coefficient arrays and the same closed intervals.

The file [seven-circle-seed.json](seven-circle-seed.json) specifies 142 pairs of real decimal vectors
$(c_i,n_i)$, indices read cyclically. Use the moving slice
$$
 H_s(x)=(1-s)n_i\cdot(x-c_i)+s n_{i+1}\cdot(x-c_{i+1}),
                       \qquad 0\le s\le1 .
$$
The letter $H_s$ in this section denotes a scalar slice, separate
from the octic $H$. The certificate bisects a closed interval until
all tests pass. On an accepted subinterval use $s=q+\eta t$ for
$-1\le t\le1$, and put
$$
      \Phi(t,x)=(P(x),H_{q+\eta t}(x)),\qquad J=\partial_x\Phi .
$$
All norms below are maximum norms and induced row sums.

At the thirty Chebyshev points $\cos(\pi(j+1/2)/30)$ the code proposes
an approximate root and an approximate inverse. The guesses may be
inaccurate. Their exact dyadic representatives specify polynomial
interpolants $p(t),B(t)$ of degree at most 29. The use of ordinary
floating-point arithmetic to propose matrices makes no assumption
about the floating-point inverse error.

For a vector or matrix polynomial of degree less than $m$, the
supremum norm on $[-1,1]$ is at most $2m$ times the largest norm at
the $m$ Chebyshev points of the same kind. Indeed the constant
coefficient in the Chebyshev expansion is the sample mean. All other
coefficients are sums with absolute weights totaling at most two.
Each Chebyshev polynomial has absolute value at most one on this
interval. The same bound is valid in any vector norm.

Every coordinate of $P$ has total degree at most nine. Namely $M,N,K$
have degree at most two in the parameters, $R$ at most one,
$A$ at most five, $B$ in §1 at most four, $F$ at most five and
$G$ at most four. Thus $\Phi(t,p(t))$ and $I-B(t)J(t,p(t))$ have
degree at most $9\cdot29=261$, including the affine slice.
The script checks the following bounds using real balls at 210 bits
on all 271 Chebyshev points, and checks the preconditioner bound
on its defining 30 points
$$
 \|\Phi(t,p(t))\|<2^{-127},\qquad
 \|I-B(t)J(t,p(t))\|<2^{-14},\qquad
 \|B\|_{\text{30 samples}}<2^{16}.
$$
Consequently on the entire interval the first two bounds become
$2^{-117}$ and $542/2^{14}$ and the last becomes $2^{22}$.

Here are details of the uniform nonlinear remainder test.
Let $c_j$ be the vector Chebyshev coefficients of $p$ and put
$D_i=|(c_0)_i|+\sum_{j>0}|(c_j)_i|$. Evaluate the expression of §1
with all minus signs replaced by plus, $X=1$, $u=1$ and every input
$x_i$ replaced by $D_i+2$. The verified positive bound is less than
$2^{32}$. This bounds the sum of the absolute coefficients in the
expansion about any $x$ with $\|x-p(t)\|\le 2^{-87}$, on a further
unit polydisc. In particular the bilinear second derivative has
norm at most $2^{33}$ by the degree-two terms. The slice has no
second derivative in $x$.

Use the closed ball of radius $\rho=2^{-87}$ about $p(t)$. For the
fixed point map $x\mapsto x-B(t)(\Phi(t,x)-(y,0))$, the derivative
there has norm at most
$$
                542/2^{14}+2^{22+33}\rho <1/16 .
$$
Its displacement at the midpoint is less than
$2^{22}(2^{-117}+2^{-116})<2^{-93}$. This proves contraction into
the ball including both endpoints, with a unique root in the ball
and displacement less than $\rho/32$. The preconditioner and $J$
are invertible, and $\|J^{-1}\|\le 2^{23}$. The roots vary
analytically locally in the parameter and in the output data.

## 3. Joins and winding

All adjacent intervals use the identical affine constraint at their
common endpoint. This also holds at the junction of successive
seed edges and at the final join to the first edge. Each of the 44
endpoint entries of $p$ is enclosed within $2^{-99}$ of a stored
multiple of $2^{-100}$. The check allows the adjacent integers to
differ by at most 256. Thus the two centers are closer than
$\rho/16$. The root at one end is in the ball of the other, and
uniqueness identifies them for every allowed $y$. The dyadic
subinterval test checks the full closed cover of each edge as well.

The slice derivative $\partial_t H_{q+\eta t}(p(t))$ is checked
strictly below $-2^{-42}$ by the Chebyshev coefficient bound.
Its gradient in $x$ has norm below 20. Thus it is negative at the
actual solution. This implies that the roots trace a regular curve
segment. At a shared endpoint the tangent directions agree up to
positive rescaling since the common augmented derivative is
invertible and the two right sides for the velocity are positive
multiples of the last standard basis vector. Hence the cyclic path
is a local homeomorphism onto the smooth one-dimensional level set.
It is compact and connected, open in that level and closed there,
so it covers a connected component. The same coefficient checks
give $v>0.44$, $\kappa>0.27$, hence $h>0$ by the three head
identities throughout the stated target box.

On every accepted interval the certificate proves that one of the
coordinates $a,b$ of the interpolant has constant sign and magnitude
greater than $10^{-7}$. The actual path and the polygon joining the
stored initial endpoints lie in the same open half-plane on this
interval. The actual path is therefore homotopic to the polygon in
the punctured plane by straight segments, consistently at all joins.
The winding of the polygon is checked by signed crossings of the
positive ray $(1,1)$ using only integers. For consecutive vertices
$(a,b),(c,d)$ in the common integer units, set $x=b-a,\ y=d-c$.
All $x,y$ are nonzero. Count a crossing if $xy<0$ and
$(ad-bc)(y-x)>0$, with sign positive when $x<0$. The sum is $-1$.
Thus the covering in the preceding paragraph has degree one in
absolute value, and the component is an embedded circle. The augmented determinant at the first
join is negative, verified on the radius $2^{-82}$ box around the
rounded first vertex. With outputs in ascending order and ambient
coordinates $(u,x)$, appending $du$ after the 43 outputs contributes
another minus sign. Thus the visit order agrees with the positive
boundary orientation on the positive $u$ end. Reflection preserves
this sign, since 13 input and 21 output weights are odd.

## 4. Certified crossings of four real conditions

In addition to the two axes the certificate inspects $m_+$ and $m_-$.
For details of the derivative enclosure write $x(t)$ for the true root.
The script checks $\|p'\|<16$ using $|T_j'|\le j^2$ on $[-1,1]$
for the Chebyshev polynomials $T_j$. The residual of §2 at $p$ has
derivative bounded by $261^2\,2^{-117}<2^{-100}$ by the polynomial
derivative inequality, applied to each component. From the two
differentiated identities and the slice bound of §3, using the
**inner** root estimate $\|x-p\|<\rho/32$ from §2, we obtain
$$
 \|x'-p'\|\le 2^{23}
       (2^{-100}+(16\cdot2^{33}+20)\rho/32)<2^{-31}.
$$
For the individual tests the code uses the looser position and
derivative radii $\rho,2^{-25}$ and elementary interval operations.
For each axis quantity on every accepted closed interval either zero
is absent or the derivative has a strict sign. The endpoints are
tested separately, and no endpoint is a zero.

For the two marking quantities there is also a cancellation-preserving
test. If the individual checks do not decide both, form
$$
          D=m_+m_-=a^2-4\kappa b^2
$$
on the interpolating polynomial. Its Chebyshev coefficients are
enclosed by multiplication using
$2T_iT_j=T_{i+j}+T_{|i-j|}$. On the box $\|x\|\le12$ its gradient
has norm below $2^{11}$ and its Hessian has norm below $2^9$.
Here the product_ok test uses both sharper estimates
$\|x-p\|<\rho/32$ and $\|x'-p'\|<2^{-31}$.
The true value differs by less than $2^{11}\rho/32<2^{-75}$ and
the true derivative by less than
$2^{11}2^{-31}+2^9\cdot16\rho/32<2^{-19}$.
For the coefficients $(d_j)$ the test requires either
$$
      |d_0|-\sum_{j>0}|d_j|>2^{-75}
       \quad\text{or}\quad
      |d_1|-\sum_{j>1}j^2|d_j|>2^{-19}.
$$
The product therefore has no zero, or at most one zero with nonzero
derivative. The two quantities cannot vanish simultaneously on
the circle. An endpoint sign change of either identifies the
crossing. This proves the exact crossing counts including
transversality, beyond what follows from the winding alone.

The full check accepts 179 closed intervals on the 142 edges. The
largest number of pieces on one edge is nine. The largest discrepancy
between the adjacent endpoint integers is zero. In the traversal order
the crossings are as follows. The signs record the direction through
zero, and the edge numbers start at zero.

| Edge | Quantity | Direction |
| --- | --- | --- |
| 0 | $b$ | positive to negative |
| 5 | $m_+$ | positive to negative |
| 11 | $a$ | positive to negative |
| 15 | $m_-$ | positive to negative |
| 20 | $b$ | negative to positive |
| 100 | $m_+$ | negative to positive |
| 141 | $a$ | negative to positive |
| 141 | $m_-$ | negative to positive |

The two events on edge 141 occur in separate subintervals.
There are no other zeros. In the coordinates $(a,2\sqrt\kappa b)$,
each of the eight rays of the two axes and two diagonals is met
exactly once. The transverse crossings and their order persist for
the whole target box. The four marked events are events **in the
relaxed coordinates**. Their projections to unlabelled singly
marked data need not be distinct.

## 5. An end for every target, and a necessary compensation

For arbitrary centered monic $Y$ take $r>0$ large enough that
$r^{-44}Y(rX)$ is in the certified box. Undo the dilation throughout
the formulas. Each coefficient is multiplied by $r$ to its degree
deficit. In particular $u=r^2$, $h$ is multiplied by $r^5$,
$\kappa$ by $r^8$, $(a,b)$ by $(r^{15},r^{11})$ and $m_\pm$ by
$r^{15}$. This positive diagonal action preserves the winding.
The analytic solutions on the normalized box give a cylinder for all
sufficiently large $r$, with each circle an entire connected component
of its level. The cylinder is relatively open by regularity and the
moving slices, and relatively closed above its initial level by
compactness on every bounded closed range of $r$. It is therefore
a whole component above that level. Its frontier in the full surface
is the initial circle. The cylinder defines an annular end. Treat
$Y(-X)$ by the same construction and reflect back to $Y$. This keeps
$u$ and $\kappa$, reverses $h$ and both correction signs, and gives
the other end.

If there is no genuine program, the map
$$
          \Theta=(a,b)/\sqrt{a^2+b^2}
$$
is defined everywhere on the two-correction surface. Its induced
homomorphism on the first integral homology of the relevant component
sends the circle to a generator of $\mathbb Z$. The class of the
circle must be primitive and nonzero. This conclusion uses no claim
that every essential loop is a boundary.

For general $Y$ each connected component is a smooth orientable
semialgebraic surface, oriented by the regular-value convention.
Take a compact core cutting off all ends by disjoint circles. Such
a core exists by finite semialgebraic triangulation or by taking a
large regular sublevel of the proper function given by the squared
norm of all coordinates plus $\kappa^{-2}+h^{-2}$. Above a sufficiently
large level there are no critical points, by semialgebraicity and
the critical-value theorem. On compact slabs the normalized gradient
flow gives cylinders. One may use a constant $r$ section on the
certified cylinder. The sum of the winding degrees on the oriented
boundary of the core is zero if $\Theta$ is defined everywhere.
Therefore on each residue sign the other ends of the same component
have total degree opposite to that of its certified end. In particular
at least one of them has nonzero degree.

A nonzero-degree cross section meets every ray of the correction
plane. The same is true after replacing $b$ along the section by
$2\sqrt\kappa\,b$, since positive multiplication gives a homotopy
avoiding zero. Thus each such cross section meets both signs of both
axes and both signs of each diagonal in the rescaled coordinates,
the latter giving true single markings. This conclusion does not
specify which unbounded coefficients or lost guards occur at that
additional end.

Conversely, finding a component for which the certified circle is
null-homologous, or for which all other ends have zero total degree
with well-defined angles, forces an actual program. The uniform
circle is only one piece of this global alternative.

The same conclusion on the certified cylinder gives eight disjoint
continued curves, one for each of the oriented rays just listed.
Here is the additional statement for a general target with no
genuine program. Work with the correction vector $(a,2\sqrt\kappa b)$.
For each of the four lines a single extra scalar equation eliminates
one of $a,b$ smoothly on $\kappa>0$. By the regular-value theorem
away from a proper semialgebraic exception of targets, each ray
preimage is a smooth one-dimensional manifold. It is closed in the
surface under the no-program hypothesis because its only additional
finite boundary in that surface could be the correction origin.
A connected component meeting the certified cylinder in the single
unbounded branch is a properly embedded line. Its opposite end cannot
return to the same cylinder. A second returning branch would give a
second point over every sufficiently large $u$ on the same ray. The
eight lines are disjoint because their rays are disjoint. Their other
ends need not all belong to the same annular end of the surface.

## 6. Reproduction

Run the two scripts in this directory with Python 3.10 or later,
NumPy and python-flint, with assertions enabled.

~~~sh
python -B check_seven_circle.py
python -B seven_circle.py 3
~~~

The argument of [the second command](seven_circle.py) is the number of local processes
for independent edge tests. Omitting it uses one process.
The only data needed by the latter script are [seven-circle-seed.json](seven-circle-seed.json).
The [replay](seven-circle-replay.txt) records the crossing order and
winding. Processing the final join uses the same check
as all internal joins. The floating-point proposals can vary with
the machine. No proof depends on their unverified residuals.

As an independent check of the augmented derivative's nonlinear
block, [check_seven_circle.py](check_seven_circle.py) forms the two genuine products at signed
spacings $t$ and $-t$ by integer multiplication, forms their mean
and normalized difference, then adds the two corrections. It checks
all 44 derivative columns in all polynomial coefficients at two
integer points using exact degree-nine differentiation weights.
For the spacing coordinate the variation is in $t$ with $\kappa=t^2$,
so the derivative column is multiplied by $2t$. The degree in $t$
is at most four. See the same [replay](seven-circle-replay.txt).
