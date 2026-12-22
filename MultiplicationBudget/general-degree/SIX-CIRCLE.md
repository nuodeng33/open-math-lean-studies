# Four annular ends of a real surface at degree 32

Here we work only on the B ending of [the six-product problem](WEAK-SIX.md).
For every real centered monic degree-32 polynomial there are four
certified annular ends after allowing two specified extra product
directions. They realize every pair of signs of $u$ and $h$ at
infinity. On each level circle the vector of the two corrections has
winding number of absolute value one.

The two directions of large $u$ have **opposite** oriented boundary
degrees. Both reflections at the same end of the $u$-axis have the
same oriented boundary degree. This calculation identifies a possible
cancellation which a proof by winding must address. It is independent
of the seven-product question.

## 1. What the two extra coefficients do

Use $H,L,T,E,V_8,V,u,v,h$ from [WEAK-SIX](WEAK-SIX.md). Write
$J\in T+V_8^+$, $D\in H+E^+$, $M_0\in V^+$,
$N_0\in V_8$, $W\in V$. The map with two free scalars $a,b$ is
$$
       F=JD+M_0+aHX,\quad G=T+N_0+bLX,\qquad Y=FG+W .              \tag{1}
$$
Setting both to zero gives an actual six-product circuit.
The line $b=0$ is the corrected B chart of [SCALAR-67](SCALAR-67.md).
The second extra term is in the final operand of degree twelve.
It can change the prefix constraint on that operand, so (1) does
not require a weak B decomposition with the original prefix.
On the full surface here allow $h=0$. Formula (1) makes sense and
its zero-correction points remain genuine even then.

At fixed $Y$ there are 31 equations in 33 real parameters. Over general
targets this is a smooth orientable surface by the regular-value
theorem and semialgebraicity. The top logarithmic drops are
$$
 \alpha=Y_{30}=3u+2d,\quad \gamma=Y_{29}=3v+2e,\quad
 \chi=Y_{27}-\alpha\gamma=3(z-uv)-2de.
$$
Indeed $H^3L^2$ gives these three drops. The corrections at drop four
are centered, and the two new directions start at drops eleven and
seven. Substitution yields
$$
 h=\frac58(4u-\alpha)(4v-\gamma)+\frac{\alpha\gamma+8\chi}{24}.      \tag{2}
$$

In particular $h=10uv$ over the monomial. It is important that
$h=0$ cannot simply be discarded on a generic two-correction surface.
The derivative to $(Y,h)$ at a point of $h=0$ has rank 32 modulo
65537 in [the independent check](check_six_circle.py). To reproduce
the point use the recurrence of [WEAK-SIX](WEAK-SIX.md) with seed
198 on all 33 inputs, then set $z=ue+vd-2de$ over the integers.
The rank proves submersion at a real point after lifting the
other integers. Thus a real open set of targets has arcs crossing
$h=0$ on the enlarged surface. This observation gives no such
crossing in the genuine square chart over general targets.

## 2. Certificate, with an arbitrary small target perturbation

For each $U=\pm1$ fix $u=U$. Use entries 1 through 31 of
the B chart in [scalar_67.py](scalar_67.py), renaming the correction
at index 14 to $a$, then add $b$ at index 32. Write $x$ for this
32-vector and $P(x)$ for the 31 output coefficients in increasing order.
The two sets of nodes at [positive](six-circle-+1.json) and
[negative](six-circle--1.json) $U$ are lists of pairs. Divide the first
vector by $10^{14}$ and the second by $10^7$ to obtain $c_i,n_i$.
Use the indices cyclically.

[The proof script](six_circle.py) continues actual roots of
$$
 \Phi(t,x)=(P(x),H_s(x))=(y,0),\qquad
 H_s(x)=(1-s)n_i\cdot(x-c_i)+s n_{i+1}\cdot(x-c_{i+1})
$$
for every $\|y\|_\infty\le2^{-119}$. Here $s=q+\eta t$, $|t|\le1$,
on each verified subinterval of an edge $0\le s\le1$.
All vector norms are maximum norms and matrix norms are row sums.
The variable $H_s$ in this paragraph is a slice equation.

The following details give the interval argument independently
of any other budget. On the 30 nodes $\cos(\pi(j+1/2)/30)$,
$0\le j<30$, the code proposes parameter points and square
preconditioners. These dyadic numbers specify interpolants
$p,B$ of degree at most 29. All subsequent tests use real balls
at 220 bits. A vector or matrix polynomial of degree below $m$
has uniform norm at most $2m$ times the maximum norm on the
$m$ corresponding Chebyshev nodes. Indeed the constant coefficient
in the Chebyshev expansion is the mean of the values and each other
coefficient has absolute weights summing to at most two. The basis
polynomials have absolute value at most one.

In (1) the two factors have total degrees at most three and two in
the parameters, so $\Phi(t,p)$ and $I-B\partial_x\Phi(t,p)$ have
degree at most $5\cdot29=145$. On the 151 verification nodes the
respective bounds are $2^{-134}$ and $2^{-14}$. On the original
30 nodes $\|B\|<2^{22}$. Thus on the full interval
$$
 \|\Phi(t,p)\|<2^{-125},\qquad
 \|I-B\partial_x\Phi(t,p)\|<302/2^{14},\qquad \|B\|<2^{28}.
$$

The sum of the absolute coefficients of the full circuit is below
$2^{15}$. To see this set every scalar and $X$ to one and replace
the sign of $U$ by plus. The octic, quartic and twelve have sums
at most 7, 3 and 21. Hence $J,D$ have sums at most 31, 10,
$F,G$ at most 348, 35 and $W$ at most 32.
The script bounds $\|p\|<11$ by its Chebyshev coefficients.
Throughout $\|x\|\le12$ the bilinear norm of the second differential
in $x$ is bounded by $2^{15}\cdot5\cdot4\cdot12^3<2^{31}$,
by differentiating each monomial twice.

Take $\rho=2^{-84}$. The derivative of
$x\mapsto x-B(t)(\Phi(t,x)-(y,0))$ on the closed ball about $p(t)$
of radius $\rho$ has norm at most
$$
                  302/2^{14}+2^{28+31}\rho<1/16 .
$$
The displacement of $p$ is below
$2^{28}(2^{-125}+2^{-119})<\rho/64$. Thus a unique solution exists
in the box, with distance below $\rho/32$ from $p$. The augmented
derivative is nonsingular. This gives local analytic dependence
on $t,y$ even at the ends of a verified interval.

## 3. Closing the curve and fixing the orientation

The dyadic intervals cover each closed edge without gaps. At every
join, including the last, the two slice equations coincide exactly.
At the ends of an interval each coordinate of the predictor is within
$2^{-99}$ of an integer times $2^{-100}$, and the integers on the two
sides differ by at most 256. The centers thus differ by less than
$\rho/16$, so the root on either side lies in both uniqueness boxes.

The Chebyshev bounds give $v<-10^{-4}$ on the predictors, hence
$v<-9\cdot10^{-5}$ on the roots. Formula (2) fixes
$\operatorname{sgn}h=-U$ in the certified box. The partial derivative
$\partial_t H_s(p)$ is below $-2^{-42}$, and its gradient in $x$ has
one-norm below 20. Hence $\partial_t H_s(x(t))<0$ with $x$ held fixed
in this partial derivative. The resulting tangent to the curve maps
by the augmented derivative to a positive multiple of the last
coordinate vector. At the joins the two velocities therefore agree
up to positive scaling. The loop covers an entire connected component
of the regular level at fixed $U$, since it is locally open in the
level and compact.

On each interval either $a$ or $b$ of the predictor stays strictly
on one side of zero with magnitude greater than $10^{-7}$.
The exact arc and the straight segment joining the rounded endpoints
used by the script lie in this same open half-plane. The correction
loop is homotopic in the punctured plane to this polygon. Count
crossings of the positive diagonal with integer arithmetic. For
vertices $(A,B),(C,D)$ use $p=B-A,q=D-C$. Neither vanishes.
A crossing requires $pq<0$ and $(AD-BC)(q-p)>0$ and has sign positive
when $p<0$. This gives the following [verified counts](six-circle-replay.txt).

| $U$ | Original edges | Accepted intervals | Largest join discrepancy in integer units | Winding in visit order |
| ---: | ---: | ---: | ---: | ---: |
| $+1$ | 188 | 243 | 1 | $+1$ |
| $-1$ | 70 | 176 | 1 | $+1$ |

The script also checks how often the axes are crossed. Let
$x(t)$ be the true root on an accepted interval. The coefficient
bound $|T'_j|\le j^2$ on each Chebyshev polynomial gives the
verified $\|p'\|<16$. The derivative of the residual polynomial
has norm at most $145^2\,2^{-125}<2^{-110}$ by Markov's
inequality. The augmented derivative at the root has inverse norm
below $2^{29}$ by the preconditioner and contraction bounds.
Subtracting the differentiated equations at $x(t)$ and $p(t)$
and using the slice norm bound gives
$$
 \|x'-p'\|<
  2^{29}\big(2^{-110}+(16\cdot2^{31}+20)\rho/32\big)<2^{-22}.
$$
For each coordinate $a,b$ on each interval, either the absolute
constant coefficient exceeds the sum of the other absolute
coefficients by more than $\rho$, or the absolute first coefficient
exceeds the sum of $j^2$ times the higher absolute coefficients
by more than $2^{-22}$. Thus either the coordinate is nonzero or
its derivative has strict sign throughout. Endpoint signs survive
the full box perturbation. The crossing order, starting at the
recorded node zero and before orienting the boundaries, is as follows.

| $U$ | $a$ decreasing | $b$ decreasing | $a$ increasing | $b$ increasing |
| ---: | ---: | ---: | ---: | ---: |
| $+1$ | edge 29 | edge 129 | edge 133 | edge 187 |
| $-1$ | edge 13 | edge 30 | edge 41 | edge 69 |

Each of the four open axis rays meets each recorded circle exactly once.

The absolute winding one proves the covering is single. Reverse traversal
would change both signs. The last check in each run encloses the
augmented determinant at the first join in the ball of radius $2^{-82}$
about the rounded vertex. It is **negative** for both $U$. Its sign
is constant by continuation.

## 4. Dilation, reflection and boundary degree

For any centered monic real $Y$ take $s>0$ large enough that
$s^{-32}Y(sX)$ has all 31 coefficients below the leading two bounded
by $2^{-119}$. Undo the dilation by multiplying every coordinate by
$s$ to the power of its degree deficit. Then $u=Us^2$,
$h$ rescales by $s^5$, and the two corrections by $s^{11},s^7$.
Both positive scalings preserve winding. Each circle varies regularly
on this entire tail, parametrizing an open cylinder. On any compact
range of $s$ it is closed by compactness of the continued circles.
It is thus a whole component beyond the initial $u$ level and has
only the initial circle as frontier in the surface. The cylinder
gives a single annular end. Apply the construction to $Y(-X)$
and reflect back to $Y$ to get the opposite sign of $h$ at each
sign of $u$. All four ends are distinct.

Orient the surface by the 31 ordered outputs followed by an ordered
tangent basis, using the input order $(u,x)$. At either initial join
the determinant with rows $(dY,du,n)$ has sign
$(-1)^{31}$ times the sign of the augmented determinant, hence
positive. Since the chosen tangent has positive pairing with $n$,
the induced boundary orientation of a compact core agrees with
the visit order at $U=1$ and disagrees at $U=-1$. Positive dilation
preserves the sign. Reflection has 11 odd input weights and 15 odd
output weights, and negates both corrections. Thus each reflected
end has the same boundary degree as its partner for the original
target. The four oriented contributions are $+1,+1,-1,-1$.

In particular on a general target admitting no B program, any connected
component containing an unbalanced subset of these ends must have
another end of nonzero winding. Indeed normalize $(a,b)$ to the unit
circle and apply the boundary relation to a compact core. Formula (1)
continues over $h=0$, so signs of $h$ alone cannot be used to rule out
connections between these ends. Even a complete obstruction for B
would still require checking A and C to exclude six products.

## 5. Reproduction

Use Python, NumPy and python-flint with assertions enabled.
The argument of the second command is a local process count.

~~~sh
python -B check_six_circle.py
python -B six_circle.py 4
~~~

[The integer cross-check](check_six_circle.py) uses a different
grouping of the factors in (1) and verifies the full derivative in
all 32 columns for both signs by degree-five finite differences.
See its [short replay](six-circle-check.txt).
