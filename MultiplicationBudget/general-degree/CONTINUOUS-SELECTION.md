# When no continuous choice of programs improves on the constant monomial

We give a uniform obstruction for approximating an entire sphere by programs
whose **weights depend continuously on the target**. This is a stronger
requirement than the original [real MF-25 problem](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md).
The distinction allows two exact determinations even while the original
pointwise questions remain open.

Write $P_r=\mathbb R[X]_{\le r}$ with the Euclidean coefficient norm and
$P_r^*=\{p:p_r\ne0\}$. Let $B_R$ be the open ball of radius
$0<R<1$ about $p_*=X^r$ in $P_r$. Thus all targets in its closure
have degree r. A program is described by its two lists of weights on
$1,X$ and all preceding raw products at each of m gates, followed by a
free readout. Idle slots are allowed. The output is denoted by $\mathcal F$.
Only programs with outputs in $P_r^*$ are allowed below. There is no
constraint on intermediate degrees.

**Theorem.** For $(m,r)=(6,32)$ and $(7,44)$,
$$
 \inf_{\theta\in C(\partial B_R,\ \mathcal F^{-1}(P_r^*))}
       \ \max_{y\in\partial B_R}
         \|\mathcal F(\theta(y))-y\|_2=R.                              \tag{1}
$$
The same minimax value holds with the maximum over the whole closed
ball for choices defined there. It also holds if both targets and outputs
are required to be monic,
using the relative ball in that affine slice. The constant program for
$X^r$ attains the infimum.

Define $d_{\rm cont}(m)$ as the largest r admitting a continuous
selection of **exact** programs on some neighborhood of the monomial.
Then
$$
       d_{\rm cont}(6)=30,\qquad d_{\rm cont}(7)=42,
       \qquad d_{\rm alg}(6)=32,\qquad d_{\rm alg}(7)=44 .             \tag{2}
$$
The continuous maxima are unchanged if a continuous selection is only
required to give error strictly smaller than the radius on the boundary
of some such ball, with the selection required only on that sphere.
The results do **not** decide $d_{\mathbb R}(6)$ or $d_{\mathbb R}(7)$.
In particular discontinuous choices and target-by-target limiting sequences
are still allowed in those two questions.

## 1. General criteria

We use the elementary properties of [Brouwer degree](https://www.ljll.fr/~smets/ULM/Brouwer_Degree_and_applications.pdf).
If $h:\partial B_R\to P_r$ has error strictly less than R, the
straight-line homotopy to the inclusion misses $p_*$. Hence the
degree about $p_*$ is one. Here we may compute degree using any
continuous extension of h to the ball, without extending the programs.
It is locally constant as a function of the test point off the boundary
image and vanishes on the unbounded component. On the monic slice
the identical argument uses dimension r instead of $r+1$.

Here are two ways to rule out that homotopy.

* **Unbounded weights required.** If no single bounded box of raw
  parameters can cover a neighborhood of $p_*$, a continuous choice
  on the sphere is impossible with this error. This applies even
  to parameterizations with redundant coordinates and uses the free
  constant in the readout.
* **A square coefficient map.** Suppose the boundary outputs can be
  written $F\circ g$, with $g:\partial B_R\to\mathbb R^n$
  continuous and $F:\mathbb R^n\to\mathbb R^n$ polynomial, using
  coordinates on the target space of dimension n. If every connected
  component of $F^{-1}(p_*)$ is unbounded, the boundary map has degree
  zero about $p_*$, whenever it avoids that point.

For the first statement write $K=h(\partial B_R)$ and let M bound the
absolute values of all raw weights on the sphere. Choose
$T>1+\max_{z\in K}\|z-p_*\|$ and
$0<\delta<\min(1,\operatorname{dist}(p_*,K))$. For each y in the
$\delta$-ball about $p_*$ consider the segment from $p_*$ to y
followed by the ray $y+t\cdot1$, $t\ge0$. This path to infinity
must hit K since the degree about $p_*$ is one. The segment misses K
and so does the part of the ray with $t\ge T$. At a hit with
$0\le t<T$, subtract t from just the constant readout weight to
realize y with all weights bounded by $M+T$. The argument works
both on the monic slice and in the full space, with no degree changes.
In particular such a choice on just the sphere implies pointwise
**exact** evaluation of the whole degree by [dilation](WEIGHTED-LIFTS.md).

For the second statement extend g continuously to the closed ball by
radial interpolation to any one point. The function
$z\mapsto\deg(g,B_R,z)$ is locally constant off the compact image of
the boundary, and zero far away. Each component of $F^{-1}(p_*)$
avoids the boundary image and is unbounded. Thus this degree vanishes
on an open set containing the fiber. By compactness, for every y close
enough to $p_*$, every point of $F^{-1}(y)$ in
$g(\overline B_R)$ lies in that same open set. Take such a regular
value y of F. The preimages in this compact set are finite and
$$
 \deg(F\circ g,B_R,y)
   =\sum_{\substack{F(z)=y\\z\in g(\overline B_R)}}
       \operatorname{sgn}\det DF(z)\ \deg(g,B_R,z)=0 .
$$
For example, isolate these finitely many points by disjoint inverse
neighborhoods of F and apply additivity and the local change of
coordinates formula for degree. Regular values can be taken arbitrarily
close by Sard's theorem. The degree at $p_*$ is the same by local
constancy. This proof only needs g on the boundary.

A useful sufficient condition for the fiber hypothesis is that the
coefficient map at leading coefficient 1 be weighted homogeneous with
strictly positive input weights and a nonzero real point above the monomial.
Each point of that fiber contracts to the zero parameter, and the
nonzero point also has an unbounded orbit. The same fiber is used in
the full coefficient chart if its additional leading parameter must
equal 1 at $p_*$. With zero or negative weights one must check the
domain of the chart. For a globally defined continuous equivariant map
with positive target weights the entire subspace with positive-weight
input coordinates zero maps to zero, by scaling toward infinity.
Every other zero has an unbounded positive scaling orbit.

## 2. Six products

We use the [degree-32 classification](../degree32/classification.md).
We recall why it applies to the **actual ordered input degrees** and
why a continuous choice cannot jump among the three effective cases.

Call a raw program of type A, B or C when, up to the ordering of the two
factors at each gate, the input degrees are
$$
 \begin{array}{c|ccc|ccc}
 &1&2&3&4&5&6\\ \hline
 A&(1,1)&(2,2)&(4,4)&(8,4)&(12,4)&(16,16)\\
 B&(1,1)&(2,2)&(4,4)&(8,4)&(12,8)&(20,12)\\
 C&(1,1)&(2,2)&(4,4)&(8,4)&(12,12)&(24,8).
 \end{array}
$$
All other raw programs with output of degree 32 have their outputs
in a finite union of proper algebraic subsets. For six strictly increasing
maxima ending at 32 this is precisely the classification's increasing-path
calculation. A greater last maximum would leave the output computable
in five gates. With only five increases they must all be doublings.
Moving the remaining gate earlier, when its degree is new, does not
change the input degrees of the doubling gates. None of A, B, C contains
all five doubling pairs. Duplicate doublings and redundant gates are
covered by the lower-dimensional cases of the classification. Fewer
than five increases are impossible. For the monic claim, the ignored
sets of outputs are invariant under nonzero scaling and so are still
lower dimensional after normalization. Equivalently take a nonzero
homogeneous part of a polynomial relation.

**Each ordered type is open and closed** in the raw parameter locus of
outputs of exact degree 32. To see openness, at every step one of the
two inputs uses the immediately preceding highest register with nonzero
weight (start with $X$). The other input has a nonzero coefficient
at its listed degree, and the final readout uses the last register.
These finitely many nonvanishings persist locally. The chosen input
therefore has exactly the current top degree and the other has at least
its listed degree. Each new product remains strictly higher than the
previous maximum. Any increase beyond a listed degree persists as a
positive excess up to the final output, which must have degree 32.
Thus no increase is possible.

For closedness take a converging sequence of raw programs in the ordered
type and suppose the limit still has degree-32 output. Individual degrees
can only drop. The last product must retain degree 32 because every earlier
register has degree at most 24. Thus both its factors retain their listed
degrees. The factor at the fifth product's degree forces that product
to retain its degree, since every earlier register has a strictly smaller
degree. Continue backwards. This proves the assertion even when the
ordering of unequal factors is specified.

The boundary sphere is connected. A continuous choice there either
stays in one ordered type or has only exceptional outputs. In the latter
case a ray from $p_*$ to infinity avoids its entire image, apart from
possibly the endpoint $p_*$ which is already excluded by the strict
error assumption. Indeed choose a generic monic degree-32 polynomial
p outside the exceptional output set and different from the monomial.
The curve $s^{32}p(X/s),\ s>0$, stays outside it because input
dilation and output scaling preserve each raw history. Thus the degree
about $p_*$ is zero. For a choice defined on the ball, the
empty-interior argument in §1 suffices instead.

In an ordered type, express the span after three products using
$1,X,X^2$ and
$$
 Q=X^4+tX^3,\qquad H=X^8+2tX^7+aX^6+bX^5+cX^3.
$$
The monic reduced representatives are obtained by degree descent, as
in [SEVEN-FLAG §2](SEVEN-FLAG.md). Normalize each later factor by
its leading coefficient and remove its constant. Use the resulting
product as the next monic register. Each step is an invertible triangular
change of generators. The coordinates are continuous functions of the
raw weights on that ordered type because all leading pivots are nonzero.

The three later gates use respectively $5,6,10$ factor coordinates
in A, $5,7,9$ in B and $5,8,8$ in C. Together with $t,a,b,c$
and the eight readout weights the count is 33. In the monic case the
readout weight on the last product is fixed at 1, leaving 32.
In either case the coefficient map F from these coordinates is a
globally defined polynomial map **between equal dimensions**.
Throughout its fiber at $p_*$ the last weight equals 1.
The other coordinates have strictly positive weights: $1,2,3,5$
on the first four, input degree minus old degree on each later
input coordinate, and 32 minus old degree on each earlier readout.

There is a nonconstant real line of choices through the zero lower
parameters giving $p_*$. Take the early monomials and the fourth product
$$
                 (X^8+uX^4)X^4=X^{12}+uX^8 .
$$
Use this register minus $uX^8$ at every subsequent use of the
degree-twelve monomial. Take all other factors to be the indicated
pure powers and read out just the last product. This works in each
ordered type. The fiber is therefore connected and unbounded by §1.
The second obstruction gives degree zero, which is incompatible with
the strict boundary error. The constant program furnishes the upper
bound in (1).

## 3. Seven products

Take $r=44$ and use the first obstruction of §1. For any fixed
generic reachable monic target p, the [weight estimate](WEIGHTED-LIFTS.md#4-the-seven-product-test-at-44)
requires maximum absolute flattened weight at least $c_p s^{-4/95}$
for $s^{44}p(X/s)$ as $s\downarrow0$. Such a p exists by the
[nonempty open image](KHAN-BORDER.md), and the entire path eventually
belongs to every neighborhood of $X^{44}$. Thus no compact continuous
family covers such a neighborhood. The constant-shift argument already
rules out strict improvement on the sphere alone. The constant program
uses the chain
$1,2,4,8,12,24,20,44$.

## 4. Consequences and limits

The [degree-30 certificate](../README.md#why-the-certificate-covers-every-degree-30-polynomial)
and the [degree-42 certificate](SEVEN-42.md) both have a nonsingular
minor at the monomial, giving a real analytic local selection.
At six products 31 is excluded by the [six-product dichotomy](../README.md)
and every degree above 32 is excluded even for ordinary density.
[Replays of the degree-30 and degree-32 checks](continuous-baseline-replay.txt).
At seven products [SEVEN-FLAG](SEVEN-FLAG.md) excludes 43 and all
degrees above 44. Together with (1) and §1 this proves (2).
A continuous local exact selection extends to all targets of the same
degree: normalize the leading coefficient, choose a continuous positive
scale small enough as a function of the norm of the lower coefficients,
then undo both free scalings.

In these two budgets, the minimum number of products for a continuous
choice on a neighborhood is respectively **seven at degree 32** and
**eight at degree 44**. For the matching upper bounds divide by $X^2$,
apply the regular degree-30 or degree-42 family to the quotient, multiply
by the already available $X^2$ and add the affine remainder. In both
families $X^2$ is an initial product. This even gives a regular
monomial in each larger budget.

More generally, local continuous exact selection is squeezed between
the regular monomial construction in [GENERAL-FLAT](GENERAL-FLAT.md)
and algebraic dominance. It therefore shares both asymptotic terms of
[SECOND-TERM](SECOND-TERM.md). At the original budget (1) prohibits
a choice that is continuous **as a function of the target**. It gives
no open set of pointwise missing targets and does not require one. The [sharp sector result](SIX-HOLDER.md)
explains how continuous inverse branches can still exist over open
families of directions.
