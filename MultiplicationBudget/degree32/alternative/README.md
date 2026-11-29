# The monomial fibre and a five-variable real chart

November 29, 2026. This work concerns the degree-32 same-degree real
coverage problem with six nonscalar multiplications. It rules out a
regular monomial preimage in the four charts below and reduces a dense
open branch of the $20\times12$ chart to five equations in five unknowns.
Existence of a real solution to those equations for every generic target,
or of a real open exclusion, is unresolved.
[Precise MF-25 model and original references](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/3de4136c98c213ce2ee322256b305e85d37c1d92/matrix-functions-and-stability/MF-25/README.md).

## The effective degree-eight generator

Put $Z=x^4+g x^3$. The degree-eight operation is
$(Z+a x^2+b x)(Z+c x^2+d x)$. Subtracting $(ac+g(b+d))Z+bdx^2$ leaves

$$
Z^2+Ux^6+(V+gU)x^5+Kx^3,\quad U=a+c,\quad V=b+d,\quad K=ad+bc-g(ac+gV).
$$

This triangular change of basis preserves the span, and every later use
of the old degree-eight generator absorbs the subtracted multiples in its
lower coefficients. For an everywhere-defined real section set
$a=(U+1)/2$, $c=(U-1)/2$, $D=UV-2K-2g(ac+gV)$, $b=(V+D)/2$,
$d=(V-D)/2$. There are only three effective degree-eight shape parameters.

After leading normalization and the seven free lower output coefficients
are eliminated, all four charts have 25 effective shape parameters and
25 missing target coefficients. The weights of $g,U,V,K$ are $1,2,3,5$.
Each downstream factor headed by a monic basis element of degree $d$
assigns weight $d-e$ to the coefficient of the lower element of degree
$e$. A final output coefficient at degree $32-k$ has weight $k$.
Induction over addition, multiplication and monic triangular elimination
therefore gives $F(t^w z)=t^v F(z)$ for the residual map at the
monomial $x^{32}$.

For a nonzero monomial preimage $z$, the nonconstant radial path
$t\mapsto t^w z$ stays in the fibre. Its derivative at one is a nonzero
Jacobian-kernel vector. At $z=0$ the Jacobian intertwines the two diagonal
weight actions; target weight 13 has no source of weight 13, so this row
vanishes. Consequently **none of these charts has a full-rank preimage
of $x^{32}$**, even before compression since the original map factors
through the reduced one. Reintroducing the independent seven lower
coefficients and the monic scale does not remedy a deficient residual rank.
A singular or nonproper map can have dense real image.

For a finite **nonzero** effective monomial preimage, one can say more.
Take the affine slice $S$ fixing one nonzero source coordinate to its
value at this point. The 25 output polynomials restricted to this
24-dimensional affine space are algebraically dependent. Pick a nonzero
polynomial $Q$ vanishing on $F(S)$, and let $H$ be its lowest nonzero
ordinary homogeneous component. Choose $e$ with $H(e)\ne0$. If every
neighborhood of the point mapped onto a neighborhood of zero, we could
choose $y_j$ tending to it with $F(y_j)=\epsilon_j e$ for positive
$\epsilon_j\to0$. By fixing the chosen coordinate we write
$y_j=D_{\rho_j}s_j$ for $s_j\in S$ and positive $\rho_j\to1$.
Thus $Q(\epsilon_j D_{\rho_j}^{-1}e)=0$. Dividing by
$\epsilon_j^{\deg H}$ and taking the limit contradicts $H(e)\ne0$.
This rules out local surjectivity at each such point without assuming any
Jacobian rank. The origin and limits involving unbounded parameters
remain possible routes to real density. This last argument is a paper
proof; the Lean file checks the preceding differential obstructions.

The four schedules studied here have initial degrees $2,4,8,12$. The remaining products
have degrees $20,32$ (from $12\cdot8$, $20\cdot12$ in degree notation,
i.e. *polynomials* of these degrees are multiplied) or $16,32$ (from
$12$ plus $4$, or $8$ plus $8$, and then $16$ plus $16$), or $24,32$
from products with factor degrees $12,12$ and then $24,8$.
The corresponding products of output weights divided by products of input
weights are $27163424925/16384$, $162204451695/16384$,
$2973748281075/401408$ and $121172495535/180224$, respectively.
In particular none is an integer. A homogeneous
square map whose complex zero fibre is isolated at the origin would give
an integer here by the graded complete-intersection Hilbert series. The
naïve isolated-origin complex degree argument is unavailable.

## Five variables for a generic branch

In the $20\times12$ chart, translate the input to center a monic target
at zero $x^{31}$ coefficient. Translation preserves the arithmetic model.
The implementation uses reciprocal-polynomial coefficients in increasing
deficit $32-k$. For each target weight with a fresh parameter having
nonzero linear coefficient, solve for a fixed such parameter. This leaves
12 variables. In the exact zero-based coordinate order of normalize.py,
five of these are $x_1,x_2,x_5,x_6,x_{12}$.

* Leave $x_{11}$ temporarily free. Solve row 9 for $x_{15}$, then row 13
  for $x_4$. These are scalar linear equations. Rows 14, 15 and 17 are
  jointly affine in $x_9,x_{10},x_{20},x_{11}$. Solve the three rows for
  $x_9,x_{10},x_{20}$. Row 21 is affine in $x_{19}$; solve it last.
* The two scalar coefficients, the $3\times3$ determinant, and the final
  scalar coefficient are independent of $x_{11}$. On their nonzero set
  the reconstructed $x_9,x_{10},x_{20}$ are affine in $x_{11}$, and
  $x_{19}$ is at most quadratic. Exact expansion over $\mathbb Q$ with
  *all centered target coefficients left symbolic* proves each remaining
  row is at most cubic in $x_{11}$ after these substitutions.
* Interpolate those cubics at $0,1,2,3$. Rows 22, 23 and 26 give a
  linear system for $X=x_{11},Y=x_{11}^2,Z=x_{11}^3$. On its nonzero
  determinant locus compute $X,Y,Z$ rationally. The 5 remaining equations
  are $Y=X^2$, $Z=X^3$, and rows 25, 27 and 29. Given any real solution
  satisfying all five guards, all original program coefficients are recovered
  by the explicit rational reconstruction.

The scripts verify the four early guards equal $-58,-58,-22050,406$ and
the fifth is $2149857$ in one consistent rational example, which recovers
the original program exactly. Thus the open branch is nonempty. Conditions
on guard-zero strata, boundedness, and parity of the generic fibre remain
independent questions. Merely multiplying through the denominators can
introduce spurious solutions.

## Reproduction

Use Lean 4.24.0 with the MatrixFormal mathlib environment. From MatrixFormal
run:

~~~sh
lake env lean ../MultiplicationBudget/degree32/alternative/WeightedFiber.lean
lake env lean ../MultiplicationBudget/degree32/alternative/CubicLift.lean
~~~

Lean checks normalization, the everywhere-defined lift, the general
nonzero radial kernel theorem, the missing-weight Jacobian theorem, cubic
interpolation, and the invertible three-moment elimination equivalence.
The concrete chart schedules and their identification with the
straight-line operations are expressed in Python and in the induction above,
rather than by an end-to-end Lean verification of the complete chart.

From this directory run the following using Python and python-flint 0.9:

~~~sh
python normalize.py
python six_chart.py
python five_chart.py
python remaining_axis.py 12 5 6 2 1
~~~

The final script computes rational functions *exactly* under one
$\mathbb F_{1009}$ specialization, in each of the five coordinates in turn.
Their reduced numerator degrees range from 26 to 193. Each five-way gcd
in the consistent test is linear, recovering the planted value. These
specializations do not determine the generic complex degree or ensure
real roots for unrestricted inputs. The optional eliminate.py exports the
intermediate 12-equation finite-field system in msolve format.
