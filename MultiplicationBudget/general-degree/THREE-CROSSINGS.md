# A scalar crossing comparison in each of the three directions

This appendix uses only the full real errors of [WORST-ERROR](WORST-ERROR.md).
Write $E_m=E(m,12m-40)$ at $m=6,7,8$. For each of
$$
                          6\to7,\quad 7\to6,\quad 7\to8
$$
we give an independent sufficient geometric condition for
$$
                  E_{\rm recv}\le C E_{\rm send}^{\,\theta},
                                 \qquad C,\theta>0 .               \tag{1}
$$
All algebraic tests may be made without assuming a true sending
program on the tested paths. The estimate **uses** the sending
error to obtain a real lift. The hypotheses are not proved
on a dense set of general targets. We give in §5 a proof of
a genuine crossing involving different real inverse branches
on a smaller open set, with the scope of that example specified.

## 1. Actual charts and a concrete choice of operations

Let $r,n$ be the sending and receiving degrees. Retain the
active centered monic entries $3,5,6,\ldots,r-2$ and respectively
$3,5,6,\ldots,n-2$. The active dimensions are $p=r-5$ and
$q=n-5$. Use
$$
 E=\langle1,X,X^2,X^4\rangle,\quad
 H=X^8+h_6X^6+h_5X^5+h_4X^4+h_3X^3+h_2X^2+h_1X,
 \quad T=H(X^4+dX^2+eX).
$$
The prefix $V=E+\langle H,T\rangle$ in the charts takes
four true products, with eight free coordinates. The four
omitted entries in $E$ are freely available. Take the sending
charts of [POLAR-LIFT](POLAR-LIFT.md) §1, with ordered factors. Write
$V_8=E+\mathbb RH$ and use a superscript $+$ for the
nonconstant coordinate subspace in this basis. Put
$V_0=\langle T,H\rangle$. The six-product formulas are
$$
 \begin{array}{ll}
  A:&(\phi M+U)(\phi M+U')+w,\\
  B:&(MD+U)P_0+w,\\
  C:&(P_1+U)D+w,\qquad P_1=(T+M_1)(T+M_2).
 \end{array}
$$
Here $w\in V_0$. The suffix lists in the three charts are,
in the order indicated,
$$
 \begin{array}{c|l|l}
 &\text{coordinates}&\text{lengths}\\\hline
 A&M\in T+V_8^+,\quad\phi\in X^4+\langle X^2,X\rangle,\quad
             U\in V,\quad U'\in V^+,\quad w &4,2,6,5,2\\
 B&M\in T+V_8^+,\quad D\in H+E^+,\quad
             U\in V^+,\quad P_0\in T+V_8,\quad w &4,3,5,5,2\\
 C&M_1,M_2\in V_8^+,\quad D\in H+E,\quad U\in V^+,\quad w
                                                &4,4,4,5,2 .
 \end{array}                                                       \tag{2}
$$
Use the basis in descending pivot order for every list. The
ordered seven-product chart has another independent product
$P_2$ of the same form as $P_1$ over $V$. Put
$$
  B_0=(P_2-P_1)/[X^{20}]\,(P_2-P_1),\qquad
        Y=(P_1+bB_0+u)(B_0+v)+w,\qquad u,v\in V,\ w\in V_0 .        \tag{3}
$$
These charts take $p$ free data apiece after discarding
the final $E$ readouts. They are square and dominant in
the sending coordinates by POLAR-LIFT and [CUBIC-LINE](CUBIC-LINE.md).
The general seven-product case has a nonzero denominator
in (3). Only this open chart is needed for the sending
argument. Generality at six requires retaining all three
charts, including A.

Here are explicit operations $G_i(x,\lambda)$ producing
true receiving outputs from the sending coordinates $x$
of any of the indicated charts, with real auxiliary variables
$\lambda$. The operations need not act on the sending
**output polynomial** alone.

* At $7\to6$ retain the prefix and $P_1$, take $D$ to be
  $H$ plus the four $E$ entries of $v$ in (3), take $U$
  to be the nonconstant part of $u$ and retain $w$.
  Use C in (2). This is a projection onto all 27 receiving
  coordinates over a dense open set of parameters. No auxiliary
  variable is needed, and twelve sending variables may vary.
* At $6\to7$ retain the eight prefix parameters. In each
  row of (2) read its nineteen suffix numbers in the order
  $4,4,4,5,2$ for the entries of row C. This reassigns scalar
  coefficients in A and B. It does not assert that an A or
  B factor is a physical C product. The first eight give
  $P_1$, the next four the $E$ coordinates of $v$, the next
  five the nonconstant coordinates of $u$, and the last two
  give $w$. Supply the eight entries of $P_2$, the scalar
  $b$, the constant of $u$ and the two remaining coefficients
  of $v$ as twelve independent real auxiliaries. Evaluate
  (3), with its nonzero denominator.
* At $7\to8$ retain (3) as an actual seven-product
  evaluation. Use twelve free auxiliary coefficients for
  $D\in T+V_8$, $g\in E$ and $\lambda_1,\lambda_2,\lambda_3$
  in
  $$
            D(Y+g)+\lambda_1P_1+\lambda_2P_2+\lambda_3H.
  $$
  These are the genuine mixed ending 39 with the four final
  entries in $E$ suppressed. In particular no product of
  output spaces is being treated as a free readout.

These are examples. The proof applies to any specified
rational operations in the sending and auxiliary coefficients
giving true outputs of the stated receiving charts, with free
$E$ readouts, where their nonvanishing guards hold. Real
coefficient reassignment need not identify any two spaces.
No value of a denominator is assumed at an exceptional point.

## 2. Common equations before testing a real branch

Write $y$ for the sending target and $N$ for the receiving
target, in the active coordinates. On a nonempty Zariski
open set of $(y,\lambda)$ the combined list of all sending
charts has finite unramified fibers and the receiving
operations are defined on each of their points. One uses
the ordered charts, with true factors at real points.
Indeed the chart maps are generically finite and separable.
Remove the images of their exceptional sets and of the
boundaries of their graphs in projective source coordinates.
The boundaries have smaller dimension. A nonzero denominator
on the general receiving operation also costs a dimension
on each sending chart times its auxiliary space, so its
projection can be excluded. At the sending degree exclude
as well the lower-dimensional exceptions of the complete
program classification when applying the margin below.

Over this open set take all the distinct **receiving**
vectors $G_i(x,\lambda)$ over the sending target $y$.
Use a fixed real linear coordinate $\ell$ separating the
distinct vectors generally. Such a coordinate exists since
there are only finitely many vectors over the function field
and a finite union of proper linear subspaces cannot exhaust
the real coefficients. Complete it to coordinates $(\ell,L)$
with $L$ of length $q-1$. Put
$$
       P_{y,\lambda}(U)=\prod_{\text{distinct }z}
                              (U-\ell(z)),\qquad
       R(y,\lambda,\ell(z))=L(z),\qquad\deg_U R<\deg P .
$$
The polynomial $R$ is the unique componentwise interpolant.
The coefficients of both polynomials are rational in the
joint base since the full finite list is invariant under
the Galois group. Shrink the open set to exclude poles and
the discriminant of $P$. If several labelled inverses have
the same receiving output identically, the formula simply
lists that output once. The construction does not say that
a real root of $P$ has a true real lift.

For $\eta>0$ use the following **common** conditions,
applied in that open set.
$$
                \|R(y,\lambda,\ell(N))-L(N)\|<\eta .                \tag{4}
$$
These are respectively **38, 26, 50** scalar residuals.
The coordinate counts for $(y,\lambda)$ are respectively
39, 39, 51, using the choices of §1. For $7\to8$ the
specialized divisor test of [SEVEN-COMPETITION](SEVEN-COMPETITION.md) gives a
different version with just ten residuals on eleven variables.

Use two endpoint cuts on a connected component of (4).
At the first point let $\ell(N)$ be smaller than every
real root of $P_{y,\lambda}$, at the second larger than
every such root. These comparisons are strict and are
understood also for an empty set of real roots. A variant
uses only the values arising from genuine real inverse
sheets in the comparison. It is enough that **every**
genuine branch continued from the first point has opposite
strict signs relative to $\ell(N)$ at the endpoints.
This variant is semialgebraic as well. Along the admissible
open set the real roots of $P$ are distinct and retain their
increasing order. A continued real output stays at the same
index in this order. Thus the comparison uses only the ordered
endpoint lists and which indices occur at a true source lift
at the first endpoint.

## 3. The conditional comparison

Suppose that for every $\eta>0$ and a dense set of $N$
in the unit active box, both endpoint cuts occur in one
component of (4). No uniform sizes of the components, the
parameters, or their distances from the boundary are
assumed. Then (1) holds. The constants are determined by
the algebraic data and this family of tests, independently
of the values of either error.

Here is the role of the genuine sending problem. Use a
full-coordinate ordinary Zariski open set $\mathcal O$ at
the sending budget where the complete classification into
ordinary charts holds, the centered active rows are on the
regular locus, and all true lifts there are ordinary.
There is a minor technical point if a nondominant
history becomes dominant after only **projecting away**
the four free rows. Use the full open set for the starting
test as follows. Require the active $y$ to lie outside the
proper algebraic locus where no choice of those four free
rows belongs to the full open set. Such a locus is proper
by polynomial expansion in the four entries. Select a
representative $\tilde y$ in the full open set at the
starting endpoint. Centering and scaling are restored in
that set as usual. Define its relative margin by
$$
              \mu(\tilde y)=
             \frac{\operatorname{dist}(\tilde y,\Pi_r\setminus
                                      \mathcal O)}{\|\tilde y\|}.
$$
One may take the supremum over all its admissible restored
rows, or use one witness. If $E_{\rm send}<\lambda_0$
and $\mu(\tilde y)>\lambda_0$, the open ball of the
specified radius contains an actual sending output, by
the definition of the full error. Continue its true program
along the segment to $\tilde y$ within $\mathcal O$ and
then along the component path in active coordinates. Finite
unramified covers give continuous path lifting, preserving
reality and the guards. This argument does not use a
continuous choice of all inverse sheets. The scalar of the
receiving program must cross $\ell(N)$ on the path. At
that point the **actual** output has error at most
$\|(\ell,L)^{-1}\|\eta$ in the active coordinates, by (4).
The omitted rows can be restored exactly by free readouts.

To remove quantitative assumptions, take the supremum over
the unit active box of the infimum of
$\|N-N'\|+\eta$ over all trials $N'$, with endpoints as
above at tolerance $\eta$, starting at a representative of
relative margin greater than $\lambda_0$. Cap the result
at one and call it $J(\lambda_0)$. This is semialgebraic by
Hardt triviality as in SEVEN-COMPETITION §7. Being in one
component of the fiber is a semialgebraic relation, and all
other conditions are semialgebraic. A finite net in the
dense family at any small tolerance shows $J(\lambda_0)\to0$
as $\lambda_0\downarrow0$. A polynomial relation on its graph
after cancellation of common factors of $\lambda_0$ gives
$J(\lambda_0)\le C_0\lambda_0^{1/a}$ for some positive integer
$a$. The distance on the receiving box is at most a constant
times $J(\lambda_0)$ whenever $E_{\rm send}<\lambda_0$ and
$J(\lambda_0)$ is small.

Finally take a receiving unit worst polynomial with positive
leading coefficient $c>E_{\rm recv}$, if this error is positive.
As in SEVEN-COMPETITION §4, [BOUNDARY-AXES](BOUNDARY-AXES.md) or the corresponding
six-product degree-drop estimate bounds the next entry by
$C\sqrt c$. The substitution $X\mapsto tX$, $t=A/\sqrt c$,
followed by monic normalization and centering, puts the
active part in the box with a uniform bound on the centering
shift. Undoing this shift and scaling the coefficients after
removing the three free low rows costs a factor at most
$C'c t^{n-3}$. Thus
$$
       E_{\rm recv}^{(n-3)/2}\le C'' J(\lambda_0).
$$
Taking $\lambda_0=2E_{\rm send}$ for small positive sending
error, or letting $\lambda_0$ tend to zero for zero sending
error, proves (1) with $\theta=2/(a(n-3))$. Larger sending
errors are handled by the unit bound and the fixed threshold.
This proof uses the **entire** sending budget, even when
there are several competing charts and different numbers
of true inverse branches.

## 4. A useful permissible specialization

The scalar in (4) can be preassigned in advance. It suffices that it separate all generically
distinct receiving outputs over the sending sheets, with
distinct values in the open set used. For the example below
we use row eight of (3). That row can be set arbitrarily
by the coefficient of $H$ in its final readout. In particular
this scalar is active and independent of the four free
readouts. At any regular receiving point a local substitution
of the scalar for that readout coefficient is regular rational
and invertible on that chart. It leaves an ordinary square inverse problem
of size 38 for the remaining entries at fixed scalar.

## 5. A crossing through different real branches on one path

Here is a local existence theorem for these paths. It uses
two previously established **regular receiving points at the
same target**. Consequently it demonstrates that the crossing
can use competing histories and distinct real receiving
programs on a single common path, but does not enlarge the
known global region of receiving coverage.

Take the step $32\to44$. Use the following alternative
coefficient assignment of the general type permitted in §1.
It has the same number of auxiliary parameters and is fixed
once on the whole neighborhood in the proof. It is not the
prefix-preserving assignment in the second bullet of §1.

* Take a general centered active $y_0$ with regular real
  programs in A, B and C simultaneously. Such a common real
  open set is given by [THIRD-DROP-32](THIRD-DROP-32.md). Use the ordinary
  open from §§2–3, shrinking away from proper algebraic
  exceptions. Write $x_{ij}$ for all its complex ordered
  solutions in chart $i$. Choose real affine linear functions
  $\sigma_i(x)$ such that the numbers $\sigma_i(x_{ij})$
  are all distinct across all three lists. This avoids
  finitely many proper linear equations.
* Choose a centered active $N_0$ with two regular real
  degree-44 charts at it having opposite signs of the
  centered octic sixth entry. The two solutions of
  [SIGNED-SCALES](SIGNED-SCALES.md) §1 at the seventh drop have exactly this
  property. One may dilate the target to put it strictly
  inside the active box. Use the same ordered receiving
  chart (3) for each. Assign the first point to source
  A and the second to B and C. Denote the two choices,
  indexed by source letter, by $(z_i^0,N_{0,8})$, where
  $z$ contains the 38 receiver parameters other than the
  shifted eighth-row coordinate $s$ of §4. Let $\Psi(z,s)$
  be the other 38 active rows. The matrices
  $J_i=D_z\Psi(z_i^0,N_{0,8})$ are nonsingular.

Fix an injective linear map $T:\mathbb R^{27}\to\mathbb R^{38}$
and a small positive scalar $\delta$ to be specified. The new
assignment from the actual sending coordinates $x$ of chart
$i$ uses $y=f_i(x)$ and the twelve auxiliary parameters
$(b,\tau)\in\mathbb R^{11}\times\mathbb R$ to set
$$
        z=z_i^0+J_i^{-1}(y-y_0,b)+\delta T x,\qquad
        s=\tau+\delta\sigma_i(x).                                  \tag{5}
$$
The parentheses inside $J_i^{-1}$ denote a column of length
38. Evaluate the receiving chart at these coefficients and
set its final $H$ readout by §4. These are legitimate real
programs whenever their ordinary guards hold. In particular
the operation uses the actual ordered inverse parameters,
including the nonzero term $\delta T x$. It uses the same
fixed constants for all nearby receiving targets. The
scalar $s$ distinguishes all ordered source solutions at
the base point and in a small neighborhood for $\delta\ne0$.

Choose $M>0$ strictly beyond the absolute values of all
the $\sigma_i(x_{ij})$ at $y_0$. Use the path parameter
$t\in[-M,M]$ and substitute $\tau=N_8-\delta t$ in
(5). The common residual, evaluated at scalar $N_8$, has
an analytic extension through $\delta=0$. To see this let
$x_{ij}(y)$ be the simple local complex solutions and write
$\sigma_{ij}=\sigma_i(x_{ij}(y))$. The interpolation weights
at $N_8$ are exactly
$$
                    L_{ij}(t,y)=
            \prod_{(a,b')\ne(i,j)}
                  \frac{t-\sigma_{ab'}}{\sigma_{ij}-\sigma_{ab'}}.
$$
This holds because the actual nodes are
$N_8+\delta(\sigma_{ij}-t)$, so the common factors
$\delta$ cancel. The desired residual is therefore
$$
  \sum_{i,j} L_{ij}(t,y)\,
    \Psi\left(z_i^0+J_i^{-1}(y-y_0,b)+\delta T x_{ij}(y),
              N_8+\delta(\sigma_{ij}-t)\right)-N_{\ne8}.           \tag{6}
$$
It is real at real inputs by conjugation. Over this ordinary
neighborhood these formulas compute the rational interpolant
of §2 without requiring an extra arbitrary exclusion for a
particular presentation of its coefficients. The symmetric
sums are regular where the finite cover, the receiver guards
and the distinct-node tests hold. Equivalently one may use
these last tests to define its open domain.

At $\delta=0$, $N=N_0$, $y=y_0$, $b=0$, every vector in the
sum equals $N_{0,\ne8}$. Since the weights sum to one,
(6) vanishes for **every** $t$. Its derivative in $(y,b)$
is the identity for every $t$. The derivative of the
weights sums to zero and the frozen vector derivatives
are $J_i J_i^{-1}$. By the implicit function theorem and
compactness of $[-M,M]$ there is a common neighborhood of
$(0,N_0)$ on which the solutions $(y,b)$ near $(y_0,0)$
form a single continuous arc in $t$ and depend locally
analytically on all parameters. For example one can take
a small uniform ball where the derivative is within $1/2$
of the identity and use the same contraction across the
compact interval. This also gives uniqueness for gluing.
All the ordinary guards and distinct-node tests persist.
For the original rational operations the chart denominators
at every complex sending sheet are nonzero nearby, since
at $\delta=0$ they are those of the two regular real anchors.

Fix a sufficiently small **nonzero** $\delta$ and retain
the corresponding neighborhood of receiving targets.
The arc has zero common residual throughout. All real
$\sigma_{ij}(y)$ remain strictly between $-M$ and $M$.
At an endpoint the inequalities for the $\ell=s$ cuts
hold simultaneously for all real roots. In fact a real
node with a nonreal source would collide with its conjugate,
which is impossible. Every genuine sending branch at the
base point has a real continuation over this whole small
neighborhood. For each such branch $\sigma_{ij}(y(t))-t$
has opposite signs at the endpoints. At a zero its actual
scalar is $N_8$, so the interpolation in (6) is precisely
that branch's output and **every receiving coefficient
agrees**.

In particular there is a crossing from source A and a
different one from source B, and also one from C. Their
path parameters cannot coincide because the nodes are
distinct. At the A and B crossings the two receiving
programs have opposite nonzero octic signs, so are
inequivalent even under independent affine substitutions
of the input. The ordered programs remain regular by
openness of the original derivatives. This realizes the
multi-branch situation with the full common equations,
including all complex nodes in their interpolation.
It is a local construction using known receiving regularity,
not a proof that the path criterion holds at a general
unknown receiving target.
