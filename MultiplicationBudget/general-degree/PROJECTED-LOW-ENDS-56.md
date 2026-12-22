# Endpoints after projection of a tilted gap at degree 56

Use the eleven tilted histories and notation of [QUARTIC-COMPETITION](QUARTIC-COMPETITION.md).
Write $A=N_4,\ B=N_3$ and $h=(N_5,\ldots,N_{54})$. All assertions
about a section use the full joint closures before the section.
In the first three sections take general real $h$.

## 1. A finite list independent of the horizontal histories

Over $h$ form the distinct nonlinear projective curves of line
data in [QUARTIC-MONODROMY](QUARTIC-MONODROMY.md), in the dual plane to $(A,B)$. Adjoin
a finite exceptional list of individual real lines, including
limits. Take for this list all singular, intersection, vertical
and slope-exceptional data and all exceptional endpoints of
the open attainable line arcs as in §5 of that note. On each
remaining arc the lines have form $B=tA+c(t)$ with $c''\ne0$,
and are attained for all nearby slopes on the arc. Retain also
the lines with $t=0$ as exceptional data. There are only
finitely many such lines by nonlinearity.

Form a reduced real plane polynomial $D(A,B)$ in the **output
plane**. Use the affine parts of the projective duals of the
nonlinear line-data curves together with the exceptional lines.

Include conjugates as necessary and remove repeated factors.
Use $H$ here just for a polynomial factor. Write $D=H(B)D_0(A,B)$
with $H$ containing all the purely horizontal factors. Put
$d=\deg D_0$. A finite list containing the endpoints of **every**
projected component $I_O$ in QUARTIC-COMPETITION §2 is
$$
  \{B:H(B)=0\}\ \cup
  \{B:\exists A,\quad D_0(A,B)=\partial_A D_0(A,B)=0\}.              \tag{1}
$$
When $d=0$ the second set is empty. Otherwise this list has
at most $\deg H+d(d-1)$ elements by Bézout. In particular
when $d>0$ one can use the nonzero polynomial
$H(B)\operatorname{Res}_A(D_0,\partial_A D_0)$, including
extraneous heights harmlessly.

Indeed the tilted boundary is contained in $D=0$. On an open
attained arc a nonzero derivative at fixed $A$ makes the point
interior by moving $t$ and the free readout. A supporting
line on this arc must therefore have $A=-c'(t)$ and
$B=c(t)-tc'(t)$, the dual envelope. On a complementary
component $O$ both projected extrema are attained on
$\partial O$ by compactness. At a smooth boundary point of
$D_0=0$ with $\partial_A D_0\ne0$ and $H(B)\ne0$, a small box
is divided by the graph $A=A(B)$ into two connected open
sides. Each side is either wholly inside or wholly outside
the tilted set, since there is no boundary on that side.
At least one side belongs to $O$ and extends to both higher
and lower $B$. This contradicts extremality. The factors
in $D_0$ are reduced and depend on $A$, so $D_0,\partial_A D_0$
are coprime. This proves (1). The bound is uniform in
general $h$ using the geometric degrees and the uniform
finite exceptional lists.

Thus in the zero test for this high block one can divide
the $B$ axis **before** any horizontal tests, using just (1).
On each remaining open interval, whether some $A$ misses
the tilted union is constant. Test the tilted family at
one height there. Whenever it misses, the horizontal union
must cover the whole height interval, including its endpoints
by closedness. A miss at any of the cut heights would extend
to a neighboring open interval. These conclusions allow
the competing histories to change.

## 2. The support lines responsible for (1)

For the following sharper rule no genericity is needed for
the convex-geometric part. At an upper endpoint take
$x=(A_*,B_*)\in\overline O$ over that height. Orient each
generating line to put $O$ on its strict inner side. The
normal $(0,1)$ is in the cone spanned by the outer unit
normals of the generating lines through $x$. For a lower
endpoint use $(0,-1)$. Thus there is either a horizontal
generating line at that height, or a pair of generating
lines through the **same** point with independent normals,
having strictly opposite first components.

For proof the closure of the cell is the intersection of the
closed half-planes with these orientations. Use a fixed
interior ball and strict mixtures with its center. The
active normal cone is closed, since the active directions
are compact on the unit circle and point strictly outward
against the segment from that interior center to $x$.
If the objective normal were outside the cone, separation,
followed by an arbitrarily small shift toward the interior,
would give a direction of strict increase pointing strictly
inside all active tests. It works for all sufficiently small
steps. Indeed the oriented family of lines meeting a fixed
compact neighborhood is compact, after taking the full
closure and using the interior ball to keep the orientation.
The other lines pose no restriction. This contradicts
maximality. In two dimensions two generators suffice by
eliminating linear dependences.

If both lines are finite-slope nonhorizontal lines with
$t_1\ne t_2$ then
$$
               B_*=\frac{t_2 c_1-t_1 c_2}{t_2-t_1}.
$$
The two slopes need not have opposite signs when the cell
lies below one line and above the other. If both lines
are on regular arcs, the dual line $c=B_*-A_*t$ is tangent
at **two distinct points** of the line-data curves.
With one exceptional line this is a tangent through its
dual point. With two exceptional lines their intersection
already gives the candidate. A vertical line is allowed
in the last two alternatives. The single horizontal case
requires an actual or limiting data point $(0,B_*)$.
This refines the algebraic list by real and support tests.

## 3. A straight edge requires a wholly singular line

For a single tilted program line at $h$ suppose there is
a genuine regular tilted realization generating this very line at
**any** one point on it.
Such a line can support a missing cell only at a single
point, which admits no regular tilted realization.

Indeed choose a differentiable local right inverse at the
regular point $(A_0,B_0)$ and vary $B$ alone with $h,A_0$
fixed. The lifted slope and intercept have derivatives
satisfying $A_0\dot t+\dot c=1$. Varying the readout now
gives the original line with all its points at the central
parameter. At an arbitrary one of them, boundary contact
requires $A\dot t+\dot c=0$, by the inverse function theorem
on the variation and the last readout. This condition is
either impossible or gives a single $A$. Thus any nontrivial
straight edge of a missing cell is supported by a line
that **no regular realization generates anywhere along its length**
in any of the eleven histories. A regular realization by a different
line at a point outside the edge is immaterial. This includes lines supplied
only by limits. The argument does not require continuation
through the singular supporting point.

For general $h$ one may also work with closures of the
ordinary genuine scalar sets **at that exact high block**.
Indeed the ordinary open images are dense in their joint
closures by perturbing chart parameters. Semialgebraic
triviality of the pair (joint closure, ordinary image) over
the high block, on pieces of full dimension, makes the
fiberwise closure agree there with the joint closure.
The same argument works over general $(h,B)$. In particular
the latter sections have no isolated points in $A$.
For general $B$ outside (1) each gap thus has two separate
ends and two different gaps cannot share an endpoint.
There are at most $\lfloor d/2\rfloor$ gaps on that line.

## 4. Motion of the endpoints along the fifth coefficient

There is a further test when the two contacts come from
histories 56 and 57. Write $C=N_5$, fixing the rows from 6
upward. Their common first three nonconstant pivots are
$2,4,5$ and their readouts, after centering, are
$$
              X^4+tX^3,\qquad X^5+uX^3\pmod{\Pi_2}.
$$
Thus the entire true generating family consists of planes
$B=tA+uC+c$, with all plane limits included projectively.
At a general fixed high block the moving planes form
curves. The two free readouts remove two dimensions from
the 52-dimensional incidence, leaving one over the 49
high coefficients. Split the real plane curves into smooth
arcs where $t$ is a local parameter, and exceptional points.
Such a split is finite by QUARTIC-MONODROMY (1), since
varying $B$ with $A,C$ fixed moves $t$ generically. All
missing components for this subfamily in three dimensions
are convex and bounded by [LOW-PLANE-56](LOW-PLANE-56.md). The full gap need
not be convex as a subset of this three-space.

Fix a component for that subfamily. Its projection to
$(C,B)$ is open, bounded and convex. On the interior of its
$C$ range its upper endpoint $B_+(C)$ is concave and its
lower endpoint is convex. The following formulas also hold
for a moving endpoint of the **full tilted** family as long
as the selected supporting lines of §2 are supplied by these
plane arcs. Work on an interval where the selected pair
persists smoothly, with finite distinct slopes, writing
$A_*(C),B_*(C)$ for the contact and $u_i(t),c_i(t)$ for
the two arcs, $i=1,2$. Require
$$
      D_i=c_i''(t_i)+C u_i''(t_i)\ne0 .
$$
The condition holds at generic contact data outside the
exceptional dual points of §1 by nonlinearity in the
fixed-$C$ plane. At the contact we have
$$
     B_*=t_i A_*+u_i C+c_i,\qquad A_*+C u_i'+c_i'=0 .
$$
A prime on $u_i,c_i$ means derivative with respect to $t_i$.
Put $\lambda_1=t_2/(t_2-t_1)$ and
$\lambda_2=-t_1/(t_2-t_1)$. Differentiation gives
$$
 \begin{aligned}
    A_*'&=(u_2-u_1)/(t_1-t_2),&
    B_*'&=\lambda_1u_1+\lambda_2u_2,\\
    t_i'&=-(A_*'+u_i')/D_i,&
    B_*''&=-\sum_{i=1}^2\frac{\lambda_i}{D_i}(A_*'+u_i')^2 .
 \end{aligned}                                                     \tag{2}
$$
For an upper endpoint the two coefficients $\lambda_i/D_i$
in the last expression are **both positive**. In fact let
$\epsilon_i=1$ if the cell is below line $i$, and $-1$
otherwise. The outward horizontal-plane normal is proportional
to $\epsilon_i(-t_i,1)$, so $\epsilon_i\lambda_i>0$ by §2.
Each nearby line stays on its oriented side of the cell by
continuity using a fixed interior point. Hence
$\epsilon_i(tA_*+u_i(t)C+c_i(t)-B_*)$ has a local minimum
at that slope. This gives $\epsilon_i D_i>0$.
For the lower endpoint both coefficients are negative.
Thus curvature is strict unless the two actual
$(t,u)$-tangents agree with the chord between those two
points. A stationary endpoint $B_*'=0$ requires the two
slope vectors $(t_i,u_i)$ to be proportional.

If equality in the curvature test occurs at an interior
point of such a persistent pair, that endpoint is locally
affine. Indeed (2) then gives both $t_i'=0$ and
$u_i'=-A_*'$. Keeping $t_i$ fixed and moving $A_*,B_*$
linearly solves all four contact equations identically.
Their Jacobian in the four unknowns is invertible by
$t_1\ne t_2$ and $D_1D_2\ne0$, so this is the local solution.
A single persistent $t=0$ plane gives an affine endpoint as
well. These constraints do not by themselves exclude
overlap with a horizontal missing interval.

## 5. The opening rate when a projected endpoint meets a wall of 39

Fix a general high block. At any real height $b$ on the finite
fold or either of the two label walls of 39, none of the eleven
tilted histories can supply a horizontal generating line $B=b$,
even as a limit. Indeed such data would give $(t,c)=(0,b)$
on a sloped incidence, excluded by
[QUARTIC-WALLS39](QUARTIC-WALLS39.md). This argument concerns
the **generating** lines, not lines covered by their union.

Suppose $b$ is also an upper endpoint of $I_O$. Then the top
of $\overline O$ consists of one point $(a,b)$. In fact §2
gives two nonhorizontal supports there, with opposite first
normal components, so their half-planes isolate $a$ at height
$b$. For each active line write $A=a+s(B-b)$, with $s=1/t$
or $s=0$ for a vertical line. Let $\mathcal L$ be those
requiring $A>a+s(B-b)$ inside $O$, and $\mathcal R$ those
requiring $A<a+s(B-b)$. They are nonempty compact lists
(possibly infinite). Put
$$
            s_L=\min_{\mathcal L}s,\qquad
            s_R=\max_{\mathcal R}s.
$$
Then $s_L>s_R$, and the two ends of the open quartic section
of $O$ at $B=b-\delta$ satisfy
$$
 \begin{aligned}
  A_{\rm left}&=a-\delta s_L+o(\delta),\\
  A_{\rm right}&=a-\delta s_R+o(\delta)
                 \qquad(\delta\downarrow0).
 \end{aligned}                                                     \tag{3}
$$
The width has a strictly positive **linear** leading term,
even for singular or escaping support programs.

To see this, join $(a,b)$ to one interior point of $O$.
The slope $s$ of the joining line in these coordinates is
strictly between $s_R$ and $s_L$. Compactness of active
line data follows as in §2, and horizontal limits are excluded.
The two extremizing lines give the outer bounds in (3).
For any fixed $s_R<s<s_L$, the vector $(-s,-1)$ points
strictly inward against all active lines. By the same
compactness argument as in §2 every sufficiently short step
in that direction is in $O$. Let $s$ approach either end
to obtain (3). For a lower endpoint replace $B$ by $-B$.

The calculation applies at every height without a horizontal
generating line. On the three specified walls the exclusion
is uniform locally on bounded quartic ranges. Otherwise
lines meeting such a range with slopes tending to zero and
heights tending to $b$ would supply the forbidden limiting
line. Neither the two-line possibility nor a strict overlap
away from a wall is excluded. For example a horizontal
hole could lie **inside** the projection of a tilted hole,
with four distinct endpoints.
