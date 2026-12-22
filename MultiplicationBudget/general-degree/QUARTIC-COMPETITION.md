# Eliminating the quartic coordinate in the full 56 competition

This is an error decomposition on the whole union. In particular
replacing a family of tilted readouts by a single continuation of a
degree-44 program changes the test.

Work in centered monic coordinates with independent entries
$$
       h=(N_5,\ldots,N_{54}),\qquad A=N_4,\qquad B=N_3.
$$
The remaining three low coefficients can always be set by readout.
Take closures in this entire reduced space, **before** taking
any section. Denote by $L$ the closed union of the eleven histories
$$
                   32,45,47,48,49,52,53,54,55,56,57
$$
of [EIGHT-FLAGS](EIGHT-FLAGS.md). Call them tilted, even at a limit which happens
to have a horizontal line. Call the other 21 dominant histories
horizontal. Their joint closure has the form
$$
              \{(h,A,B):(h,B)\in H,\ A\in\mathbb R\}
$$
for a closed $H$. Indeed each supplies the free centered quartic
by [PREFIX-56](PREFIX-56.md) and [LOW-NORMAL-SELECTION §2](LOW-NORMAL-SELECTION.md). The centered
normalization respects the real same-degree closures locally
because the leading coefficient is nonzero. No uniform bound
on the parameters of a realizing sequence is imposed.

## 1. Two independently defined errors on a common base

Use the Euclidean metrics on these arrays. For $x=(h,B)$ put
$$
         e_H(x)=\operatorname{dist}(x,H),\qquad
         e_L(x)=\sup_{a\in\mathbb R}
                        \operatorname{dist}((h,a,B),L).
$$
These are finite 1-Lipschitz semialgebraic functions. Over any
bounded set of $x$ the second supremum is attained on a common
compact interval by [LOW-PLANE-56](LOW-PLANE-56.md), which places the whole
exterior in history 56. Write $K$ for the joint dominant closure
in the reduced space. Then
$$
       \sup_{a\in\mathbb R}\operatorname{dist}((h,a,B),K)
                              =\min\{e_H(x),e_L(x)\}.                \tag{1}
$$
The equality holds because the horizontal error is constant
throughout this supremum. In particular the approximants used
in (1) can have different high blocks, slopes, orders and
limiting spaces.

On the closed unit box $\mathcal B$ in the base set
$$
                        J=\max_{\mathcal B}\min(e_H,e_L).
$$
For the original full unit-sphere error $\mathcal E_8$,
including every nondominant program, there are constants
independent of all unknown errors such that
$$
                  c\mathcal E_8^{53/2}\le J\le C\mathcal E_8.      \tag{2}
$$
For the first inequality the bounded representative of a
positive-error full maximizer in [LOW-NORMAL-SELECTION §1](LOW-NORMAL-SELECTION.md) is
in this box. Its distance to the full cone is at least
$c\mathcal E_8^{53/2}$. Restore the free low rows on every
normalized dominant approximant to apply this lower bound to
the left side of (1). For the second inequality use only
the compact range of $a$ noted above and take the free rows
to be zero. By [SEVEN-COMPETITION §1](SEVEN-COMPETITION.md) the full-coefficient
dominant error is $O(\mathcal E_8)$ uniformly there, using
polynomial avoidance for the thin part. For small errors the
approximants have leading coefficient bounded away from zero,
and monic centering is uniformly Lipschitz on this compact
neighborhood. For larger errors compare to $X^{56}$ and
increase the constant. This proves (2).

Here is the consequence for a proposed seven-to-eight comparison.
It suffices to bound the horizontal error on just
$\{e_L>0\}$, or the tilted error on just $\{e_H>0\}$.
For example, if on a dense set in the box
$$
             e_L(x)>M\epsilon^\gamma
                 \ \Longrightarrow\ e_H(x)\le M\epsilon^\gamma
        \qquad(\mathcal E_7<\epsilon\le1),                          \tag{3}
$$
then $\mathcal E_8\le C' \mathcal E_7^{2\gamma/53}$ by (2).
The constants $M,\gamma>0$ must come from the geometry independently
of both worst errors. The zero test can use the one-variable
projections in §2. A horizontal bound may use just history 39
as a sufficient construction. A failure for that history alone
is inconclusive. No estimate of the form (3) is assumed below.

## 2. An interval test without inverse choices

For each fixed $h$ let $L_h$ be the section of $L$ in the
$(A,B)$ plane. It is a closed union of complete lines. As in
[PLANE-GAPS §1](PLANE-GAPS.md), extract a limiting unit quartic direction from
each approximating sequence and add any multiple of it before
passing to the limit. The argument includes directions tending
to vertical. Write $O$ for a component of the complement of
$L_h$. Each such $O$ is open, bounded and convex. A segment
between two of its points stays strictly on the same side of
every line, and [LOW-PLANE-56](LOW-PLANE-56.md) bounds the complement. There are
only finitely many components, uniformly in $h$ by semialgebraic
cell decomposition. Let $I_O$ be the projection of $O$ to the
$B$ axis, an open bounded interval.

Let $J_\nu$ be the open intervals complementary to the horizontal
set $H_h$ in the $B$ axis. They are bounded by [CUBIC-LINE](CUBIC-LINE.md) in
history 39. Then the connected components missing from $K$ in
this plane are precisely
$$
          O\cap\{B\in J_\nu\},\qquad I_O\cap J_\nu\ne\varnothing .
                                                                    \tag{4}
$$
Indeed each nonempty intersection is convex, and a connected
subset missing the union must stay in a single such intersection.
Thus a **full** open gap exists exactly when some pair of open
intervals in (4) overlaps at some $h$. One may also insist on
general $h$. A miss in the reduced problem is open in all the
coordinates by closedness. Before centering, restoring the
free low entries, translation and leading scaling gives a full
open miss for the dominant union. The thin supplementary images
cannot fill an open subset of it. Conversely any full open miss
avoids the dominant families.

There is also a useful quantitative form in the fixed plane.
Let $w=|I_O\cap J_\nu|>0$ and let $\rho_O$ denote the inradius
of $O$. The inradius $r$ of the corresponding joint miss obeys
$$
        \frac{\rho_O}{|I_O|}\,w\ \le r
                               \le\min\{\rho_O,w/2\}.                \tag{5}
$$
For the lower bound take the homothety of ratio $w/|I_O|$
sending $I_O$ to the overlap. For ratio less than one its
fixed height lies in $\overline I_O$, so choose a point of
$\overline O$ there as the center. An open convex set is
closed under strict mixtures of one of its points with a
point of its closure. The homothety sends $O$ inside the
required intersection. At ratio one the result is immediate.
The upper bound follows by inclusion and projection. A fixed
slice inradius need not be the distance allowing motion of $h$.

For each **one** projected interval $I_O=(l,r)$, absence of
all such overlaps is equivalent to a single component of the
closed set $H_h$ containing $[l,r]$. In particular it is
insufficient to supply unrelated horizontal hits at the two
endpoints. This is a connectedness question about **outputs**,
and makes no demand on continuous inverse choices.

## 3. An exact test at positive tolerance using only line intervals

For a prescribed $h,B$ and tolerance $\eta\ge0$, use the
whole closed family of tilted-program lines over **moving**
high blocks $h'$ with $\|h'-h\|\le\eta$. Here the line family
is the closure of the high block and line data together,
intersected afterwards with this high-block ball. Use unit
normals $(p,q)$, so a line is $p A'+q B'=c$. Opposite
orientations give the same tests. Write
$$
                     r'=\sqrt{\eta^2-\|h'-h\|^2}.
$$
If any $p=0$ satisfies $|qB-c|\le r'$, declare success.
For the remaining test take the connected components of
the part with $p\ne0$. On each component take the union
of the closed intervals
$$
                  \left[\frac{c-qB}{p}-\frac{r'}{|p|},
                         \frac{c-qB}{p}+\frac{r'}{|p|}\right].      \tag{6}
$$
Use one vertex per resulting interval, and join two vertices
when their intervals meet. Also join a left vertex to all
intervals unbounded below and a right vertex to all intervals
unbounded above.

**Claim.** $e_L(h,B)\le\eta$ exactly in the success case or
when there is a path between the left and right vertices.
The number of intervals is uniformly finite. Testing $e_H$
separately gives the threshold in (1).

Indeed (6) is exactly the result of minimizing over all points
of the line, by orthogonal projection in $(A,B)$. The union
of (6) on a component is connected, since the center is a
continuous function and each closed interval contains its
center. If the first test failed each union is closed at finite
ends. Along any bounded sequence of tests in (6) both $h'$
and $c$ stay bounded. Pass to a subsequence with the line
data converging. A horizontal limit would have passed the
first test. Otherwise the limit stays in the component by
relative closedness.
 Conversely limits of line data give actual
lines in the indicated closed union, by approximation with
perpendicular projections and complete free readouts.
Semialgebraicity gives the uniform finite bound. A finite
union of closed intervals covers the real axis exactly under
the path condition. A path of intervals connecting both ends
covers the axis. If there is no such path a connected component
extending to the left has a finite right endpoint and an open
gap immediately beyond it. The existence of both unbounded ends
here also follows from [LOW-PLANE-56](LOW-PLANE-56.md).

Thus one need not require each section to be covered by a
single tilted family. A chain can switch histories at every
overlap. If no path exists there is a partition into two
nonempty lists with
$$
    \sup_{\rm left}\left(\frac{c-qB}{p}+\frac{r'}{|p|}\right)
      <\inf_{\rm right}\left(\frac{c-qB}{p}-\frac{r'}{|p|}\right).    \tag{7}
$$
The partition respects the connected components. With the
lists fixed the two sides are respectively convex and concave
in $B$. The strict inequality and the separate exclusion of
horizontal limits describe a real obstruction to coverage over
an interval of cubic values. The same partition can be used
at nearby $B$ in an open miss. In fact, evaluating at any
fixed interior $A$ of (7), the signed margins of the half-line
tests before division by $p$ are uniformly positive by the
same compactness argument. No choice of a continuous real
inverse on a component was used.

The test describes a finite incidence structure. Computing
its intervals at arbitrary high data remains a mathematical
problem. Knowing the complex curves, or the existence of
one scalar program at each of several probe targets, does
not decide these intervals.
