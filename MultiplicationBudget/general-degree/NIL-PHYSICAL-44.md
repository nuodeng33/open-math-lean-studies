# Simultaneous changes of real program counts for ordinary degree 44

This is a seven-product statement in the 45 ordinary coefficients.
It treats a fixed part of the space of programs. The neighborhoods
specified below are in **normalized** coordinates. No upper bound
on the number of all programs is intended.

Fix
$$
 t=X^4+aX^2+bX+c,\qquad E=\langle 1,X,X^2,X^4\rangle,\qquad
                          Y_0=t^{11}+e,\quad e\in E.
$$
All coefficients are real. A position is a parameter of one of
the two products preceding the last multiplication. We use the
[39 interpolation coordinates](NIL-SECANT-44-CHECK.md) with
unordered distinct real positions. The shape recorded for a solution
is the tuple of four coefficients of its monic degree-20 factor
$\mathsf G$ in slots $16,12,8,4$ of the basis $t^iU^j$, $0\le j<4$,
$U=\tau X$. These are the nonconstant lower pure coefficients.
The scale $\tau\ne0$ will be specified for each assertion.

See also the [independent audit](NIL-PHYSICAL-44-CHECK.md).

**Two conclusions.**

* Arbitrarily close to $Y_0$ there are ordinary degree-44 targets
  at which four independent local transitions occur simultaneously.
  In a fixed set of seven disjoint parameter neighborhoods there
  are sixteen adjoining open regions. Generically on each one
  the exact count of distinct shapes there is
  $3+\epsilon_0+2(\epsilon_1+\epsilon_2+\epsilon_3)$, with the
  four indicators independently zero or one. The regions can
  be traversed by varying just four ordinary polynomial directions
  $X^3,X^3t,X^3t^2,X^3t^3$. Three regular solutions continue across
  every transition. There is a real analytic description of the
  transitions, valid also under arbitrary small perturbations
  of the other coefficients.
* There are two nested compact boxes in a single normalized
  parameter system with the following property. For **each** integer
  $0\le m\le10$ there is a nonempty open set $\Omega_m$ of ordinary
  directions $P$ and an $r_0>0$ such that for every $P\in\Omega_m$
  and $0<|r|<r_0$, the target $Y_0+rP$ has exactly $m$ distinct
  shapes in the inner box and at least three in the outer box.
  Every solution counted is regular and uses real split products.
  The weights for these solutions can be kept bounded as $r\to0$.
  In particular a positive fraction of every sufficiently small
  ordinary ball about $Y_0$ admits at least ten distinct degree-20
  factors separated by a fixed positive distance, with bounded
  weights. The assertion includes $t=X^4$.

The first conclusion is local at the transitions. The boxes in
the second are kept away from coincident positions and need not
contain those transition points. The counts concern different
targets as $m$ varies. In particular a zero in the smaller box does
not give a missing open set of targets. This distinction matters
for $d(7)$.

## 1. Real charts and their limits

Use the polynomial map of [the direct check §1](NIL-SECANT-44-CHECK.md).
To keep the symbols separate from $a,b,c$ in $t$, write $a_G$ for
the shared scalar in $\mathsf F$. Interpolate thirteen coordinates
affinely in $v$ and reduce the marked product modulo
$v^2-\sigma v+\pi$. The identity is
$$
                  V(v)=\mathsf G+v(\mathsf F+a_G\mathsf G)
                      \pmod{v^2-\sigma v+\pi}.
$$
Use the output $\mathsf F\mathsf G+r_T T+s_H H$ in slots 3 through
42 except 4. In place of $U^4=0$ use the ordinary multiplication
table
$$
 U^4=-a\tau^2 U^2-b\tau^3 U+\tau^4(t-c).                         \tag{1}
$$
All the maps remain polynomial in these variables including $\tau$.
The leading terms stay $t^5,t^6$ in the two factors and the coefficient
of $X^{43}$ is zero, as in §7 of that check. For fixed $\tau\ne0$
the slot basis is invertible by distinct leading degrees.

Require $\sigma^2>4\pi$, $1-4vx(v)>0$ for both roots, and the
nonzero fourth-product pivot of [the real recovery](QUARTIC-DIRECTIONS-44.md).
The two evaluations of $V$ are genuine single products with
linear readouts by (4) of [the reciprocal construction](NIL-SECANT-44.md).
The identity there is an ordinary algebraic factorization, valid
also for (1). When $v=0$ the same formula is valid without division
by $v$. The two evaluations recover $\mathsf F,\mathsf G$ by linear
combinations. The four free readouts and leading normalization and
translation restore the six other coefficients. Thus an invertible
39-row derivative with the strict tests gives a local analytic
seven-product program in **all** ordinary coefficients. A repeated
position is used only in the polynomial extension.

## 2. Four simultaneous transitions after lifting

Start with [the compensation target](NIL-COMPENSATION-44.md)
$W_\circ$. At $\tau=0$ use the following seven distinct points of
the interpolated parameter space, from
[the independent check §§3–4](NIL-PAIRS-44-CHECK.md).

1. The three ordinary pairs at the three nonzero reciprocal positions
   have invertible 39-row derivative.
2. The double position at zero has invertible 39-row derivative in
   the extended variables. Its local inverse is admissible exactly
   for $\sigma^2-4\pi>0$.
3. The three mixed pairs have derivative of rank 38. For each,
   the second derivative in the kernel direction projects nontrivially
   to the one-dimensional cokernel. Both roots are distinct at
   that point.

All other guards are strict. The four normal covectors, from case 2
and the three points in case 3, are independent even on the four
target slots $4i+3$ for $0\le i\le3$. In case 2 use $-4\,d\pi$ at
the contact. The independent check gives minor 20 modulo 101 before
this nonzero rescaling and choice of signs.

Choose small disjoint neighborhoods of the seven points. In case 1
use the inverse function theorem with parameters. In case 2 do the
same and pull back the discriminant by that inverse. For each point
in case 3 first invert the 38 tangential rows with one free parameter.
The remaining scalar equation has a simple critical point in that
parameter. Its critical value varies analytically with the other
target variables and the table entries, by the implicit function
theorem on its first derivative. Subtract the critical value and
orient the sign to make the two-solution side positive. Factoring
out the square of the displacement from the critical point leaves
a nonvanishing analytic factor, giving two analytic sheets on
the positive side and none on the negative side. In shrinking the
neighborhoods one may first use compact closures in the inverse or
fold charts, then shrink the target neighborhood. The central fiber
in each such closure consists of just its designated point. Thus
these counts refer to everything inside the seven chosen neighborhoods.

Use the four signed functions just obtained as target coordinates in
place of the four slots $4i+3$, keeping all other slots fixed. The
nonzero minor shows that this is an analytic change of variables
for all small $\tau$. In particular when the other slots stay at
their central values the four equations have a unique nearby common
zero. If $W_\tau$ denotes the resulting cubic layer, then
$$
 W_\tau=W_\circ+O(\tau^2),\quad
 W_\tau-W_\circ\in\langle1,t,t^2,t^3\rangle,\qquad
 Y_\tau=Y_0+\tau^3 X^3 W_\tau(t).
$$
The estimate follows from (1). These $Y_\tau$ for small nonzero
$\tau$ are the claimed ordinary targets. Varying the four slots
changes only the four directions stated above. The other 35 active
slots, the four free readouts, leading multiplier and translation can
also vary, since the full coefficient change is locally invertible.

It remains to separate shapes. At $\tau=0$, with the other slots
fixed, choose one interior point of each sign region where the
counted shapes are distinct, as provided by NIL-PAIRS-44-CHECK §4.
They remain distinct for all sufficiently small $\tau$ by continuity
at these sixteen points. One can take a common small box in the
signed target coordinates. In each of its strict sign regions the
inverse branches are real analytic, labeling each of the two sheets
by its square-root sign. An equality between two different shapes
has empty interior there, since it fails at the selected point.
This proves generic distinctness in every region, also on the
indicated four-dimensional slice. The same argument removes any
exact zero reciprocal position. The three regular continuations
exist even on the walls, where their shapes need not be distinct.

## 3. A common pair of boxes

For this part replace $\pi$ by $\delta>0$ with
$\pi=(\sigma^2-\delta^2)/4$. The two ordered roots are
$(\sigma+\delta)/2,(\sigma-\delta)/2$, with only this ordering
allowed. Make one more coordinate change, using the **nilpotent**
polynomial map even when the actual table will vary. In the
thirteen affine functions $l+vr$, replace the intercepts of
$x,\phi_3,\phi_2,\phi_1$ by the four nilpotent pure coefficients
of $\mathsf G$, in descending order. This is a global triangular
change with diagonal one. Indeed the pure degree-four term of
$V(v)$ is $x+y+vd$ where $d$ is the coefficient of $t$ in the
second polynomial $C$. Its intercept after reduction is
$l_x+l_y-\pi r_d$. Each of the next three coefficients acquires its
own indicated readout intercept with coefficient one. These four
coordinates define the box even after perturbation, whereas the
shape **counted** always uses the actual $\mathsf G$.

At $U^4=0$ take the finitely many centers constructed in
[NIL-COMPENSATION-44 §4](NIL-COMPENSATION-44.md), including the
original one. Their common central shape is
$G_\circ=t^5-t^4+t^3-t-1$. Take nested closed four-dimensional
cubes $B_{\rm in}\subset\operatorname{int} B_{\rm out}$ around its
four coefficients. One first chooses the outer cube in the
original shape neighborhood, then chooses the modified centers
sufficiently close to the original target to retain the three
regular continuations inside it. The inner cube can be chosen
arbitrarily small after that finite choice. All participating
branches in the smaller neighborhoods have central shape
$G_\circ$ at their respective modified centers. Restricting each
target neighborhood again keeps them in the interior of this same
inner cube and excludes the unselected clusters on its closure.
This is the nested-neighborhood argument of the cited proof, with
cubes in place of balls.

For each count $m$ select a general target $W_m$ in the corresponding
open set. We can stay off **all** the transition surfaces in both
neighborhoods and off the exceptional sets for shape collisions
and reciprocal zeros. In particular the outer cube has just the
finite list in (1) of NIL-COMPENSATION-44, all solutions are
regular and distinct in shape, and no solution is on either cube
boundary. For the last assertion the cubes and target neighborhoods
can be nested with strict slack as above. Alternatively shrink the
inner radius slightly after selecting the eleven targets, since
there are finitely many shapes and the required ones are interior.

Here it matters that this exhausts even potentially singular
solutions of the interpolated equations with distinct real
positions at those targets. The pure and lower solves are invertible
throughout the small target and shape neighborhoods. The upper
solve recovers a nonzero $\alpha$, so $k=0$ is impossible by
[NIL-SECANT-44-CHECK §4](NIL-SECANT-44-CHECK.md). Its argument uses
only the upper equations and therefore also applies at the
compensation example. The recovered line $x=A+Cv$ has
$A^2+C<0$, whence $1-4vx>0$ for all real $v$, including zero.
The fourth pivot stays nonzero by continuity of the recovered
parameters. The lower-position polynomial and the simple local
branches in NIL-COMPENSATION-44 §3 now give the exhaustive list.
There is no extra interpolation freedom because the positions are
distinct and all thirteen affine functions are fixed by their
two values.

Take, in the new coordinates,
$$
                 K_j=B_j\times[\eta,L]\times[-L,L]^{34},
                 \qquad j\in\{\mathrm{in},\mathrm{out}\},         \tag{2}
$$
with $\delta$ in the middle factor. Choose $L$ large and $\eta>0$
small enough that every point in the finite lists lies strictly
inside the relevant remaining intervals. At each selected target
the equations have only simple zeros in these boxes, with no
boundary zeros. The inverse function theorem continues each root
to nearby output and table data. To exclude further roots, remove
small open neighborhoods of the finitely many roots and take the
positive minimum of the residual norm on the compact remainder.
When a list is empty the same compactness argument applies to
the whole box. This proves stability of the exact counts,
the strict guards, and separation of the actual shapes.

## 4. Ordinary directions and bounded weights

For $Y_0+rP$ divide by $1+rP_{44}$ and substitute
$X-rP_{43}/(44(1+rP_{44}))$. The first-order perturbation of the
centered monic target is
$$
                 D=P-P_{44}Y_0-P_{43}Y_0'/44 .
$$
Let $D_i^{(3)}$ be its coefficient of $X^3t^i$, $0\le i\le9$.
The translation term involving $11t^{10}t'$ does not contribute
to these ten coefficients. The part from $e'$ contributes
$-P_{43}e_4/11$ at $i=0$ and must be retained. The map to these
ten entries is onto, as witnessed by $P=X^3t^i$ in this range.

Use the real scale
$$
               \tau^3=rD_9^{(3)}/4,\qquad
               W=4\sum_{i=0}^9 (D_i^{(3)}/D_9^{(3)}) t^i .
$$
For $P$ near $X^3 W_m(t)$ the denominator is separated from zero.
After dropping the free readouts the target in the slot basis
converges to $t^{11}+U^3W$. The first three layers change by
$O(|r|),O(|r|^{2/3}),O(|r|^{1/3})$ respectively. In the cubic
layer the Taylor remainder is $O(r^2)/\tau^3=O(|r|)$.
These are uniform on a small closed direction ball and hold for
both signs of $r$. Equation (1) and the stability just proved
give the count for all directions in a smaller open ball and a
common punctured interval. The same proof works on rescaling the
direction balls by any fixed positive factor.

All factors in the seven ordinary products can be constructed
with bounded raw weights on these sets. Indeed $X^2,X^4$ are the
first two products. Form $t,U,U^2$ by bounded readouts.
The recovery of $H,T$ divides only by a fourth pivot separated
from zero. The real splitting uses $1+\sqrt{1-4vx}\ge1$ in
its denominator. The inverse two-point interpolation divides
by $\delta\ge\eta$. First subtract the fixed $e$ in $1,X,X^2,X^4$. The four
remaining low target slots are bounded in the scaled basis by the
Taylor estimates above. The computed readout corrections in $1,t,U,U^2$ have
bounded coefficients. Reversing the normalizations costs bounded
weights as well.

For the ten-solution example the limiting degree-20 factors are
the different polynomials $G(t)$, because the terms involving
positive powers of $U$ vanish. Substitution of a fixed nonconstant
quartic is injective. The minimum pairwise distance in ordinary
coefficients therefore stays positive on shrinking the direction
ball and the interval. Choose such a direction ball strictly
inside the unit ball by positive rescaling. Its image under
$P\mapsto Y_0+rP$ occupies a fixed positive fraction of the
radius-$r$ ball in the 45 coefficients. The count statements for
the other ten choices also apply on such positive-volume sets.

All assertions transfer by fixed affine input changes and nonzero
output scaling, with $E$ interpreted in the centered coordinates.
No bound is asserted on programs for a whole ball. In particular
the [divergence on some weighted approaches](WEIGHTED-LIFTS.md)
at the monomial is compatible with these open sets of ordinary
directions.
