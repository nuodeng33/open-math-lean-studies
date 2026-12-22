# The eleven tilted families on a quartic line

Use [QUARTIC-COMPETITION](QUARTIC-COMPETITION.md). Write a centered monic target as
$N=X^{56}+\sum_{j=5}^{54}h_jX^j+A X^4+B X^3$ modulo $\Pi_2$.
Changing the final readout on its monic quartic gives a whole
line
$$
                      B=t A+c
$$
in the plane over $h$. Here $t$ is the cubic coefficient of
the quartic, after centering the output and using the same input
translation on every earlier register.

**Results.** Freeze the general high block and work over
$k=\overline{\mathbb C(h)}$. Each of the eleven tilted histories
gives curves of lines. Keep the distinct geometric components
$C_i$ in the dual plane of coordinates $(t,c)$, and write
$d_i$ for their degrees. There is no assumption that a new
history always gives a new component.

1. Every $C_i$ is nonlinear. The geometric splitting group
   of the **entire list of lines** through $(A,B)$ is
   $\prod_i S_{d_i}$. It stays the same with $B$ frozen
   and only $A$ varying. Equivalently adjoining all tilted
   line data does not affect **any** algebraic problem over
   the cubic coordinate $B$ with the high block fixed.
2. Even if over every line one supplies all its normalized
   tilted flags, the extra common subextension with problems
   over $k(B)$ is at most abelian. This holds for arbitrary
   finite algebraic data on the lines, independent of the
   final readout along a line.
3. In particular, giving **all** these flags does not lower
   the degree of a single ordered history-39 inverse. For
   its entire splitting field, §4 leaves at most three binary
   characters. The only possible finite horizontal ramification
   of a common subextension is at a point $(0,c)$ on a tilted
   dual curve. This last test includes points reached at infinity
   in program parameters. [The three wall exclusions](QUARTIC-WALLS39.md)
   subsequently eliminate all three characters.

At a real boundary the same curves describe the possible first
contacts in the quartic direction. Section 5 gives a dichotomy
between a simple envelope and a single straight support line,
allowing several programs on that line. The group assertions
are about algebraic functions and do not decide which lifts
are real.

## 1. Why these are curves and why none is linear

Fix one of
$$
                    32,45,47,48,49,52,53,54,55,56,57 .
$$
The normalized generic incidence of flag and output has
dimension 52 after omitting the three low readouts, and is
generically finite over the output by [EIGHT-FLAGS §6](EIGHT-FLAGS.md).
Keep the high block fixed and record the flag and $t,c$
instead of the flag and $A,B$. The removed scalar $A$ is
independently free. The same consecutive register spaces
realize every point of the line by a final readout adjustment.
Thus the remaining data have dimension one over $k$ on each
component contributing to a general target. The image in
$t,c$ has dimension one as well, since a fixed line cannot
supply general $A,B$. Its generic flag fibers are finite.
We may take projective closures and pass to normalized curves.
These assertions concern flags and do not count irrelevant
continuous choices of raw coefficients.

At a general point vary only $B$ and follow a local geometric
inverse. Both
$$
                        \partial_B t,\qquad \partial_B^2 t          \tag{1}
$$
are nonzero. The exact arithmetic is in §6. If a component
of $(t,c)$ were a line, substituting $c=B-tA$ into its linear
equation would give an affine expression for $t$ at fixed
general $A$. This contradicts (1). As the underlying raw chart
is irreducible, nonvanishing holds on every component after
extending the field of high parameters. Indeed the localized
nonzero functions are units in its function field, so remain
nonzero on each geometric generic component.

## 2. Independent line permutations with $B$ fixed

For clarity the following proof also works for any finite
collection of distinct irreducible nonlinear plane curves in
characteristic zero. The unconditioned product of symmetric
groups is the classical hyperplane section theorem, see
[Entin, Theorem 2](https://arxiv.org/pdf/1805.05454#page=3).
For the uniform position problem for a single projection see
[Pirola and Schlesinger](https://arxiv.org/pdf/math/0312375).
We give the argument for the specified projection to keep
track of inertia with additional flag data.

Use the fields $K=k(A,B)$ and $K^+=\overline{k(B)}(A)$.
One point of $C_i$ is chosen by intersection with
$c=B-At$. Two distinct points of $C_i$ over a general
$(A,B)$ form an irreducible ordered incidence as the pair
determines $A,B$ uniquely. Indeed, on a dense open in the
square of the curve the two slopes are different, and the
resulting map to $A,B$ has finite generic fibers. The line
group over $K$ is thus doubly transitive on each such list.
This also proves that any two different intersections from
that component are independent generic points over $k$.

A generic tangent to $C_i$ meets this curve with a single
simple tangency, and all other components transversely.
Here is a direct verification. Locally write $c=c(t)$,
using a separating coordinate at the general point. Then
$c''\ne0$ by nonlinearity in characteristic zero. Its dual
point in the target plane is
$$
           A=-c'(t),\qquad B=c(t)-t c'(t).                        \tag{2}
$$
The tangent slope of this dual curve is $t$ since
$dA/dt=-c''(t)$ and $dB/dt=-t c''(t)$. Thus at a smooth
general point of the dual curve one recovers $t$ and then $c$.
There cannot be another general point of tangency or a second
component with the same dual. The finitely many exceptional
points of the curves impose at most finitely many straight lines
in the target plane and can be avoided. In particular the
argument includes points on the line at infinity and any
specified finite branch sets of further coverings.

The inertia at (2) exchanges two intersections of this
component and fixes all others. Locally one has a double
root with nonzero second derivative and a transverse
constant term. The dual divisor dominates the $B$ axis
since $-t c''(t)\ne0$ generically. Thus the inertia survives
in the normal subgroup after passing from $K$ to $K^+$.
Indeed the valuation of the divisor is trivial on $k(B)$,
hence also on algebraic constants over this field, which
embed into the residue field. Inertia fixes them. By normality
and double transitivity all single-component transpositions
belong to this subgroup. This proves both product assertions.

## 3. What can be learned by adding all flags at once?

Allow a finite collection of covers of each normalized curve,
including the different flag realizations if a projected curve
is shared by several histories. Replace them jointly by one
connected Galois cover with group $W_i$ over $k(C_i)$, using
the compositum of their normal closures. At the $d_i$ points
of a general section take every lift of this cover.
In the total splitting field write $G$ for the group over
$K$ and $H$ for the subgroup after extension to $K^+$.
With choices of references in each fiber,
$$
            H\triangleleft G\ \le\
                   \prod_i (W_i^{d_i}\rtimes S_{d_i}).
$$
Each fiber of the Galois cover is a torsor. Its deck
transformations are defined over the curve, so the identifications
can be made with the same $W_i$ over every point of a given
component. Changing references conjugates the description.

We prove
$$
 G/H\ \simeq\ \text{a quotient of a subgroup of }
                              \prod_i W_i^{\rm ab}.               \tag{3}
$$
This assertion controls possible information shared with
the entire algebraic closure of the frozen field, not only
the separate added fields of individual histories.

Fix two points of one component in a general section. The
stabilizer fixing them individually in $G$ acts as all of
$W_i\times W_i$ on their lift fibers. In fact the field of
the two points over $K$ is the function field over $k$ of
the square of the curve by §2. The product of the two
connected covers is geometrically integral over $k$ and
gives exactly this group. Restriction from the full splitting
field is onto the resulting Galois group over the pair field.

The inertia of §2 is supported on two blocks, interchanging
them by inverse bijections, since the added covers are
unramified there and at all the untouched points of the
general tangent section. By conjugation in $G$ one obtains
such an interchange in $H$ for the specified two blocks.
Conjugating again by their stabilizer gives **all** choices
of the transport between the two lift fibers. The action on
the remaining blocks stays trivial. In particular $H$ contains
the pure transposition and every element
$$
                      (w,w^{-1}),\qquad w\in W_i,
$$
supported on those two blocks. This last statement does not
require commutativity. Multiplying the elements for $x,y$
and the inverse of the one for $xy$ gives
$(1,x^{-1}y^{-1}xy)$. Thus $H$ contains each individual
commutator subgroup and, after abelianization, the full
kernel of the sum on the blocks. This works already for two
blocks. Together with the pure permutations this proves (3).

There is a useful location test for finite ramification of
this common quotient. At the generic point of a line $B=b$
for $b\in k$, the moving section $c=b-At$ avoids all
singularities, points at infinity and branch points of
the added covers, except possibly points over $(0,b)$.
Indeed that is the sole point common to the pencil.
The section is transverse elsewhere by (2). Hence a
horizontal branch of even the whole enlarged field requires
a point of some $C_i$ with $t=0,c=b$. This is a necessary
condition and does not assert that a finite true program
occurs over that point.

## 4. Consequences for the horizontal inverse problem

A solution flag in a horizontal history is unchanged by
varying $A$ alone. Its coordinates are algebraic over
$k(B)$ since before adding back the free quartic there
are still only finitely many flags generically. In particular
the history-39 splitting group over $K$ is
$D_8\wr S_m$ with $m\ge53$, where $D_8$ has order eight.
Here one uses the geometric cubic-line theorem of
[LABEL-WALLS39](LABEL-WALLS39.md) and the independence of the four free
readouts. The full ordered field is included in $K^+$.

By §2 the extension giving all tilted lines is linearly
disjoint from this entire ordered problem. By (3) the loss
on giving all tilted **flags** can only be an abelian quotient
of $D_8\wr S_m$. Its abelianization is
$$
                        C_2\times C_2\times C_2 .
$$
Indeed conjugation identifies the images of the individual
$D_8$ factors, each with two binary characters, and there
is the sign of the permutation of blocks. Conversely the
two total characters and this sign are independent. The
commutator subgroup is transitive on blocks and acts transitively
on the ordered choices. To see the latter, any motion of
one block's labels can be compensated on a different block
by the inverse. Thus the degree of **one ordered inverse**
cannot fall, even if the whole eight-product tilted flag
list is supplied. The stronger [full splitting-field result](QUARTIC-WALLS39.md)
uses the three generating divisors of LABEL-WALLS39 and the
horizontal branch locations of §3. It also rules out single
horizontal support on those divisors at general high data.

**The particular twelve in a seven-to-eight transfer.**
On a general program of 39 let $D$ denote the outer twelve
after absorbing the last high readout. It has
$$
                     H_6=N_{54}-4D_{10}.
$$
By [INVERSE-JET](INVERSE-JET.md) this scalar generates the whole unlabelled
inverse field. Its degree $m$ is unchanged after supplying
all the competing tilted flags, even jointly. In fact the
entire single ordered inverse field is linearly disjoint from
their field by the degree calculation. In particular the list
of tilted flags cannot give a rational choice of the required
$D$, or even its tenth row. The same holds for an algebraic
choice of degree less than $m$. This does not obstruct a
real existence argument that makes no such algebraic selection.

## 5. A real first-contact consequence

For general real $h$, consider the tilted part $L_h$ alone
in [QUARTIC-COMPETITION](QUARTIC-COMPETITION.md). At general real $B$, every finite
endpoint of a missing interval on the quartic axis has
**one** supporting line in the closed family of generating
lines. Distinct programs or histories can still supply that
line. As $B$ varies locally the endpoints have just two types.

* The supporting line stays fixed, possibly vertical in the
  $(A,B)$ plane. The endpoint $A$ is affine in $B$.
* It is an ordinary tangency to a smooth dual curve. Here the
  endpoint is the envelope (2), with $t\ne0$ finite. Along
  the boundary
  $$
                    \frac{dA}{dB}=\frac1t,\qquad
                    \frac{d^2A}{dB^2}=\frac{1}{t^3 c''(t)}\ne0 .   \tag{4}
  $$
  On the covered side two nearby true lines coalesce with
  separation of their slopes of exact square-root order
  in the quartic displacement at fixed $B$.

For the proof retain the line data projectively and take
the joint closure with the high block before restricting it.
The real line incidence before closure has dimension at most
$\dim h+1$, since adding the last free readout back adds one
dimension and the full incidence has dimension at most
$\dim h+2$. The real frontier has smaller dimension, so at
a general high block it contributes only finitely many extra
lines. Likewise exceptional algebraic strata of the projected
curves contribute at most finitely many points, after removing
exceptional high blocks. One can see this by taking the
closures of the generic line incidences and their lower
dimensional exceptional loci, then applying the fiber
dimension theorem. The same argument treats intersections
of distinct geometric components. All finite exceptions can
be retained as possible supporting lines.

Split the remaining real semialgebraic one-dimensional pieces
into open arcs, removing endpoints, singularities and finitely
many additional points where the slope is infinite or a local
slope coordinate fails. Remove also the zeros of $t,c''$.
These exclusions are finite by nonlinearity and the generic
tangent calculation. On the arcs all the indicated lines are
attained and $c$ is a smooth algebraic function of $t$.
At a boundary point on an arc, varying $t$ in $B=At+c(t)$
cannot have nonzero first derivative at fixed $A$.
Otherwise a whole neighborhood would be covered.
The derivative vanishes precisely at (2).

Thus all boundary points are on finitely many straight lines
and dual curves. For general $B$ avoid horizontal exceptional
lines, singular and intersection points, and the finitely
many critical values of the projection of the curved pieces.
At the remaining points the supporting line is unique. A
straight piece and a curved piece cannot coincide, and on a
curved piece (2) recovers the line from its tangent. Local
persistence of each endpoint on its piece follows by splitting
the semialgebraic boundary into arcs once more. Formula (4)
follows by differentiation. For fixed $B$, the function
$A=(B-c(t))/t$ has zero derivative and second derivative
$-c''(t)/t$ at tangency, proving the real separation estimate.

For a general $h,B$ admitting a missing point for the joint
dominant union, the horizontal lists miss the whole line
of $A$ values. The same endpoint alternatives apply to this
full dominant test. The [smooth-wall argument](LOW-NORMAL-SELECTION.md)
handles the relation to the original thin families. The
two alternatives concern supporting **readout lines**.
Neither is a determination of the real count away from them.

## 6. Exact checks for the competing histories

[quartic_monodromy.py](quartic_monodromy.py) uses the raw ordered map $f$ of
[prefix_56.py](prefix_56.py) with seed 42 changed to 9929 at the fifth
product. Keep the original 57 output coefficients to calculate
the derivative. Select the first 57 independent Jacobian columns,
write $R$ for their inverse inserted into the full row list
with the other coordinates zero, and set
$$
     v=R e_3,\qquad w=-R D^2 f(v,v).
$$
These are the first and second parameter derivatives along
the output change $f+sX^3$, with the unused parameters held
fixed. The uncentered slope is linear in the two raw quartic
inputs. Its centering correction $f_{55}/(14 f_{56})$ is fixed
under this motion. The output scaling and translation take the
perturbation to a nonzero multiple of the centered cubic
modulo $\Pi_2$. The two slope derivatives therefore check (1)
up to nonzero factors.

For the second derivative take the linear term in
$Df(z+sv)v$. The interpolation degree bound allows a linear
coefficient multiplying any lower left register and a quadratic
coefficient on the right, including the forced correction at a
repeated degree. Add operand bounds when multiplying and take
the maximum on subtraction. Add one for the final readout and
subtract one for the derivative. The bounds are at most 72
and all points used are distinct modulo 1009. See
[quartic-monodromy-replay.txt](quartic-monodromy-replay.txt). The nonsingular minors and
two nonzero entries in each case prove nonvanishing over
characteristic zero. No real signs are inferred from reduction.
