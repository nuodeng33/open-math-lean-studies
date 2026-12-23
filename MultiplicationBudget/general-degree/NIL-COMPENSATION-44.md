# Four transverse folds and every local count from zero through ten

Take the nilpotent seven-product target
$$
 t^{11}+U^3 W(t),\qquad W=4t^9+\sum_{i=0}^8 w_i t^i,\qquad U^4=0
$$
modulo the four free entries $1,t,U,U^2$. Use the chart of
[QUARTIC-DIRECTIONS-44](QUARTIC-DIRECTIONS-44.md), including its
reciprocal position from [NIL-SECANT-44](NIL-SECANT-44.md).
We count distinct **pure quintics** $G$ in its second factor,
with two distinct real projective positions, for regular solutions.
The four shape variables are $[t^4]G,\ldots,[t]G$ as before.
This statement is local in $G$ but puts no separate bounds on any
arm, position or other coefficient. In the local counting statements
a general target lies outside a proper algebraic subset of the nine
entries, within the specified open region. The corresponding usage
on five fixed upper entries or seven parameters is relative to
the indicated parameter space.

## Theorem

There are a real $W_\circ$, an open neighborhood $\mathcal O$ of it
in the nine lower cubic entries, and a fixed neighborhood $\mathcal B$
of $G_\circ=t^5-t^4+t^3-t-1$, with the following properties.

* Three individually regular solutions vary smoothly on **all** of
  $\mathcal O$ with their shapes in $\mathcal B$. In particular every
  target here is regularly attainable.
* Four smooth hypersurfaces in $\mathcal O$ pass through $W_\circ$
  with independent normal covectors there. After shrinking $\mathcal O$
  they may be taken as the first four coordinate hyperplanes.
  Denote the positive-side indicators by
  $\epsilon_0,\epsilon_1,\epsilon_2,\epsilon_3$ with the orientations
  specified below. For general $W$ in their complementary regions,
  the number of distinct shapes in $\mathcal B$ is exactly
  $$
          3+\epsilon_0+2(\epsilon_1+\epsilon_2+\epsilon_3).          \tag{1}
  $$
  Each of the sixteen sign combinations occurs on an open set.
  Thus **every count from three through ten** occurs on an open
  set arbitrarily close to $W_\circ$. These open sets may be chosen
  with all positions finite.
* The first hypersurface $\sigma^2=4\pi$ has dimension eight.
  Its points with $\sigma\ne0$ have repeated **finite** position
  $u=2/\sigma$. Its submanifold $\sigma=\pi=0$ of dimension seven
  gives the repeated position at infinity. On a relatively open
  dense subset of **that seven-dimensional submanifold** the
  nonzero finite Sylvester condition of NIL-SECANT-44 holds.
  For each such fold, the three continuing regular solutions
  in $\mathcal B$ lie outside the smaller shape neighborhood
  excluded on one side by that theorem.

**Corollary.** One can keep the central shape $G_\circ$ and use a **single
smaller shape neighborhood** for all counts from zero through ten,
by varying the central target slightly. For each $k=0,1,2,3$
one may arrange
$$
             \binom{k}{2}+\epsilon_0+2\sum_{i\in I}\epsilon_i,
             \qquad |I|=k,                                        \tag{1a}
$$
with independent signs, each time in a target neighborhood adapted
to that choice.
Here $I$ is a subset of the three finite roots. In particular $k=1$
gives $0,1,2,3$. **Even when this smaller count is zero**, the three
regular continuations in the original larger neighborhood remain.
For general targets in the zero region these have three distinct
shapes there.

We make no exclusion for shapes outside $\mathcal B$, and do not infer
that every general real cubic layer is attainable. The theorem gives
a setting where loss of a branch can be verified alongside actual
replacement by other shapes. It concerns a different choice of
interpolation line from [NIL-FIVE-44](NIL-FIVE-44.md), even though
the central pure quintic is the same.

## 1. Designing a multiple incidence

Retain the notation of NIL-SECANT-44. At $G_\circ$ the pure quotient
is $F=t^6+t^5-t^3+3t+4$. Choose the real root $Y_*$ of
$$
 68474599Y^3+43209863Y^2+58644168Y+154132926=0,\qquad
              -1.30164<Y_*<-1.30163.                               \tag{2}
$$
The polynomial of (2) is a nonzero rational multiple of the branch
cubic $\Phi$. It is irreducible by reduction modulo seven. The two
lower equations in reciprocal coordinates $v=1/u$ determine functions
$Y(v),z(v)$ with $Y(0)=Y_*$. Take the tangent line
$$
                  A=a-Y_*,\qquad C=-Y'(0),\qquad P=Au+C.
$$
Its lower position polynomial $p$ from (9) of NIL-SECANT-44 has
degree at most three because two positions coincide at infinity.
Direct rational interval evaluation gives $A^2+C<0$ and the signs
$$
\begin{array}{c|rrrrr}
  u & -5&-4&0&1&2\\ \hline
  p(u)&+&-&-&+&-
\end{array}
$$
with the unnormalized $p$. There are exactly three finite simple
roots, one in each of $(-5,-4),(0,1),(1,2)$. Write $w_i'=1/u_i$
for their reciprocal locations. All finite positions satisfy
$u^2-4P>0$ since $A^2+C<0$. The second lower row has a nonzero
linear pivot at each root by §5 below. Thus each actually satisfies
the two lower rows after solving for its remaining scalar.

For $v$ near zero let $L^{(0)}(v,t)$ denote the cubic layer of the
scaled mark in (5) of NIL-SECANT-44. Write $L_j(t)$ for its Taylor
coefficients at zero, so they already include division by $j!$.
For each of the three finite roots, (3) of that paper has an
invertible Jacobian in $Y,z$ by §5. Hence we have the three
corresponding analytic maps $L^{(i)}(v,t)$ for $v$ near $w_i'$.
Each map depends smoothly on the seven common parameters
$$
               \theta=(a,b,c,d,\alpha,\lambda,\ell)
$$
and is affine in the last three at fixed shape and position.

At the chosen shape the positive $t$ coefficients of
$L^{(i)}(w_i',t)$ coincide with those of $L_0+w_i'L_1$. Indeed the
positive entries of a scaled mark are affine in $v$ and $vP$, and
$vP=A+Cv$ is the tangent line. Impose the three remaining equations
$$
        [1]\big(L^{(i)}(w_i',t)-L_0-w_i'L_1\big)=0,\quad 1\le i\le3.
                                                                    \tag{3}
$$
This is a nonsingular linear system for $\alpha,\lambda,\ell$.
Its solution has $\alpha\ne0$ and $1+77\lambda/9\ne0$ by §5.
Take these values to complete $\theta_\circ$. Define $W_\circ$
by (7) of NIL-SECANT-44 with the interpolant $L_0+vL_1$.
In particular all three pairs of finite roots give this same output.

**Relation to the exclusion theorem.** At this special target the
finite cubics $p,n$ of (9) of NIL-SECANT-44 have three common roots.
Indeed $n$ is a scalar multiple of $p$, possibly zero. Their Sylvester
determinant vanishes. The local exclusion theorem with its nonzero
Sylvester hypothesis does not apply at this center. Its analytic
secant formula and the derivative test at the repeated root still
apply. Section 4 explains what happens when the hypothesis becomes
valid again.

## 2. The four maps with folds

Write
$$
 H_0=F-aG,\qquad
 V_\theta=\alpha(F_1G_2+F_2G_1)+2\lambda F_1G_1+
                r(\widehat g t+\ell)+s g .
$$
A secant through marks $L(v)$ and $\widetilde L(w)$ has output
$$
 B_1=\frac{L(v)-\widetilde L(w)}{v-w},\qquad
 B_0=L(v)-vB_1,\qquad W=H_0 B_0+G B_1+V_\theta .                    \tag{4}
$$
All derivatives used below are in coordinates $w_0,\ldots,w_8$.
The first seven columns of each derivative vary $\theta$ with the
specified positions held fixed. The full rank test reduces to this
nine-dimensional map by the lower pivots, as in §3 of NIL-SECANT-44.
In particular varying the positions freely uses their individual
implicit lower solutions. The tangent relation and (3) are imposed
only at the example, never as additional constraints on nearby maps.

**Pairs among the three finite positions.** At $(v,w)=(w_i',w_j')$,
$i\ne j$, the last two columns are
$$
       (G-wH_0)\frac{L'(v)-B_1}{v-w},\qquad
       (G-vH_0)\frac{\widetilde L'(w)-B_1}{w-v}.
$$
The three determinants are nonzero. This proves existence and
local uniqueness of the three regular branches throughout a
neighborhood of the central target.

**Two positions near infinity.** In the symmetric variables
$\sigma=v_1+v_2,\ \pi=v_1v_2$ the analytic secant derivative is
invertible at $(\theta_\circ,0,0)$. In addition to the first seven
columns it has $G L_2$ and $-H_0L_2-G L_3$. The local pair is
available precisely when $\sigma^2-4\pi>0$. It contributes one
unordered pair on this side, which defines $\epsilon_0=1$.
The last row of the inverse derivative is normal to the fold,
up to scaling.

**One position near infinity and one finite.** Now take
$L=L^{(0)},\ \widetilde L=L^{(i)}$, and evaluate at
$(v,w)=(0,w_i')$. Equations (3) including the positive slots give
$\widetilde L(w)=L_0+w L_1$. At fixed $\theta,w$ we have
$$
 B_1=L_1-v^2L_2/w+O(v^3),\qquad B_0=L_0+v^2 L_2+O(v^3).
$$
The $v$ derivative therefore vanishes. Replace its column by the
coefficient of $v^2$ in $W$. The last two columns of the resulting
matrix are
$$
                 (H_0-G/w)L_2,\qquad
                 G(\widetilde L'(w)-L_1)/w.                        \tag{5}
$$
All three augmented determinants are nonzero. This proves a simple
fold in each case. Indeed one can solve eight tangential rows for
$\theta,w$ as functions of the projected target and $v$. The first
derivatives of these solutions in $v$ vanish at the central point.
The remaining scalar equation has nonzero second derivative there
by (5) projected to the cokernel. The implicit function theorem
first locates its local extremum, then strict convexity or concavity
gives two regular solutions on one side and none on the other.
Equivalently one may use the Morse lemma with parameters.
We set $\epsilon_i=1$ on the two-solution side. A normal covector
is row eight of the inverse augmented matrix in the order
$(\theta,v,w)$, counting rows from one.

The four normals are independent by §5. Thus four signed defining
functions, with the signs just specified, can be completed to a local
target coordinate system. This proves the independence of the four
choices in (1). In fact the first four cubic coefficients $w_0$ through
$w_3$ alone can realize every sign combination locally while keeping
$w_4$ through $w_8$ fixed.

## 3. Exhaustion and distinctness

The twelve upper rows and the two lower matrices are invertible at
the center. Thus every nearby $W,G$ with a regular solution gives
nearby values of the other common parameters and of $A,C$, by the
linear solves. The case $k=0$ is ruled out for regular solutions
as in §5 of NIL-SECANT-44. The strict inequality $A^2+C<0$ persists.

Homogenize the lower polynomial $p$ to degree five. At the center it
has exactly the three simple finite roots of §1 and a double root
at infinity. By continuity every solution with nearby shape has
its two marks near these four locations. Each finite cluster has only
one candidate root. In the cluster at infinity the reciprocal variable
$z$ is bounded and tends to its required value by the nonzero linear
pivot and $x=A+Cv$. All roots under discussion therefore use the
implicit branches above. This leaves exactly the pair types of §2.
The local inverse and fold neighborhoods can be chosen simultaneously
in some fixed $\mathcal B,\mathcal O$, by first shrinking the shape
neighborhood for the exclusion of any other solutions and then the
target neighborhood for the existence of the described branches.
This proves the count for unordered **pairs** off the four hypersurfaces.

To see that distinct pairs give distinct shapes for general $W$,
hold the six variables of the shape and line $(a,b,c,d,A,C)$ fixed.
There are only finitely many candidate positions since the homogenized
$p$ stays nonzero. Use the remaining five linear variables of §1 of
NIL-FIVE-44, namely the intercept and slope of the scaled constant
cubic interpolant, followed by $\alpha,\lambda,\ell$.
Each selected root gives one affine equation in these five variables.

The five rows at the center, counted with the first derivative at
zero as the second row, are independent. The two rows at zero
recover the intercept and slope. Eliminating these leaves exactly (3).
Independence persists for every subset of distinct nearby roots.
When both selected roots tend to zero replace the second equation
by its divided difference with the first. This tends to the derivative
row, since the functions in §1 are jointly analytic. For just one
root tending to zero use the value row alone. The other root clusters
are simple and separated.

Two distinct pairs with one shape force at least three distinct
accepted positions because the upper solve uniquely recovers the common
line and the constant cubic interpolant. This gives a semialgebraic
incidence of dimension at most $6+5-3=8$. One may take all the local
neighborhoods in this argument semialgebraic, using simple isolated
polynomial roots and rational operations.
The case of one position exactly at infinity is also exceptional.
It imposes the additional equation $\Phi(a-A)=0$ on the six variables
of shape and line, before the two independent linear rows, giving
dimension at most $5+5-2=8$.

These exceptional images have proper Zariski closure. Indeed the
dimension of the Zariski closure of a semialgebraic set equals its
semialgebraic dimension. One can see the bound directly here by
splitting into finitely many choices of nonzero linear minors and
affine charts for the projective roots. On each piece the roots are
algebraic over the six shape and line variables, as $p$ is nonzero.
The independent linear equations then leave only two additional
free variables for triple incidence. In the infinity case $A$ is
algebraic over the four shape entries, leaving at most five shape
and line parameters and three free linear variables. Thus on every
component the nine outputs are algebraically dependent over the
constant field. Taking the product of the nonzero relations gives
a common polynomial exception. Removing this exception proves
(1) for **shapes** and gives open sets with only finite positions.
The earlier assertion on varying just four entries concerns the four
signs. The dimension argument uses the full nine-dimensional space.
One can also choose the upper five entries generically in a small
neighborhood and then vary only $w_0,\ldots,w_3$ to obtain all the
open counts in (1). Indeed the four-normal minor stays nonzero, so
all the sign regions persist on each of these nearby slices, and
the exceptional polynomial remains nonzero as a polynomial in
the four varying entries unless all its coefficients vanish at the
chosen upper entries. The latter condition is proper algebraic.

## 4. Replacement around nearby double-infinite folds

The real branch (2) persists for all seven parameters near
$\theta_\circ$. The symmetric chart is a local diffeomorphism, so
the double-infinite centers $\sigma=\pi=0$ form a seven-dimensional
family of outputs near $W_\circ$. The nonzero finite Sylvester
condition of NIL-SECANT-44 holds outside a proper algebraic subset
of the seven parameters, by its norm calculation on every cubic
branch. Its failure at the special center thus has no relative
interior. The resulting open dense set is relative to
$\sigma=\pi=0$. The exceptional image there has dimension at most
six even after Zariski closure, since the output coordinates are
algebraic over these parameters. This provides folds satisfying
the actual local exclusion theorem arbitrarily close to the
special center.

Fix one such nearby fold center. The small shape neighborhood in
NIL-SECANT-44 excludes all its regular solutions at the repeated
position and on the side $\sigma^2<4\pi$. But the three finite pairs of
§2 have ordinary nonsingular inverse maps on the larger neighborhood
$\mathcal O$. Their shapes at this nearby fold center must differ
from its repeated-position shape. One can therefore shrink the
excluded shape neighborhood and the local output neighborhood so
that the three finite branches stay outside the former and inside
$\mathcal B$ on both sides. They need not differ from each other at
the fold center. For general nearby outputs their shapes are distinct
by §3.

In particular the smaller exclusion neighborhood cannot be taken
uniformly down to the special center $W_\circ$. All three continuing
branches and the repeated-position construction tend to the same
shape $G_\circ$, where the finite Sylvester determinant is zero.
The fixed larger neighborhood and the smaller moving one serve
different quantifiers.

### Choosing exactly which finite roots survive

To prove the corollary fix $G_\circ$ and retain the double-infinite
position and its tangent line. The three finite lower roots stay
fixed too. The three left sides of (3) are independent affine
coordinates on $(\alpha,\lambda,\ell)$. Set the ones in $I$ to
zero and the others to arbitrarily small nonzero values.
The new center is given by the symmetric formula at
$\sigma=\pi=0$ with these modified parameters. It can be taken
inside $\mathcal O$.

At this new center, the unselected finite clusters fail the constant
cubic requirement. They still fail throughout a sufficiently small
neighborhood in both target and shape by continuity of the upper
solve and the simple finite roots. All selected clusters continue
to satisfy the tangent equation at the center. All ordinary pair
determinants and mixed fold tests required for those clusters persist
by openness. The same holds for the symmetric derivative and the
independence of the subset of normals. Thus the proof of §§2–3
inside this smaller neighborhood has $\binom{k}{2}$ ordinary finite
pairs, one symmetric pair test and $k$ mixed fold tests. The linear
independence argument for distinctness still applies to any selected
rows, giving (1a). The smaller neighborhoods can be chosen within
the original $\mathcal B,\mathcal O$. On a zero side, the original
three ordinary branches must use other shapes. There is no conflict
with (1), which continues to count shapes in the larger neighborhood.

To make the smaller shape neighborhood common, select the finitely
many modified centers first. Intersect their shape neighborhoods and
retain a ball about $G_\circ$ inside the intersection. For each
modified center, every participating branch has limiting shape
$G_\circ$. Thus the corresponding target neighborhood can be shrunk
to keep all participating shapes in this same ball. The exclusions
persist on the smaller ball. In particular the construction works
for every sufficiently small such ball with these centers fixed.
For a fixed ball the zero regions need not approach $W_\circ$
arbitrarily closely, because three regular branches start at
$G_\circ$ there.

## 5. Exact verification

Use [nil_compensation44.py](nil_compensation44.py) with
[nil_secant44.py](nil_secant44.py) and [nil_five44.py](nil_five44.py).
The script uses Python integers and rational polynomials from
`python-flint`. For the real checks it computes $z(0)$ modulo the
cubic (2) and
$$
 C=\frac{\partial_v(f+2jq/M)}{\Phi'(Y_*)}
$$
at $(0,Y_*,z(0))$. The partial derivative is obtained by the centered
difference at offsets $\pm1$, exact because the expression at fixed
$Y,z$ has degree at most two in $v$. For each sign in §1 reduce the
polynomial in $Y_*$ modulo (2). Bound the resulting quadratic by
adding the smaller endpoint values for the lower bound and the
larger for the upper bound term by term on the negative interval.
These are rational outward bounds.

For all nonvanishing checks reduce at the simple root $Y_*=52$ in
the field of 101 elements. The three finite roots reduce to
$15,75,97$. The upper determinant is 38 and the fourth pivot is 8.
The three-by-three determinant in (3) is 93 and
$(\alpha,\lambda,\ell)$ specializes to $(10,10,52)$.
The two-by-two lower determinants in the reciprocal charts at the
three finite roots are $90,90,26$. Here the first equation is
$f+2jq/M$ and the second is $q$.

The symmetric determinant is 85. In the indicated residue order the
three ordinary finite pair determinants are $59,84,62$, and the
three mixed augmented determinants are $27,87,9$. For the four
covectors specified in §2, in symmetric then mixed order, the minor
in columns $w_0,w_1,w_2,w_3$ is 20. These computations carry seven
first differentials, varying each of the four shape parameters and
three cubic parameters independently. The implicit $Y,z$ derivatives
at the finite roots use their two-by-two matrices. The columns for
the two positions use the displayed formulas in §2.

For clarity, the specialization is justified as follows. Work over
the number field of the chosen root of (2), localized at reduction
to 52. The implicit derivatives use the simple pivot there. One need
not invert the discriminant of the entire cubic modulo 101.
The three finite roots are used symmetrically. Their defining
polynomial has unit leading coefficient and three separate reductions,
and the low linear pivots and the split discriminants are units at
all three. Square the linear determinant to remove any ordering sign.
The solution of (3) is invariant under permutation of its equations.
The products of the finite determinants and the squared normal minor
are likewise symmetric, taking squares for ordering signs if necessary.
Consequently nonvanishing of these quantities in the specialization
proves the claimed nonvanishings in characteristic zero. This also
justifies the finite pivots in §1 without identifying individual
real roots with residues.

~~~text
python -B nil_compensation44.py
~~~

See the [replay](nil-compensation44-replay.txt).
