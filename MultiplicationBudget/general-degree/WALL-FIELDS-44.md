# Which bounded weak limits can bound a gap at degree 44?

Work only with the real seven-product problem. Make the target monic,
center it and retain the 39 coefficients
$$
 I=\{3\}\cup\{5,\ldots,42\},\qquad w_i=44-i .
$$
Write $K$ for the closure of this ordinary polar image with real inputs
and positive spacing. By [the dominant history](SEVEN-FLAG.md) and
[the classification](SYNTHESIS.md), the existence of an open gap
for seven products is equivalent to $K\ne\mathbb R^{39}$. The four
rows $0,1,2,4$ are free. A general boundary point below means that
we discard sets of dimension at most 37 in this 39-space. No claim
is made that the boundary has dimension 38 or is nonempty.

**Theorem.** Suppose an ordinary sequence approaches a general
boundary point of $K$, with the centered octic $H$, quartic $L$,
and monic terminal factors $F,G$ bounded, and $h$ bounded away
from zero, in the notation of §1. After passage to a subsequence,
one of the following holds.

| Type | Necessary limit of the two product positions and their inputs |
| --- | --- |
| Fold | A finite critical point with two distinct finite positions |
| D | Two finite positions coalesce at the same ordinary unordered input pair |
| X or S | At one of two distinct finite positions the input difference diverges toward $X$ or $X^2$ |
| Q1 or Q2 | At one or both distinct finite positions it diverges toward $L+(uX^2+vX)/2$, necessarily with $uv=2h$ |

In Q2 two explicit quantities $k_1,k_2$ must have the same nonzero
sign. In either Q type the prefix satisfies
$h=-11h_*/3$, where $h_*=(11Y_{39}-10Y_{42}Y_{41})/44$.
The six listed types each have an irreducible algebraic image closure of
dimension 38. We do not assert that any has an exposed real boundary.
In particular, a position tending to infinity and coalescence at
**different** unordered input pairs are both excluded. The latter
exclusion includes coalescence on the zero of the first square
coordinate. Five local charts cross these configurations with real
programs on each side. The points at zero parameter are interior
to the closure, even when the displayed limit formula requires
division by zero in the original program.

There is also a constraint on normalization by changing the target.
On any one of the six hypersurfaces every tangent polynomial vector
field of ordinary degree at most two has the form
$$
                   V(Y)=a(Y)(w_iY_i)_{i\in I},
                   \qquad \deg a\le1.                             \tag{1}
$$
Consequently an infinitesimal affine or projective target change
that lifts differentiably through the ordinary polar program at
all its simple real folds must be a constant weighted dilation.
This last statement needs no hypothesis about gaps or limiting
sequences. A version for symmetries of the actual closed image,
conditional on a dimension-38 patch as above, is in §8.

## 1. Positions and independent coordinates

Use [the weak chart](MARKED-CURVE.md) and [the square basis](PENCIL-44.md).
Take $L=X^4+lX^2+mX$, and a monic octic $H$ with $H_7=H_0=0$.
Set
$$
 \begin{aligned}
 u&=H_6-2l,\quad v=H_5-2m,\quad
 h=H_3-mH_6-lH_5+2lm,\quad j=uv-2h,\\
 T&=HL,\qquad D=(H,L,X^2,X),\qquad V=(T,D,1).
 \end{aligned}
$$
The eight prefix variables include $u,v,h$ as independent
coordinates, with $h\ne0$. Use the six classes
$(H^2,HX^2,HX,LX^2,LX,X^3)$ modulo the span of $V$, writing $[M]$
for their linear combination. The square of a list on $D$ has
classes
$$
 q(r,s,x,y)=(r^2,2rx,2ry,2sx-us^2,2sy-vs^2,2xy-hs^2).
$$
Write
$$
 \begin{aligned}
 F&=T^2+TP+[M]+f,\qquad G=TR+[N]+g,\qquad
 Y=FG+w,\\
 S(\lambda)&=q(P+\lambda R)-4(M+\lambda N)
               =U+\lambda W+\lambda^2q(R).
 \end{aligned}
$$
Here $P,R$ are on $D$, $R=(1,f_0,g_0,j_0)$, $f,g$ on $V$,
and $w$ on $(T,H)$. Thus $U,W$ are independent six-vectors.
A position $\lambda$ with $S(\lambda)=q(z)$ gives the product
of $T+(P+\lambda R+z)/2$ and $T+(P+\lambda R-z)/2$
modulo $V$. Two distinct real positions with real lifts give the
program by interpolation, and independent negations of the differences
$z$ just exchange operands. At bounded weak data all coordinates
above stay bounded by the basis test at $h\ne0$. The last two
readout entries are recovered by triangular subtraction.

Before marking, the total dimension is $8+7+12+14=41$.
At two distinct finite positions, their two values of $S$ replace
$U,W$ freely. With both positions the dimension is 43, so we can
discard limiting data of codimension at least six. At a single finite
position $\ell$ use $S(\ell),S'(\ell)$ instead. The dimension is
42, so codimension at least five suffices. With both positions
at infinity we discard codimension at least four. All these counts
use the **limiting** data. Their later projection to $Y$ cannot
increase dimension. In each dimension-38 chart below, once the
Jacobian of the full 39-parameter chart at the limiting face is
nonzero somewhere, the bad part on that face itself has dimension at
most 37. The parametrizations are rational on open subsets of affine
space. These arguments discard subsets contained in proper algebraic
sets of the stated dimensions and apply simultaneously to the real
choices at the target.

## 2. The three divergent input limits at a finite position

Write $S=(p,a,b,c,d,e)$ and $k=2e-ud-vc$. For an unbounded
lift, $r$ stays bounded. If $s$ diverges, write
$\eta=s^{-2}$ and $A=rs$. Solving for $x,y$ gives
$$
 j=\eta k-\eta^2cd,\qquad
 p=\eta A^2,\qquad a=A(u+\eta c),\qquad b=A(v+\eta d).               \tag{2}
$$
Indeed $2x=us+c/s,\ 2y=vs+d/s$. At the limit $j=0$, so
$u,v\ne0$ since $h\ne0$, and $A$ stays bounded. This is type Q.
Conversely (2) gives real lifts when $\eta>0$.

If $s$ stays bounded then $xy$ stays bounded. At $|x|\to\infty$,
$r,s,y=O(1/|x|)$. Put $\eta=x^{-2}$ and $(A,B,C)=(rx,sx,xy)$.
The six coordinates are
$$
 (\eta A^2,2A,2\eta AC,2B-u\eta B^2,\eta(2BC-vB^2),2C-h\eta B^2).
                                                                    \tag{3}
$$
This is type S. Type X interchanges $x,y$ and at the same time
$u,v$, $a,b$ and $c,d$. This proves exhaustion, after passing to
limits of the bounded parameters. The same identities in a corrected
model occur in [RAY-ESCAPE-7](RAY-ESCAPE-7.md).

At distinct finite positions an ordinary finite lift costs at least
two conditions, X or S costs three and Q costs two plus $j=0$.
Only Q can share a condition between two escapes. This gives exactly
the listed possibilities. Finite ordinary data with positive spacing
give an interior point unless critical, in which case
[SEVEN-GENERIC-FIBER](SEVEN-GENERIC-FIBER.md) gives the Fold
hypersurface at $h\ne0$.

For X and S one may use [the escaping input chart](SIGNATURE.md)
with $I_0=X$ or $X^2$ respectively. In it the square correction to
the first mean $M_0$ is
$$
  M_0^2-2I_0 C_0-\tau C_0^2,\qquad
  C_0\in\langle H,X^4,I_1\rangle,\quad
  \{I_0,I_1\}=\{X,X^2\}.
$$
For $\tau>0$ the omitted term $-I_0^2/\tau$ is in $V$.
The other product is $(M_0+tR)^2-N_0^2$, $t\ne0$, with the
remaining coordinates as in SIGNATURE. This covers all limiting
classes in (3) and its X version at $\tau=0$, since $I_0 C_0$
spans precisely those classes, up to the harmless factor 8 in the
square test. The first position can be chosen as the origin in
the pencil and the second fixes $2t$. The shifts in $V$ are free.
For S one uses the $X^4$ basis entry in $C_0$, which has the same
span of product classes as the $L$ entry after including $I_1$.
The full Jacobians at the two faces are generically invertible by §9.

For Q1 choose the second position ordinary. At the first use
$\eta,A,c,d,e$ from (2), determining $j$ and thus $h$. For Q2
use the same first choice, $\eta_2=t\eta$ and free $A_2,c_2,d_2,t$,
where
$$
               k_2=(k-\eta cd+\eta t^2 c_2d_2)/t .
$$
This determines $e_2$. In both charts the positions are independent
and $S$ at the positions determines $U,W$. At a Q limit, $k=0$
costs an extra condition and is discarded at the present dimension.
In Q2 equation (2) therefore forces $\eta_2/\eta\to k_1/k_2>0$
and supplies all these limits. The Q1 and Q2 faces use $\eta=0$.
At positive $\eta$, and $t>0$ in Q2, both products are real.
The top three drops give $h=7uv/11+h_*$ as in
[SEVEN-ENDS](SEVEN-ENDS.md), so $j=0$ yields the stated sign
restriction.

## 3. Positions escaping to infinity

Put $x=1/\lambda$ for a distant position. A lift rescales to
$\tilde z=xz$, satisfying
$$
         q(\tilde z)=q(R)+xW+x^2 U .                               \tag{4}
$$
The first coordinate tends to one, so after input exchange
$\tilde r\to1$, and the third and fourth lift coordinates converge to
$g_0,j_0$. The last square entry and $h\ne0$ bound $\tilde s$.
At the limit $q(\tilde z)=q(R)$ forces $\tilde z=R$, except
that for $g_0=j_0=0$ the value $(1,-f_0,0,0)$ is possible too.

**Two infinite positions.** If $(g_0,j_0)\ne(0,0)$ the square map
is immersive at $R$. Choose two smooth analytic normal equations
for its local image. Both vanish on the right of (4) at
$0,x_1,x_2$. At the limit their first and second derivatives vanish
by Rolle's theorem. These impose two independent conditions on $W$
and two more on $U$.

If $g_0=j_0=0$ the same use of two derivatives can be made without
choosing a sheet. Write the right side of (4) as $(p,a,b,c,d,e)$
and set
$$
 B=(a,b)/(2\sqrt p),\qquad
 C=(2B_1B_2-e)/h,\qquad A=(c,d)+(u,v)C.
$$
For each of the three arguments $0,x_1,x_2$ the equations
$A_i^2=4CB_i^2$ hold. All functions are analytic near zero with
continuous derivatives along the convergent sequence. In the limit
$A(0)=B(0)=0$ and $C(0)=f_0^2$, so
$(A_i'(0))^2=4f_0^2(B_i'(0))^2$ for $i=1,2$. These are two
additional conditions since $W_4,W_5$ in one-based indexing enter
the respective $A_i'(0)$ with coefficient one and do not enter
$B_i'(0)$ or $C'(0)$. Including $g_0=j_0=0$, this again costs four.

**One infinite position.** If $(g_0,j_0)\ne(0,0)$, (4) requires
$W\in\operatorname{im}Dq_R$ by the first derivative argument.
Otherwise the two costs $g_0=j_0=0$ already apply. At the remaining
finite position $\ell$, $S(\ell)$ is free through $U$ for fixed
$W$. The cost there is at least two, and at least three in each
input escape case including Q. Together with the two at infinity
an escape would thus cost at least five in a 42-dimensional list.
We can also discard $f_0=g_0=j_0=0$.

Both remaining cases are crossed by using $x$ of either sign.
Hold a finite ordinary difference $z$ at $\ell$. Write
$$
  Z=q(z)-\ell^2 q(R),\qquad D_x=(q(\tilde z)-q(R))/x,\qquad
  W=(D_x-xZ)/(1-x\ell),\qquad U=Z-\ell W .                         \tag{5}
$$
In chart I use $\tilde z=R+x a$ with $a$ a free four-vector.
The limiting $D_0=Dq_R a$ covers the prescribed tangency.
In chart J put
$$
 R=(1,f_0,xg,xj'),\qquad \tilde z=(1,-f_0,0,0)+x a.
$$
Here $D_0$ is a free six-vector. Its first, second, third and last
entries recover $a_1,a_3-g,a_4-j',a_2$ with respective nonzero
coefficients $2,2,2,2hf_0$, using one-based indices. The other
two then recover $a_3+g,a_4+j'$ with coefficient $-2f_0$.
Thus chart J covers the whole second limiting family, without any
supposed bound on the relative rates at which $g_0,j_0$ vanish.
Both formulas for $D_x$ are regular through $x=0$ by quadratic expansion.

## 4. Two coalescing finite positions with bounded differences

Write the positions as $\ell+\rho,\ell$ with $\rho\to0$. For each
varying pencil the exact divided difference of its two values is
$W+(2\ell+\rho)q(R)$, hence it tends to $S'(\ell)$.
Use $S(\ell)=(p,a,b,c,d,e)$ for the limiting value.

First suppose that the limiting lifts agree after exchange and
$Dq$ has full column rank there. Then $S'(\ell)$ belongs to its
image, by a local analytic inverse onto the image. These are the D
limits. Indeed the two lifts differ by $O(\rho)$, so their sum
divided by 4 and difference divided by $\rho$ stay bounded, giving
the two polar difference lists of [SEVEN-SPACING](SEVEN-SPACING.md).
The means, spacing square $\rho^2/16$ and all old shifts now stay
bounded by recovery. This includes $p=0$ when the rank holds.

**Nonzero first coordinate.** At $r\ne0$ the first three coordinates
of $q$ recover $r,x,y$ up to common sign. A rank loss requires
$s=x=y=0$ because $h\ne0$. Its image costs five conditions. Two
different lifts require $x=y=0$ and opposite nonzero values of $s$.
These limits cost four, with $S'(\ell)$ unrestricted. Use chart A,
where $a_i$ below are independent of the square entry $a$.
$$
 \begin{aligned}
 z_1&=(r,s,0,0)+\rho (a_1,a_2,a_3,a_4),\\
 z_2&=(r,-s,0,0)+\rho (0,0,b_3,b_4).
 \end{aligned}
$$
The limiting divided difference determines all six increments.
It recovers $a_1,a_2$ from the first and last entries via $2r,-2hs$,
the two differences $a_i-b_i$ from entries two and three and the sums
from entries four and five, using $rs\ne0$.

**Zero first coordinate.** Here $p=a=b=0$. When $s=0$ also
$c=d=0$, a cost of five. For $s\ne0$ write
$$
 x=(us+c/s)/2,\quad y=(vs+d/s)/2,\qquad
                  j s^4-ks^2+cd=0.                              \tag{6}
$$
On $vc-ud\ne0$ and $s\ne0$, any merging pair of such lifts has
$p'(\ell)=0$, including when the lifts agree. To see this, use the
varying data of the two positions. The matrix with columns
$(u,v)$ and $(c_i,d_i)$ is uniformly invertible, with the two
matrices differing by $O(\rho)$. Its inverse applied to $(a_i,b_i)$
gives $(r_i s_i,r_i/s_i)$. Both products tend to zero here and
their differences are $O(\rho)$. Hence the difference of their
products $p_i=r_i^2$ is $o(\rho)$.

We can now dispense with all but the simple nonzero roots in (6).
Indeed $p=a=b=0$ has already cost three. When $vc-ud\ne0$,
$p'(\ell)=0$ is a fourth condition. The vanishing of any of
$u,v,c,d,j,k^2-4jcd$ costs at least one more. When $vc-ud=0$,
that equality replaces the fourth condition. The locus $u=v=0$
is already too small. On the rest, the vectors $(c,d)$ and
$(u,v)$ are proportional, and a further vanishing among
$u,v,c,d,j,k^2-4jcd$ still costs at least one more condition
(use the free $e$ for the discriminant). A remaining lift is
regular. The three lower entries determine $s,x,y$ locally by (6).
The variation of $r$ is detected by $a,b$ since $x=y=0$ would be
an extra condition on $(c,d,e)$. More explicitly such a lift
requires $(c,d,e)=(-u,-v,-h)s^2$. Thus if the lifts agree it
suffices to use D.

Write the two different lifts at zero first coordinate as
$$
 B(s)=(0,s,x_s,y_s),\quad
 (x_s,y_s)=\tfrac12(us+c/s,vs+d/s)
$$
and $B(t)$ similarly. Choose $s,t$ nonzero with $s^2\ne t^2$.
Then $cd=js^2t^2$ by (6) and
$2e=ud+vc+j(s^2+t^2)$. Conversely the parameters reconstruct
the lower triple.

**Chart B.** For $vc-ud\ne0$ put $d=js^2t^2/c$ and take
$$
              z_1=B(s)+\rho(A,n_1,n_2,n_3),\qquad
              z_2=B(t)+\rho(B,0,0,0).
$$
The limiting divided difference has first entry zero as required.
The next two entries recover $A,B$ since the determinant of
$(x_s,y_s),(x_t,y_t)$ is nonzero by $vc-ud\ne0$ and $s^2\ne t^2$.
The last three recover $n_1,n_2,n_3$ by the regularity just proved.

**Chart B0.** When $vc-ud=0$ we must allow $p'(\ell)\ne0$.
Vanishing is now an extra condition and can be discarded.
Use a signed parameter $\epsilon$ and set
$$
 \begin{gathered}
 \rho=\epsilon^2 b_0,\quad d=vc/u+\epsilon D_0,\quad
 j=cd/(s^2t^2),\quad h=(uv-j)/2,\qquad
 \beta=x_t/x_s,\\
 z_1=B(s)+(\epsilon\beta+\epsilon^2 A,0,0,0)
                 +\rho(0,n_1,n_2,n_3),\qquad
 z_2=B(t)+(\epsilon,0,0,0).
 \end{gathered}
$$
Here $B$ uses the moving $d$, and the octic entry $H_3$ is recovered
from $h$. At $\epsilon=0$, $x_s,x_t$ are nonzero since otherwise
the corresponding $y$ also vanishes. Moreover
$$
        4(x_s^2-x_t^2)=(s^2-t^2)(u^2-c^2/(s^2t^2))\ne0,
$$
since the second factor is $2uh/v$. The divided difference of $q$
has a removable singularity. Its first three limiting entries are
$$
 \frac{\beta^2-1}{b_0},\qquad
 \frac{2x_s A}{b_0},\qquad
 \frac{2y_s A+D_0(\beta/s-1/t)}{b_0}.
$$
This follows by subtracting before division and using
$2y_s=2v x_s/u+\epsilon D_0/s$. The coefficient $\beta/s-1/t$
is nonzero since $t x_t-s x_s=u(t^2-s^2)/2$. Thus the entries
recover $b_0,A,D_0$, with $b_0\ne0$, and the other three recover
the $n_i$ as before. Here the spacing has the same sign on both
sides. It is $\epsilon$ itself which crosses zero.

In A, B and B0 recover $U,W$ by interpolation, namely
$$
 W=(q(z_1)-q(z_2))/\rho-(2\ell+\rho)q(R),\qquad
 U=q(z_2)-\ell W-\ell^2 q(R).
$$
We only need the limiting values, with the prescribed $S'(\ell)$.
The formulas cover them irrespective of how fast other coordinates
in the approaching programs have varied. No differentiability of
those programs at the limit has been assumed.

## 5. Why merging positions cannot also have diverging inputs

Only codimension at most four in the single-position list can
matter. We give the extra constraints here. Estimates with
$O(\rho)$ mean $O(|\rho|)$, and the two square values always
differ by $O(\rho)$ in every entry.

* **Two X escapes.** The common limit has $p=a=c=0$ by (3)
  with entries interchanged. On the X chart the variables
  $(A,B,C,\eta)$ are regular local coordinates in the image near
  $\eta=0$ except possibly when $A=0$ and $2BC-uB^2=0$. Indeed
  $b,d,e$ recover the first three at the face and $\eta$ is
  detected by $p$ or $c$. The exception costs two additional
  conditions since $d,e$ determine $B,C$ on the face. Otherwise
  $S'(\ell)$ is tangent to this four-dimensional image, which
  again costs two. The same proof applies to S. An X and an S
  already require $p=a=b=c=d=0$.
* **X and a finite lift.** The common limit has $p=a=b=c=0$.
  We may assume $u\ne0$ and $s\ne0$ at the finite lift,
  since otherwise another condition holds (if $s=0$ then $d=0$).
  Thus $x=us/2\ne0$ there. In the X chart $a=\eta b C$,
  while at the finite lift $a=2rx$ and $b=2ry$. Hence
  $|r|\le O(|\rho|)+o(1)|r|$, giving $r=O(\rho)$ and $b=O(\rho)$
  on both sides. Both first entries are $O(\rho^2)$, which adds
  $p'(\ell)=0$. Interchange X and S with $u,v$ interchanged.
* **Q with X or S.** Use $j=0$, $p=0$, $va-ub=0$ and
  $u,v\ne0$. For X we also have $a=c=0$, for S we have
  $b=d=0$. In either case the cost is five.
* **Q with a finite lift.** The common limit has $j=p=a=b=0$.
  We may assume $s\ne0$ at the finite lift and $vc-ud\ne0$.
  Its vector $(x,y)$ is then independent of $(u,v)$. Comparing
  $(2rx,2ry)$ with $A(u+\eta c,v+\eta d)$ gives
  $r,A=O(\rho)$. Again $p'(\ell)=0$.
* **Two Q escapes.** Besides $j=p=va-ub=0$, first assume $k\ne0$.
  The first equation of (2) solves for $\eta$ as a smooth function
  of $j,c,d,e,u,v$, and then $a$ determines $A$. The resulting
  formulas for $p,b$ prescribe two entries of $S'(\ell)$ in terms
  of the others, since all prefix coordinates are shared at the two
  positions of each pencil. If $k=0$ we have already paid four
  conditions. Discard $A=0$ as one more. Now $p,a$ recover
  $\eta,A$ at fixed $c,u$ by (2), so $b$ still gives an extra
  derivative constraint.

This completes the finite and infinite case list.

## 6. A two-sided real inverse and its scope

For the charts I, J, A, B and B0, count the 39 parameters
as in §9. At zero transverse coordinate their images contain
the corresponding possible limits by §§3–4. The original
polynomial output is regular through zero by (5) and the
divided difference formulas. For either sign off zero we have
two distinct finite positions with actual real lifts, so the
output belongs to $K$. The entire face also belongs to $K$
by continuity. The nonzero Jacobian tests of §9 and the inverse
function theorem give interior to $K$ at the image of every
regular point of the face. The exceptional part of the face
has dimension at most 37, including after projection. This
excludes all five types from a general boundary point.

For D, X, S, Q1 and Q2 the transverse coordinates are respectively
$\kappa,\tau,\tau,\eta,\eta$, with positivity needed for the displayed
construction. At regular points these charts give one side of each
candidate face. The Jacobian checks imply rank 38 on the face,
so its rational image closure is an irreducible hypersurface.
This argument gives no exclusion of competing programs on the
other side. As usual the Fold case uses the horizontal critical
divisor of [CRITICAL-WALLS](CRITICAL-WALLS.md), with generic fold
points and no other finite critical factor on $h\ne0$ by
[SEVEN-GENERIC-FIBER](SEVEN-GENERIC-FIBER.md).

## 7. The degree-two tangent test

Let $B$ be any one of the six complex hypersurfaces just listed.
All six are invariant under the dilations
$Y_i\mapsto t^{w_i}Y_i$, $t\ne0$. This follows directly
by rescaling the ingredients by their degrees. For example
$(u,v,h)$ scale with weights $(2,3,5)$, a finite position has
weight 4, and the difference coordinates have weights
$(4,8,10,11)$. The condition $j=0$ and each input escape type
are preserved. Invariance over positive real scales suffices by
algebraic continuation.

The Euler field $E=(w_i Y_i)_i$ is tangent. For a monomial field
$Y^\alpha\partial_{Y_i}$ assign weight
$\sum_j\alpha_j w_j-w_i$. Every weight part of a tangent vector
field is separately tangent, by conjugating under all dilations
and comparing Laurent coefficients. Thus all degree-at-most-two
fields can be tested in blocks. At a parametrized point with
conormal $n$, each tangent field gives a homogeneous linear equation
on its coefficients with entries
$$
                            n_iY^\alpha.                           \tag{7}
$$
For D, X, S, Q1 and Q2 the conormal is the row of the inverse
Jacobian recovering the transverse variable at its zero. For Fold
it spans the left kernel of the coefficient Jacobian. The equations
hold identically on the respective parametrizations, since they
hold at smooth general image points where the restricted derivative
has rank 38. In particular after clearing denominators one may
test them even over exceptional image points with the indicated
Jacobian rank. For Fold the identity uses the adjugate of the
coefficient Jacobian on $h\ne0$ and its unique horizontal divisor.

In each case §9 gives lower bounds on the ranks over characteristic
zero. For each weight block the kernel has dimension at most one
when its weight is in $\{0\}\cup\{w_i\}$ and zero otherwise.
The fields $E,Y_iE$ attain all these bounds, proving (1).
The assertion holds over the reals by restriction.

## 8. Consequences for changes of the target

Suppose that a polynomial velocity $V$ of degree at most two
can be lifted through the ordinary polar chart at every simple real
fold with $\kappa>0$ and $h\ne0$. For this it suffices at each
point to have a differentiable path of program coefficients through
that point giving velocity $V$ in the output. There need be no
consistency of the lifts across points. Then $V$ is tangent to the
Fold hypersurface. Indeed a nonempty relatively open real fold patch
exists by [CRITICAL-WALLS](CRITICAL-WALLS.md) and is Zariski dense
in the irreducible complex Fold hypersurface. Hence (1) applies.
For an affine velocity $a$ must be constant. For a projective
velocity the quadratic part must have the form $b(Y)Y$ with $b$
linear. Comparing with (1) and using two distinct weights shows
$b=0$ and $a$ constant.

There is a conditional consequence without prescribing the input
program. Suppose that the boundary points admitting the bounded
approaches in the theorem have dimension 38. The set is
semialgebraic, by taking the closure of the joint graph in the
target and finite weak coordinates, keeping $h\ne0$, projecting
and intersecting with the boundary. Its intersection with at least
one listed hypersurface
contains a relatively open smooth patch. One can take the patch
where the whole boundary is smooth, by semialgebraic stratification.
A vector field of degree at most two whose local flow preserves
$K$ is tangent there, so (1) again applies. This uses only the
actual closed image. A connected affine or projective group preserving
it therefore has only the infinitesimal weighted dilation direction.

In fact every global **affine** automorphism of $K$ in this case is a
weighted dilation followed by coordinate signs. Conjugating the Euler
flow gives an affine infinitesimal symmetry, hence a scalar multiple
of $E$. The origin is its unique zero, so the transformation is
linear. The positive distinct weights in its spectrum force that
scalar to be one and the transformation to be diagonal. Some even
power fixes the chosen complex boundary hypersurface, since
the automorphism permutes the finitely many components of the
algebraic closure of the boundary. Its diagonal entries are positive.
Acting on an irreducible equation multiplies it by a constant, so
the products of diagonal entries associated with its monomials are
all equal. Taking logarithms and then arbitrary real multiples
shows that the entire flow with these logarithmic rates preserves
that hypersurface. By (1) the rates are proportional to the weights,
as claimed. No claim that arbitrary sign choices do preserve the
image is needed.

Differentiable liftability through folds and invariance
of the full closed image are different hypotheses. A discontinuous
choice of a new program, a singular change of target or a boundary
with only unbounded or $h\to0$ approaches is not excluded by these
symmetry tests.

## 9. Coordinates and independent arithmetic

Run [wall_fields44.py](wall_fields44.py) and
[wall_check44.py](wall_check44.py) with NumPy, python-flint and
assertions enabled. See the [replay](wall-fields44-replay.txt).
The computation is in $\mathbb F_{1009}$. All parameter and
target lists in the checks start at index zero. The first eight
entries are $l,m,H_6,H_5,H_4,H_3,H_2,H_1$ with the stated replacements
below. The outputs are the 39 entries of $I$ in increasing order.

For the polar, D and X charts use the 39 entries of
[CUBIC-LINE](CUBIC-LINE.md) or [SIGNATURE](SIGNATURE.md),
omitting the final four free rows. In S replace the distinguished
$X$ by $X^2$ and the third entry of its complementary list by $X$.
Use entry 23 as transverse variable for D, X and S.

For the other six-vector formulas, after the prefix put
$P$, the last three entries of $R$, $f,g,w$, the position $\ell$,
the transverse parameter at index 30, and eight further scalars.
The two six-entry lists use $(T,H,L,X^2,X,1)$ for their old shifts.
Use the following last eight entries.

| Chart | Transverse | Last eight | Other replacements |
| --- | --- | --- | --- |
| I | $x$ | $z,a$ | none |
| J | $x$ | $z,a$ | indices 13,14 hold $g,j'$ |
| A | $\rho$ | $r,s,a_1,a_2,a_3,a_4,b_3,b_4$ | none |
| B | $\rho$ | $s,t,c,A,B,n_1,n_2,n_3$ | none |
| B0 | $\epsilon$ | $s,t,c,A,D_0,n_1,n_2,n_3$ | index 5 holds $b_0$ |
| Q1 | $\eta$ | $A,c,d,e,z_2$ | index 5 holds $\ell_2$ |
| Q2 | $\eta$ | $A,c,d,e,A_2,c_2,d_2,t$ | index 5 holds $\ell_2$ |

The three replacements of index 5 recover the actual $H_3$ via
$h=(uv-j)/2$. The first calculation differentiates values on
$X=0,\ldots,44$ and interpolates. In the second, products in the
original variable are reduced by the descending basis with old
and square entries at
$16,12,10,9,8,6,5,4,3,2,1,0$. For I and J the reciprocal-position
formula cancels a power of the transverse variable. In B0 one cancels
two powers, using series through order three. For Q1 and Q2 multiply
the desired square by $\eta_i$ before reducing, using the ordinary
square of
$$
 \eta_i A_i H + L+(u+\eta_i c_i)X^2/2+(v+\eta_i d_i)X/2 .
$$
After reduction and removal of old vectors divide back by $\eta_i$.
For the derivative verification take directions $e_b$ and
$e_b+e_i$ for $i\ne b$, where $b$ is the transverse index. These
form a basis and make the zero transverse coordinate equal the
series variable. This recomputes the entire derivative independently
of the square formulas.

Start the integer stream at 3107 and for each entry update
$s\gets48271s\bmod2147483647$ and use $s\bmod1009$. Take the
first 39 draws, setting the transverse entry to zero. The full
Jacobian determinants at the faces are

| D | X | S | I | J | A | B | B0 | Q1 | Q2 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 675 | 114 | 382 | 256 | 768 | 640 | 749 | 790 | 573 | 122 |

In particular each determinant is a nonzero rational function on
its face over characteristic zero. For the six hypersurfaces use
successive draws of 39 entries restarting the stream for each chart,
skipping failed guards, poles and singular square matrices on the
nonfold faces. For Fold, vary entry 38 by $s$ and take both simple
roots when the quadratic determinant has degree two and splits
with distinct roots modulo the prime. Its degree is at most two
by [CRITICAL-WALLS §3](CRITICAL-WALLS.md). The first script uses
the three values at $s=0,1,-1$ and verifies rank 38 at each chosen
root. The second verifies all 39 directional derivatives and conormal
conditions for each of the 605 rows per hypersurface.

For clarity, these modular ranks are genuine lower bounds. For
the five nonfold faces the rows have rational lifts with denominators
prime to 1009. For Fold one may lift the univariate readout root
to a 1009-adic root. Recursively adding a multiple of $1009^k$ to
a root modulo $1009^k$ solves uniquely at the next power since the
derivative is a unit. At the lifted point $h$ is a unit, so it lies
on the horizontal determinant component. A nonzero rank-38 minor
makes a conormal lift possible, for instance by normalizing a
nonzero adjugate row and multiplying by a scalar unit. The identities
of §7 hold over characteristic zero on this component, which is
absolutely irreducible. Equivalently use the identities over the
rationals for a rational basis of the tangent fields, obtained as
the kernel of the rational linear constraints from vanishing on
the component. Thus reduction of a nonzero modular minor certifies
its corresponding characteristic-zero lower bound even though the
sample need not itself come from a real point.

For each hypersurface the 121 weight blocks together have 31,980
columns and rank 31,940. The script checks the stated defect in
every block separately. Matrix entries of (7) are reduced after
each multiplication. All evaluated polynomials have degree at
most 44 in $X$ and the reduced inner products in the first
implementation have length at most 45, well within the signed
64-bit bounds. Both calculations are classical checks, with no
formalization assumption.
