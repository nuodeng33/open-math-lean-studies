# Three transverse passages through the same vertical flag

Keep the 49 high entries $h=N_{6,\ldots,54}$ fixed.
Use $D=N_5,A=N_4,B=N_3$. Use the effective chart 8 in
[VERTICAL-57](VERTICAL-57.md), with coordinates $z$ in the precise order of
[vertical_57.py](vertical_57.py). Here $r$ is the first of those coordinates,
$H=X^8+a_0X^7+b_0X^6+c_0X^4$, $L=X^5-rX^4$, $Q=X^3$,
and $T$ is the indicated free centered fourteen. Write $Y(z)$
for the output (1) of [TILT-WINDING-56](TILT-WINDING-56.md) in these bases before
the $Q,L$ readouts. Let $\pi$ read the 49 high entries and
$J=\partial_z(\pi Y)$.

**Result.** At a general real $z$, the passage from history
57 and the two passages from 54 below have no common
first-order failure over **any** pair $(D,B)$. In particular
the limiting vertical plane lies entirely in the interior of
the joint real closure. More precisely there are a single
open neighborhood of $h=\pi Y(z)$, an analytic continuation
of the base $z_0(h)$ and a constant $c>0$ on that neighborhood
such that for every real $D,B$ the entire interval
$$
 |A-A_*(h,D)|<c\left(1+|D|+\frac{|B|}{1+|D|}\right),
 \quad A_*(h,D)=Y_4(z_0)-r(z_0)(D-Y_5(z_0))                         \tag{1}
$$
is covered in closure. Outside the central value the programs
are exact with nonzero reciprocal slope and have local real
analytic right inverses. No upper bound on $D,B$ is used.
In particular this applies to every general high block
admitting a real solution of the effective chart 8.
Such high blocks contain a nonempty open set by the
rational nonvanishing checks below.

## 1. The two lifts by history 54

Take $e=1/t$ and
$$
 Q_e=X^3+eX^4,\qquad L_e=X^5-rX^4-\tfrac12 eX^6,\qquad
 H_e=H+d(X^{10}-t X^9),\qquad
 d=\frac{e^2}{1-a+e^2T_{12}}.
$$
The ordinary third pivot is
$C=X^6-2tX^5-2rt^2 X^3$. Its span with $X^4+tX^3$
modulo $\Pi_2$ is precisely that of $Q_e,L_e$.
For the fourth product use [JOINT-PLANE-56](JOINT-PLANE-56.md) §2, which
generates the monic $H_e/d$ by a six times a quartic
modulo the old space. The relevant determinant is
$-4rt^2+2t/d+t^3-a_0/d$ and has leading coefficient
$3-2a(0)$ in units of $t^3$.

Take $W=X^4+tX^3+a t^2 X^2+b t^3X+c t^4$,
$H'=[(T-\nu L_e)/W]_{>0}$ and
$R=T-\nu L_e-H'W$. Then $H'_{10}=1$,
$H'_9=-t$, $H'_8=1/d$.
The remaining requirements are
$$
 H'_7=a_0 H'_8,\quad H'_6+e H'_5/2=b_0 H'_8,\quad
 H'_4-eH'_3+rH'_5=c_0 H'_8,\qquad R_4=eR_3 .
$$
Indeed after reducing by the third space the monic ten
is $H_e/d$, and the remainder of degree at most four
is in that space. Thus the fifth product supplies $T$.

Rescale $X=t y$ and put $\omega=\nu/t^9$. At zero let
$$
 U=y^4+y^3+ay^2+by+c,\quad
 Z=[(y^{14}-\omega(y^5-y^6/2))/U]_{>0},\quad
 S=y^{14}-\omega(y^5-y^6/2)-ZU .
$$
The limiting equations are $Z_7=0,\ Z_6+Z_5/2=0,\
Z_4-Z_3=0,\ S_4-S_3=0$. Direct division gives
$$
 b=2a-1,\qquad a(3a-2)/2=0,\qquad
 (4a-5)c+a^3-7a^2+9a-3=0.
$$
After solving these, the coefficient of $\omega$ in
$S_4-S_3$ is $1-a$, equivalently $a-1$ with the opposite
residual. Both roots $0,2/3$ are simple and all remaining
pivots are nonzero, including the fourth-product determinant.
The scaled equations are analytic with these limits.
This proves the two genuine analytic passages in the effective
bases for either sign of $e\ne0$.

## 2. The first derivative with the row-six compensation

In all three passages the first derivatives at zero,
at fixed $z$, have the form
$$
             Q'=X^4,\qquad L'=p X^6,\qquad H'=q X^9,
                       \qquad T'=0.
$$
Here the prime denotes variation, separate from the quotient
polynomial of §1. The triples of choices $(p,q)$ are
$$
                 (0,-1),\quad (-1/2,-1),\quad (-1/2,-3).
$$
Indeed use VERTICAL-57 (5) for the first and §1 for the
other two. Let $U_Q,U_L,U_H$ denote the output derivatives
of the common formula from individually changing $Q,L,H$
in these three directions with unit coefficients, and
let $U=U_Q+p U_L+q U_H$. Write $Y(z,e)$ for that formula
in a moving basis. The final readout on $L_e$ has coefficient
$D-Y_5(z,e)$. In particular
$$
  h=\pi Y(z,e)+p e(D-Y_5(z,e))e_6,\qquad
  A=e(B-Y_3(z,e))+Y_4(z,e)-r(D-Y_5(z,e)) .                          \tag{2}
$$
Here $e_6$ is the row-six unit vector. These are exact
for the displayed three branches. In the first one $p=0$.

At a regular base put $x=D-Y_5(z)$ and let
$\ell=\partial_z Y_4+r\partial_z Y_5$. Differentiation
at fixed $h,D,B$ gives
$$
 \dot z=-J^{-1}(\pi U+p x e_6),\qquad
 \dot A=B-Y_3+U_4+rU_5+(\ell-x\,dr)\dot z .
$$
Hence the derivative is
$$
              B-Y_3+f_Q(x)+p f_L(x)+q f_H(x),                      \tag{3}
$$
where $f_Q,f_H$ have degree at most one and $f_L$ at
most two. The quadratic coefficient is $dr\,J^{-1}e_6$.
Dropping the first correction in (2) would lose this term.

The structural check [vertical_first.py](vertical_first.py) gives at the same
integer base as vertical_57.py, modulo 1009,
$$
 \det J=843,\qquad
 f_Q=776 x+12,\quad f_L=367 x^2+101 x+709,\quad
 f_H=349 x+331,\qquad\gcd(f_L,f_H)=1 .
$$
The script differentiates the full output at the indicated
basis perturbations, then changes the 49 coordinates by the
solution of the high system and checks all corrected high
derivatives are zero. It reads the polynomials at $x=0,1,2$.
These nonvanishings over the rationals establish the generic
degrees two and one and the nonzero resultant, on every
ordinary sheet after removing proper high-block exceptions.
The three pairs $(p,q)$ are affinely independent. Thus
all three derivatives can vanish together only if
$f_L=f_H=0$, which has **no** solution, even over the
complex numbers. In particular no exceptional real pair
$(D,B)$ is left.

## 3. Uniformity for arbitrary low entries

Uniformly on a sufficiently small neighborhood of such a
base,
$$
    \max_{\text{three passages}}|\dot A|
                    \ge c_1(1+|B|+D^2).
$$
Indeed the maximum bounds all three quantities
$B-Y_3+f_Q,\ f_L,\ f_H$ up to constants by the fixed
invertible three-row matrix. The last two dominate
$1+x^2$ jointly by their degrees and lack of common
roots, uniformly by compactness on bounded $x$ and the
leading coefficient at infinity. The first then controls $B$.

In the high equation of (2) replace $eD$ by an independent
parameter $\eta$. The implicit function theorem gives
$z=z(h,e,\eta)$ on a fixed neighborhood of the base with
$e,\eta$ small, with bounded first and second derivatives
on smaller closed neighborhoods. Restore $\eta=eD$.
For $|e|\le\delta/(1+|D|)$ the second derivative of $A$
in (2) is bounded by $C(1+|D|)^3$, with no dependence on
$B$ since it enters only in $eB$. Select a branch attaining
the maximum in the displayed inequality at zero. A single
small $\delta>0$ keeps its derivative of the same sign and
at least half that lower bound throughout the interval.
Integrating to both ends proves (1). A noncentral $A$ is
reached at nonzero $e$, and both the high solve and the
last one-dimensional solve then have analytic local inverses.

The same first-order formula (3) applies to a further
passage with the stated first derivatives even if the
higher-order terms of $L_e$ differ. Any three affinely
independent direction pairs give the same noncoincidence.
No ordering of the signs of the three derivatives is
required for this two-sided construction.

## 4. Distinct slopes and simultaneous histories

Even the first three passages give opposite signs on a
large set. The thresholds $B_j(D)$ in $\dot A_j=B-B_j(D)$
include one from 57 and two from 54. At least one of the
latter differs from the former by at least $c(1+D^2)$
by the same matrix and resultant argument. On the middle
third of that interval of $B$, the corresponding two
derivatives have opposite signs with that lower bound up
to constants. The same proof then yields true regular
programs in **both** histories with opposite quartic
slopes on the noncentral part of a strip
$|A-A_*|<c'(1+|D|)$.

More generally let a further history have four analytic
passages with direction pairs $(p_j,q_j)$ not contained
in the union of two parallel lines. Allow higher-order
terms in the effective bases, with $Q_e$ unchanged and
$L_e$ normalized at rows $5,4,3$ to $1,-r,0$. In the high
solve replace $p e\,e_6$ of (2) by the high block of
$L_e$, which is analytic and divisible by $e$. The
argument with independent $\eta=eD$ still gives the
same uniform second derivative bound. Then every
noncentral target of (1), decreasing $c$ if needed, has
two true regular realizations in **different histories**
with distinct quartic slopes satisfying
$$
                  |t_i-t_j|\ \ge\
                     c'\frac{1+D^2}{|A-A_*|} .                     \tag{4}
$$

Indeed choose the first index $i$ among 57 and 54 with
$|\dot A_i|\gtrsim 1+|B|+D^2$. The four additional values
$p_j f_L+q_j f_H$ contain three pairwise separated by
$\gtrsim1+D^2$. Otherwise after normalizing the nonzero
pair $(f_L,f_H)$ and passing to a limiting direction on
the unit circle, the four projections would assume at
most two values, contrary to the hypothesis. Choose one
of the three separated from both zero and $\dot A_i$
after adding the common term $B-Y_3+f_Q$.
Its gap from each is at least $c_2(1+D^2)$. If
$|B|\gg1+D^2$, its modulus is in fact comparable with
$|B|$, since all terms besides $B$ are $O(1+D^2)$.
Thus both selected branches have the lower bound used
in §3. For their actual solutions at the same noncentral
$A$, the products $(A-A_*)t_i$ and $(A-A_*)t_j$ differ
from their respective first derivatives by at most
$C\delta(1+D^2)$, by integrating the second derivative
bound to their possibly different values of $e$.
Choose $\delta$ small to prove (4).

[Four real lifts of 48](VERTICAL-48.md) give precisely this
extra family. Their six joining slopes have disjoint certified
ranges. Any three of their four direction pairs can also be
used directly in §3. Hence **48 alone** covers the entire
strip in closure, with true regular programs off the central
plane. The other two histories together cover it independently.
The two-slope conclusion (4) uses the stronger four-pair property.
See [the computation record](vertical-passages-replay.txt).
