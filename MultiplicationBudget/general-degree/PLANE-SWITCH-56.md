# When the three limiting approaches can cover an unbounded low plane

Use [JOINT-PLANE-56](JOINT-PLANE-56.md) including (4)–(9).
The question here concerns the three **local** real families
there, including all unbounded low readouts. The two-sided
families are 54 and 48. The third, 56, has only $q>0$. We give
a criterion involving a single two-dimensional linear map,
and an exact example in which a common gap of all three local
families is repaired elsewhere. No assertion about nonattainment
by the complete histories is made.

## 1. A common matrix and its eigenlines

Use (6) of JOINT-PLANE-56. Take the quotient of the 50-dimensional
high space by the span of the 48 rows of $J_f'$. In this quotient
use basis $(\partial_t f,e_5)$, valid because $b_0\ne0$.
Suppose also $s_{54}\ne0$, so the two directions $e_5,e_6$
identify their plane isomorphically with the quotient. Each
$w_i$ is obtained by the **same** derivative $D_L g$ applied
to $u_i$. Therefore the quotient map $u_i\mapsto w_i$ has
a common matrix
$$
                     M=\begin{pmatrix}a&d\\-K&p\end{pmatrix}
$$
in column conventions. The letters here are local scalar names.
Indeed the quotient coordinates of $u_i$ are
$(b_i/b_0)(-r_i,1)$. Taking the second component and the
two-by-two determinant gives
$$
 p_i=p+K r_i,\qquad
 k_i=k(r_i),\qquad k(r)=K r^2+(p-a)r+d .                           \tag{1}
$$
In particular $r_{56}=0$ and $p=p_{56}$. The three $r_i$ are
distinct by (3) of that note and the isomorphism of planes.
We have $K\ne0$ by (4). The zeros of $k(r)$ give exactly the
real eigenlines represented by $(-r,1)$ when the zeros are real.
There is no other eigenline at infinity.

Assume from here on that $k_i\ne0$ and $k$ has no repeated
root. Both are general conditions, as checked below.

**Criterion.** For every sufficiently small choice of the local
families, their union covers the whole $(A,B)$ plane in closure
over some neighborhood of $f(z_*)$ exactly in the following cases.

1. The three $k_i$ have both signs.
2. All have the sign of $K$ and $k$ has **two distinct real
   roots strictly between** $r_{54}$ and $r_{48}$.

In both cases coverage is exact off the local hypersurface.
In every other case there are high blocks arbitrarily close
to $f(z_*)$ where an open set of low data is missed even by
the joint closure of these local families. Its escape along
$A$ is of order $1/|\delta|$.

## 2. The only scale where the two-sided misses can meet

Here $\delta\ne0$ and $h=f(\zeta)+\delta e_5$ in (5). Evaluate
all constants at $\zeta$ unless indicated. Set
$$
    x=A\delta,\quad
    y=B-A t(\zeta)-l_*(\zeta)+p,\quad
    q=\delta(b_0/b_i)w .
$$
The letter $w$ denotes a scalar. By (8)–(9) the values of $y$
obtained on branch $i$ have the form
$$
       y_i(w)=(x-K)r_i+1/w-xk_iw+\mathcal R_i .
                                                                    \tag{2}
$$
For fixed nonzero $w$ the remainder is $O_w(|\delta|(1+|x|))$,
uniformly with $\zeta$ near $z_*$. More generally, expanding
$t_i$ to first order in $q,\delta$, and expanding $v_i(0,\delta)$
separately before dividing, gives
$$
 |\mathcal R_i|\le C\left[
   |\delta|(1+|x|)(1+|w|)+|x|\,|\delta|w^2+|\delta|/|w|
 \right].                                                         \tag{3}
$$
This uses $|q|$ small, with no lower bound in terms of $\delta$.
In particular on bounded $x$ the error is at most
$C'(|q|+|\delta|)(1+|w|+|w|^{-1})$.
The pole at $w=0^+$ gives $+\infty$ and at $w=0^-$ gives
$-\infty$. Both signs of $w$ occur on 48 and 54, while
$\operatorname{sgn}(w)=\operatorname{sgn}(\delta)$ on 56.

Here is the precise limiting argument. If neighborhood coverage
fails off the hypersurface there are missed pairs along a sequence
with $\zeta\to z_*$ and $\delta\to0$. At every fixed $w>0$,
each two-sided family forces
$$
                         y_i(-w)\ \le y\le y_i(w).                 \tag{4}
$$
Otherwise continuity on one half-interval from the pole gives
an exact hit. If $x\to0$, these tests force $y$ to tend to
$-Kr_i$ for each $i=48,54$, by first fixing $w$ and then taking
it arbitrarily large. This contradicts (4) of JOINT-PLANE-56.
If $|x|\to\infty$, divide (4) by $x$, reversing orders as
necessary, then take $w$ arbitrarily small. The two limits for
$y/x$ would be the distinct $r_i$. The estimates use limits
after each fixed test and require no compactness of the original
programs.

Thus along a subsequence $x$ tends to a finite nonzero value,
and $y$ also has a finite limit by one test. Use $x,y$ for the
limits now, and evaluate constants at $z_*$. Taking all positive
$w$ in (4) forces
$$
                x k_i<0,\qquad
         |y-(x-K)r_i|\le 2\sqrt{-x k_i},\qquad i=54,48 .            \tag{5}
$$
If $x k_{56}>0$, the function $1/w-x k_{56}w$ on either
half-line takes all real values with strict crossings. Two
fixed test points on the allowed side and continuity then
give an exact hit in the original sequence. Necessarily all
three signs of $k_i$ agree. This proves case 1.

## 3. Strict separation or strict simultaneous failure

Suppose first that all $Kk_i>0$. Then $x$ has sign opposite to $K$,
and (5) implies
$$
 |r_{54}-r_{48}|\le
 \frac{2\sqrt{|xK|}}{|x-K|}
       \left(\sqrt{k_{54}/K}+\sqrt{k_{48}/K}\right)
 \le \sqrt{k_{54}/K}+\sqrt{k_{48}/K}.                               \tag{6}
$$
If the two real roots of $k$ lie strictly between the two
$r_i$, each square root on the right is strictly smaller than
the distance to the midpoint of the roots. This contradicts
(6), proving case 2. In the absence of real roots the two
square roots are strictly larger than the distances to the
vertex abscissa of the quadratic. If both roots are real
but outside the interval, the two $r_i$ are on the same
exterior side of them, since $k_i/K>0$ at both. The square
root at the farther point already exceeds $|r_{54}-r_{48}|$.
Thus in both remaining cases the final inequality comparing
the distance and the sum of square roots is strict in the
direction allowing overlap. Choose $x=-K$ to attain the
last factor one. The two intervals of (5) overlap **strictly**.

If all $Kk_i<0$, take $x=K$. The two centers in (5) now
coincide at zero and the radii are positive. This also gives
strict overlap.

In either failure case choose $y$ in the strict intersection.
Select the sign of $\delta$ opposite to $y$ when $y\ne0$
and either sign when $y=0$. Fix $\zeta=z_*$ and take
$A=x/\delta$ and $B=A t(\zeta)+l_*(\zeta)-p+y$.
For a two-sided branch the limiting expression
$$
                     (x-K)r_i-y+1/w-x k_i w
$$
has the sign of $w$ with modulus bounded below by
$c(1+|w|+|w|^{-1})$. Indeed the inequality is strict at
the minimum absolute value on each half-line, and both
asymptotic coefficients are nonzero. For 56 the same
assertion on the allowed half-line follows from $r_{56}=0$
and the choice of sign. By (3), for sufficiently small
local families and then all sufficiently small nonzero
$|\delta|$ of that sign, no branch hits the target. All
bounds persist on a neighborhood of each such target,
allowing $h$ to move. The local closure therefore misses
an open set. The implicit-function neighborhoods are valid
for every local candidate by the first paragraph of
[JOINT-PLANE-56 §5](JOINT-PLANE-56.md).

The sequence argument in §2 concerns misses of the exact
images for $\delta\ne0$. On $\delta=0$ take limits.
This proves both directions of the criterion. The strict
sign and distinct-root hypotheses avoid any conclusion from
a first-order touching of the two limiting intervals.

## 4. The role of unrestricted competition

The [integer computation](joint_plane_56.py) and its
[independent verification](joint_plane_56_audit.py) give
both successful cases and a failure with $Kk_i<0$ for all $i$.
In the third input, $k_i/K$ are all positive and the minimum
of $k/K$ is strictly negative at an interior point between
$r_{54}$ and $r_{48}$. The two-sided families cover there
even without opposite signs. In the second input the two-sided curves and
even the additional one-sided approach fail together.
The high data stay in a bounded set whereas $|A|\to\infty$.
Consequently [LOW-PLANE-56](LOW-PLANE-56.md) supplies
regular programs of 56 **outside** these local families.
This proves a real change of the necessary parameter region.
The example supplies no lower bound on the error for the
full history 56 or for the full eight-product game.

The reduction to one quadratic used only two independent
approach directions, a common derivative on their plane,
the rank conditions, a common free line and the indicated
two-sided or one-sided parameter ranges. It requires no
agreement of the inverse choices off the limiting space.
