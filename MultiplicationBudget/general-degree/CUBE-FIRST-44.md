# Real marking ends on the first cube-root branch

The two weak boundary curves of [CUBE-ENDS-44](CUBE-ENDS-44.md)
need different real tests. Here the target $Y$ is fixed and
general, and we treat **all ends limiting to branch I**, including
its intersections with branch II, in the regime of that note.

**Result.** Use the integer $E(m)$ of [MARK-CUTS-44](MARK-CUTS-44.md)
on the oriented single-marking curve. In a count of ends, give
an outgoing end weight $+1$ and an incoming one $-1$.
Keep the sign of $h$, the sign of the minimum first square
$\delta$, and the value of $E(m)$ separate. Then the total
weight coming from branch I is zero in every group with
$E(m)\ne0$. More precisely:

* Finite nonzero limiting positions come in a pair of opposite
  positions, giving two ends with the same $E$ and opposite
  orientations on each side.
* An infinite limiting position gives $E=0$.
* On the side $\delta>0$ a zero limiting position is impossible.
  On the negative side any such ends occur in pairs with equal
  $E$ and opposite orientations.
* The nodes do not give additional marking ends.

These statements allow all program parameters to vary. They do
not omit a position merely because its limiting first square
is zero. The result leaves other rates and the second branch
open. In particular it does not establish the existence of a
genuine pair at the prescribed target.

## 1. Data and free coordinates

Use (3)–(10) of CUBE-ENDS-44. On branch I write
$$
 \begin{gathered}
 z=0,\qquad S=R,\quad K=P-SW,\quad W=L+c,\quad
 a=K_6,\ b=K_5,\quad r=(K_3-db-ea)/h,\\
 k=(U,D),\quad \nu=rk-(a,b),\qquad
 S-H=rL+\nu_1 X^2+\nu_2 X+\text{constant},\\
 v=tL+xX^2+yX,\quad \beta=(x,y),\quad
 \chi=rh-Da-Ub,\qquad
              t\chi+bx+ay=0,\qquad \gamma=r^2h-2ab .               \tag{1}
 \end{gathered}
$$
Thus $t,x,y$ here are the coefficients of $v$, **half** those
of $Q^\sharp$ outside the constant. The limiting classes are
$$
          \bar G\equiv SP,\qquad \bar F\equiv P^2+Lv\pmod V,        \tag{2}
$$
since $[Kv/S]_+$ has degree at most two.
We use $P$ as the monic twelve in place of $T$. This leaves the
six entries of the square test unchanged: a change by an old
direction shifts the linear coefficient and completes the same
square. More explicitly, replacing $P$ by $P+D'$ in
$P^2+P Q'+M'$ changes the cross coefficient to $Q'-2D'$
and the lower class to $M'-Q'D'+D'^2$. The constant in $D'$
has no effect.

The following genericity convention will be used repeatedly.
On the total branch-I incidence the variables
$$
              U,D,h,\quad a,b,r,\quad K_2,K_1,\quad t,x,y
$$
are free subject to (1) and $h\ne0$. Indeed take $S$ as in (1)
with the other prefix data free, choose $P$ by its $H$ coefficient
and four $E$ coefficients, and set the high rows of $Y$ by (3)
of CUBE-ENDS-44 with $z=0$. In these coordinates $K_2,K_1$ can
be changed by changing $P$ by $X^2,X$. The remaining $A$ in
that formula and all rows of $Y$ below 20 are free. The inverse
is the cube-root reconstruction. In particular two independent
extra equations exclude a locus over general $Y$, since the
fiber has dimension one. A smooth hypersurface condition gives
finitely many points, transverse on the fiber by generic
smoothness, or none. We use this statement on locally closed
pieces, discarding lower-dimensional exceptions first. This is
a dimension statement on the **total** incidence, not a
claim that these quantities can be varied independently over
one fixed target.

We may exclude $\nu=0$ and $\beta=0$. In the latter case either
$v=0$, two conditions on the plane in (1), or $\chi=0$ with
$x=y=0$, an additional condition on that node locus.
Write $\ell_0=S-H\bmod\mathbb R$. We also have
$$
                      v\notin\mathbb R\ell_0 .                    \tag{3}
$$
Indeed $\ell_0$ belongs to the plane in (1) precisely at
$\gamma=0$, and proportionality is then another condition.
The equation defining the plane has rank one since $a,b$ cannot
both vanish. On $\chi=0$ the condition $\gamma=0$ is proper
by freedom of $U,D,a,b,h$, so is absent at the nodes.

All tests on the actual weak family use
$\epsilon=1/s$ from CUBE-ENDS-44. Away from a node,
$(\xi,\epsilon)$ are smooth local coordinates, with $\xi$
a coordinate on branch I. In particular $z=O(\epsilon)$ there.
At a node, $\epsilon$ is $z\chi$ times a unit. Throughout
this note put $d_{19}=[X^{19}]\,(Y-\bar F\bar G)$, so that
$\delta=-4\epsilon d_{19}/h$. Its boundary value has a free
slope one in $Y_{19}$.

## 2. The finite nonzero positions

Work with the pair $\mathcal F=((1+\lambda^2)X,Y_*+
(1+\lambda^2)R_1)$ of [REAL-MARK-WINDING](REAL-MARK-WINDING.md)
before division by the first position. Only in these formulas
$X$ denotes a determinant rather than the polynomial variable.
Use $w'=(a',b')$ for the second and third entries of the
six-vector, and $c',d',e'$ for its last three. With
$N_*=Dc'-Ud'$ the limiting equations of (2) read
$$
 \begin{aligned}
 p&=\lambda^2,\qquad w'=2\lambda^2\nu,\\
 (c',d')&=\lambda^2(2r\nu-r^2k)-4(\beta-tk),\\
 e'&=\lambda^2(2\nu_1\nu_2-hr^2)+4ht,\\
 J'&=r^2\lambda^4-4t\lambda^2,\qquad
 B'=2r\lambda^4\nu-4\lambda^2\beta,\qquad
 X=-8\lambda^4\det(\nu,\beta).
 \end{aligned}                                                     \tag{4}
$$
These follow by $L^2\equiv-U LX^2-D LX-hX^3\bmod V$.
An input difference over a finite nonzero $\lambda$ stays
bounded as we approach the boundary: the octic entry stays
away from zero, the next two square equations then bound its
two low entries and the last bounds the quartic one.

By (4), a mark requires $\beta=\alpha\nu$ with $\alpha\ne0$.
Then (1) gives $\alpha\gamma=\mu\chi$ for $\mu=r\alpha-t$.
In particular $\chi\ne0$, excluding the nodes. Now
$$
    Y_*=16\|\nu\|^2\lambda^4(\alpha^2-\mu\lambda^2).
$$
At $X=0,\lambda\ne0$ the second component of $\mathcal F$
is a positive multiple of $Y_*$. Thus the nonzero real
positions are precisely
$$
        \mu>0,\qquad\lambda=\pm\alpha/\sqrt\mu .                    \tag{5}
$$
One can also factor using the difference $\lambda S+\rho L$
with $\lambda\rho=-2\alpha$ and $\rho^2=4\mu$.
At the alignment $\det(\nu,\beta)=0$ one may assume
$\gamma\ne0$, $\det(k,\nu)\ne0$, and $d_{19}\ne0$. These
are independent proper additional conditions since on
$\chi\ne0$ the pair $\beta$ is free. The alignment itself
cuts the curve simply. At the two positions the first row of
$\mathcal F$ has zero $\lambda$ derivative and a nonzero
$\xi$ derivative of the same sign. The second row has opposite
nonzero $\lambda$ derivatives. Each mark therefore lifts uniquely
for small $\epsilon$ of either sign. Their orientations on any
one side of $\epsilon=0$ are opposite by the orientation
comparison of REAL-MARK-WINDING §4. This compares two points
over the same weak chart, so the choice of orientation on the
chart does not matter. Equality of their levels will follow
in §6 after accounting for the other possible positions.

## 3. An independent guard for an infinite position

Identify $\Pi_6/E$ by the basis $(LX^2,LX,X^3)$. Put
$$
 \mathcal D=\det\big(K\bmod E,\ (Lv\bmod S)\bmod E,\
                                       (Kv\bmod S)\bmod E\big).    \tag{6}
$$
The residues modulo $S$ here are ordinary remainders and have
no seventh slot, for $Kv$ by (1). The first two columns are
$$
              (a,b,rh),\qquad(x-tU,y-tD,-th).
$$
They are independent by (3) and the invertible projected
multiplication by $L$. We prove that an end with position tending
to infinity requires $\mathcal D=0$.

Use the reciprocal position $\omega=1/\lambda$. On the nearby
surface write $Z=zP+v+\epsilon B_1$ using the last equation
of CUBE-ENDS-44 (5). At the boundary $B_1\equiv-C\bmod V$
with $C=S\bar F-P\bar G$. The infinite product in (2) has
only one factorization: the first factor has the form $P+J$
and must satisfy $SJ\in V$. Multiplication by $S$ from
$\langle H,L,X^2,X\rangle$ modulo $V$ is injective since
$\nu\ne0$ (equivalently use $Dq$ at $(1,r,\nu)$).
There is no lost unbounded input. In reciprocal coordinates
the normalized first square tends to one, the difference
stays bounded, and its only limits are $\pm(1,r,\nu)$.
Choosing the appropriate order, the factor $J$ in the
reciprocal chart tends to zero. Indeed the normalized square
equation and injectivity of $Dq$ give difference from the
current automatic square of order $O(\omega)$ before division
by $\omega$.

Write $\bar F=P^2+P Q'+M'$ modulo $V$. The product equation is
$$
        \epsilon B_1+\omega M'\equiv SJ+\omega J(Q'-J)\pmod V .
$$
Hence $J=O(|\epsilon|+|\omega|)$ by injectivity.
The cokernel within $\mathcal U/V$ is
$\Pi_6/(E+\mathbb R K)$ by division by $S$: the extra old
direction $P$ has remainder $K$ in the limit. In this quotient
$M'$ tends to $Lv\bmod S$, and $B_1$ to $Kv\bmod S$ by
$-C=P\bar G-S\bar F$. The two vectors must be linearly
dependent, by dividing by $|\epsilon|+|\omega|$ and taking a
subsequence. This proves (6) as a necessary zero test.

The following details ensure this condition imposes a genuine
restriction even on some smaller strata. The two slopes of the
last column under changes of $K_2,K_1$ are
$$
                     (t,0,y),\qquad(0,t,x).
$$
At a general alignment in §2 the first two columns span the
plane of $(U,D,h)$ and $(\nu_1,\nu_2,0)$. If the two slope
columns also belonged to this plane, their linear combination
with coefficients $\nu_1,\nu_2$ would give
$(t\nu_1,t\nu_2,2\alpha\nu_1\nu_2)$ there, impossible when
$\nu_1\nu_2\ne0$. On a general node one can test the slope
with $t=0,\ (x,y)=(a,-b)$, giving a nonzero minor if $ab\ne0$.
On the locus $Dx-Uy=0$, take
$(U,D,h,a,b,r,x,y)=(1,2,4,1,1,1,1,2)$, $t=-3$.
The first slope gives determinant 68. The latter locus, outside
codimension two, is parameterized by $\beta$ proportional to
$k$ on $\chi\ne0$ and is irreducible. At $\chi=0$ it also
requires $r=0$ or $\beta=0$. These checks prove that $\mathcal D$
vanishes at most finitely often over a general target, and never
at the alignment, a node or $Dx-Uy=0$. The additional independent
condition $d_{19}=0$ is excluded there too.

## 4. The zero position and its two scales

One must test the zero position separately. The limiting lower three
entries there are
$$
       (c_0,d_0,e_0)=(-4(x-tU),-4(y-tD),4ht).
$$
These can be genuine square data. For a difference
$(A',B',C',D')$ with $A'=0$, the possible nonzero values of
$\rho=(B')^2$ are the positive roots of
$$
  (UD-2h)\rho^2+(Ud_0+Dc_0-2e_0)\rho+c_0d_0=0,                   \tag{7}
$$
and $2B'(C',D')=(c_0,d_0)+\rho k$.
The existence of these limiting roots does not imply an actual
mark on either side.

First work at an ordinary point with $\chi\ne0$.
Along the smooth weak surface, with $\xi$ the coordinate in §2,
write
$$
 \delta=\epsilon d_*(\xi)+O(\epsilon^2),\quad
 p=(\lambda+\lambda_0)^2+\delta,\quad \lambda_0=O(\epsilon),\qquad
 w'=2\lambda^2\nu+\epsilon w_1(\xi)
                     +O(\epsilon|\lambda|+\epsilon^2).
$$
Here $d_*=-4d_{19}/h$ at the boundary. The square coefficients
use $k=(U,D)$ at the current prefix. Replacing them in the
leading terms by the values on the nearby boundary changes the
error by at most $O(|\epsilon|\lambda^2)$. Put
$$
                     W_0=w_1-2d_*\nu .                            \tag{8}
$$
The two entries of $W_0$ are independent additional labels at a
fixed boundary point. To check this, vary $Y_{18},Y_{17}$ while
keeping the boundary value of $z/\epsilon$ fixed by adjusting
$Y_{15}$ using CUBE-ENDS-44 (9). Indeed $B/\epsilon$ there depends only
on the limiting data. Write
$$
    \bar F-P^2=[PZ/S]_++[C/S]_+ .
$$
The $v$ term inside the first polynomial part has degree at most
eight. In the $z$ and $B$ terms the corresponding first-order
values are fixed. In the second polynomial part the three high
rows of $C$ at $19,18,17$ equal those of $\epsilon D_0$, since
$\mathcal U$ has degree at most 16. Thus the change, to first
order, in the two coefficients on $HX^2,HX$ is exactly
$(\Delta Y_{18},\Delta Y_{17})$. Changing the old basis in
a degree-at-most-eight term cannot affect these entries.
The cross term in $\bar F-P^2$ vanishes on the boundary so its
square has zero first variation. Hence $w_1$ varies by $-4$
times this pair, as claimed.

Here are the genericity details at the low entries.
We can exclude $c_0=d_0=0$ over a general target. Indeed then
$\beta=tk$ and (1) gives $trh=0$, so $r=0$ with the alignment,
or $v=0$. Each equation among
$$
    d_*=0,\quad UD-2h=0,\quad c_0d_0=0,\quad
    Dc_0-Ud_0=0,\quad \text{discriminant of (7)}=0
$$
specifies an exceptional set finite on the boundary curve.
Each is a proper condition on the free data, as is a root with
$C'D'=0$ or $DC'-UD'=0$ at an ordinary nonzero $B'$.
For example $U=1,D=2,h=4,a=b=r=1$, $(x,y)=(2,1)$
gives $t=-3$, $c_0=-20$, $d_0=-28$, $e_0=-48$.
The quadratic $-6\rho^2+28\rho+560$ has two nonzero
simple roots, neither $20$ nor $14$. On $UD=2h$ the extra
condition $c_0d_0=0$ is still proper by varying $x,y$.
The limiting lower triple has at most finitely many possible
projective directions of $(C',D')$. For a finite nonzero $B'$
use (7), and $(C',D')=0$ would force $\beta=0$.
If $B'\to0$ then $c_0d_0=0$, since $C'D'$ stays bounded,
and the direction is a coordinate axis. If $|B'|\to\infty$
then $UD=2h$ and the direction tends to that of $k$. In all
cases the norm of $(C',D')$ stays bounded below.

For any actual mark approaching zero we now have
$$
 |A'|\le C_1(\lambda^2+|\epsilon|),\qquad
 \lambda^2=O(|\epsilon|),\qquad A'=O(|\epsilon|).
$$
The first estimate follows from $w'=2A'(C',D')$. Combine the
square $p=(A')^2$ with $\lambda\to0$ to get the other two.
Therefore $\lambda^2/\epsilon\to-d_*$ and $w'/\epsilon\to W_0$
at the limiting point. By the two free entries of $W_0$, it does
not vanish anywhere on this curve over general data. At any of
the finitely many exceptional points above, or any of the
alignments in §2 or determinant zeros in §3, $W_0$ can be required
not to have any of the indicated limiting directions. Indeed
those points were determined before using the two free labels.
This excludes in particular $d_*=0$. For the same reason at the
points of §§2,3 we may require
$W_{0,1}W_{0,2}\det(W_0,k)\ne0$ and
$\det(W_0,\nu)\ne0$, with $k\ne0$ there. Thus a zero-position
end must have $\delta<0$, ordinary data in (7), and a nonzero
real solution with
$$
                          W_0\parallel(C',D').
$$
This last condition is simple in $\xi$ on the finite root cover
by the free-vector argument and generic smoothness. It holds at
most finitely often, with one unordered difference at a time,
since $Dc_0-Ud_0\ne0$ makes the two directions in (7) distinct.

Conversely take such an alignment and write
$\epsilon=\sigma q^2$ with $q>0$ and $\sigma=\pm1$ chosen so that
$\sigma d_*<0$. Use variables $\lambda=q j$, $A'=\epsilon a'$.
Divide the first square equation by $q^2$ and the next two by
$\epsilon$. At $q=0$ the system becomes
$$
        j^2+\sigma d_*=0,\quad W_0=2a'(C',D'),\quad
        q_{\rm low}(B',C',D')=(c_0,d_0,e_0).
$$
In the middle two rows we have used the first to replace $j^2$.
The last three rows have invertible derivative in $(B',C',D')$
by the simple root in (7), the two middle rows after those
eliminations have independent pivots in $a',\xi$, and the
first has derivative $2j$. This gives precisely two real ends.
Their orientations are opposite: in these equations only the
sign of the $2j$ pivot changes, and the coordinate and row
rescalings are the same on both. Input exchange does not change
the orientation. In particular the negative side cannot be
analyzed by simply ignoring the gap in the admissible positions.

## 5. The nodes

At a node, $\epsilon=o(z)$ along the interior weak surface.
A finite nonzero limit was excluded in §2 and an infinite limit
in §3. Suppose $\lambda\to0$. We may require
$c_0d_0(UD-2h)ab\ne0$ here, by the free choices of $t$ and
$\beta$ on the line $bx+ay=0$. Thus the last three components
of the difference stay bounded with $(C',D')$ away from zero.
Now $\lambda_0=O(\epsilon)$: the term from $zP^2/S$ in
$\bar F$ changes the cross coefficient by $zL$, which does not
affect the octic entry. For the same reason, as $\lambda\to0$,
$$
               w'=2\lambda^2\nu-4z(a,b)+o(|z|+\lambda^2).
$$
Indeed $[PK/S]_+$ at $z=0$ has coefficients $a,b$ at $10,9$,
and the terms on the remaining old basis give no other
contribution there. Hence $|A'|=O(\lambda^2+|z|)$ and
$\lambda^2=O(z^2+|\epsilon|)=o(|z|)$. It follows that
$(C',D')=\eta(a,b)$ at the limit for a nonzero $\eta$.
In the low square equations take $b$ times the first plus $a$
times the second, using $bx+ay=0$ and $Da+Ub=rh$.
Together with the last equation this gives
$$
    2B'=r\eta,\quad
    4t=\eta^2(2ab/h-r^2/4),\qquad
    4\beta=\eta^2\big((2ab/h)k-r(a,b)\big).
$$
The last two expressions force $(t,\beta)$ onto a line in its
free two-dimensional space. This extra condition at a node is
absent at a general target. Thus no marking end was lost at the
crossing of the two boundary curves.

## 6. The levels and their signed sums

Near either paired event (§2 or §4), take a short interval in
$\xi$ at one fixed small signed $\epsilon$. Exactly two marks
occur there. Any other limiting position was excluded in §§2–4
and the two local lifts are unique. The two points have different
$\xi$ at every sufficiently small nonzero $\epsilon$. Otherwise
the same general target has genuine pairs with arbitrarily large
old shifts, contrary to generic finiteness in MARKED-CURVE §3.
The coordinates describe actual weak data for $\epsilon\ne0$
by the local uniqueness of the normalization in CUBE-ENDS-44 §2.

If $p$ has real roots, they have $w'/\epsilon\to W_0$ as
$(\xi,\epsilon)$ approaches the event. The guards
$W_{0,1}W_{0,2}\det(W_0,k)\ne0$ in §4 imply $X\ne0$ there
throughout a sufficiently small such chart. At a zero-position
event these guards follow from $C'D'(DC'-UD')\ne0$.
Thus **no** boundary corrections from $p=0$ enter.

Use the vertical crossing count of MARK-CUTS-44 §1 on the
allowed fiber, now before dividing out a mark. It is constant
apart from the two marked points, where it changes by opposite
amounts of magnitude two by the local disk argument in
REAL-MARK-WINDING. Indeed there is no extra zero with
$p>0,w'=B'=0$ on a general weak surface: these are four
independent conditions on the trial six-vector, leaving
dimension at most $45+1-4=42$. At infinity $\nu\ne0$ gives
the ordinary test. At a simple crossing the value with the
primary line divided out is the average of the two neighboring
counts. Locally the two-vector is to first order
$v_1(\xi-\xi_*)+v_2(\lambda-\lambda_*)$ with independent
$v_1,v_2$. Its angle along a small interval about $\lambda_*$
makes opposite half turns on the two sides, while the divided
map extends through its center. Off the interval both maps
converge projectively to the same divided map. One may rotate
the test direction slightly off tangencies and off the value
of this extension, since boundary values avoid the vertical.
This also works on moving allowed intervals. The two averages
are equal, proving the level and orientation assertions at
the paired events.

For a mark tending to infinity, $\det(\nu,\beta)\ne0$,
$Dx-Uy\ne0$ and $\chi d_*\ne0$ by §3. Divide the first
coordinate $X$ by the primary line normalized to tend to one on
bounded intervals. The resulting quartic tends to
$-8\lambda^4\det(\nu,\beta)$, so all its roots tend to zero.
On the positive side $p\gtrsim\lambda^2+|\epsilon|$ there and
$w'=O(p)$. Thus
$$
           Y_*+(1+\lambda^2)R_1=(1+\lambda^2)p N_*^2+O(p^2)>0
$$
on a sufficiently small interval, since $N_*\to-4(Dx-Uy)\ne0$
at zero. The quartic crossings cancel in pairs.

On the negative side use the centered coordinate
$\lambda+\lambda_0$ and a small symmetric interval around zero.
Suppress the odd parts in that coordinate of $w',c',d',e'$
by straight-line homotopy. Those parts are
$O(|\epsilon|\,|\lambda+\lambda_0|)$ by (4). Keep $p$ fixed.
The determinant $X$ stays nonzero at both outer endpoints by
(4) and at the roots of $p$ by (8) and the guards in §4.
There is no interior zero of $\mathcal F$ during the homotopy.
In fact $w'=2\nu p+\epsilon W_0+o(p+|\epsilon|)$ near zero
and $W_0,\nu$ are independent there. A real square would
require the alignment in §4 by the same estimates, excluded
at this determinant zero. Away from zero use (4) directly.
Replace $1+\lambda^2$ by $1+(\lambda+\lambda_0)^2$ through
positive quadratics using REAL-MARK-WINDING (4).
There is no primary position in this interval. At the end of
the homotopy the two allowed intervals have identical
projective maps under reflection with opposite orientations.
Thus their combined signed vertical crossing count vanishes.
This proves $E=0$ also on the negative side.

## 7. Both types with nonzero or infinite limiting position occur

At a simple zero of (6) satisfying the general guards there is
also a converse at infinity. Set $\omega=\epsilon \omega_1$,
$J=\epsilon J_1$ in the product equation of §3 and divide by
$\epsilon$. At zero the equation is
$$
                   B_1+\omega_1 M'\equiv S J_1\pmod V.
$$
The four columns on the right are independent. In the
two-dimensional quotient the $M'$ column is nonzero and
the determinant condition is exactly (6). Its simple variation
in $\xi$ gives the remaining pivot. The six equations therefore
lift by the implicit function theorem to an actual single
mark at either sign of $\epsilon$. Even if $\omega=0$ on
an exceptional fiber, this chart tests the actual infinite
product. At a general target there are only finitely many
actual infinite first marks, so on a punctured arc sufficiently
near this end the position is finite.

[Direct checks](check_cube_first.py) include rational examples
of (5) and (6) using the high map of CUBE-ENDS-44. On the
paired locus take $\beta=\alpha\nu$ with $\mu=\alpha\gamma/\chi$,
$t=r\alpha-\mu$. At the sample $\alpha=16/11$, the two
positions are $\pm1$ and their factorizations are checked by
multiplication. On the infinite locus solve (6) linearly in
the coefficient of $X^2$ in $P$, keeping the same ordinary
prefix parameters. The two maps to rows 20 through 42
have full rank 23, with determinants $24300$ and $23524$
modulo $65521$. This gives real open sets of high targets
with the respective ends, after restricting to general data.
The examples need not have the same high target. The script
also checks the identities in (4) and §2 symbolically.
[Replay](cube-first-replay.txt) uses SymPy and python-flint.

The statement is about the levels of the one-marking curve
at these ends. It does not say that the two limiting positions
in (5) occur at the **same** nearby weak solution. Their
separation at a general target is essential to the signed
cancellation.
