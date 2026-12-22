# Weight groups and a reduction to the second and third layers

Fix either $(n,k,s)=(32,8,3)$ or $(44,11,4)$ with its own product
budget. Sections 1–3 reduce the density question to regular inverses
for specified limiting targets. The [integer checks](NIL-GRADES-CHECK.md)
supply the tests required in [the density theorem](QUARTIC-DENSITY-67.md).
No relation between budgets is used. The pure-composition estimates
in §5 use smaller families of previously certified limits.

## 1. Coefficients and the first scaling

Take $Y$ centered and monic. Put
$$
 t=X^4+aX^2+bX+c,\quad
 a=Y_{n-2}/k,\qquad b=Y_{n-3}/k,\qquad c=(Y_{n-4}-\binom k2a^2)/k.
$$
Modulo $E=\langle1,X,X^2,t\rangle$ write
$$
 \begin{aligned}
 Y={}&t^k+\sum_{i=2}^{k-2}P_i t^i+
       \sum_{i=1}^{k-2}(A_iX+B_iX^2)t^i+
       X^3\sum_{j=0}^{k-2} C_jt^{k-2-j},\\
 \Delta={}&C_0=Y_{n-5}-\frac{k-1}kY_{n-2}Y_{n-3}.
 \end{aligned}
$$
Retaining the four free coefficients gives polynomial coordinates
with polynomial inverse and constant nonzero Jacobian by descending
degree. Let $y=|\Delta|>0$, $\tau^3=\Delta/s$ and $N>0$. Set
$Z=t/N,\ U=\tau X/N^{2/3}$ and divide $Y$ by $N^k$. Then
$$
 U^4=\tau^4 Z/N^{5/3}-a\tau^2U^2/N^{4/3}
       -b\tau^3 U/N^2-c\tau^4/N^{8/3}.
$$
The leading terms are $Z^k+sU^3Z^{k-2}$. For any other nonfree
entry $L_{iu}$ on $X^u t^i$, $1\le u\le3$, define
$$
 d_{iu}=\frac{3(k-i)}u-2,\quad
 I_d=\{(i,u):d_{iu}=d\},\quad
 D_d=\max_{I_d}|L_{iu}|^{1/u},\qquad
 S_d=(sD_d^3/y)^{1/d}.
$$
Every $d$ here is positive. When $D_d>0$, the normalized coefficient
is exactly
$$
    (\operatorname{sgn}\Delta)^u
    \frac{L_{iu}}{D_d^u}(S_d/N)^{ud/3}.                              \tag{1}
$$
In particular the relative coordinates within a group are independent
of $y$ at $N=S_d$. Define the background scale
$$
 B_*=\max\left(
 |\tau|^{12/5},|a|^{3/4}|\tau|^{3/2},|b|^{1/2}|\tau|^{3/2},
 |c|^{3/8}|\tau|^{3/2},\max_{2\le i\le k-2}|P_i|^{1/(k-i)}
 \right).
$$
Small $B_*/N$ controls every lower pure term and all four table
parameters.

A group has at most three entries. If two distinct layers occur then
$p=(d+2)/3$ is an integer, since $(k-i)=up$ and the two distinct
$u$ in $\{1,2,3\}$ are coprime. Here is the complete nonsingleton list.

| $d$ | Degree 32 | Degree 44 |
|---|---|---|
| 1 | $B_6,C_1$ | $B_9,C_1$ |
| 4 | $A_6,B_4,C_4$ | $A_9,B_7,C_4$ |
| 7 | $A_5,B_2$ | $A_8,B_5,C_7$ |
| 10 | singleton | $A_7,B_3$ |
| 13 | singleton | $A_6,B_1$ |

There are 14 groups on 18 slots at degree 32 and 20 groups on
27 slots at degree 44. For each integer $p$ the perturbation of a
single group has the Laurent expression
$Z^k\sum_u z_u(U/Z^p)^u$, involving only nonnegative powers of $Z$.
The limiting reflection $Z\mapsto-Z$ with division by $(-1)^k$
multiplies its coefficients by $(-1)^{up}$. For odd $p$ this
exchanges the two profiles for the two signs of $\Delta$. The
reflection is implemented by rescaling the monic gates according
to their leading $Z$ degrees.

## 2. Local profile criterion

At a point on $\Delta=0$ with a nonzero group take $d$ least with
$D_d>0$. Compute $D_d$ and $L_{iu}$ at that point.
It suffices to have strictly guarded regular inverses in the limiting
ring $U^4=0$ at both signed profiles
$$
 Z^k+sU^3 Z^{k-2}+
 \sum_{(i,u)\in I_d}\epsilon^u\frac{L_{iu}}{D_d^u}Z^iU^u ,
 \qquad \epsilon=\pm1 .                                               \tag{2}
$$
Use regularity in all active rows. In the charts of
[QUARTIC-POWERS-67](QUARTIC-POWERS-67.md) the prescribed top rows
are $D_2=D_3=0,D_5=s$. The fourth guard becomes $1+10hv$ at 32
or $1+77hv/9$ at 44. The polar chart at 44 requires $\kappa>0$.

Under this hypothesis any nearby failure of regular evaluation with
$y>0$ satisfies
$$
           y\le K\max_{d'<d,\ (i,u)\in I_{d'}}
                  |L_{iu}|^{3d/[u(d-d')]} .                        \tag{3}
$$
Constants may depend on the center and the maximum over an empty
set is zero. Otherwise there would be a sequence violating every
such constant with $N=S_d\asymp y^{-1/d}\to\infty$. Every smaller
weight has $S_{d'}/N\to0$ by the violation. Every larger one does
so by local boundedness. Also $B_*/N\to0$. After fixing the sign
the normalized targets converge to (2). The implicit function
theorem gives actual inverses in the nearby tables, a contradiction.
The free coordinates can be ignored and restored after lifting.
For a certified entire group, compactness gives the global estimate
$S_d\le K\max(B_*,\max_{d'\ne d}S_{d'})$ on all failures.

For $d=1$ a whole neighborhood off the wall is covered.
For $d>1$ the smallest exponent of (3) is $d/(d-1)$, attained by
$C_1$. Thus $y=O(r^{d/(d-1)})$ in a radius-$r$ ball on failures.
The relative volume is $O(r^{1/(d-1)})$ by the independent smooth
coordinate $C_0$. Every transverse differentiable arc is regular
on both sufficiently short punctured sides.

For any nonconstant arc with $y\asymp r^e$ and nonzero entries
$|L_{iu}|\asymp r^{a_{iu}}$, the individual scales grow with exponents
$$
                \theta_{iu}=(e-3a_{iu}/u)/d_{iu}.
$$
If the largest exponent is positive, exactly the maximizing terms
survive in the nonleading profile on a convergent normalized
subsequence. Thus different weights can compete on higher-order
arcs. Ordinary transverse perturbations of a nonpure center give (2).

## 3. Every first-layer winner reduces to a single second-layer test

Suppose a winning group in §2 contains $A_{k-p}\ne0$ at the center,
$2\le p\le k-1$. There is a different way to prove density one here.
It uses only the two signs of the single $VZ^{k-p}$ entry.
In particular neither of the three-entry groups needs a two-dimensional
family of inverses for this conclusion.

Write $\beta=|b|>0$, $D=3p-4$, $A=A_{k-p}$, and set
$$
 \tau^3=-\Delta/(s b),\quad
 N=\left(\frac{s^2|A|^3}{\beta y^2}\right)^{1/D},\qquad
 Z=t/N,\quad f=\tau N^{-2/3},\qquad U=fX^2,\quad V=-bf^2X,\quad W=UV .
$$
As in the [degree-44 exchange calculation](SWAP-REVIEW-44.md), the
relations are $U^2=V+f^2NZ-afU-cf^2,\ V^2=b^2 f^3U$. The top rows
at physical drops two and three exchange positions. Both products
and active rows use the same independent $V$ in place of the formal
second layer. For either budget the changed basis is invertible at
each finite step and $U^2,V^2\in E$. The first four products use the
same prefix, and the six-product ending uses only available linear
combinations and two ordinary products. Its top formulas follow by
the same drop count as at 44.

At any nearby target the normalized entry of $A$ is
$-\operatorname{sgn}(A b)$ in layer $V$. The other sizes, up to
constants depending on the fixed nonzero $A$ at the center, are
$$
\begin{aligned}
 |f|&\asymp y^{p/D}\beta^{-(p-2)/D},&
 f^2N&\asymp y^{(2p-2)/D}\beta^{-(2p-3)/D},\\
 A_{k-j}&:\quad |A_{k-j}| N^{p-j},&
 B_{k-j}&:\quad |B_{k-j}|\beta^{(p-2+j)/D} y^{(2j-p)/D},\\
 C_j&:\quad |C_j|\beta^{j/D}y^{(2j-D)/D}.&&
\end{aligned}                                                       \tag{4}
$$
In fact it suffices that all $A_{k-j}$ for $j<p$, all $B_{k-j}$
for $2j\le p$, and all $C_j$ for $2j\le D$ vanish at the center.
Only the nonfree indices with $j\ge1$ in the $C$ list are meant.
These vanishings follow from the least-weight condition of §2.
When $b=0$ at the center the two weak inequalities in the last two
lists may be replaced by strict ones, by the positive powers of
$\beta$ at equality.

For $p=2$ the only necessary vanishing just listed is $C_1=0$.
On failures $\beta\lesssim y^2$, giving fraction $O(r)$ when $b=0$
at the center and a neighborhood of regular programs off the wall
otherwise. Assume $p>2$. By (4) and the two signed inverse tests,
every failure in a sufficiently small ball with $y\beta>0$ satisfies
at least one of
$$
\begin{aligned}
 \beta&\lesssim y^{(2p-2)/(2p-3)},\\
 y&\lesssim r^{D/(2p-4)}\beta^{-1/2},\\
 y&\lesssim r^{D/(D-2)}\beta^{1/(D-2)},\\
 y&\lesssim r^{D/(p-4)}\beta^{p/(p-4)}\quad (p>4).
\end{aligned}                                                       \tag{5}
$$
Indeed if all ratios in (5) diverge, $f^2N\to0$, hence $f\to0$.
The three remaining tests force $rN^{p-2}\to0$,
$r/(yN)\to0$, and $r/(|f|N^2)\to0$ respectively. In the last
case $p\le4$ gives convergence automatically. These are precisely
the largest possible entries from the three earlier vanishing lists.
All later entries in (4) decay directly. The pure lower terms also
decay. This contradicts a failure by the regular signed limit.
The zero sets of $y,\beta$ have zero full-dimensional measure.

If $b\ne0$ at the center the relative volume bound from (5) is
$O(r^{2/(3p-6)})$. If $b=0$ at the center, the first region has
fraction $O(r^{1/(2p-3)})$ and the last three together have fraction
$O(r^{1/(p-2)})$. For the second region integrate $\beta^{-1/2}$
over $0<\beta\lesssim r$ before dividing by $r^2$ for the two
coordinates $\beta,y$. Thus all these points are density-one
centers. At $b=0$ this argument by itself makes no assertion on
a transverse arc that stays in $b=0$ or has unusually small $b$.

Consequently the only joint profiles still required for density one
outside pure compositions are
$$
 (B_6,C_1),\ (B_4,C_4)\quad\text{at 32},\qquad
 (B_9,C_1),\ (B_7,C_4),\ (B_5,C_7)\quad\text{at 44},
$$
together with the single second- and third-layer axes. For example,
the winner $A_7$ at 44 can use the single $B_7$ test even if
$B_3$ is nonzero.

## 4. A previously available joint limit at six

Five entries $C_1,C_2,C_3,B_6,B_5$ can be treated together using
the existing limiting results. The target is
$$
 Z^8+U^2(\xi Z^6+\eta Z^5)+U^3(3Z^6+p Z^5+m Z^4+w Z^3)
$$
with $(p,m,w,\xi,\eta)\ne0$.
For $w\ne0$ use
[QUARTIC-COVER](../degree32/function-field-abc/DIRECT-MF-19/QUARTIC-COVER.md).
For $w=0,\ m<13p^2/32$ use
[QUARTIC-THRESHOLD](../degree32/function-field-abc/DIRECT-MF-19/QUARTIC-THRESHOLD.md),
whose threshold exceeds $13/32$. In both cases take zero first-layer
source and solve for the second layer with the invertible horizontal
matrix. The full derivative is block triangular in the order first,
pure and third, second. Every dependence of the third layer on the
second involves a first-layer factor. The lifting argument is in
[CUBIC-LIFT §3](../degree32/function-field-abc/DIRECT-MF-19/CUBIC-LIFT.md).
For $w=0,\ m\ge13p^2/32$ use
[CUBIC-COVER](../degree32/function-field-abc/DIRECT-MF-19/CUBIC-COVER.md)
with its $\gamma=0$. This gives the simple root with strict guard.
For a physical application one can use $X/N^{1/4}$ to give a monic
quartic variable. A constant term in it is in the free space, and
the constant term in the $U^4$ table only lowers a carry by four
slots. The triangular divisions and top guards are unchanged.

By compactness the maximum scale of these five entries on a failure
is bounded by a constant times the maximum remaining scale, including
$B_*$. In particular the neighborhood conclusion off the wall holds
for all six-product centers whose least weight is at most three.

## 5. Every pure composition has density one in thin collars

The pure-composition set remaining in §3 is
$$
 \mathcal P_k=\left\{H(t)+e\ :\
 H(t)=t^k+\sum_{i=2}^{k-2}P_i t^i,\ e\in E\right\}.
$$
Its codimension is $3k-5$ in the centered monic slice, namely 19
or 28. Each point itself has a program. Form $X^2,X^4$, then
$t^2,t^3$ and apply Horner in $t^3$ to blocks of length three.
This uses two further products at 32 and three at 44.

Fix any center in $\mathcal P_k$. Intersect its radius-$r$ ball
with $|C_0|\le\delta$, where $0<\delta\le r$. All fractions in
this section use the volume of that intersection as denominator.
The nonpure coefficients are $O(r)$ and the background is bounded.
The volume of the collar is comparable to $\delta r^{n-2}$ by
the smooth coordinates of §1. These estimates also hold for an
adapted coefficient box.

At 32 the remaining weights after §4 are at least four.
Their scales and the background are $O((r/y)^{1/4})$ on the
collar with $y>0$. Thus every failure of regular evaluation satisfies
$$
 \begin{aligned}
 |C_j|&\lesssim r^{j/4}y^{1-j/4}\quad(1\le j\le3),\\
 |B_6|&\lesssim r^{1/6}y^{1/2},\qquad
 |B_5|\lesssim r^{5/12}y^{1/4}.
 \end{aligned}                                                     \tag{6}
$$
Integrating these five independent widths gives the relative bound
$$
 O\left((\delta/r)^{3/2}
       \min(1,\delta^{1/2}r^{-5/6})
       \min(1,\delta^{1/4}r^{-7/12})\right).                       \tag{7}
$$

At 44 use the two established joint tests $(C_1,B_9)$ and
$(C_1,C_2)$ of [QUARTIC-WALL-44](QUARTIC-WALL-44.md).
Put $R=(r/y)^{1/3}$ and $R_0=R+(r^{3/2}/y)^{2/5}$.
After removing $C_1,C_2,B_9$ the largest remaining scale is
$O(R_0)$, including the background. The second term accounts
for $B_8$. We have both $R_0\lesssim\sqrt{r/y}$ and
$R_0\lesssim R+r^{3/2}/y$. Thus on failures
$$
 \begin{aligned}
 |C_1|+|B_9|^{3/2}&\lesssim y R_0+\sqrt{y|C_2|}\lesssim\sqrt{ry},\\
 |C_1|&\lesssim r^{1/3}y^{2/3}+r^{3/2},\\
 |C_2|&\lesssim yR_0^2+|B_9|^3/y\lesssim r^{2/3}y^{1/3}+r^3/y .
 \end{aligned}                                                     \tag{8}
$$
The first line gives a relative bound
$$
        O\left((\delta/r)^{1/2}\min(1,\delta^{1/3}r^{-2/3})\right).
$$
One can sharpen it using the other two lines. At fixed $y$
the relative upper bound in the other coordinates, measured
against their full $O(r)$ widths, is a constant times
$$
 \begin{cases}
 y^{5/6}r^{-7/6}, & 0<y\le r^2,\\
 r^{5/2}/y,       & r^2\le y\le r^{7/4},\\
 y/r,             & r^{7/4}\le y\le r .
 \end{cases}                                                       \tag{9}
$$
The first range uses $C_1,B_9$, the other two use $C_1,C_2$.
Integrate from zero to $\delta$ and divide by $\delta$.
In particular for $\delta=\eta r$ with $0<\eta<1$ fixed, the
upper limit as $r\to0$ is $O(\eta)$.

Both budgets separately have density one of regular programs
in all collars with $\delta=o(r)$. Taking a small fixed $\delta/r$
also gives **positive lower density in ordinary balls**. These
conclusions leave open ordinary density one for general $\mathcal P_k$.

## 6. Tangent linear slices

Use centered monic affine coordinates at the same center $Y_0$.
Let $d_j,b_i$ denote the differentials of $C_j,B_i$ there.
In the tangent hyperplane $d_0(D)=0$ the exact identity
$$
 C_0(Y_0+D)=-\frac{k-1}{k}D_{n-2}D_{n-3}
$$
shows the wall itself has relative measure zero. The two factors
on the right are independent coordinates on that hyperplane,
also after imposing the further projected linear constraints below,
by the triangular change in §1. The remaining entries vanish at
the center and are their linearizations plus $O(r^2)$.

At degree 32, (6) with $y=O(r^2)$ gives exponents
$7/4,3/2,5/4,7/6$ for the widths of $d_1,d_2,d_3,b_6$.
Their excess over one sums to $5/3$. Thus in balls in the tangent
hyperplane the fraction lacking regular programs is $O(r^{5/3})$.
One may set any proper subset of those four coordinates to zero
and retain the sum of the remaining excess exponents.

At degree 44, (8) gives $|d_1|=O(r^{3/2})$, hence fraction
$O(r^{1/2})$ in the tangent hyperplane. Two further slices
in this hyperplane have density one as well.

* Set $d_1=d_2=0$. Then $|C_2|=O(r^2)$.
  The first line of (8) gives $|B_9|^{3/2}\lesssim yR_0+
  \sqrt{y|C_2|}=O(r^{5/3})$. Thus the fraction is $O(r^{1/9})$.
* Set $d_1=b_9=0$. Then $B_9=O(r^2)$. At $y\ge r^3$ the
  last line of (8) gives $|C_2|\lesssim yR_0^2+r^6/y
  =O(r^{4/3})$. The set $y<r^3$ has fraction $O(r\log(1/r))$
  by integrating the product of the two independent coordinates
  in the displayed identity. This gives fraction $O(r^{1/3})$
  in the slice.

The assertions use tangent linear slices and do not assign
regularity on the curved hypersurface $C_0=0$ itself.

## 7. The remaining ordinary-ball question

For a direction at $Y_0\in\mathcal P_k$ with $d_0\ne0$, take $N=1$
and send the step to zero. The limiting test is
$$
 H(Z)+U^3\left(sZ^{k-2}+\sum_{j=1}^{k-2} w_j Z^{k-2-j}\right),
 \qquad w_j=s\,d_j/d_0,\qquad U^4=0.                               \tag{10}
$$
All first- and second-layer direction coordinates drop out.
A strictly guarded regular inverse for almost every vector
$w\in\mathbb R^{k-2}$ at the fixed $H$ is sufficient for ordinary
density one, by lifting and bounded convergence. This is a six-
or nine-label test. At a pure power other results already give
ordinary density one.

Taking $N\to\infty$ cannot by itself give the required regular inverse
in the two charts of QUARTIC-POWERS-67. This erases $H-Z^k$ and
all the lower $w_j$, leaving $Z^k+sU^3 Z^{k-2}$. The continuous
scaling $(Z,U)\mapsto(\lambda Z,\lambda^{2/3}U)$ with $\lambda>0$
fixes this target after division by $\lambda^k$. A nonconstant
solution orbit gives a Jacobian kernel. At seven the positive
$\kappa$ changes to $\kappa/\lambda^2$. At six the only fixed
choice has all 24 unknowns zero. Indeed the five prefix coefficients
have nonzero weights and every end-gate correction has strictly
smaller weight than the monic quantity to which it is added.
At this fixed choice the derivative in all five coefficients of
$N$ in the six-product formula vanishes, since
$(K(M-N)+F)(M+N)=KM^2-KN^2+FM+FN$ and $F=N=0$.
This obstruction concerns just this one regular-inverse argument.

There is a quantitative angular criterion for (10). In a unit box
on independent tangent coordinates, $d_0,\ldots,d_{k-2}$ are independent
uniform on $[-1,1]$. Writing $m=k-2$, the substitution $w_j=s\,d_j/d_0$
gives the density
$$
 \frac{1}{(m+1)2^m s^m}
   \min\!\left(1,\frac{s}{\|w\|_\infty}\right)^{m+1}.              \tag{11}
$$
Integrate $|d_0|^m/s^m$ over the allowed interval for $d_0$.
The integral of (11) over labels without a certified limiting inverse
bounds the upper limiting fraction of actual misses. Other solutions
and unbounded lifts could reduce that fraction.

By §5 the upper limiting contribution of $\|w\|_\infty>T$ to
the actual missed fraction is $O(T^{-5/2})$ at 32 and $O(T^{-2})$
at 44. Indeed the indicated region has $|d_0|\le s/T$ on the unit
box. Use the collar bounds with relative thickness $s/T+O(r)$
to account for the quadratic difference from $C_0$, and multiply
by its thickness to return to the full box. Thus the unresolved
part of the ordinary density test can be studied on bounded
label ranges with a controlled tail.

## Exact checks

[quartic_weight_groups.py](quartic_weight_groups.py) enumerates the
rational weights, verifies the volume exponents in (5), and checks
the collar and tangent powers. [swap_review44.py](swap_review44.py)
tests the physical exchange in the two seven-product charts.
See the [replay](quartic-weight-groups-replay.txt). These checks
do not certify any additional limiting inverse.
