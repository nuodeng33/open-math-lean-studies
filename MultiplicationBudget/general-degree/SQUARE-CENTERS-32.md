# Six products near squares of quartic compositions

All statements concern ordinary real degree 32 with six products.
Work on the centered monic slice. Set $E=\langle1,X,X^2,X^4\rangle$,
$S=[\sqrt Y]_+$ including the constant term, $R=Y-S^2$ and
$\tau=R_{15}$. Use the independent coordinates $t,P_i,A_i,B_i,C_j,e$
of [the quartic density theorem](QUARTIC-DENSITY-67.md), in particular
$$
 t=X^4+aX^2+bX+c,\qquad \Delta=C_0=Y_{27}-7Y_{30}Y_{29}/8.
$$
A missing regular program means that no regular six-product program
of the charts used here is available. All upper bounds on these
failures also bound the complement of the exact image.

## 1. Two more independent conditions at 32

At every center on $\Delta=0$ **or** $Y_{29}=0$, regular programs
have ambient density one, with at most the following exception:
$$
 \boxed{\quad
 Y=(t^4+A t^2+B t+D)^2+e,\qquad e\in E.
 \quad}                                                        \tag{1}
$$
The possible exception has codimension 21 in the centered monic
slice and dimension six modulo $E$. On $Y_{29}=0$ the same formula
requires $b=0$ and has dimension five modulo $E$.
All these centers have exact programs. The ordinary density-one
property at $t^8+E$ is already in [the cubic remainder test](QUARTIC-POWERS-67.md).
For $A=B=0$ and arbitrary real $D$, [the signed selection](CONSTANT-SQUARE-32.md)
now proves ambient density one as well. The [positive quadratic case](SQUARE-POSITIVE-32.md) does the same
when $A>0,B=0$. For $A<0$ and $B\ne0$ see also
[the exceptional family](SQUARE-ZERO-32.md) in §7 there.
The exception in (1) is a necessary condition for a failure of
ambient density one at these centers, with no assertion that such
a failure occurs.

For $Y_{29}=\Delta=0$ use the argument on $\Delta=0$. If
$Y_{29}=0,\ \Delta\ne0$, the [odd weight theorem](../degree32/function-field-abc/DIRECT-MF-19/ODD-WEIGHTS.md)
gives regular programs off $Y_{29}=0$ in a neighborhood, since
the next odd coefficient $Y_{27}$ is nonzero.
On $\Delta=0$ only $Y=H(t)+e$ remains after
[the quartic density theorem](QUARTIC-DENSITY-67.md), where
$$
 H(t)=t^8+P_6t^6+P_5t^5+P_4t^4+P_3t^3+P_2t^2 .
$$
Set
$$
 A=P_6/2,\quad B=P_5/2,\quad D=(P_4-A^2)/2,\qquad
 u=P_3-2AB,\qquad v=P_2-2AD-B^2 .
$$
Then
$$
 S=t^4+At^2+Bt+D,\qquad R=ut^3+vt^2-2BDt-D^2+e.
$$
Indeed the right hand remainder has degree at most twelve.
Thus $\tau=0$. If $u\ne0$ then $R_{12}\ne0$ and
[the four-coefficient tail theorem](../degree32/function-field-abc/DIRECT-MF-19/TAIL-FOUR.md)
gives regular A programs throughout a neighborhood off $\tau=0$.
If $u=0,\ v\ne0$, the largest nonzero active remainder index is 8.
By [the transverse remainder theorem, §1](../degree32/function-field-abc/DIRECT-MF-19/TAIL-TRANSVERSE.md),
nearby failures satisfy $|\tau|\lesssim r^{7/6}$ in a ball of radius $r$.
Indeed the smallest of the exponents $7/(i-8)$ for $9\le i\le14$
is $7/6$. This bounds the fraction by $O(r^{1/6})$.
Only the independent conditions $u=v=0$ remain, giving (1).
In particular the 19 conditions defining the composition set leave
two more independent pivots $P_3,P_2$ in this argument.

For a concrete distinction, $t^8+t^3$ and $t^8+t^2$ are both
compositions. Their tests use $R_{12}$ and $R_8$, respectively.
The center $(t^4+t+1)^2$ reaches the last case. The test does
not label it as a gap.

## 2. The exact link between the two normal coordinates

The two hypersurfaces $\Delta=0$ and $\tau=0$ have independent
normals, since they are monic in $Y_{27}$ and $Y_{15}$ respectively,
with only higher rows in their other terms. There is also an exact
identity between the different coefficient systems, valid at every
centered monic target:
$$
\begin{aligned}
 \tau={}&C_3-\tfrac12\big(
 P_6 C_1+P_5 C_0 + A_6 B_5+B_6 A_5
                 -a(B_6 C_1+B_5 C_0)-b C_0 C_1\big)\\
       &+\tfrac18\big(3 A_6 C_0^2+3B_6^2 C_0-2a C_0^3\big).
\end{aligned}                                                       \tag{2}
$$
To verify it write $S=t^4+U t^2+Vt+W$ with the last three
coefficients of degree at most three in $X$.
Put $L_i=P_i+A_i X+B_i X^2+C_{6-i}X^3$ for $i=4,5,6$.
Then $2U=L_6$ and $2V=L_5-[U^2/t]_+$.
Only the cubic term in $2UV\bmod t$ must be subtracted from $C_3$.
All quotients from products of two cubics have degree at most two.
For two cubics the reductions of $X^4,X^5,X^6$ have cubic entries
$0,-a,-b$. Substitution gives (2). At every composition center this
implies
$$
             d\tau=dC_3-A\,dC_1-B\,d\Delta .                     \tag{3}
$$

There is a useful uniform bound on compact sets. Put $\rho$ equal
to the maximum modulus of all the $A_i,B_i,C_j$, including $C_0$.
On failures with $y=|\Delta|>0$,
$$
                         |\tau|^4\lesssim \rho^3 y .             \tag{4}
$$
In fact [the five-coefficient estimate, (6)](QUARTIC-WEIGHT-GROUPS.md)
applies with $\rho$ in place of $r$. Its proof uses only a bound
on the remaining coordinates, and their background scale stays
bounded while $(\rho/y)^{1/4}\ge1$. In particular
$$
 |C_j|\lesssim \rho^{j/4} y^{1-j/4}\ (j=1,2,3),\quad
 |B_6|\lesssim \rho^{1/6}y^{1/2},\quad
 |B_5|\lesssim \rho^{5/12}y^{1/4}.
$$
Each term in (2) is then $O(\rho^{3/4}y^{1/4})$. For instance the
two terms with $A_6B_5,B_6A_5$ are bounded by the same expression
times $O(\rho^{2/3})$. This proves (4). No exchange of the two
products or correlation between selected inverse branches is assumed.

## 3. Tangent hyperplanes and the angle of a possible failure

At a composition center with $u=0$, let $T_\Delta,T_\tau$ denote the
two **affine tangent hyperplanes**. In balls of radius $r$ within
the indicated subspaces the fraction without regular programs is
bounded by $O(r^\alpha)$ for these values of $\alpha$.

| center | $T_\Delta$ | $T_\tau$ | $T_\Delta\cap T_\tau$ |
| --- | ---: | ---: | ---: |
| $v\ne0$ | $73/42$ | $9/7$ | $227/84$ |
| $v=0$ | $13/6$ | $2$ | $41/12$ |

The second row applies to every point of (1). In particular the
bounds in ordinary balls and in an affine tangent hyperplane
address different questions.

First consider $\tau\ne0$, writing $z=|\tau|$. By the four-coefficient
tail theorem a failure requires, for $j=1,2,3,4$,
$$
 |R_{15-j}|\lesssim z\left((r/z)^{1/5}
                    +{\bf1}_{v\ne0}\,z^{-1/7}\right)^j.           \tag{5}
$$
Indeed all active rows of $R$ through degree 10 have magnitude
$O(r)$ at (1). At the other centers they have magnitude $O(r)$
above degree 8, and are bounded below that cutoff and at it.
The $S$ coefficients are bounded and $z=O(r)$.
This proves (5) directly from the maximum in that theorem.

On $T_\Delta$ we have $y=O(r^2)$. The four widths for
$C_1,C_2,C_3,B_6$ from §2 have exponents
$7/4,3/2,5/4,7/6$. Subtracting one from each and summing gives
$5/3$. By (4), $z=O(r^{5/4})$. Substitute this into (5), which
is increasing as a function of $z$. At $v=0$ each exponent in
(5) is $1+(5-j)/20$, adding $1/2$ to the exponent on the
relative volume. At $v\ne0$ the exponent for $R_{14}$ is
$15/14$, and no other row in (5) gives an additional saving.
This proves the first column of the table.

On $T_\tau$ we have $z=O(r^2)$. At $v=0$ the four exponents
from (5) are $2-j/5$, contributing a total excess of 2. At
$v\ne0$ the three effective exponents are $2-2j/7$ for $1\le j\le3$,
contributing $9/7$. On the intersection the bound on $z$ remains
the same. Use $C_1,C_2,B_6$ again, omitting $C_3$ by (3).
This adds $5/3-1/4=17/12$ to either exponent and gives the last
column.

For these volume calculations the chosen linearized constraints
are independent. In descending coefficient order the differentials
of $\Delta,B_6,C_1,C_2,C_3$ have unit pivots at $27,26,23,19,15$.
When $d\tau$ is imposed it replaces $dC_3$. The four remaining
differentials of $R_{15-j}$ have unit pivots at $14,13,12,11$.
All Taylor errors are $O(r^2)$ and hence fit within the asserted
widths. This justifies multiplying relative widths in linear
coordinates on each slice.

The nonlinear zero sets used in the integration have zero relative
volume. For $Y_0+D'$ in $T_\Delta$ one has
$\Delta=-7 D'_{30}D'_{29}/8$. Both factors can be varied
independently even with the additional constraint $d\tau=0$.
To see that $\tau$ is not identically zero even on the intersection,
put $G=X^8+X^7$ and take $Y_0+2sSG$. Its polynomial square root
part is $S+sG-s^2/2$, since $G^2-S$ has degree fifteen and
leading coefficient two. Thus $\tau=-2s^2$ on this line, which
is tangent to both hypersurfaces. Nonzero real polynomials have
null zero sets in the respective affine spaces.

There is also a restriction on individual differentiable arcs
outside the closed image. At a center of (1), a velocity with
$d\Delta=0$ must satisfy
$$
 d\Delta=dC_1=dC_2=dC_3=dR_{14}=dR_{13}=dR_{12}=dR_{11}=0 .
$$
Indeed neither $\Delta$ nor $\tau$ vanishes on a missed point,
by [the closed B hypersurface](QUARTIC-DENSITY-67.md) and
[the closed A hypersurface](../degree32/function-field-abc/DIRECT-MF-19/README.md).
The widths of §2 give the first four equalities when $y=o(r)$,
where $r$ may now be the absolute arc parameter. Equation (4)
gives $z=o(r)$, and (5) gives the other four. Thus eight independent
linear conditions apply to this class of tangencies.

## 4. Thin regions in the full coefficient space

At a center of (1) restrict a radius-$r$ ball to $y\le\delta$,
where $0<\delta\le r$. Put $\lambda=\delta/r$. The possible missed
fraction **within this region** is
$$
 O\!\left(\lambda^2\,
       \min(1,\delta^{1/2}r^{-5/6})
       \min(1,\delta^{1/4}r^{-7/12})\right).                     \tag{6}
$$
The first three $C_j$ widths contribute $\lambda^{3/2}$.
The two $B_i$ widths give the two minima. By (4) the remaining
region has $z\lesssim r\lambda^{1/4}$, and (5) bounds the four
remaining relative widths by $O(\lambda^{(5-j)/20})$. Their product
contributes $\lambda^{1/2}$. For any $\delta$ here use the actual
smooth coordinates rather than their first differentials. The
same triangular pivot argument applies with $B_5$ added at row 22.
The denominator is comparable to $\delta r^{30}$ on the
31-dimensional centered monic slice. No lower bound on $\delta$
relative to $r^2$ is required.

In the direction box of [the angular calculation, §7](QUARTIC-WEIGHT-GROUPS.md)
this bounds the upper limiting contribution of labels of norm
greater than $T$ to actual misses by $O(T^{-3})$. The corresponding
directions have $|d\Delta|=O(1/T)$ in that box, so take
$\delta/r=O(1/T)+O(r)$ and multiply the conditional estimate by
the relative thickness. This leaves the set of directions with
generic nonzero first derivatives unresolved.

## Checks

[The exact calculation](square_center32.py) obtains (2) by two
symbolic polynomial divisions. It also works directly with ordinary
coefficients, recovers $t,S,R$ from scratch, checks (3) by division
by $S$, and tests the transverse line and the rational exponents.
See the [replay](square-center32-replay.txt). Use Python with
assertions enabled, SymPy and python-flint. The interval and
algebraic results cited above are separate inputs. The [additional
input checks](square-inputs32-replay.txt) include the 8,935 tail
cells, all eleven signed remainder axes, the thirteen odd weights,
the quartic threshold tests and the 16,146 third-layer cells.
No conclusion
here uses local convexity or a different budget.
