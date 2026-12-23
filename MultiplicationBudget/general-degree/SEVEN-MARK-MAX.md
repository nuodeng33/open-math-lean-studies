# A sharp seven-position bound for one degree-44 pencil

Use ordinary univariate polynomials throughout. Every product in
the construction has degree at most 44. We start with $1,X$ and use
seven nonscalar products. No assumption on a different budget enters.

**Theorem.** Fix a weak point in the seven-product chart, including
the two final factors and the readout, with the prefix pivot $h\ne0$
as below. Count real positions in its projective pencil admitting
one actual product modulo the available readouts. If this number is
finite, it is at most **seven**. Even allowing an infinite family of
positions, at most seven unordered markings can participate in a
regular two-position representation. There are at most 21 such
unordered pairs at this weak point.

Both bounds are attained simultaneously. We give an ordinary rational
monic polynomial of degree 44 with one weak point having exactly
seven real positions. All seven use distinct leading arm coefficients
inside the respective product. **Every two** of the seven give a
regular real program for that same target. A second rational example
also has the following properties.

* On a whole neighborhood of the target, each of the 21 pairs has
  its own analytic continuation to real programs.
* On a dense open subset of that neighborhood the 21 continuations
  use 21 different spaces after three products. At the central target
  they all use the very same space even after four products.
* Changing just the coefficients at $3,5,6$ realizes all the local
  coincidences described in [the chamber calculation](SEVEN-MARK-CHAMBERS.md).
  A small transverse sphere has 982 complementary regions.

The number seven is per **fixed weak point**. There is no upper bound
of 21 here on the total number of programs over the target. Likewise
the statement about 21 different prefixes is local in the target.

## 1. Markings and the exceptional case of the quintic test

Use [the marked curve coordinates](MARKED-CURVE.md) and write
$$
 \begin{gathered}
 L=X^4+dX^2+eX,\qquad H=X^8+a_H X^6+b_H X^5+f X^4+
                         c_H X^3+jX^2+kX,\qquad T=HL,\\
 u=a_H-2d,\qquad v=b_H-2e,\qquad
 h=c_H-a_H e-b_H d+2de,\\
 \mathcal U=(H,L,X^2,X),\quad V=(T,H,L,X^2,X,1),\\
 \mathcal B=(H^2,HX^2,HX,LX^2,LX,X^3).
 \end{gathered}
$$
We identify tuples of coefficients with their linear combinations
when the basis is specified. Take
$$
 \begin{aligned}
 F&=T^2+TP+M+F_V,\qquad G=TW+N+G_V,\\
 Y&=FG+Y_V,\qquad P,W\in\langle\mathcal U\rangle,\quad W_H=1,\\
 M,N&\in\langle\mathcal B\rangle,\qquad F_V,G_V,Y_V\in\langle V\rangle .
 \end{aligned}                                                     \tag{1}
$$
This is the 45-dimensional weak parameter space, of dimensions
$8+4+3+6+6+6+6+6$. Its output is monic centered of degree 44.
A degree-44 neighborhood follows from a neighborhood in its 43
coefficients by free translation and leading rescaling.

In the six coordinates on $\mathcal B$, the square of an element
of $\langle\mathcal U\rangle$ modulo $\langle V\rangle$ is
$$
 q(A,B,C,D')=(A^2,2AC,2AD',2BC-uB^2,2BD'-vB^2,2CD'-hB^2).
$$
At a finite position $\lambda$ the equation for a product is
$$
 q(Z)=q(P+\lambda W)-4(M+\lambda N)=(p,a,b,c_1,d_1,e_1).             \tag{2}
$$
Indeed the arms are $T+(P+\lambda W\pm Z)/2$. Their product agrees
with $F+\lambda G$ modulo $\langle V\rangle$. Real constants in
the arms can be absorbed into readouts. Two distinct positions
permit interpolation to obtain $F,G$. The first four gates give
$X^2,X^4,H,T$, using the explicit product in
[the bound and its proof §4](SEVEN-MARK-BOUND-CHECK.md) for $H$
up to a readout. Thus two real markings give a genuine seven-product
output with only the last multiplication remaining.

The usual [two quintics](PENCIL-44.md) use a division by
$\Delta=va-ub$. In our example both $\Delta$ and
$\mathcal N=vc_1-ud_1$ vanish identically. Instead put
$$
 D=(ab-2pe_1)/(2h),\qquad R_a=(pc_1+uD)^2-a^2D .
$$
At a marking $D=(AB)^2$. The polynomial $R_a$ is of degree at
most seven since the would-be leading term of degree eight comes
from $q(W)$ and cancels. In the open chart $p>0,au\ne0$ the
equivalent equations and real recovery are
$$
 \begin{gathered}
 z=(pc_1+uD)/(pa),\qquad R_a=0,\quad \mathcal N-z\Delta=0,\\
 Z=\sqrt p\,\big(1,z,a/(2p),b/(2p)\big).
 \end{gathered}                                                     \tag{3}
$$
For the bound including infinity, repeated factors, multiple
markings at one position, and identities among the tests see
[the full proof §§1–3](SEVEN-MARK-BOUND-CHECK.md). In particular
at seven distinct positions the two proportionalities making
$\Delta,\mathcal N$ identically zero are forced. Conversely those
identities alone do not guarantee seven simple real positions.

## 2. Two explicit rational constructions

Use the following data in (1).
$$
 \begin{aligned}
 H&=X^8+6X^6+6X^5-4X^4+35X^3/2+4X,\quad L=X^4+2X^2+2X,\\
 P&=(3,2,0,3),\qquad W=(1,11/6,1,1),\\
 F_V&=(1,-1,4,-2,0,-2),\quad G_V=(-3,0,4,-2,0,-3),\\
 Y_V&=(-3,1,3,4,-3,1).
 \end{aligned}
$$
Here $(u,v,h)=(2,2,3/2)$. In both constructions let
$$
 p=\lambda^2+\tfrac45(\lambda+1),\qquad A_0=\lambda^2+2\lambda .
$$
Start with $C_0=-55p/36$, $E_0=-73p/36$. For the second construction
only, change them to
$$
 C_0=-55p/36-\frac{231458+11285\lambda}{10^{14}},\qquad
 E_0=-73p/36+\frac{2335+251471\lambda}{10^{14}} .
$$
Choose $M,N$ by requiring the right side of (2) to be
$$
                   (p,2A_0,2A_0,2C_0,2C_0,3E_0/2).                \tag{4}
$$
This is possible and unique since these quadratics have exactly
the leading vector $q(W)$. The constant and linear coefficients
of the difference from $q(P+\lambda W)$ recover $M,N$ by division
by four with the signs of (2). This completes the specification of
both targets. For the second the [transcript](seven-mark-max-replay.txt)
also prints all 45 ordinary coefficients.

Now $p=(\lambda+2/5)^2+16/25>0$, and
$$
 D=\tfrac43 A_0^2-p E_0,\quad
 J=p C_0+D,\quad z=J/(p A_0),\quad R=R_a/4=J^2-A_0^2D .
$$
For the first example
$$
 R=\frac{(p^2-A_0^2)(9p^2-16 A_0^2)}{36}.
$$
It has exactly the seven simple roots
$$
                 -6,\ -6/5,\ -1,\ -2/5,\ -2/7,\ 2/5,\ 2/3 .
$$
The factorization comes from choosing two levels of $p/A_0$.
For the second example the degree remains seven and the signs
at distance $1/2000$ on either side of each listed value are
opposite by rational calculation. These disjoint intervals avoid
both roots of $A_0$. Thus all seven positions are real, finite
and simple in the first equation of (3). The other equation holds
identically by (4). There are no other positions, including infinity,
by the root-order proof of the bound. The small affine change in
the second construction is used for the stronger independence
test of §3.

## 3. Regularity in the full weak chart

Write $\xi$ for the 45 weak variables in (1). At each of the seven
roots first solve $R_a=0$ for its position near that root. Use the
second equation of (3) to define the remaining scalar error $f_i$
on the weak chart. At the central data its differential is
$$
                  df_i=d\mathcal N(\lambda_i)
                                   -z_i\,d\Delta(\lambda_i).       \tag{5}
$$
Here one differentiates all weak variables at a **fixed** position.
The terms from $d\lambda_i$ and $dz_i$ vanish because the central
$\mathcal N,\Delta$ are identically zero as polynomials. The
eliminations in (3) are invertible on these neighborhoods, including
their first differentials.

The [first verifier](seven_mark_max.py) certifies that the 43
rows of $dY$ and any two rows (5) are independent for both
examples. For the second example it also certifies the following
facts.

* $(Y_0,\ldots,Y_{42},d,e)$ are local coordinates on weak space.
  The corresponding determinant is 977927 modulo 1000003 in the
  indicated script order.
* Restricted to variations of $d,e$ keeping $Y$ fixed, any two
  rows (5) have rank two. Restricted to $d,e,Y_3,Y_5,Y_6$ any
  five have rank five.

For each pair the ordinary inverse theorem now solves $f_i=f_j=0$
analytically in $d,e$ as functions of $Y$. Every marked pair gives
a local section on the full target, including changes to all the
other coefficients. At the first example one may use the stacked
45 rows directly, without the separate coordinate check. At the
second, the 21 inverse neighborhoods can be intersected. Every nearby
position satisfying (2) at any nearby weak point is among the seven
candidates, since the seven roots stay simple, real and finite, and
the degree and all guards persist. The only test remaining at each
root is $f_i=0$. Thus locally these are the complete pair lists.

For a fixed $Y$ in the common neighborhood two weak points here
have the same three-product space if and only if they coincide.
Indeed that space determines $a_H,b_H$ by reading the top part
of its unique monic octic modulo $\langle1,X,X^2,X^4\rangle$.
Since $Y_{42}=4a_H+3d$ and $Y_{41}=4b_H+3e$, these two numbers
determine $d,e$, and hence the weak point by the coordinate test.
The [coincidence calculation](SEVEN-MARK-CHAMBERS.md) proves that
all 21 spaces are distinct off a finite union of hypersurfaces.

## 4. Two independent checks of the differential

Run in this directory with assertions enabled, Python 3.10 or newer
and python-flint.

~~~text
python -B seven_mark_max.py
python -B seven_mark_direct.py
~~~

The first check varies the entries of $\xi$ in the following order.
$$
 (d,e,a_H,b_H,f,c_H,j,k),\quad P,\ W_{\rm tail},\ M,\ N,\ F_V,\ G_V,\ Y_V .
$$
It forms all 43 ordinary coefficients of (1), then the three
coefficients each of $\mathcal N$ and $\Delta$. Each is of degree
at most eight along an individual coordinate line. Even in total
degree, $H,L$ are affine, $T$ is quadratic, $F$ has degree at
most four and $G$ at most four. The square entries and the two
tests involving $u,v$ obey the same bound. Thus the eight values
at displacements $\pm1,\ldots,\pm4$ with positive-side weights
$(672,-168,32,-3)/840$ and opposite negative-side weights give
the exact derivative. The script uses rational arithmetic for
these rows before reduction. It evaluates (5) at all seven roots
and checks the stated minors and the [normal incidence tests](SEVEN-MARK-CHAMBERS.md).

The [independent verifier](seven_mark_direct.py) for the second
example has no dependency on the first. It uses the different
prime 2065961, reconstructs both factors by ordinary polynomial
subtraction at positions 0 and 1, then recovers the six readouts
of every actual product by descending degree. At each position
its fourteen coordinates describe
$$
 V_i=(T+U_i/2)^2-\frac{s_i}4(H+y_i L+c_i X^2+d_iX)^2+B_i,
 \qquad U_i\in\langle\mathcal U\rangle,\quad B_i\in\langle V\rangle .
$$
The data are $U_i=P+\lambda_i W,\ s_i=p_i>0$ and the three lower
entries from (3). The difference of squares is evaluated by
one split product. For the differential the two sets of fourteen
entries are independent. The remaining coordinates are the eight
prefix entries, one scalar $\beta=\lambda_i$ and the six final
readout entries. This gives 43. Put
$$
 \delta=(U_j)_H-(U_i)_H,\qquad
 G=(V_j-V_i)/\delta,\qquad F=V_i-\beta G .
$$
The computation uses the product rule, including
$\dot G=(\dot V_j-\dot V_i-\dot\delta\,G)/\delta$ and the derivatives
of the moving bases. Every one of the 21 resulting $43\times43$
matrices is invertible. The inverse rows for $d,e$ on the three
specified ordinary coefficients reproduce the incidence tests.

In each modular computation the degree-seven polynomial splits
with seven distinct residues, and every denominator used is a
unit. More explicitly, localize the rational coefficients away
from the prime, including the inverse of the leading coefficient.
The seven roots are integral over this local ring. Reduction in
a prime of the splitting field above the chosen prime therefore
sends the seven roots bijectively to the listed residues. The
checks run over all subsets that are required, so no matching
with real order is necessary. A nonzero modular minor proves
nonvanishing in characteristic zero. The real roots and positive
splits were proved independently over the rationals. The upper
bounds on ranks in the dependent cases follow from the incidences,
not from modular rank loss.

None of these local computations excludes other weak points at
the same target or a different open set missed by every pencil.
