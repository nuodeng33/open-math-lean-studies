# Five derivatives of the degree-44 fold recover the prefix and terminal factors

Use the centered monic degree-44 polynomial map in
[CUBIC-LINE §1](CUBIC-LINE.md). We work over $\mathbb C$, in the
39 output rows $3,5,\ldots,42$ obtained by ignoring
$E=\langle 1,X,X^2,X^4\rangle$. Write
$$
 V=E+\langle H,T\rangle,\qquad T=H L,\quad
 L=X^4+dX^2+eX,\qquad Y=FG+tT+sH\bmod E .
$$
The source coordinates of $t,s$ are $37,38$ respectively, counting
from zero. Call their plane the readout plane. The horizontal
critical divisor is the one that varies in these coordinates.
Its image closure $D_F$ is an irreducible hypersurface by
[CRITICAL-WALLS §§3–4](CRITICAL-WALLS.md). At a general point the
map has a fold there and there is no escaping ordered inverse.
[SEVEN-GENERIC-FIBER](SEVEN-GENERIC-FIBER.md) also establishes
that every other critical factor on this chart is contracted.

**Theorem.** At a geometric general point $Y$ of $D_F$ the
fifth-order Taylor data of the hypersurface, including the point
itself, recover $V$ and the two actual monic factors $F,G$
of degrees 24,20 by rational operations. In particular all finite
critical preimages give these same data. There is precisely one
unlabelled critical orbit by [the marking test](TERMINAL-MONODROMY-44.md).
Other **regular** preimages are permitted. The theorem is about the
hypersurface regardless of whether an open real gap is incident to it.

The method uses the fact that a plane of possible final readouts
is tangent all along a curve on the hypersurface. A single tangent
line, or only a test of the octic's first-order equations, does
not supply the data used here.

## 1. The possible low planes

Normalize the conormal $k$ by $k_3=1$, possible at a general fold.
All four omitted coordinates are killed by $k$. Let
$$
 A=Y_{42},\qquad B=Y_{41},\qquad C=Y_{39}/4-AB/6 .
$$
For the octic put $u=H_6$, $v=H_5$, $w=H_3$. The three top
equations of [HIGH-PAIR-44](HIGH-PAIR-44.md) and $k(H)=0$ give
$$
 d=(A-4u)/3,\qquad e=(B-4v)/3,\qquad
 w=(7uv-Bu-Av)/3+C=-k_8-k_6u-k_5v .
$$
Thus the octic modulo $E$ is on the conic
$$
   a u v+b u+c v+d_0=0,\qquad
   (a,b,c,d_0)=(7/3,k_6-B/3,k_5-A/3,k_8+C).                        \tag{1}
$$
At a general point $a d_0-b c\ne0$. In homogeneous coordinates
$\mathbf h=(m,x,y)$ for $(1,u,v)$ a parametrization is
$$
  \mathbf h(\theta)=D(1,\theta,\theta^2)^{\mathsf T},\qquad
  D=\begin{pmatrix}c&a&0\\0&c&a\\-d_0&-b&0\end{pmatrix}.
$$
This is the conic including the point at infinity of the parameter
line. For a monic candidate $\theta=u$.

All candidate planes through the point lie in one **linear
six-space of tangent directions**, described as follows. The
coordinates are $(\mathbf h,\mathbf l)$ in two triples, unrelated
to the residue $h$ used elsewhere. For $\mathbf h=(m,x,y)$ put
$$
  w_*=-k_8m-k_6x-k_5y,\qquad
  j=(3w_*+Bx+Ay-3Cm)/7 .
$$
Insert the entries
$$
 (12,10,9,7)\ \longleftarrow\
       \big(m,(Am-x)/3,(Bm-y)/3,w_*+(Bx+Ay-8j)/3\big)
                                                                    \tag{2}
$$
and insert $\mathbf l$ at $(8,6,5)$. Choose row 3 by annihilation
under $k$, and all other entries zero. This is an injection since
the first three entries recover $\mathbf h$.
Indeed on the conic with $m\ne0$ we have $j=muv$. Equation (2)
then gives precisely the four upper entries of $mT$. The readout
plane has octic direction $H_0=(0,\mathbf h)$ and another direction
$W=(\mathbf h,\mathbf l)$ up to scalings and multiples of $H_0$.
This construction allows every choice of the remaining three
entries of $T$. It uses no choice of the lower entries of $H$.

## 2. A system of four homogeneous equations

Write the hypersurface locally as the graph of row 3 over all
the other rows. For a tangent direction $V_0$ in (2), let
$P_j(V_0)$ be the degree-$j$ term of the Taylor expansion of
this graph in that direction, with the factorial already included.
Let $S$ be the Hessian, so $P_2(V_0)=V_0^{\mathsf T} S V_0/2$.

At a general point of the horizontal divisor, vary the two final
readouts with all earlier data fixed. The determinant in their plane
has nonzero partial derivative in $s$ by CRITICAL-WALLS. Its zero
curve has a local parameter given by change of $t$. In the output
plane it traces a germ
$$
               Y+\xi W+q(\xi)H_0,\qquad q=O(\xi^2),
$$
where the coefficient of $T$ in $W$ is one before projective
rescaling. At **each** point of this germ the normal kills both
readout directions. Thus on these vectors the graph minus its
linearization vanishes together with its derivative along $H_0$.

At first order in the derivative and second order in the value
we get $H_0^{\mathsf T}SW=0$ and $P_2(W)=0$. Put
$$
 \begin{aligned}
   A_2&=P_2(H_0),& C_1&=[z]P_3(W+zH_0),\\
   D_1&=[z]P_4(W+zH_0),& C_2&=[z^2]P_3(W+zH_0).
 \end{aligned}
$$
At the next order the derivative gives $2A_2 q_2+C_1=0$ with
$q_2=[\xi^2]q$. In the value, $q_3=[\xi^3]q$ has coefficient
$2A_2 q_2+C_1$ at order five and thus drops out. The necessary
equations are
$$
 \begin{aligned}
   R_2&=P_2(W)=0,\\
   R_3&=P_3(W)=0,\\
   R_4&=4A_2 P_4(W)-C_1^2=0,\\
   R_5&=4A_2^2 P_5(W)-2A_2 C_1 D_1+C_1^2 C_2=0 .                   \tag{3}
 \end{aligned}
$$
All remain necessary if $A_2=0$ since then $C_1=0$.
In our application $A_2\ne0$ at a general fold, checked in §5.

The bottom right $3\times3$ block $S_{ll}$ is nonsingular by §5.
Put $U=-S_{ll}^{-1}S_{lh}$, $B_0=S_{ll}^{-1}D^{-\mathsf T}$.
For every finite $\theta$, all projective directions of the
required upper type satisfying the mixed Hessian condition are
among
$$
 W=\big(r\mathbf h,\ rU\mathbf h+
  x_1 B_0(-\theta,1,0)^{\mathsf T}
       +x_2 B_0(0,-\theta,1)^{\mathsf T}\big),
 \qquad [r:x_1:x_2]\in\mathbb P^2 .                               \tag{4}
$$
The two columns used here are independent and orthogonal to
$\mathbf h$ under $S_{ll}$, by the two linear relations on
$(1,\theta,\theta^2)$. The true tangent has $r\ne0$.
Importantly there is no denominator depending on $\theta$.

## 3. Recovering the only plane

In (4) each $R_j$ is homogeneous of degree $j$ in $(r,x_1,x_2)$.
For a term $r^{j-e-f}x_1^e x_2^f$ the coefficient has degree in
$\theta$ at most
$$
             b_j-e-f,\qquad (b_2,b_3,b_4,b_5)=(4,6,12,18).
$$
Indeed $\mathbf h$ and the $r$-column have degree two and each
other column degree one. Count also the copies of $H_0$ in (3).

Use the $52\times36$ matrix $\mathcal M(\theta)$ whose rows are
all monomial multiples of the four equations of total degree seven,
with columns all monomials of that degree. In each group list
exponents of $x_1,x_2$ in lexicographic order, filling the rest
of the degree by $r$. The four row counts are $21,15,10,6$.
A candidate in (4) produces a nonzero right kernel vector by
evaluation of monomials. In the row multiplying $R_j$ by a
monomial with exponents $(i,l)$ the entry in column $(e,f)$
has degree at most $b_j+i+l-e-f$. Thus a square maximal minor
has a degree bound given by the sum of its row bounds $b_j+i+l$
minus the sum of all column costs $e+f$.

Take two minors using the following zero-based row lists, with all
columns in order.
~~~text
0..29, 36..41
0,46,50,1,10,39,26,51,5,47,48,8,29,20,32,34,7,31,
21,41,44,15,33,6,37,11,12,14,38,42,2,40,23,36,18,9
~~~
At the specialization of §5 they attain their full degree bounds
141 and 214. Their gcd is linear. At the true parameter the full
matrix has rank 35. These are open tests on the horizontal
critical source. In particular the gcd bound follows from a
Sylvester rank minor at the full degrees, so it cannot lose an
unknown factor through a drop of degree in specialization.

At a general fold both minors have the true root $u$ and their
gcd has degree at most one. This recovers $u$ rationally.
The kernel of $\mathcal M(u)$ is a line, and the true evaluation
has $r\ne0$. Dividing the columns for $r^6x_1,r^6x_2$ by the
one for $r^7$ recovers $x_1/r,x_2/r$. Equations (1), (2), (4)
recover the unique $H_0$ and $W$ up to scaling. This proves
uniqueness of $V=E+\langle H_0,W\rangle$. The original $H,L$
can also be read back by the triangular prefix recovery of
[SHARED-PREFIX §1](SHARED-PREFIX.md), since $\mathrm{res}(H/L)\ne0$
generally. The readout tangent can now be normalized as
$W=T+\beta H$ modulo $E$.

## 4. Only two derivatives of the conormal along the curve are needed

We can take $H_0=H\bmod E$ and $W$ as just normalized. Use the
coefficient $\xi$ of $T$ as local parameter and write the curve
as $Y+\xi W+q_2\xi^2 H+O(\xi^3)$ modulo $E$. Its second
coefficient is determined by §2, $q_2=-C_1/(2A_2)$ in these
normalizations. Consequently the normalized conormal
$k(\xi)=k_0+\xi k_1+\xi^2 k_2+O(\xi^3)$ is the same through
order two for every critical preimage. These coefficients use
the derivatives of the whole graph up through order three.

Consider the following linear space in the 17-dimensional
product span of [PENCIL-44](PENCIL-44.md).
$$
        \mathcal L=\{P\in V^2:k_j(PV)=0,\quad 0\le j\le2\}.
$$
Here each $k_j$ is extended by zero on $E$.
It contains $1,F,G$ because the readout and the two terminal
factor shifts vary freely in $V$ at every point of the curve,
and the factors stay fixed on that curve. By §5 the 18 equations
have rank at least 14 generally. The three known elements have
different degrees. Hence
$$
                        \mathcal L=\langle 1,F,G\rangle .          \tag{5}
$$
Two possible pairs thus satisfy
$F'=F+\lambda G+\mu$, $G'=G+\nu$ by their monic normalizations
and degrees. In $F'G'-FG\in V$ compare degrees $40,24,20$ in
that order to get $\lambda=\nu=\mu=0$. This is a rational solve
starting from any echelon representatives of (5), using the
three corresponding upper rows of $Y$. The final readout is
then determined.

In using (1)–(5) at a general point of $D_F$, every critical
preimage on the horizontal divisor is itself general for the
finitely many tests. Indeed the divisor is irreducible of the
same dimension as its image. The image closure of the proper
exceptional subset has smaller dimension. At the point in the
image all the local graphs are of the **same** smooth hypersurface.
The calculation therefore compares every critical preimage, without
assuming uniqueness at the start.

## 5. Two finite-field calculations and the lifting step

Use the very same specialization of CRITICAL-WALLS, over
$\mathbb F_{1009}$. Generate the 43 coordinates by
`inverse_jet.newpoint(43)`, then add 222 to coordinate 38.
The calculation with all 43 rows includes the independent last
four readouts. The critical graph in row 3 is constant in those
four directions, so it gives precisely the reduced test. The
following are residues, in the normalizations of this note.

| Quantity | Value |
|---|---|
| Conic $(a,b,c,d_0)$ | $(675,984,122,757)$ |
| Tangent $(1,u,v,\mathbf l)$ and $\beta$ | $(1,2,868,631,506,359)$ and 55 |
| Rank of $S$, determinant of $S_{ll}$ | 6 and 544 |
| $P_2(H)$, $(P_2,P_3,P_4,P_5)(W)$ | 779 and $(0,0,451,23)$ |
| First minor degree, leading, constant | 141, 76, 285 |
| Second minor degree, leading, constant | 214, 33, 40 |
| Monic gcd and rank at the true root | $\theta-2$ and 35 |
| Projective solution of (4) at this root | $[1:456:832]$ |
| Linear and quadratic coefficients on $H$ along the readout curve | 55 and 1004 |
| Cumulative ranks in (5) | 6, 12, 14 |

**First calculation.** [fold_plane.py](fold_plane.py) uses the
coefficient map from [wall_hessians.py](wall_hessians.py) and
a bordered system. Let $J$ be the full $43\times43$ derivative
and let $n$ generate its right kernel with one chosen component
one. Solve for the source and $n$ from the 42 output rows other
than 3, the 43 rows of $Jn=0$, and the normalization of $n$.
This $86\times86$ derivative is invertible. In its kernel the
source velocity must be a multiple of $n$, which is zero by
$kD^2\Phi[n,n]\ne0$. The remaining velocity then vanishes by
normalization. Here $\Phi$ is the polar coefficient map.

Use the same linear solve in positive orders through four.
At each order the missing graph coefficient is the known
output term projected on $k$ since $kJ=0$. Thus only the forward
evaluation is needed in order five. The code takes the derivative
on $n$ via a dual number. It packs $X^i\xi^j$ at exponent $i+48j$,
which is valid as the true polynomial degrees never exceed 44.
Interpolate the four homogeneous $P_j$ in six variables on
the chart with first coordinate one, using the simplex of
nonnegative integer five-tuples of sum at most five. Substitute
(4) and expand also in the direction $H_0$. Interpolate in
$\theta$ at $0,\ldots,18$ by the proved degree bounds.
Recover the determinants by forward differences.

For (5), let $J_t,J_s$ be the derivatives of $J$ in the two
readouts. Along the curve $s-s_0=\beta\xi+q_2\xi^2+\cdots$,
$J$ is exactly $J_0+\xi J_t+(s-s_0)J_s$. In the equation
$k(\xi)J(\xi)=0$ at each positive order, right multiplication
by $n$ recovers the new coefficient of $s$ with nonzero pivot
$kJ_s n$. Then solve for the conormal coefficient by the same
left system, holding its row-3 entry at zero. Use the basis
$\Pi_6,\ H\Pi_6,\ H^2\langle1,L,L^2\rangle$ in the last rank test.

**Independent check.** [fold_check.py](fold_check.py) evaluates the
program at the 45 ordinary values $X=0,\ldots,44$. It leaves one
source coordinate free in a kernel direction, inverts 42 rows,
and takes the stationary value of the resulting function of two
variables, the target displacement and the remaining source coordinate.
The second derivative in that coordinate is nonzero by the fold
condition. Solving the stationarity equation in turn through order
four gives the graph through order five. In this implementation
each test direction in (4) goes directly into this separate solve.
For the minors it uses Fourier interpolation on 252 distinct
roots of unity. The two arithmetic procedures agree.
[TERMINAL-MONODROMY-44 §1](TERMINAL-MONODROMY-44.md) gives a separate
rank check for the terminal reconstruction without series.
Both calculations and the input wall checks are in
[the replay](fold-plane-replay.txt).

**Characteristic zero.** The determinant of the polar differential
has a simple zero along the octic readout at the sample. Lift that
coordinate by Hensel's lemma with the other coordinates lifted as
integers. This gives a characteristic-zero point on the horizontal
critical divisor. The nonzero minors and all denominators in the
implicit derivatives persist. The graph Taylor coefficients computed
at this point refer to its local branch of the critical image. They
are rational functions of the critical source on the indicated
open set, by the linear implicit recurrences. In particular we do
not require the specialized image point to have just one local
branch. The nonzero rank tests hold on a dense open subset of
the critical divisor. There the graph is the graph of the smooth
general image, as used in §4. This proves the theorem.
