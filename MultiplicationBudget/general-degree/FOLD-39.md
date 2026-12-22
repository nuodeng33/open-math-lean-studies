# One critical orbit and the unlabelled monodromy of history 39

Use the polynomial chart, slots and fold of
[CRITICAL-39](CRITICAL-39.md). Write $Z$ for the final degree-56
output and $Y=FG+w$ for the degree-44 intermediate output.
All outputs are taken modulo $E=\langle1,X,X^2,X^4\rangle$.
Use $V=E+\langle H,T\rangle$ also for the corresponding vector space.
The only labels forgotten here are the order of the two middle
products and the two exchanges of their inputs. As usual, one
passes to reduced spaces and removes irrelevant constants at
the earlier gates.

**Theorem.** Over a general point of the finite fold image there
is just one unlabelled critical orbit. At a general real point
of this hypersurface the true unlabelled counts on the two local
sides differ by exactly two if the critical orbit is realizable
over the reals, and are equal otherwise. This counts **all**
true orbits of history 39 on each side, allowing the coexisting
regular sheets. Both the uniqueness and the real count here are
specific to this history.

If the number of unlabelled geometric sheets is $m$, their
geometric monodromy is $S_m$. Its subgroup generated normally
by the finite fold inertia is already $S_m$. This holds on the
geometric generic fiber of each proper surjective affine projection
of the 51 outputs as well.

## 1. The readout plane from the fold germ

The two variables $z_{42},z_{50}$ change the output in the
directions $D,H$ modulo $E$. Their plane is
$\langle T,H\rangle$ modulo $E$. At a general fold the determinant
has nonzero derivative with respect to $z_{50}$ by CRITICAL-39 (2).
The critical curve in this plane can be parametrized by the
change in $z_{42}$. In the output it has the form
$$
                  Z+\xi W+q(\xi)H,\qquad
           W=T+\beta H,\qquad q=O(\xi^2)\quad\bmod E .             \tag{1}
$$
At every point its normal kills the entire plane. We show that
the fold germ recovers this plane uniquely.

Normalize the conormal $k$ by $k_3=1$ and put
$A_0=Z_{54}$, $B_0=Z_{53}$,
$C_0=Z_{51}/5-3A_0B_0/20$. In the construction of
[FOLD-PLANE-44 §§1–3](FOLD-PLANE-44.md) use instead the conic
and the entries below. For a low triple $\mathbf h=(m,x,y)$
set $w_*=-k_8m-k_6x-k_5y$. The conic coefficients in the order
$xy,xm,ym,m^2$ are
$$
 (a,b,c,d)=(9/4,k_6-B_0/4,k_5-A_0/4,k_8+C_0).
$$
Use the linear injection of two triples $(\mathbf h,\mathbf l)$
filling the slots
$$
\begin{gathered}
 j=(4w_*+B_0x+A_0y-4C_0m)/9,\\
 (12,10,9,7)\ \longleftarrow\
   (m,(A_0m-x)/4,(B_0m-y)/4,w_*+(B_0x+A_0y-10j)/4),\\
 (8,6,5)\ \longleftarrow\ \mathbf l .
\end{gathered}                                                      \tag{2}
$$
Fill row 3 by annihilation under $k$ and set all other rows to
zero. Indeed $j=muv$ on the conic when $m\ne0$, and (2) follows
from $[Z]=5[H]+4[L]$ and the normalized twelve. The octic is
represented by $(0,\mathbf h)$, the tangent in (1) by
$(\mathbf h,\mathbf l)$, with $m=1$.

Use the graph of the fold at row 3. Its Taylor coefficients
on the six-space (2) satisfy exactly the mixed Hessian equation
and the four homogeneous conditions (3) of FOLD-PLANE-44,
because of (1) and the annihilation of $H$ along the curve.
These equations use no other degree-specific facts. In particular,
the second coefficient $q_2$ of $q$ is obtained from the derivative
in the $H$ direction as $q_2=-C_1/(2A_2)$ in the notation there
when $A_2$ is nonzero. The calculation in §4 verifies this guard,
the two Hessian ranks and the two maximal minors of the
$52$ by $36$ system of that proof at full degrees, with a linear
gcd and rank 35 at the true parameter. Consequently the same
argument gives the unique plane and tangent, and $q_2$.
The affine conic parameter of the monic octic is finite at the
general point, since the conic is smooth and its parametrization
at infinity has $m=0$.

This also recovers the normalized $H,T$ individually. For example
one subtracts the row-eight coefficient times $H$ from $W$ to
recover $T$ modulo $E$. Finally the conormal along (1), normalized
at row 3, is determined through order two by the same germ,
$$
                         k(\xi)=k_0+\xi k_1+\xi^2k_2+O(\xi^3).
$$
This last step uses $W,q_2,H$ and only the first three orders
of the graph. Extend each covector by zero on $E$.

## 2. Recovering the last twelve and both factors

All the following statements hold for **any** critical preimage
at the same general point. The critical divisor is irreducible,
its map to the hypersurface is generically finite, and its
restriction at each ordinary fold is locally invertible onto the
same smooth germ. Thus the finitely many generic conditions used
here may be required simultaneously at every such preimage.

First $k_0(DV)=0$ by the six independent shifts of $w$ in (1)
of CRITICAL-39. This determines the four nonconstant free entries
of $D$ by a linear system of rank four. Indeed $k_0$ kills $V$,
so the constant never enters. Write $D=D_0+d$, $D_0(0)=0$.

To find the constant, observe that $k(\xi)$ annihilates $V$
and $Y+\xi$, by variation of the $V$ readouts and the constant
of $D$ along (1). Also
$$
                         \pi_D Z=Y\bmod V ,
$$
where $\pi$ is ordinary division at infinity. Indeed
$\pi_D(V^2)\subset V$ by [COMMON-FIBER §2](COMMON-FIBER.md).
The proof uses only the degrees of the lower products and the
centering of the twelve. Therefore the true $d$ is a common zero of
$$
                     k_i\big(\pi_{D_0+d}Z\big),\qquad i=0,1.         \tag{3}
$$
These polynomials have degree at most two. The only term of
degree three before application of $k_i$ has coefficient
$-[Z/D_0^4]_+$. This octic is in $H+E$ by its logarithmic drops
$[Z]-4[D_0]=[H]$. Section 4 gives two quadratics with a
linear gcd at the sample, proving uniqueness at the general fold.

For the middle factors use
$$
 \mathcal L=\{P\in V^2:\ k_i(P)=0,\ k_i(D P V)=0,\quad i=0,1,2\}.
$$
Along (1) the coefficients on $A,B,H$ are free readouts and
the constant of $Y$ gives $D$, so the normal kills both $F,G$
and all of $V$. Independent shifts of the two factors by $V$
supply the other tests. Hence $1,F,G$ belong to $\mathcal L$.
The rank on the 17-dimensional $V^2$ is fourteen by §4, giving
$$
                         \mathcal L=\langle1,F,G\rangle .
$$
For two choices we would have $F'=F+\lambda G+\mu$,
$G'=G+\nu$. Since both products agree modulo $V$ with
$\pi_D Z$, the rows $40,24,20$ imply $\lambda=\nu=\mu=0$,
in that order. This calculation is rational by using monic
echelon representatives.

The critical equation is genuinely quadratic in $\gamma$, so
its divisor maps dominantly to all other parameters. The generic
two-mark recovery of [PENCIL-44](PENCIL-44.md) thus applies to
this $V,F,G$, just as in [TERMINAL-MONODROMY-44 §2](TERMINAL-MONODROMY-44.md).
It recovers the two products and their factors up to the stated
exchanges, and therefore $A,B$ in the chart. The remaining
readouts of $Z-DFG$ are unique since the nine columns
$DV,A,B,H$ modulo $E$ are independent by §4. This proves the
unlabelled uniqueness.

## 3. Real orbits and complex monodromy

At the general fold value there is no escaping normalized lift,
and no lift with $h\kappa=0$, by CRITICAL-39 §6.
No two input factors at a marking are equal at any inverse there.
Indeed such equality is a proper algebraic condition independent
of $\gamma$, and the image of any such locus is disjoint from
a general fold point by the same octic-line argument.
The ordered labels are therefore free throughout a neighborhood.
Every regular preimage persists there and the real ones carrying
true labels stay real. A nonreal lift cannot give a real point
arbitrarily near the value. Compactness of lifts precludes any
other contributions. At a real value the unique unlabelled
critical point is fixed by conjugation. If it has a true lift,
all eight ordered lifts are real and each is an ordinary fold,
related by real label permutations. They produce two true
unlabelled solutions on one side and none on the other.
Otherwise neither side gains a true solution from this local
orbit. These conclusions concern generic real points of the
wall. Genuine examples exist by CRITICAL-39 §5 and the openness
of the ordinary real fold locus within the critical divisor.

The polar label set has four elements over a general unlabelled
orbit, or eight after adjoining $\sqrt\kappa$ and ordering the
positions. The unlabelled inverse is an intermediate cover of the
polar map. Since only one unlabelled point folds and no other
sheet escapes, its local inertia is a single transposition.
The normal subgroup generated by that inertia acts transitively
by CRITICAL-39 §4. A transitive permutation group generated by
transpositions is symmetric, proving the assertion on $S_m$.
For any proper surjective affine projection the fold image is
dominant over the projected coordinates by (2) of CRITICAL-39
and homogeneity. Its valuation is therefore trivial on that
base field. Inertia acts trivially on algebraic constants over
the base. The geometric subgroup is normal and contains the
transposition, hence is still $S_m$.

## 4. Exact arithmetic

Use the same fold point as in [CRITICAL-39 §3](CRITICAL-39.md),
over the prime field of order 65537. The two programs use
assertions and python-flint. The first uses NumPy as well.

[The plane calculation](fold_plane39.py) reinstates the four
independent readouts, evaluates the polynomial at $X=0,\ldots,56$
and interpolates exactly. It computes the graph jets by holding
one source coordinate free and inverting the 54 output entries
other than 3 by bivariate power series through degree five.
Substitution of the stationary value of the free variable gives
the graph of the fold. Its second derivative in the kernel
direction is nonzero. In this algorithm the equations in the other
source variables at each order use the same invertible minor.
This is the stationary-value calculation of FOLD-PLANE-44.
All modular array operations are reduced after each matrix
product and the short series convolutions fit signed 64-bit
integers.

The conic is the one of CRITICAL-39 §6. The normalized tangent
has coordinates $(1,53838,57182,52488,56590,1650)$ in (2).
The Hessian has rank six and its lower block has determinant 38876.
The second derivative along $H$ is 41725. On the true tangent,
the graph coefficients of orders 2 through 5 are $0,0,56029,46874$.
Use the two row lists of FOLD-PLANE-44 §3. The respective degree,
leading coefficient and constant term of the two minors are
$(141,55894,42056)$ and $(214,38042,19381)$.
Their monic gcd is $\theta+11699$ and the matrix at that root
has rank 35. The two projective low ratios are $29031,23442$.
As both minors have full degrees the Sylvester rank test
gives the gcd upper bound generically. The known common root
gives equality. All arithmetic nonvanishings transfer to the
general point of the irreducible divisor as in CRITICAL-39 §3.

[The terminal calculation](fold_terminal39.py) varies only
$z_{42},z_{50}$ in the critical determinant. Write the Jacobian
as $J+\xi J_1+\delta\gamma J_2$. For each of orders one and
two solve $k(\xi)(J+\xi J_1+\delta\gamma J_2)=0$ with fixed
cubic normalization, using the constant bordered matrix with
rows of $J$ except row 3 followed by $k_0J_2$. The linear
coefficient of $\delta\gamma$ plus $z_{43}$ is 52488 and the
quadratic one is 52709. The rank determining $D_0$ is four.
Equations (3) have respective constant, linear and quadratic
entries $(42026,28145,10691),(3474,48940,42808)$ and the monic
gcd is $d+17151$. The cumulative ranks for $\mathcal L$ through
$k_0,k_1,k_2$ are $7,14,14$ using the full list of 21 products
in $V^2$. The nine last readout columns have rank nine.
See [the complete replay](fold-39-replay.txt).

## 5. Exact normal closure of the finite fold, including labels

In fact the finite fold already gives a subgroup of index four
in the entire wreath product on the fully ordered labels. This
statement concerns the subgroup generated normally by **this**
inertia. The [two label walls](LABEL-WALLS39.md) provide both missing characters.

Let $K_0$ be the field of the 51 target entries, $L_0$ the
polar field of (1) in CRITICAL-39 and $L_o=L_0(\sqrt\kappa)$.
Let $\mathcal G$ be the group of the ordered normal closure and
$\mathcal N$ the normal subgroup generated by the fold inertia.
Use the label notation
$$
       D_8=\langle a_+,a_-,b\rangle
          =(C_2\times C_2)\rtimes C_2
$$
from [TERMINAL-MONODROMY-44 §3](TERMINAL-MONODROMY-44.md).
Here $a_\pm$ change signs on the two half-differences and $b$
changes the sign of $\sqrt\kappa$ at fixed polar data. The
polynomial letters $N,K$ of CRITICAL-39 enter the products
through $N\pm\sqrt\kappa K$. The same eight label permutations
therefore fix $A,B$, the later input data and the target.
They act freely on a general ordered fiber. Each unlabelled
orbit has four polar representatives and eight ordered ones.
The generic degree bound in [CUBIC-LINE](CUBIC-LINE.md) gives
$m\ge53$, since the coordinate changes and the four suppressed
free readouts preserve the generic degree. As in the seven-product
calculation, $\mathcal G\subset D_8\wr S_m$, acting on the left
on the blocks with regular right labellings.

Write $D_8^{\rm ab}=D_8/[D_8,D_8]$. Up to choice of the labels
in each block, the precise conclusion is
$$
 \mathcal N=\ker\left(
      D_8\wr S_m\longrightarrow D_8^{\rm ab},\qquad
      (g_1,\ldots,g_m;\sigma)\longmapsto\sum_i [g_i]\right).        \tag{4}
$$

**Transitivity with all labels.** CRITICAL-39 §4 gives transitivity
on the polar sheets. If $\mathcal N$ were not transitive on
ordered sheets, it would have exactly two orbits there since
each polar point has two ordered lifts. The fixed field of
$\mathcal N$ intersected with $L_o$ would have degree two over
$K_0$, with trivial intersection with $L_0$ over $K_0$. Write
this quadratic field as $K_0(\sqrt g)$. Necessarily
$$
                     g(\Phi)=\kappa\,r^2,\qquad r\in L_0^\times .    \tag{5}
$$
This is impossible. The divisor $\kappa=0$ is generically regular
for the coefficient map because the only critical equation is
$\Delta$, distinct from $\kappa$. Its image closure is therefore a
hypersurface, with irreducible equation $P$. It is distinct from
the fold image by CRITICAL-39 §6. The order of $g$ on $P$ must
be odd by (5). Every irreducible component of $P(\Phi)=0$ is
generically regular for the map. Otherwise it would be the sole
critical divisor and map densely to the fold image. Thus every
component maps dominantly onto $P=0$ with multiplicity one, and
(5) forces each component to be $\kappa=0$. It follows that
$P(\Phi)$ is a nonzero constant times $\kappa$.

By homogeneity and dominance, this would make $\kappa$ a
polynomial in the target of weight eight, hence a function of
the rows through drop eight. But $\kappa$ first enters at drop
eight, through the term $R^2-K^2$ in $A$. Its change in that row
can always be canceled by changing the coefficient of $T$ in
$G$, namely $z_{31}$, with unit pivot and without affecting
earlier rows. This contradicts (5) and proves ordered transitivity.

**Computing the subgroup.** The finite inertia on ordered sheets
interchanges exactly two blocks and fixes every point in all
other blocks, by §§2–3. It is an involution, so its two labels
are inverse elements of $D_8$. All conjugates have the same
form. They give edges of a connected graph on the $m$ blocks.
Relabel successively along a spanning tree to make its generators
pure block transpositions. Thus $\mathcal N$ contains all pure
permutations. Every other edge, multiplied by its pure swap,
gives an element with labels $a,a^{-1}$ in two positions, and
pure permutations allow any chosen positions. These $a$ generate
$D_8$, since otherwise the orbit of the identity-labelled sheet
could use only the generated proper subgroup, contrary to ordered
transitivity. Because $m\ge3$, take commutators of two such pairs
whose supports meet in exactly one position. They give single
commutators at that position. Some two generators do not commute,
and any nonidentity commutator generates the order-two derived
subgroup of $D_8$. Thus the derived subgroup is available
independently at every position. Modulo these subgroups the pairs
generate precisely all lists of total sum zero. Conversely every
inertia generator has total sum zero, proving (4).

**Partial lists of inverses.** It follows that $\mathcal N$
is transitive even on ordered lists of $j$ fully labelled inverse
points in distinct blocks, for each $1\le j<m$. Indeed decide
the permutation and the translations on the listed blocks
arbitrarily, and correct the total in one unused block.

In particular let $f$ be any dominant rational map of the target
that remains dominant when restricted to the fold hypersurface.
Any element of the field of such a partial list which is algebraic
over $\mathbb C(f)$ already belongs to $K_0$. In fact the
divisorial valuation at the fold is trivial on $\mathbb C(f)$,
hence trivial also on any algebraic extension of that field.
Inertia fixes every element of the normal closure algebraic over
$\mathbb C(f)$, since two distinct conjugates of such an element
have nonzero difference of valuation zero. The same holds for
the whole normal subgroup. Transitivity on the partial lists
gives the assertion. In this statement one cannot replace
$K_0$ by $\mathbb C(f)$ without an additional assumption
on the generic fiber of $f$ itself.
