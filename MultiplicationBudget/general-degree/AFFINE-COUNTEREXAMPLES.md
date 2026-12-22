# Affine input freedom, collinear open-image maxima and failure of real convexity

Input translation repairs the specific failure in
[PREFIX-CONTACT](PREFIX-CONTACT.md), with the exact new values
in [AFFINE-PREFIX](AFFINE-PREFIX.md). It does not give a general
propagation principle. Here are two counterexamples. Both use
ordinary univariate multiplication with free real linear readouts.

In each model an initial prefix of $k$ products must give one of
the specified spaces, including its whole orbit under
$X\mapsto aX+b$, $a\ne0$. The family is fixed before seeing the
target. For each target and every approximant the space, change
of variable and continuation may be chosen anew. All subsequent
products and cancellations are unrestricted. Write $D_j,d_j$ for
the largest degrees with, respectively, a real open image and
same-degree Euclidean density using at most $j$ additional products.

| Prefix choice | Total budgets | $(D_0,D_1,D_2)$ | $(d_0,d_1,d_2)$ | $2d_1-d_0-d_2$ |
|---|---|---|---|---:|
| Two six-product orbits | 6, 7, 8 | $6,20,34$ | $4,20,\le34$ | at least 2 |
| One twelve-product orbit | 12, 13, 14 | $8,32,56$ | $7,32,\le56$ | at least 1 |

In both cases $D_0+D_2=2D_1$, and every real target of degree
$D_1$ is attained exactly. We do not need to determine $d_2$.
The strict loss is already on the left. In the first example,
**different orbits are necessary at the two algebraic endpoints**.
The second example has a single orbit.

These are restricted families. In the first example, unrestricted
MF-25 has $D(6),D(7),D(8)=32,44,56$. None of the three
[unrestricted real implications](TYPICAL-COST.md#3-the-exact-logical-content-of-local-convexity)
is settled here.

## 1. Two general observations

**Scaling.** It suffices to treat monic targets. If a chart of
monic degree $r$ has full differential at an actual program for
$X^r$, then every monic target $P$ of that degree is attainable.
For large $s>0$, $s^{-r}P(sX)$ belongs to the neighborhood from
the inverse function theorem. Undo the change, using invariance
of the available family under input dilations. We make no claim
at smaller degrees based on this step.

**Two more products.** Suppose an old space $V$ has dimension
$n$, contains the constants and has maximum degree $h$. Assume
the family of such spaces is semialgebraic of dimension at most
$f$. At output degree $r>3h$ the last product must use the first
new direction in both factors. If that direction has degree
$s>h$, then $2s$ exceeds every other possible degree in the
expansion, so $r=2s$. If $s\le h$ one cannot reach the range in
question. Completing the square gives the monic form
$$
 Y=M^2-N^2+C,\qquad M\text{ monic of degree }s,\quad N,C\in V,\quad N_0=0.
$$
Indeed absorb any readout on the first direction into the mean
of the factors, and discard the constant of the half-difference
by changing $C$. The mean $M$ belongs to the space after the first
product. Allowing it to be arbitrary bounds the number of monic
parameters by $s+(n-1)+n+f$. Consequently an open image or a dense
image in such a degree requires
$$
                         s\le 2n-1+f.                                \tag{1}
$$
All sets in this argument are semialgebraic, and their closures
have the same dimension. In particular parameters escaping to
infinity do not invalidate the obstruction.

## 2. A forced change between two prefix orbits

Start with the ordered bases
$$
 \begin{aligned}
 A&=(1,X,X^2,X^3,H,X^8,X^9,X^{10}), & H&=X^6-2X^4,\\
 B&=(1,X,X^2,X^4,X^6,L,P,Q),&
 L&=X^8+X^7,\quad P=X^9-X^7,\quad Q=X^{10}+X^7 .
 \end{aligned}
$$
Allow the full invertible affine orbits of their spans. For $A$
successively make $X^2,X^3,H=X^3(X^3-2X)$ and
$X^8=(H+4X^2)X^2+2H$, then multiply $X^8$ separately by $X$ and
$X^2$. For $B$ make $X^2,X^4,X^6$, followed by
$L=X^6(X^2+X)$, $P=XL-L$, $Q=XP+L$. These are six genuine
products per prefix. The affine changes can be made before the
first product.

### No extra product

At degree six make the target monic and translate to remove its
fifth coefficient. In orbit $A$ the fourth coefficient is now
$-2/a^2$ for a nonzero real scale $a$, and all lower coefficients
are free. Conversely all negative values are possible. In orbit
$B$ the centered cubic coefficient is zero. Thus there is a real
open image at six and a common open miss where the centered fourth
coefficient is positive and the centered cubic is nonzero.
Only $A$ can give interior at six.

Neither space has a pivot at five or seven. At each degree $r=8,9,10$
the monic readout without input changes has $r-3$ parameters, so
even adding two affine parameters gives empty interior and a nowhere
dense closure. No higher degree occurs. Every monic quartic belongs
to orbit $B$ after removing its cubic coefficient by translation.
Thus $D_0=6,d_0=4$.

### One extra product

In $A$ put
$$
 \begin{aligned}
 F&=X^{10}+2X^9+2X^8-2H+X^3-8X^2-33X,\qquad G=F(-X),\\
 C&=1089X^2+65H-48X^8-84X^{10}.
 \end{aligned}
$$
Then $FG+C=X^{20}$. Use the eight old readout directions, the six
nonconstant directions below degree ten in each monic factor, and
a common input translation. For clarity write $A_*$ for the ordered
six directions. In ascending coefficient order from zero through
19, take the columns
$$
                   A,\quad F A_*,\quad G A_*,\quad 20X^{19}.
$$
Omitting $G X^3$ gives determinant $-378880$. The translation is
useful here. Omitting that column instead gives zero. By §1 every
degree-20 target is attained. No higher degree is possible, so
$D_1=d_1=20$.

### Two extra products

For both orbits $h=10,n=8,f\le2$. Therefore (1) gives $D_2\le34$.
Orbit $A$ cannot give interior at 34. To prepare $M$ of degree
17 its first product must have input degrees 9 and 8, since
7 is missing. In untransformed coordinates take both factors monic.
The coefficients at $16,15,14,13$ of $M$ depend on only three
scalars, the coefficients at 8 and 6 of the first factor and
at 6 of the second. Terms through degree three in the factors
cannot contribute there. The old readout stops at ten.
This saves a parameter in (1), even after including both input
parameters.

Orbit $B$ does attain an open image at 34. Index $B$ from 0 to 7
and write $[p]_{i:j}$ for the linear combination of entries $i$
through $j$ inclusive with coefficient list $p$. Put
$$
 \begin{aligned}
 U &=P+[(3,-3,2,1,-2)]_{1:5},\\
 V &=L+[(-3,-3,3,1)]_{1:4},\\
 M &=UV+[(1,-1,-1,0,2,2,1,3)]_{0:7},\\
 N &=[(-2,-3,-1,-2,-2,-3,-1)]_{1:7},\\
 C &=[(3,0,-3,-1,-1,-1,-1,1)]_{0:7}.
 \end{aligned}
$$
The last product gives $Y=(M+N)(M-N)+C$. Vary all 32 displayed
parameters and the translation and scale in $a^{-34}Y(aX+b)$
at $(b,a)=(0,1)$. The column order is as displayed, followed by
$Y'$ and $XY'-34Y$. The first 17 parameters for $M$ give
determinant $-6$ on degrees 0 through 16. The full 34-dimensional
determinant on degrees 0 through 33 is
$$
                         -228851587177512960.
$$
Both are ordinary integer determinants. This establishes $D_2=34$.
Since $2\cdot20>4+34$, the asserted violation does not depend on
real density at 34.

## 3. One orbit suffices in a second example

Let $S=\{0,\ldots,16\}\setminus\{6,9,11\}$ and
$V=\operatorname{span}\{X^i:i\in S\}$. Generate its twelve
nontrivial powers in increasing order. For 7, 10 and 12 use
$5+2,8+2,10+2$ respectively, and for all other powers add one
to the previous exponent. Because this space is invariant under
dilations, its full affine orbit has just one translation parameter.

At degree eight, membership after translation means that the
sixth coefficient vanishes, a quadratic equation with coefficients
$28Y_8,7Y_7,Y_6$. Both signs of its discriminant occur on open
sets. At degree seven the test is linear with nonzero slope. At
degrees 9 through 16 at least two positions are missing and one
translation cannot give interior. Thus $D_0=8,d_0=7$.

Write $T=X^4$. The monic factors
$$
      U=T^4+T^3,\qquad W=T^4-T^3+T^2-T+1
$$
in $V$ have product $X^{32}+X^{12}$. Subtract the available
$X^{12}$. For the monic differential take $V$ and its subspace
through degree 15 multiplied by each of $U,W$. These directions
have rank 32. One can split by exponents modulo four. At residue
zero all powers through $T^4$ are present and the multiples of
$U$ give the rest. After dropping the common $X^i$ for residues
1, 2, 3, use the columns $L,UL,WL$ with $L$ the list
$(1,T,T^2,T^3)$ omitting $T^k$, for $k=2,1,2$ respectively.
The first seven columns and either the eighth for $k=1$ or
the ninth for $k=2$ have determinant of absolute value two.
Scaling proves $D_1=d_1=32$.

For two extra products, $h=16,n=14,f=1$ in (1), so $D_2\le56$.
To attain an open image, set
$$
 U_1=X^{14},\quad U_2=X^{14}+X+X^7+X^{13},\quad
 M=U_1U_2,\quad N=X^{16}+X^5,\quad C=X^{12}.
$$
The first product with an old readout can vary $M$ in all monic
directions through degree 27. Indeed $V+X^{14}(V\cap\Pi_{13})$
misses only $6,9,11,20,23,25$ there. Multiplying the powers with
exponents $2,4,5,7,10,12$ by $U_2-U_1$ on those six rows has
determinant one. Write $Y=(M+N)(M-N)+C$. Its monic differential
now contains $M\Pi_{27}$, $V$, all $NX^i$ for positive $i\in S$,
and the translation $Y'$. Modulo $M$ and then omitting rows from
$S$, the last thirteen multiples and $Y'$ have determinant $-12$
in increasing order. This proves $D_2=56$, and $7+56<64$.

## 4. What the examples test

Taking an upper envelope of individual dense maxima can lose
the effect of a union. The calculations above take the union
before the closure test. Even permitting the whole affine input
group and all continuations, collinearity of three open-image
maxima together with real attainment at the middle one does not
force real contact at both ends. In the two-orbit example the
dimension is not sufficient to reach any of the unrestricted
maxima. In particular these orbits cannot replace the nine
dimensions required of the first four spaces at 32 and 44 in
[PREFIX-FREEDOM](PREFIX-FREEDOM.md).

The [coefficient check](affine_counterexamples.py) verifies both
examples in exact arithmetic. The [evaluation check](affine_evaluation.py)
independently constructs the six-product prefixes at integer nodes.
It differentiates their actual output values by exact finite
differences, then divides out the Vandermonde determinant. For
the scale column at one it subtracts $34Y$ to differentiate the
monic normalization. All non-affine parameters enter with
individual degree at most two. Affine parameters use the full
degree of the corresponding output. Evaluations for the
unnormalized polynomial are allowed even at scale zero in this
interpolation identity. The rank conclusions use only scale one.
[Replay](affine-prefix-replay.txt). These are computer-assisted
classical proofs, without an end-to-end Lean check.
