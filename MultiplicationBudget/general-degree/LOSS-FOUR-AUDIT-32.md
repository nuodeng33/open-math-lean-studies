# Independent norm and real-fiber checks for critical loss four

Use the notation of [LOSS-FOUR-CRITICAL-32](LOSS-FOUR-CRITICAL-32.md),
in particular $V_{28}=4$, $h=c_9\ne0$ constant and $\kappa=0$.
This note recomputes the two highest coefficients, characterizes
the whole zero-norm family and gives a real double root of the
norm with **no real parameter point over it**.

## 1. Tangent coordinates and the term involving the base

Write $A(x)$ for the reversed monic target at the base, truncated
after degree 13, and $V(x)$ for its velocity. Set
$C=A^{1/4}$ and $D=V/(4C^3)$. Use subscripts on these series
to denote the power of $x$. Then
$$
 (A+sV)^{1/4}=C+sD-\frac{3s^2D^2}{2C}
                        +\frac{7s^3D^3}{2C^2}\pmod{x^{14}} .
$$
In particular $D_4=1,\ D_5=0,\ D_6=C_2/2,\ D_9=0$. Besides
$p=D_{10}$ and $q=D_{11}$, the quadratic entries of
$c_{11},c_{12},c_{13}$ are
$$
 \begin{aligned}
 b&=3C_3/2-3D_7,\\
 r&=3C_4/2-3D_8-3C_2^2/8,\\
 d_2&=3(C_2D_7-C_2 C_3+C_5)/2 .
 \end{aligned}                                                     \tag{1}
$$
Here $C_4=c_4(0)$ is the **base** fourth-root coefficient.
For instance $C=1+x^4+x^9,\ D=x^4$ gives $r=3/2$.
The pivot on $D_8$ remains $-3$, so $k,q,r$ can be varied
independently with $h,p,b$ fixed.

## 2. Degree and the two leading coefficients

For fixed $l$, the top parts of $f,g$ in the weights $1,2$
on $a,s$ are relatively prime. At $a=0$ use the term $-7s^3$.
At nonzero $a$ divide by $a^5,a^6$ and set $y=s/a^2$. The two
polynomials $56+8y-6y^2$ and $280+36y-18y^2-7y^3$ have gcd one.
Thus the associated graded quotient is the complete intersection
of weights 5 and 6. One can prove this directly by taking a
combination of the two equations and reducing the largest weight
whenever the two leading terms cancel. Coprimality implies that
the cancelling pair is a multiple of the pair of opposite leading
forms. Subtract the corresponding multiple of the full syzygy
and repeat. The Hilbert series
$(1-t^5)(1-t^6)/((1-t)(1-t^2))$ gives length 15.

The [independent computation](loss_four_audit32.py) uses one
matrix of size 64, with all columns indexed by monomials of
weight at most 14. Its first 49 rows are multiples of $f$
of multiplier weight at most 9, and multiples of $g$ of
multiplier weight at most 8 with $a$-exponent less than five.
The remaining fifteen rows are the rectangular basis monomials
$a^i s^j$ for $0\le i<5,\ 0\le j<3$.
The determinant is a nonzero constant. Indeed sorting by row
and column weights gives a block triangular matrix with the
same determinant as for the two top forms, checked exactly.
This also verifies generation since the two variables times each
basis element lie in this cutoff. Replacing the last fifteen rows
by their products with the third equation and dividing by the
reference determinant gives the exact norm $R(l)$.

Before using any endpoint cancellations the degree bound is 195.
Give $a,s,l$ weights $2,4,1$. Each replaced row adds at most
13 to its old weight. In any determinant term the selected
monomial weights sum to the total column weight, the same as
the original total row weight. Thus the $l$-degree of each
term is at most $15\cdot13$. This permits direct rational
interpolation at 196 consecutive integers, with two further
evaluations held out for verification.

The refined degree calculation uses twelve outer branches and
three inner ones. At fixed parameters the four powers from each
inner $j$ and the thirteen powers from each outer $j$ give
$3\cdot4+12\cdot13=168$. For simple roots of the inner cubic
one may use ordinary analytic branches. Their product through
the next order is the resultant in the question divided by
$(-7)^2$, including the case of a missing leading coefficient
in the quadratic by specializing the fixed-degree resultant.
The twelve exterior points contribute no first-order correction.
All identities extend from simple inner data by polynomiality
in the free base and tangent labels above.

For a direct rational check, use the penultimate nonzero
subresultant of the two outer equations to write their second
coordinate in the degree-twelve separable algebra on their first.
Take the norm of the third outer equation there. Dividing by
49 gives the following exact positive factor
$$
             K=\frac{90158181183811914705420776619759462514688}
                      {243087455521}.
$$
For the inner coefficient calculation use 49 times the
determinant of multiplication by $B+t B_1$ in the monic
cubic quotient. These computations recover both coefficients
$K E_0,K E_1$ against the full size-64 calculation on all
the examples. In particular degrees 168 and 167 both occur.

## 3. Characterization when the norm vanishes identically

**Theorem.** With the above assumptions write $X_s=k+ps$.
The norm is identically zero exactly when $p^3=7h^2/2$ and
there is a real constant $U$ such that
$$
 \begin{aligned}
 c_{12}(s)&=X_s^3/h^2,\\
 c_{11}(s)&=3X_s^2/(4h)+U,\\
 c_{13}(s)&=\tfrac12\big((C_2/(4h)+8U/h^2)X_s^2-C_2 U\big).
 \end{aligned}                                                      \tag{2}
$$
In this case **every real parameter $s$** gives a uniform high
point for all nineteen lower coefficients in the full closure.

For necessity, take the norm over $\mathbb C(l)$ of
$j+\epsilon(x-a)$. Divide its lowest nonzero coefficient in
$\epsilon$ by its leading coefficient in $x$. If the original
norm vanishes identically, this gives a monic polynomial of
positive degree with roots the $a$ values on common points.
Local lengths give their multiplicities. These roots are integral
over $\mathbb C[l]$ by the finite free algebra, so the rational
coefficients of this monic polynomial are polynomials by integral
closedness. All these roots tend to zero at complex infinity.
Indeed the twelve outer points have a nonzero leading value of
the third equation. Near the inner points solve for the scaled
$a$ using the first row with pivot four. On a small circle
around each root of the remaining cubic the second reduced row
has the same number of zeros by multiplicity for all sufficiently
large $|l|$, including complex $l$. Hence all three have
$a=O(l^{-7})$ even when the cubic has multiple roots. The
nonleading coefficients of the monic polynomial therefore
vanish identically.

Thus $a=0$ on the generic common branch. The first equation gives
$p\ne0$ and $l=-X_s/h$. The second gives the $c_{12}$ identity
and its cubic coefficient gives $p^3=7h^2/2$. Now express the
quadratic $c_{11}$ in $X_s$ and compare powers four and three
of $X_s$ in the last row. They give $3/(4h)$ and zero for its
quadratic and linear coefficients. The remaining terms give
the last line of (2). Conversely substitute these formulas and
$a=0,\ l=-X_s/h$ in all three rows. They vanish identically,
proving both the norm and coverage assertions.

One can parametrize the whole family with nine free real
coordinates $C_2,\ldots,C_8,k,T$, with $T\ne0$. Set
$$
 p=7T^2/2,\quad h=pT,\quad
 D_7=C_3/2-p^2/(4h),\quad
 D_8=C_4/2-C_2^2/8-kp^2/h^2 .
$$
Compute $d_2$ from (1) and put
$U=h^2 d_2/(4p^2)-C_2h/32$.
Use the constant and linear coefficients of (2) for the
remaining labels of $C,D$. This matches all higher coefficients
by (1). The inverse reads $T=h/p$ and the other eight free
entries directly. This dimension refers to a normalized
parametrized line with a specified base point.

## 4. Two distinct uniform high points on the degree-168 example

For the explicit degree-168 example of LOSS-FOUR-CRITICAL-32 §5,
the two real triples have **different** $s$ coordinates. In fact
all 168 complex triples have different $s$ coordinates.
Thus on this line the real parameter test selects precisely
two distinct high points. Both permit arbitrary subsequent
choices of all nineteen lower coefficients. These facts persist
on an open neighborhood within the critical family.

Here is an exact certificate. In the matrix of §2 with the
fifteen third-equation rows use the row indexed by the unit
among those fifteen. Take its cofactors $C_1(l),C_s(l)$ in
the columns for the monomials $1,s$. At a simple determinant
root the matrix has corank one. Its right kernel contains the
column of all monomial values at the corresponding triple,
so if $C_1\ne0$ the ratio $C_s/C_1$ is precisely $s$.
The same determinant weight count gives degree bounds
$195-13=182$ and $195-13+4=186$ for these cofactors.

Reduce modulo 65521. The reference determinant is a unit.
Interpolate the determinant and the two cofactors at 196
distinct nodes with invertible matrix, using determinant times
the corresponding reversed entry of the inverse for each cofactor.
The degrees are respectively 168, 164 and 165. The determinant
is squarefree and coprime to $C_1$. In the quotient by this
determinant, multiplication by $C_s/C_1$ has squarefree
characteristic polynomial of degree 168. The denominator and
all divisions are units at the calculation prime, so the two
coprimality conclusions and the nonzero discriminant lift to
characteristic zero. The signed remainder count then leaves
exactly two real parameters. The determinant zeros are simple
and its top coefficient stays nonzero locally, proving the
open-set assertion.

## 5. Real fibers and a double root without real points

For nonzero $R$ a real root of odd multiplicity is sufficient by
local length over the real base and conjugate pairing. The
general signature test in LOSS-FOUR-CRITICAL-32 also works at
multiple and singular points. On a finite real fiber the trace
form $\operatorname{Tr}(xy)$ has one positive direction per
real point, a positive and a negative direction per complex
pair, and kills the nilpotent radical. Inserting the weight $j^2$
keeps exactly the contributions with $j\ne0$. With row-image
coordinates the weighted matrix is $M_j H M_j^{\mathsf T}$.
Subtracting signatures counts the distinct real common points.
The degree estimates used in the coefficient interpolation
follow from the same weight bound as in §2, applied to each
principal minor. Both matrices are symmetric over the reals,
so their characteristic polynomials have only real roots.
Descartes variations for positive and negative roots are exact,
omitting zero coefficients. For example the sum of the two
variations is at most the degree after removing the zero roots,
and each variation is at least the corresponding root count.

Consider the [additional input](loss-four-conjugate32.json)
in the descending ordinary order of the original script.
$$
 \begin{aligned}
 U&=(8,4,28,32,62,108,118,208,308,276,389,830),\\
 V&=(0,0,4,0,28,12,84,84,252,240,1294,982).
 \end{aligned}
$$
This has $h=1,\ p=25$. The norm has degree 168 and its monic
gcd with the derivative is $l$. There are thirteen distinct real
roots by an exact signed remainder chain. At $l=0$ the three
equations generate exactly the ideal
$$
                         (a-s,\ s^2+1).
$$
The two complex points are simple as triples, so the double
root contributes no real triple. The other twelve real roots are
simple and each contributes one real triple.

For comparison the repeated test in LOSS-FOUR-CRITICAL-32
has seven distinct real projection roots, with multiplicity six
at zero. The ideal there is
$(8a^2-s^2,\ as^2,\ s^3)$, supported at a single real point.
This gives one real triple over zero. The two examples test
opposite outcomes at even multiplicities without using the
signature routine for the independent calculation.

## 6. Reproduction

Run `python -B loss_four_audit32.py` next to
[audit_vertical32.py](audit_vertical32.py) in a git checkout
containing its pinned commit. Alternatively pass the checkout
location as a positional argument. The script uses Python 3.12,
SymPy and python-flint. See the
[replay](loss-four-audit32-replay.txt).
It constructs the chart from the earlier raw seven-row recurrence.
It does not import the critical-line verifier or its plane script.
For a separate check of the signature code use
`python -B loss_four_critical32.py --full --line loss-four-conjugate32.json`.
The thirteen fiber counts of the additional case, in increasing
order of the projected coordinate, are
$(1,1,1,1,1,1,1,0,1,1,1,1,1)$.

These are statements about the real parameter criterion. Failure
of that criterion would leave other real representations open.
The calculation does not decide the entire critical family or
the value of $d(6)$.
