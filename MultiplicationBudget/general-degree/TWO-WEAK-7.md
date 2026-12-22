# Two scalar choices for the weak problem at degree 44

## Uniform finiteness

Over every general centered monic degree-44 **target** $Y$, and for
**every** pair $(d,e)$ of complex numbers, only finitely many weak
factorizations in [MARKED-CURVE](MARKED-CURVE.md) are possible with $L=X^4+dX^2+eX$.
One proper algebraic subset of targets suffices, independently of the pair.
Equivalently the full weak surface maps quasi-finitely to the quartic
coefficient plane. This assertion concerns actual weak factorizations.
No claim of properness or boundedness of inverse coordinates is made.

A general real target therefore admits a genuine seven-product program
if and only if for some real pair $(d,e)$ one of the finitely many
weak candidates passes the actual two-position test of [PENCIL-44](PENCIL-44.md).
All candidate equations use the full target. The reduction permits
polynomial elimination in the remaining finite system. It does not
assert that real candidates of the required type exist for every pair,
or that some successful pair always exists.

## 1. A square polynomial map

Use the notation
$$
\begin{gathered}
 H=X^8+uX^6+vX^5+b_4X^4+w_3X^3+b_2X^2+b_1X,\quad
 L=X^4+dX^2+eX,\quad T=HL,\\
 E=\langle1,X,X^2,X^4\rangle,\quad V=E+\langle H,T\rangle.
\end{gathered}
$$
Fix $d,e,u,v,w_3$ as five parameters which are copied to the output.
Use the following 40 further free scalar inputs
$$
 \begin{aligned}
  &b_4,b_2,b_1,\\
  &F=H^2(L^2+aL+b)+HC+D,\\
  &G=H^2(L+c)+HP+Q,\\
  &W=rHL+sH+E_0,\qquad Y=FG+W ,
 \end{aligned}
$$
where $C,D,P,Q\in\Pi_6$ and $E_0\in E$.
The counts are $3+16+15+6$. Output the forty coefficients of $Y$
at $40,38,37,\ldots,0$. These and the five copied coordinates are
polynomial coordinates on $(Y,d,e)$, as the three logarithmic drops
$2,3,5$ of $Y$ equal $4[H]+3[L]$ and recover $u,v,w_3$ successively.
The top two coefficients of $Y$ are one and zero.

For $h=w_3-ue-vd+2de\ne0$ this polynomial chart is exactly the weak
problem by the direct-sum basis of [PENCIL-44](PENCIL-44.md). The polynomial calculation
uses the full extension of the formulas even through $h=0$.
By [MARKED-CURVE](MARKED-CURVE.md) §1 the **actual** weak problem on $h=0$ has image of
dimension at most 42 in the 43-dimensional target. It is absent
on general targets. The polynomial extension through that divisor
must not be used for a positive membership test.

Let $x$ be the 40 remaining inputs and let $A$ be the 40 by 40
ordinary output Jacobian at the five fixed inputs, with a row for
each output. Set
$$
 J=\det A,\qquad R=\nabla_x J\cdot\operatorname{adj}(A)e_3,
$$
where $e_3$ selects the coefficient of $X^3$. The full derivative
of the 45-coordinate map has determinant $J$ by its triangular
block structure.

## 2. An exact check that the map contracts no divisor

Each scalar coefficient has weight equal to the degree deficit in
the corresponding polynomial. The five copied weights are
$2,3,2,3,5$. In the remaining inputs the three initial weights are
$4,6,7$, the two new factors use deficits from 24 and 20, and the
readout uses deficits from 44. All weights are strictly positive.
The remaining output weights are 44 minus the row numbers. Thus
$$
                  \operatorname{wt}J=289,\qquad
                  \operatorname{wt}R=2\cdot289-41=537.
$$
Indeed the cofactor for output row 3 and variable $x_i$ has weight
$289-41+\operatorname{wt}(x_i)$.

The script [weakdiv7.py](weakdiv7.py) specializes each of the 45 inputs
to $a_i+b_i t^{w_i}$ over the prime field of order 65537, where $w_i$
is its weight. Start at 13 and draw 90 entries by multiplying by
48271 modulo 2147483647 at each step and reducing modulo 65537.
Use the first 45 for $a$ and the remaining 45 for $b$.
The determinant at $b$ is 2839. On the specialization the two
polynomials have degrees 289 and 537 and their gcd is 1.
See [replay](weak-seven-replay.txt).

For clarity the script stores $A^\mathsf{T}$, so the desired
adjugate column is read from the corresponding row. At each sample
with $J\ne0$, form the direction $v=\operatorname{adj}(A)e_3$ and
evaluate $\operatorname{tr}(\operatorname{adj}(A)\, D_v A)$.
In the direction $v$ the five copied parameters are fixed. Each
factor has degree at most three in the remaining inputs, so the
Jacobian entries have degree at most five. The six shifted evaluations
at $-3,-2,-1,1,2,3$ with weights $(-1,9,-45,45,-9,1)/60$ give
the exact derivative. Interpolation uses more points than the
degree bounds. The calculation needs only Python and python-flint.

Consequently $J,R$ have no common factor over the complexes. To
justify specialization, the ordinary univariate resultant of the
specialized polynomials over the integers remains nonzero modulo
65537 by the full degrees and gcd. If a nonconstant factor of $J$
existed that also divided $R$, its specialization in characteristic
zero could not drop to a constant. The weighted degree of a product
is the sum of weighted degrees and the specialization attains the
whole weighted degree of $J$. Each factor must therefore attain its
own weighted degree, which is positive for a nonconstant factor.

Now suppose a prime divisor of the 45-dimensional source maps into
a set of dimension at most 43. At a general smooth point of that
divisor the restriction of the derivative to its tangent space has
rank at most 43. Hence $J$ vanishes on the divisor. If the full
rank is at most 43, all 39-row minors of $A$ vanish there and so
does $R$. Otherwise the full rank is 44 and the kernel line of the
full derivative must lie in the tangent space of the divisor. The
vector with five zero initial entries and the remaining entries
$\operatorname{adj}(A)e_3$ belongs to this kernel, possibly as the
zero vector. Since $J$ vanishes on the divisor, $R$ also vanishes.
Both cases contradict coprimality. This also proves dominance of
the full map since $J$ is nonzero.

## 3. Removing the exceptional set in the target alone

For this generically finite morphism of irreducible 45-dimensional
spaces, the constructible locus of values with positive-dimensional
fiber has dimension at most 42. Indeed a constructible stratum of
dimension at least 43 with fibers of dimension at least one would
have preimage of dimension at least 44. Dimension 45 is impossible
since the stratum is nondense. A component of dimension 44 would
supply precisely a contracted divisor, already excluded in §2.

Forget $d,e$ in the target. The projection of the bad locus still
has dimension at most 42, so its closure is proper in the space
of all 43 centered coefficients. This proves the claimed uniform
finiteness. All claims are geometric, and apply in particular to
the real points. To test the original cost on the general open
set use both finite real positions, real split input pairs at both,
and the complete polynomial identity. A witness always suffices
even on an exceptional target.

## 4. An explicit bound on every finite fiber

The finite-fiber test needs at most 7,174,344 isolated complex weak
candidates at any fixed quartic over a general target. With the five
copied coordinates fixed, each equation has weighted degree at most
its row weight. Translate each unknown by a constant if needed so
no solution coordinate is zero, and replace the translated unknown
of weight $k$ by a $k$-th power. All solutions lift with the full
multiplicity of choices, and the resulting ordinary degrees are
at most the row weights. The affine Bézout bound on isolated solutions
therefore gives the integer part of
$$
          \frac{\prod w_{\rm out}}{\prod w_{\rm in}}
                  =\frac{58772228385}{8192}.
$$
No generic sharpness or numerical feasibility of enumerating the
entire list is asserted.
