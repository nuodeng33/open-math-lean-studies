# A dyadic test for regularity at physical quartic powers

The two source files [solid44.py](solid44.py) and [solid44.cpp](solid44.cpp)
check closed two-parameter squares. They use the seven-product equations
at the **physical** value $\mu=1$. They require neither a nonzero cubic
perturbation nor any assertion about six or eight products. The argument
below states the conclusion for any collection of squares that passes
this test. Coverage of each face is a separate input check.

## Geometric meaning of one row

Take a centered monic quartic $Q=X^4-AX^2-BX-C$. Exclude $(A,B,C)=0$.
Scaling and reflecting $X$ allow
$\max(|A|,B,|C|)=1$ and $B\geq0$, since scaling by $s\ne0$ acts on the
three coefficients with weights $2,3,4$. Each row starts with integers
$f,i,j,w,m$. Faces $f=0,1,2,3,4$ fix $C=1,C=-1,B=1,A=1,A=-1$ respectively.
In the remaining two coordinates, in their order in $(A,B,C)$, use
$$
 [i,i+w]/2^{16}\times [j,j+w]/2^{16}.
$$
The allowed coordinate range is $[-1,1]$, except for $B\in[0,1]$.
The checker sweeps the vertical edges. The active intervals on each
open strip must tile the entire vertical range with disjoint interiors.
All squares are closed, so this also covers all edges of the strips.
The sweep starts and ends at the prescribed horizontal extremes.

Parametrize a square affinely by $\theta\in[-1,1]^2$.
For the row scale $s=m/16>0$ put
$$
 U=sX,\qquad Z=s^4Q,\qquad (a,b,c)=(s^2A,s^3B,s^4C).
$$
Then $U^4=Z+aU^2+bU+c$. Slot $4d+j$ means $Z^dU^j$, $0\leq j<4$.
These slots give a basis by leading degrees. The multiplication routine
collects the raw $U$-powers in each $Z$-block and reduces $U^6,U^5,U^4$
in this order. Every resulting carry to the next block has $U$-degree
at most two. The final block has only a constant since the degree bounds
of both inputs are multiples of four.

The next 37 integers propose real parameters $x_0,\ldots,x_{36}$ in
units $2^{-49}$. The dummy coordinate $x_5$ must be zero. Set
$h=x_0$, $v=x_4$, $\kappa=x_{21}$ and write $[i]_V$ for the sum of
entries of a list $V$ weighted by successive $x$'s starting at $x_i$.
With $E=(Z,U^2,U,1)$ take
$$
\begin{aligned}
 H&=Z^2+hZU^2+vZU+\tfrac73hvU^3,\\
 T&=Z^3-\tfrac13hZ^2U^2-\tfrac13vZ^2U-\tfrac13hvZU^3
       +x_1ZU^2+x_2ZU+x_3U^3,\\
 D&=(H,Z,U^2,U),\qquad V=(T,H,Z,U^2,U,1),\\
 M&=T+[6]_D,\quad L=H+[10]_{(Z,U^2,U)},\quad P=[13]_D,\quad K=[17]_D,\\
 S&=ML-PK,\qquad F=M^2-P^2+\kappa(L^2-K^2)+x_{22}S+[23]_V,\\
 G&=S+[29]_V,\qquad Y=FG+x_{35}T+x_{36}H.
\end{aligned}
$$
The residual $f_\theta(x)$ is the list of slots of $Y$ from 40 down
through 3, skipping 39 and 4. There are 36 equations in 36 variables.
The derivative is the explicit product rule, stored transposed. For
example, with $W_0=F+x_{22}G$ the weights of $dM,dL,dP,dK$ in $dY$ are
$2GM+W_0 L$, $2\kappa GL+W_0 M$, $-2GP-W_0 K$ and
$-2\kappa GK-W_0 P$. The rows for $h,v$ also differentiate the mixed
entries of $H,T$.

### Why a regular zero suffices

Products one and two give $U^2,U^4$, hence all of $E$. For the next
two products and the upper slots, use the prefix identities of
[the cubic remainder test](QUARTIC-POWERS-67.md) at $\mu=1$, with its
integer $s$ there equal to four. Explicitly, allow independent target
slots $D_2,D_3,D_5$ at degrees $42,41,39$. Set
$$
 d=(D_2-4h)/3,\quad e=(D_3-4v)/3,\quad
 z=hv+(D_5+3de-D_2D_3)/4.
$$
Use $z$ for the cubic coefficient of $H$, and $h+d,v+e,z+he+vd$
for slots $10,9,7$ of $T$. These specialize to the displayed $H,T$.
For completeness write $\alpha=(h+1)/2,\ \beta=(h-1)/2$. Product three
$$
 (Z+\alpha U^2+(\alpha v-z)U)(Z+\beta U^2+(z-\beta v)U)
$$
gives $H$ modulo $E$. Put
$$
\begin{aligned}
 b'&=x_1-hda-ve+h^2d,\qquad j'=x_2-hdb-zd+hdv,\\
 g&=z-he-vd+2de,\qquad r=(zda+eb'+dj'-hdz-x_3)/g.
\end{aligned}
$$
Product four
$$
 (H+rZ+(b'+(h-d)r)U^2+(j'+(v-e)r)U)(Z+dU^2+eU)
$$
gives $T+(r+hd)H$ modulo $E$, by $U^4=Z+aU^2+bU+c$.
Here $g=77hv/9$ at $D_2=D_3=D_5=0$. The test enforces $hv\ne0$.
Products five and six are
$$
 (M+P\pm\sqrt\kappa(L+K))(M-P\pm\sqrt\kappa(L-K))
$$
with equal signs within each product. They yield $M^2-P^2+\kappa(L^2-K^2)$
and $S$ by their mean and their difference divided by $4\sqrt\kappa$.
The test enforces $\kappa>0$. Product seven gives $FG$.

The upper slots of $Y$ at drops $2,3,5$ agree with those of
$H^4(Z+dU^2+eU)^3$. Indeed the corrections to leading factors start at
drop four and have no drop-five term. A reduction either preserves the
weighted degree or loses at least two, and the earliest reduction comes
at drop four. No factor has a drop-one term. Consequently the three
coefficients are
$$
 4h+3d,\quad 4v+3e,\quad (4h+3d)(4v+3e)+4(z-hv)-3de.
$$
These are $D_2,D_3,D_5$. The leading two slots are $1,0$.
Thus a zero of the 36 residuals gives $Z^{11}$ modulo $E$.
The four remaining lower slots are available in the final linear readout.

A nonsingular residual derivative gives a smooth inverse near this
target by adjoining the three upper slots and the four free entries.
Restoring the leading coefficient and translating the input supply the
last two directions, since the derivative of the translated monic
degree-44 term has leading coefficient 44 at degree 43.
Undoing the scaling proves regular exact evaluation of $Q^{11}$,
and also of every $Q^{11}+E$ by varying the free readout. This statement
applies separately at every shape of a passing square. It gives no
conclusion at the excluded zero shape or about density at arbitrary
degree-44 targets.

## Enclosing a whole square

Write $W=2^{96}$. The scaled affine shape coefficients are exactly on
this grid, including the half widths. A 220-bit ball inverse supplies
an integer proposal $B_0$ in units $1/W$ at the square center.
The driver takes one Newton step on the grid and recomputes the proposal.
The routine `Predict` then builds a vector $p(\theta)$ of total degree 14
by proposing each homogeneous part from the residuals at previous orders.
All of these choices are heuristic. The proof begins with a fresh
evaluation of $f_\theta(p)$ and $J=D_x f_\theta(p)$ at full order.

The type `Series` bounds a quantity by a degree-14 polynomial with
integer coefficients $q$ and an absolute error $e$, both in units $1/W$.
For a second such pair $(t,u)$ let $T$ be the sum of absolute
products $|q_\alpha t_\beta|$ with $|\alpha|+|\beta|>14$. In a product
the retained coefficients are truncated toward zero after division by
$W$. The new error in grid units is
$$
 \left\lceil\frac{T+e(\|t\|_1+u)+\|q\|_1u}{W}\right\rceil
 + \#\{\text{inexact retained divisions}\}.
$$
At integer division by three take the ceiling of the old error divided
by three, plus the count of inexact coefficient divisions. At sums or
differences add both errors. These bounds hold on the whole square.

Choose a degree-four matrix polynomial $R$ as an approximate inverse.
The program stores its coefficients in units $2^{-q_R}$ and rounds the
retained Jacobian coefficients to $2^{-q_J}$, giving $\widehat J$.
Here $q_J+q_R\le 96$. Every absolute coefficient rounding difference
is added to the Jacobian's error in units $1/W$, giving an entrywise
bound $E_J$ in real units on $|J-\widehat J|$. The proposal for $R$
uses the rounded constant inverse $R_0$ and the positive-degree terms
of $-R_0\widehat J$ through degree four, successively multiplied by the
lower-degree terms of $R$. The proof uses the actual stored $R$ and
requires no accuracy assumption on this recurrence.

Let $R_*$ be the entrywise sum of absolute coefficients of $R$.
The program forms **every signed coefficient through degree 18** of
$I-R\widehat J$ before taking absolute values. It computes
$$
 M=\sum_\alpha |[I-R\widehat J]_\alpha|+R_*E_J,\qquad
 \delta=R_*\,\operatorname{bound}|f_\theta(p)|
$$
with upward rounding on the $1/W$ grid. Thus $M\ge |I-RJ|$.

For positive radii $r$, use triples $(a_0,a_1,a_2)$ bounding the
constant, linear and higher parts in the independent complex error
$w$ on $|w|\le r$. Variables start at $(\operatorname{bound}|p_i|,r_i,0)$,
shape parameters at $(\operatorname{bound}|\theta_{\rm scaled}|,0,0)$.
Add bounds at sums and differences. Product with $(b_0,b_1,b_2)$
uses
$$
 (a_0b_0,\ a_0b_1+a_1b_0,\
 a_0b_2+a_2b_0+(a_1+a_2)(b_1+b_2)).
$$
All divisions round upward. Let $N(r)$ be the last part of the residual
triples. The test checks componentwise strict inequalities
$$
 \delta+Mr+R_*N(r)<r.
 \tag{1}
$$
Guard margins use the center coefficient minus the absolute sum of
the other coefficients and the corresponding radius. For $h,v$ the
center is taken in absolute value. All three margins must be positive.

Fix a real $\theta$ in the square. The map
$w\mapsto w-Rf_\theta(p+w)$ takes the closed real box strictly inside
itself by (1), so it has a real fixed point by Brouwer. The same bound
works on the complex polydisc. After rescaling the radii to one, use
coordinatewise disc automorphisms taking the fixed point to zero. The
conjugate still has compact image in the open polydisc, so the image
lies in a polydisc of radius $\lambda<1$. Applying the Schwarz lemma on
complex lines through zero shows that its derivative there has
maximum-norm operator bound at most $\lambda$. Hence at the original
fixed point $w_*$ the matrix $R D_x f_\theta(p+w_*)$ is invertible.
Both square factors are invertible, proving that the real fixed point
gives a regular zero. No consistency between the roots chosen on
neighboring squares is needed.

## Fixed-width audit

The signed storage types have widths 64, 128 and 256. The Python driver
passes only signed 128-bit integers in aligned arrays. All quantities in
the following bounds refer to stored integers.

* Each series has absolute coefficient sum plus error at most $2^{121}$.
  Its addition and homogeneous partial sums fit 128 bits. Its product has
  absolute total at most $2^{242}$ before division. The predictor graph
  only bounds individual coefficients by $2^{121}$, so there are at most
  120 summands of that size squared per product coefficient. Every
  component of a triple is at most $2^{121}$. The high part of a product
  uses at most six products. All these products fit signed 256 bits.
* The fast multiplication branch takes coefficients of magnitude strictly
  below $2^{117}$. Write $x=2^{59}h+\ell$ by signed quotient and remainder.
  Then $|h|<2^{58}$ and $|\ell|<2^{59}$. Accumulate $hh'$, $\ell\ell'$
  and $(h+\ell)(h'+\ell')$ separately. For any output monomial at most
  120 pairs contribute, since the left monomial determines the right.
  Even the sum of the three absolute accumulator bounds is below
  $120(1/4+1+9/4)2^{118}<2^{127}$. Recombine in 256 bits. Larger
  coefficients use direct 256-bit multiplication.
* Each proposed inverse entry on the $1/W$ grid has magnitude at most
  $2^{125}$. A predictor matrix product is bounded by
  $36\cdot 2^{246}<2^{252}$. The Jacobian quantization uses
  $30\le q_J\le54$ by its magnitude cap, so its rounded error update
  fits 128 bits even before the $2^{121}$ cap is rechecked. The inverse
  proposal uses $22\le q_R\le96-q_J$. Reduced coefficients of the
  Jacobian, inverse and intermediate recurrence are bounded by $2^{56}$.
  An entry of the inverse recurrence or of a signed defect coefficient
  uses at most $36\cdot15$ products, with an additional identity term at
  most $2^{96}$. This is less than $2^{123}$. Summing the 190 absolute
  defect coefficients and changing grids uses 256 bits.
* The $R_*$ entry cap on the $1/W$ grid is $2^{126}$. Products with
  residuals, Jacobian errors and nonlinear errors sum to at most
  $36\cdot2^{247}$ in each row. Every trial radius is below $W$ since
  the proposed bound is rejected above $W/2$ before enlargement by
  $114/100$ and the small additive allowance. With defect and residual
  caps of $2^{121}$ the final positive sum including ceiling is below
  $36\cdot2^{247}+37\cdot2^{217}+2^{96}<2^{253}$.
* A failed arithmetic check rejects a row. Each retry inside the
  inverse proposal decreases $q_R$ and recomputes every proposed
  coefficient. It is entered only after checking all earlier series
  and Jacobian errors. Failure to find a representable proposal also
  rejects the row.

## Reproduction

Use little-endian Python 3.10 or newer with assertions enabled,
`python-flint`, and Clang with support for signed `__int128` and
`_BitInt(256)`. Set `QFACE_CXX` to choose the compiler executable.
The runner builds a temporary library and uses one independent library
instance per worker process. The default is one worker. A complete
replay of [all five faces](pure-center44.txt) can be run as follows.

~~~text
python -B solid44.py pure-center44.txt --all-faces --jobs 2 --trap
~~~

Without `--all-faces` the driver checks the exact partition for each
face represented in the input. With `--ids` it checks only the specified
zero-based rows and skips the partition test. Use `--trap` for Clang
overflow and undefined-behavior traps. The following example checks
three selected rows and saves a new log.

~~~text
python -B solid44.py pure-center44.txt --ids 229 383 13447 --trap --log selected.jsonl
~~~

The row order is file order, then line order. Each log record contains
the zero-based index, the first five input integers, the success step
or negative failure code, the result vector and elapsed seconds.
The result vector gives the maximum ratio in (1) rounded up in units
of $10^{-9}$ and the three guard margins in units of $2^{-96}$.
The code tests strict integer comparisons before formatting ratios.
Appending `--resume` trusts previously successful records with the same
input and source fingerprint. Use a fresh run for an independent proof.
A failed test supplies no exclusion of the corresponding real target.

## Independent arithmetic checks

The optional [cross-check](solid44_test.py) uses rational ordinary
univariate polynomial multiplication and repeated Euclidean division
to test all 36 residuals and all 1296 partial derivatives at each of
five shapes. It computes the two actual split products. For the
$\kappa$ derivative it takes the slope from $\kappa=1$ to $4$, exact
by affinity. For each other variable it applies the four-sample centered
formula at offsets $-2,-1,1,2$, exact through degree four. Each of
$H,T,M,L,P,K$ has degree at most one in any one such variable, $F,G$
at most two and $Y$ at most four. Each exact value must lie in its
dyadic enclosure. The script also checks the three high slots after a
rational perturbation and compares full products of integer bivariate
series and their error radii against a direct implementation.

Given a data row, the script additionally reconstructs the entire
signed convolution $I-R\widehat J$ with arbitrary-precision integer
matrices, from the unrounded grid coefficients of the enclosed $J$
and the proposed $R$. It checks the Jacobian rounding cost and all 1296
bounds against the compiled result. The [test transcript](solid44-test-replay.txt) includes the following rows.
The last one has the largest inclusion ratio on the five faces.

~~~text
python -B solid44_test.py pure-center44.txt --row 229 --trap
python -B solid44_test.py pure-center44.txt --row 383 --trap
python -B solid44_test.py pure-center44.txt --row 13447 --trap
~~~

These finite cross-checks audit implementation details. The strict
inclusion and partition tests give the statements on whole faces.
