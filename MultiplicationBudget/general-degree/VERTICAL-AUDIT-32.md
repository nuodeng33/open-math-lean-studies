# Fixed-prefix sharpness and the uniform high coefficients at degree 32

This note checks [VERTICAL-LINES-32](VERTICAL-LINES-32.md) and
[EVERY-LINE-32](EVERY-LINE-32.md). The main additional conclusions are
fixed-prefix sharpness in §2 and lower bounds on the number of finite
choices on general lines in §3.

Use centered monic targets and the same real A-chart closure
$\mathcal A$. Write
$$
 Y^{1/4}=\sum_{i\ge0}c_i X^{8-i},\quad c_0=1,\quad c_1=0,\qquad
 (h,k,b,r,d)=(c_9,c_{10},c_{11},c_{12},c_{13}).
$$
Throughout, general means outside a proper algebraic subset of
the indicated parameter space. Use $F,G,J$ of VERTICAL-LINES-32. All lower coefficients can be
specified after a real intersection with $F=G=J=0$.

## 1. Scope and the five-line count

The key quantifiers for an admissible line in the twelve ordinary
high coefficients are
$$
 \exists s\in\mathbb R\quad\forall (Y_{18},\ldots,Y_0)\in\mathbb R^{19}
 \quad (Y^{\rm hi}+sV,\ Y_{18},\ldots,Y_0)\in\mathcal A\bmod E .
$$
Here $E$ consists of the four free readouts. The [J15 straight-line
result](../degree32/function-field-abc/J15/README.md) supplies regular
inverses for both tails of a line fixed in the full space. Its threshold
can depend on the lower coefficients. The uniform selection above works
even when the lower coefficients run through an unbounded set. The
selection uses closure in the full coefficient space. The paths to a
particular target may depend on all its coefficients and may move the
high coefficients as well.

For this implication the external input is §4 of the
[historical lifting argument](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-vertical-degree.md).
There are real analytic lifts on a dense open part of the real
parameter graph. On that graph the free coordinates include all
remaining target labels after solving for $S_6,S_4,S_3$.
The parameter $S_5$ can move to avoid $Q=0$ on the graph and the
sign of $t$ can be selected using $K_{\rm raw}=t Q+O(t^2)$.
At a specified real point including its chosen lower coefficients,
take a sequence of general **parameter** values converging to it.
The parametrization at $t=0$ is polynomial, so closedness of
$\mathcal A$ suffices. This step needs no assertion of dense real
lifting from a general complex zero of a resultant.

For fixed $c_2,\ldots,c_9$ with $h\ne0$, the length 51 is valid for
every $k,r$. In the free rank-five module modulo $F$ over
$\mathbb C[l]$, take the determinant of multiplication by $G$.
Its highest term has degree $4\cdot12+3=51$ with nonzero coefficient
by the four nonzero angular branches and the fifth branch of
VERTICAL-LINES-32 (6). Its degree equals the length of the quotient
by both equations. The leading coefficient is a nonzero constant
times $h$ and the leading $a$ coefficient of $F$ is 56. Thus above
$h\ne0$ this parametrization is finite, including over exceptional
values. There are no missing finite specializations from the ends.

For clarity the signed count in the negative $a$ half-plane can be
made as an exact equality. Reflect so that $h<0$. At a general
solution a change of the signed count $W$ at an interior crossing
equals
$$
          \operatorname{sgn}\big(F_aG_l-F_lG_a\big)
                      =-\operatorname{sgn}l .
$$
Indeed use $G$ along the root of $F$, with derivative
$(F_aG_l-F_lG_a)/F_a$. We may exclude intersections with $F_a=0$.
The equation $F_a=0$ defines a proper curve in $(a,l)$ for each
fixed prefix, and $F=G=0$ determines $k,r$ at every point of it.
We may likewise avoid the other critical values, the axes and multiple
roots of $F(a,0)$. The exceptional sets in $(k,r)$ have dimension
at most one. The endpoint signs in §3 of VERTICAL-LINES-32 and the
single boundary crossing at $l_*=-k/h$ give
$$
          N_+=2+U+p,\qquad N_-=2+U-m ,
$$
where $N_\pm$ count negative-$a$ solutions with $\pm l>0$,
$U=W(0)$ and $p,m$ are the two boundary indicators of that note.
The integral (7) pairs every negative crossing counted at zero
with the preceding positive one. Hence $U\ge0$, and $m=1$
leaves an additional unpaired positive one. In particular both
$N_+$ and $N_-$ are at least two. Parity of the length 51 gives
the fifth real point when the solutions are simple.

Even at special $k,r$ the total **real local algebraic length** is
at least five. Real points carry their complex local lengths here.
Perturb $k,r$ to general values, use the preceding bounds at infinity
to extract limits of the five real points, and count them by local
length at each cluster. For an elementary verification choose a
linear form $w=l+\gamma a$ with $\gamma\ne0$ separating the
finitely many limiting points. Eliminate $l$ after replacing $a$ by
$(w-l)/\gamma$. The resulting polynomials have $l$-degrees 9 and 11
with nonzero constant leading coefficients $-4/\gamma,-12/\gamma$.
The resultant in $w$ therefore records the local lengths at the
separated points by the same free-module argument. The multiplicity
of each limiting root is at least the number of converging simple
real points. This argument allows points and their lines to merge.

## 2. Sharpness for each individual fixed prefix

**Theorem.** Fix *any* real $c_2,\ldots,c_9$ with $h\ne0$.
For general $(k,r)$ the 51 slopes are distinct and at least five
of the 51 lines are real. Moreover there exist constants
$K_0,\kappa>0$ depending on that fixed prefix such that
$$
               |k|>K_0,\qquad |r|<\kappa |k|^{6/5}                  \tag{1}
$$
give 51 distinct slopes, with exactly **five** real lines for
$k>0$ and exactly **seven** for $k<0$.
This applies in particular along either end of any affine
$r=r_0+v k$, with $k$ varying.

**Proof.** Put $t=|k|^{-1/10}$, $\varepsilon=\operatorname{sgn}k$,
$\rho=t^{12}r$, $a=t^{-2}A$, $l=t^{-1}L$.
Weighted homogeneity gives the rescaled equations $t^{10}F,t^{12}G$
by using the data $t^j c_j$ for $2\le j\le9$ and
$\varepsilon,\rho$ for $k,r$. At $t=\rho=0$ write $v=A/L^2$
when $L\ne0$ and use $f=f_0$, $g=g_0$ from VERTICAL-LINES-32 (5).
The equations are
$$
          L^{10} f(v)=2\varepsilon,\qquad L^{12}g(v)=0 .
$$
There are five nonzero simple roots of $g$, all negative, and
in increasing order the signs of $f$ are $-,+,-,+,-$.
Each root gives ten simple points. At $L=0$ the two equations
would require $56 A^5=2\varepsilon$ and $280 A^6=0$.
Thus the fifty bounded branches give four or six real points
according to the sign of $k$.

To see that the branches have distinct limiting $L$ values, and
that their limiting scaled slopes $(4-3v)L^2$ coincide only
in pairs $L,-L$, use the two polynomials in $T$
$$
 \operatorname{Res}_v(g(v)/v,\,2-T f(v)),\qquad
 \operatorname{Res}_v(g(v)/v,\,2(4-3v)^5-T f(v)).
$$
Both have degree five and are squarefree, as checked over the
rationals in [the script](audit_vertical32.py). The negative
sign of $k$ just negates the five values in each test. Within
each group of ten roots the fifth power of the scaled slope
is $2\varepsilon(4-3v)^5/f(v)$.

It remains to split each pair. Take $j$ the **first** odd index
among $3,5,7,9$ with $c_j\ne0$. It exists since $h\ne0$.
Let $f_j,g_j$ be the coefficients of $c_j$ in $F(v,1),G(v,1)$.
Here $F,G$ are affine in these data. At the above point,
differentiate the scaled slope $(4-3v)L^2$ with respect to
the independent scaled coefficient $t^j c_j$, at zero scaled data
and $\rho=0$. The derivative is
$$
 \frac{L^{2-j}}{5 f(v)g'(v)}
   \left((15 f(v)+(4-3v)f'(v))g_j(v)
                       -(4-3v) f_j(v)g'(v)\right).                  \tag{2}
$$
Indeed the derivative of $v$ is $-L^{-j}g_j/g'$ and the
logarithmic derivative of $L$ is
$-L^{-j}(f_j-f'g_j/g')/(10 f)$.
For each of the four possible $j$, the polynomial in parentheses
in (2) is coprime to $g/v$, checked exactly. The shift
$-t^2 c_2/2$ of the actual scaled slope is common to both points.
The two analytic branches are exchanged by reversing $L$ and
all odd scaled coefficients, while $\rho$ and all even data
stay fixed. Hence their scaled slope difference divided by $t^j$
tends to twice (2) times $c_j$ as $(t,\rho)\to(0,0)$.
This uses an analytic odd difference in the odd parameters and
so holds for arbitrary joint limits. It proves separation.

For the fifty-first point use $l=k L_1$, $a=k^{-7}A_1$.
As $|k|\to\infty$ with $r=O(|k|^{6/5})$ the equations
$F/k,G/k^3$ tend respectively to
$$
         4A_1 L_1^8-2-2hL_1,\qquad 12A_1 L_1^{10}-2h L_1^3.
$$
Eliminate $A_1$ by the first equation. The second becomes
$L_1^2(6+4hL_1)$. Thus there is a simple real point with
$L_1=-3/(2h)$ and $A_1=h/(6L_1^7)$, which lifts by the
implicit function theorem with small parameters $1/k,r/k^3$.
Its slope is asymptotic to $4k^2 L_1^2$ and is separated from
the other fifty. The length count proves exhaustion.

All conclusions hold in a sufficiently small joint neighborhood
of $t=\rho=0$ with $t>0$ for either sign, giving (1).
The general statement for the fixed prefix follows because
the discriminants of the $l$ and slope eliminants are now
nonzero polynomials in $k,r$. The leading $l$ coefficients
after substituting $a=(4l^2-z)/3$ are $f(4/3),g(4/3)$,
so this slope elimination introduces no additional roots.
A nonreal point cannot give a real line when all slopes
are distinct, by complex conjugation. This proves the theorem.

## 3. Distinct finite choices on general lines

In addition to the uniform existence assertions of EVERY-LINE-32
one gets the following generic multiplicity statement. Fix the
direction **first**, then take a general parallel translate.
Use the $c$ coordinates. For directions within $(k,b,r,d)$
fix arbitrary $c_2,\ldots,c_9$ with $h\ne0$ and vary the translate
in those four slots. For a varying $c_8$ fix $c_2,\ldots,c_7$
and $h\ne0$, and take translates in $(c_8,k,b,r,d)$.
Dots are derivatives with respect to the line parameter after
the indicated normalization.

| Direction | Lower bound on distinct finite parameters with all lower coefficients free |
| --- | ---: |
| $\dot k=1$, arbitrary $\dot b,\dot r,\dot d$ | 5 |
| $\dot k=0,\ \dot r=1,\ \dot b=0$ | 2 |
| $\dot k=0,\ \dot r=1,\ \dot b\ne0$ | 1 |
| Only $b,d$ vary, nonzero direction | 5 |
| $\dot c_8=1,\ \dot k>0$ | 4 |
| $\dot c_8=1,\ \dot k<0$ | 2 |
| $\dot c_8=1,\ \dot k=0,\ \dot r\ne0$ | 3 |
| $\dot c_8=1,\ \dot k=\dot r=0,\ (\dot b,\dot d)\ne(0,0)$ | 3 |
| $\dot c_8=1,\ \dot k=\dot r=\dot b=\dot d=0$ | 4 |

These bounds concern different high points on a line. The
exceptional set of translates can depend on its direction.

**Proof.** Consider the graph of $F=G=J=0$ over $(a,l,b)$, adding
$c_8$ if variable. It solves for $k,r,d$ with nonzero constant
pivots. Project the output coordinates along the fixed direction
to the translation space. Source and target dimensions match.
For a direction only in $b,d$ the claim follows immediately from
§2. Indeed, for a fixed slope, the incidence of that slope is a
proper algebraic subset of $(k,r)$, since all the slopes tend to
infinity in modulus on the paths of §2 with bounded $r$. Vertical
lines never coincide with one of the graph lines. Choose the
translate to miss their finitely many pairwise intersection points.

For the other directions, the signed argument of EVERY-LINE-32
§§2–5 guarantees surjectivity on real translates. Thus projection
is dominant, and over a general translate the intersection points
are simple and finite. This follows also by deleting the image
of the determinant-zero locus, which has lower dimension by
characteristic zero and dominance. The resulting isolated polynomial
zeros form a finite set.

Distinct parameter points give distinct high outputs generically.
Indeed the map to high outputs on this graph is finite by §1.
Over fixed $(k,r)$ outside the discriminants of §2, there are
only finitely many $b$ giving an intersection of two distinct
graph lines. At the exceptional $(k,r)$ one may allow all $b$.
Either set has dimension at most two. If $c_8$ varies, the bound
is three by applying §2 for **each** fixed $c_8$.
Both bounds are one below the corresponding translation
dimension, so their projections can be excluded.

At a general solution one can also require $D_a\ne0$ for the
eliminating row $D$ in EVERY-LINE-32. On the parameter graph
this derivative is $G_a-\dot r F_a$ for the first row of the
table, $F_a$ for the next two, and $A G_a-B F_a$ for varying
$c_8$, using $A,B$ from that note. None is identically zero.
For example the last expression has leading term $3360a^6$
at $l=0$. Division by $4a$ when required does not affect this
guard off the axis. The locus $A=B=0$ also has lower dimension
on the parameter graph. The common zeros counted off these
exceptions are therefore simple crossings with absolute jump one.
Indeed solve the first pivot for the line parameter, then solve
the eliminating equation for $a$. The remaining derivative in
$l$ is nonzero by simplicity. In the notation of that note,
even when several points share one $l$ the absolute total jump
is bounded by their number.

The endpoint differences now give the first three bounds directly.
For varying $c_8$ and nonzero $p=\dot k$, the absolute endpoint
differences are six for $p>0$ and four for $p<0$. At most two
units total come from the discarded $A=B=0$ points, by §4 of
EVERY-LINE-32. With $p=0$ and $v=\dot r\ne0$, there are no
such points and the absolute difference is at least three.
For $p=v=0$, general translates have no common zeros on the
discarded axis. Indeed at $a=0$, $D_1=0$ has finitely many
$l$ determined by $k,r$. When $T_1=T$ avoid the finitely many
roots of $C(0,l)$ by varying $r$, and also avoid $F=G=0$ there.
When $T_1=T/(4a)$ the coefficient of $d$ on the axis is $-2$,
so vary $d$ in a slice with fixed $c_8$. The full endpoint
bounds three and four apply, proving the last rows of the table.

## 4. The exceptional direction and the finite-jump audit

With $c_2,\ldots,c_7$ fixed, passage from the six ordinary slots
$Y_{24},\ldots,Y_{19}$ to $c_8,\ldots,c_{13}$ is an affine
isomorphism with triangular diagonal $1/4$. Two varying drops
sum to at least 16. In particular, if the highest variable slot
is $Y_{21}$ and $V_{20}=0$, then
$\dot d/\dot b=V_{19}/V_{21}-3c_2$. For special fixed
$(c_2,\ldots,c_{10},c_{12})$ with $h\ne0$ there is always at
least one real parameter point, by §1. Its graph line handles
every nonparallel direction. If $h=0$ the
[quarter-root residue theorem](../degree32/function-field-abc/DIRECT-MF-19/QUARTER-JUMP.md)
already covers every lower choice.

The four-pair bound of EVERY-LINE-32 §6 uses the stronger
local multiplicity of the **single equation** $F$. To verify that
step, the restriction of $G$ to every complex component of $F=0$
is nonconstant by the five ends, and $F$ is reduced since the
large-$l$ roots are simple and the leading $a$ coefficient is constant.
The finitely many real half-arcs at a real zero $\xi$ of both
equations contribute at most one solution each to the two nearby
opposite levels of $G$ together. A generic projection bounds the
number of these arcs by twice the vanishing order of $F$ at $\xi$.
Thus the total real vanishing order is at least five, including
at least four with $a\le0$, by preserving the regular counts
under a subsequent small generic perturbation. Restricting to
a common slope parabola preserves these lower bounds for the
gcd multiplicities by the differential identities for $G$.

For fixed slope, the odd triangular pivots verify birationality
of its degree-ten and degree-twelve section. The two divided
differences have finite common zero set. For a common-value
fiber with common-root multiplicities $n_i$, quotienting each
local ring by the two powers at an ordered pair leaves length
$n_i n_j$. Off the diagonal the difference equations vanish
there. On the diagonal their ideal lies in the kernel of
multiplication by $x-y$, of dimension $n_i$ by the cokernel.
Thus the contribution is at least
$(\sum n_i)^2-\sum n_i\ge20$. Bézout gives at most four
exceptional pairs out of this intersection budget of 99.
This counts **candidate pairs** for the chosen slope. It gives
no lower bound on how many such pairs actually obstruct the
A-chart closure.

The five parallel lines in EVERY-LINE-32 §7 are a genuine
obstruction to using this particular algebraic hypersurface for
all directions. In the example, the five known parameter pairs
give distinct offsets, all nonzero on the proposed missing line.
After they are removed there are 46 simple nonreal points.
The intersection parameter $b$ takes pairwise distinct values
at these points, by the calculation below. A real value would
also occur at its distinct conjugate point. Since the high map is
finite above $h\ne0$, these tests exhaust the algebraic surface
in this slice. This leaves the real A-chart closure on that line
undecided.

The signed argument in EVERY-LINE-32 §§1–5 requires care at three
types of points.

* At an ordinary multiple root the sum of one-variable local
  degrees on a small interval is fixed by its two boundary signs.
  Consequently no jump is lost by a collision when the tested
  sign is locally constant.
* A denominator in $T/A$ or $V_*/B$ can vanish while the other
  expression stays valid. When both vanish, the exceptional
  polynomial for $p\ne0$ has degree two. At a double root with
  $F_*=G_*=C_*=0$ and $J_*\ne0$ the local sign replacement in
  that note costs at most one per side. The reason is that the
  interval between the unique nearby $T$ root and the $A$ root
  has total degree of absolute value at most one. Neither endpoint
  can be a root of $D$ for sufficiently small nonzero $l$ in the
  no-solution case. The jump bound applies even if $D$ is singular.
* When $p=v=0$ one first divides out the common axis. Its exceptional
  node at $k=r=l=0$ has Hessian determinant $-36h^2$. The count
  there uses at most two jumps. In the case $T_1=T$ the relevant
  quadratic in $l$ then has a double zero, and in the fully divided
  case the cubic has a triple zero. The total bounds two and three
  used in that note are valid even for exceptional translates.

Thus the arbitrary-translate assertions use the finite-exception
analysis. The stronger numeric counts of §3 only apply after the
additional generic exclusions.

## 5. Independent reproduction

Run `python -B audit_vertical32.py /path/to/open-math-lean-studies`
using Python 3.12, python-flint, SymPy and git with commit
`ebd7f53001554bc0566b20fc881f3adabeaf2797` available. See the
[replay](audit-vertical32-replay.txt). The program reads only
`model.py` and `polynomial.py` of the historical boundary chart.
It imports neither of the two new manuscripts' generators.
The raw seven equations are the common starting input.

1. Set the residue parameters to zero for the limiting chart,
   regrade each raw equation by its amplitude and physical
   weights, then solve the four series recursively to order 13.
   The tangent determinant is $-8$. The remaining coefficients
   recover $P,Q,D,B$ with pivots $-2,1,2,2$. Translate to the
   fourth-root labels first and invert the three triangular
   equations in $k,r,d$. This order is equivalent to (1) of
   VERTICAL-LINES-32 since changing $k$ by $F/2$ changes
   $S_4,S_3$ by $c_2 F,c_3 F$ and $S_{14}=2c_2,\ S_{13}=2c_3$.
2. The compact sum for $F$ and a direct integral for $G$
   reproduce the equations. The program verifies the PDE,
   the determinant identity, monomial weights, the end signs
   by rational interval evaluation, the separations in §2 and
   the special-scale expansions by direct Laurent substitution.
3. In both rational examples it builds the rank-five multiplication
   matrix of $G$ modulo $F$. Its norm has degree 51 in $l$.
   An exact Sturm recurrence gives variations $(26,21)$ for
   the sharp example and $(28,23)$ for the parallel example.
   Both norms are squarefree. Thus in each case there are exactly
   five distinct real parameter solutions. Each simple real $l$
   gives a unique $a$, necessarily real.
4. For the arithmetic separation tests use a row of the adjugate of
   the multiplication matrix. At a simple norm zero the left kernel
   is generated by $(1,a,a^2,a^3,a^4)$, by evaluation. The first
   entry of the chosen row is checked invertible modulo the norm,
   so the ratio of its next entry to the first recovers $a$.
   The script uses the prime $1000003$ to check this and the other
   needed inverses. The multiplication characteristic polynomials
   for the ordinary shifted slope $4l^2-3a$ in the first case and
   for the 46 remaining intersection parameters $b$ in the second
   case are squarefree in that characteristic. All denominators
   are units and all degrees are preserved, so the corresponding
   rational discriminants are nonzero.

An optional cross-check from the directory containing these scripts
is

```sh
python -B -c "import audit_vertical32 as x, vertical_lines32 as y; assert x.get_chart()==y.chart()" /path/to/open-math-lean-studies
```

The two constructions agree symbolically. The calculations verify
finite algebra and root counts. The analytic
lifting argument from the cited historical chart, semialgebraic
dimension arguments and topological local degrees are classical
parts of the proof. There is no Lean verification here and these
results do not decide $d(6)$.
