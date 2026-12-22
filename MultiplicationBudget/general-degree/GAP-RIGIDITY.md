# Rigidity of the whole six-product gap under affine maps of coefficients

Let $H$ be the open set of exact-degree real targets omitted by
the closed six-product cone in degree 32. Work in the monic locus
and write $B$ for the relative closure of that monic gap. Assume
the gap is nonempty. The proof uses one regular first-variation inverse for each odd drop $j=5,7,\ldots,29$.
No triangularity is assumed beyond the leading block.

Use binomial coordinates
$$
            p(X)=\sum_{j=0}^{32}\binom{32}{j}x_jX^{32-j}.
$$
Thus $x_0=1$ on the monic locus and centering means $x_1=0$.
Let $\mathcal S$ be the semigroup of real linear operators $A$
preserving $B$ by inclusion and acting by
$$
 (Ax)_0=x_0,\quad (Ax)_1=x_1,\quad
 (Ax)_2=x_2+h_Ax_0,\quad (Ax)_3=x_3+3h_A x_1.                    \tag{1}
$$
The parameter $h_A$ is arbitrary. The centered third entry
$x_3-3x_1x_2+2x_1^3$ is unchanged on the monic locus.
We will use closure under composition and conjugation by the free
input changes. No topological closure of the operator semigroup
is necessary.

**Theorem.** Every member has the form
$$
    A Y=Y+\frac{p_{28}(A)}{28!}\,\partial_X^{28}Y
                                      \pmod{\Pi_2}.
$$
The additional term is a freely adjustable centered quartic, modulo
the three low entries. In particular taking any action on all the
remaining coefficients while preserving the indicated leading
block cannot enlarge the list of symmetries. No injectivity or
surjectivity is required. The result concerns the whole gap of
the original real problem, including every nondominant history
and unbounded limiting inverse.

Indeed let $K^*$ be the union of the three dominant closed images.
The extra closed images have empty interior by
[the history classification](SYNTHESIS.md). Thus $B$ is also
the relative closure of the complement of $K^*$. In this closure
we may use the three low coefficients freely and add an arbitrary
multiple of $(X+x_1)^4$ by the centered quartic readouts of all
three families. See [the low plane](PLANE-GAPS.md) for the distinction
between this conclusion and the particular outputs of exceptional
histories. Thus every map of the stated form indeed preserves $B$.
For a consequence at two budgets see [the cycle test](GAP-CYCLES.md).

**Intermediate claim.** At every $A\in\mathcal S$ there are constants
$p_d(A)$ for even $0\le d\le28$, $p_0(A)=1$, such that
$$
              (Ax)_j=\sum_{0\le d\le j,\ d\ {\rm even}}
                         \binom jd p_d(A)x_{j-d}
                         \qquad (0\le j\le29).                    \tag{2}
$$
In particular no column below the leading four can feed any
earlier row, including via degree 0, 1, 2 or 4 readouts.
The term $d=28$ acts only on an available centered quartic and
its translates, modulo degree at most two.

## 1. The only external geometric input

Write $T_b p=p(X+b)$ and
$\delta_s p=s^{32}p(X/s)$, with $s\ne0$.
In binomial coordinates
$$
 (T_bx)_j=\sum_{k\le j}\binom jk b^{j-k}x_k,\qquad
 (\delta_s x)_j=s^j x_j.
$$
The gap, and hence $B$, is invariant under these changes.
The semigroup is closed under conjugation by both, since the
leading block (1) commutes with translations and conjugation
by $\delta_s$ replaces $h_A$ by $s^2h_A$.

The geometric input used here is that for each odd $5\le j\le29$
there is some nonzero real $c_j$ with the following exclusion.
A sequence of centered elements in $B$, with $x_3\ne0$, cannot
have simultaneously
$$
 x_3\longrightarrow0,\qquad x_\ell\longrightarrow0
             \quad(\ell=2,4,\ldots,26),\qquad
 \frac{x_\ell}{x_3}\longrightarrow c_j\mathbf1_{\ell=j}
             \quad(\ell=5,7,\ldots,29).                           \tag{3}
$$
Indeed a regular first-variation inverse at just these two
odd rows persists on a neighborhood for the small parameter
$x_3^2$, after scaling the odd inputs by $x_3$ in
binomial units. Arbitrary low readouts at degrees $0,1,2,4$
are restored. The inverse is then regular for the original
map since $x_3\ne0$. A regular output has an open attainable
neighborhood and cannot belong to $B$.
Here and throughout, the $c_j$ can incorporate the fixed
binomial factors converting standard coefficients to our units.
No simultaneous choice of two signs at any $j$ is needed.

## 2. The first two possible odd obstructions

Choose a centered monic $y\in H$ with $y_2 y_3\ne0$,
possible by openness. Let $j_0$ be the least odd
$5\le j\le29$ such that $A_{j0}\ne0$ for **some**
$A\in\mathcal S$. Let $j_2$ be the least such row for
$A_{j2}$. Absent indices are omitted from the following
maxima. By (1) the outputs $A\delta_t y$ are centered with
third entry $t^3y_3$, and at any odd row $j\ge5$ have
the expansion
$$
           A_{j0}+t^2 y_2 A_{j2}+O_A(t^3).
$$
Let $M=\max\{3/(j_0-3),1/(j_2-3)\}$ when at least one index
exists. Apply an additional output dilation $\delta_s$ with
$s=b|t|^M$, $b>0$, and let $t\to0$ from one side.
All active even entries and the third entry tend to zero.
Only the indices attaining the maximum can contribute to
the limiting odd ratios in (3). Their contributions are
$$
        \operatorname{sgn}(t)b^{j_0-3}A_{j_0,0}/y_3,\qquad
        \operatorname{sgn}(t)b^{j_2-3}y_2 A_{j_2,2}/y_3,
$$
respectively. Each nonzero contribution can be made the
prescribed $c_j$ by the two choices of $b$ and the side of
approach. A unique maximizing index is thus impossible by
using any witness for that index.

The only remaining possibility, apart from absence of both,
is
$$
                  j_0=3l,\qquad j_2=l+2,\qquad l\ge3
                      \ \text{odd}.                              \tag{4}
$$
Set $Z(A)=A_{j_0,0}$ and $D(A)=A_{j_2,2}$. The same exclusion
gives a **uniform** constant $C\ge1$ for which
$$
         C^{-1}|D(A)|^3\le |Z(A)|\le C|D(A)|^3
                              \quad(A\in\mathcal S).             \tag{5}
$$
Indeed neither term can vanish alone. If their ratio in (5)
tends to zero along a sequence, normalize the second contribution
to $c_{j_2}$, so the first tends to zero by (4). Choose $t$
small enough separately for each operator to be within the
reciprocal of the sequence index of its limiting vector, with
the third entry also tending to zero. This contradicts (3).
An unbounded ratio leads to the same contradiction using the
first contribution instead. The reasoning imposes no uniform
bound on any operator norm.

## 3. Additivity at the tied weight

For $A\in\mathcal S$ put
$$
             P_j^A(b)=(T_{-b} A T_b)_{j0},\qquad
             A^{[b]}=T_{-b} A T_b .
$$
For all indices there is an exact formula
$$
    A^{[b]}_{jk}
       =\sum_{v=0}^{\min(k,j)}
             \binom jv \frac{(P^A_{j-v})^{(k-v)}(b)}{(k-v)!}.     \tag{6}
$$
In fact take the coefficient of $u^k$ in
$T_{-b} A T_{b+u} e_0=T_u(P^A(b+u))$, with $e_0$ the
binomial unit at the leading entry. In these coordinates
$(T_u e_0)_k=u^k$, with no extra factor on the left of (6).

Set $i=l+1$, so $j_2=i+1<j_0$.
Every odd $P^A_j$ with $j<j_0$ vanishes identically, including
$j=1,3$. At the odd rows $3\le j\le i+1$, formula (6)
for $k=2$ reduces to $j(P^A_{j-1})'$.
It follows that every even $P^A_h$ for $h<i$ is constant,
and some $P_i^B$ is nonconstant.

For any $h$ at which some $B_{h0}\ne0$, one has
$$
                    A_{i+1,h}=0\quad\text{for all } A.            \tag{7}
$$
Indeed set $B_s=\delta_s B\delta_s^{-1}$ and compare
coefficients of $s^h$ in
$(A B_s)_{i+1,0}=0$. In particular (7) applies at $h=i$
by translating the witness for nonconstant $P_i^B$.
It applies equally to $A^{[b]}$ for arbitrary $b$. In (6)
at $j=i+1,k=i$ only the $v=1$ term remains, so
$(P_i^A)^{(i-1)}=0$ identically. This proves
$\deg P_i^A\le i-2$. Therefore
$$
            A_{i+1,k}=0\ (k>i+1),\qquad A_{i+1,i+1}=1
$$
by the same formula.

In $(AB)_{i+1,2}$ all odd summation indices $k<i+1$ vanish
because $B_{k2}=0$. The term $k=0$ also vanishes. The term
$k=i$ vanishes by (7). For even $4\le k\le i-2$, a nonzero
$B_{k2}$ forces $B_{k-2,0}\ne0$ by (6) and constancy of
the earlier polynomials. Thus $A^{[b]}_{i+1,k-2}=0$ for all
$b$ by (7). The only possible contribution in (6) at these
indices is proportional to $(P_i^A)^{(k-3)}$, so this
derivative vanishes. Its next two derivatives vanish as well,
giving $A_{i+1,k}=0$. Only $k=2,i+1$ remain. This proves
$$
                          D(AB)=D(A)+D(B).                         \tag{8}
$$
The allowance of a nonzero $h_A$ causes no omitted term.
Indeed in the tied case any witness with $h_B\ne0$ would
already contradict nonzero $D$ by (7) at $h=2$.

## 4. A cubic contradiction

Choose $B$ with $D(B)=1$ by conjugation by a signed
dilation, possible since $l$ is odd. Then
$$
 F=s^l+t^l+u^l=D(B_s B_t B_u),\qquad
 G=Z(B_s B_t B_u).
$$
The function $G$ is a Laurent polynomial homogeneous of
degree $3l$. By (5), $C^{-1}|F|^3\le |G|\le C|F|^3$.
Consequently there are no negative powers of any variable,
by approaching zero in that variable with the other two fixed
and general. The estimate extends everywhere by continuity.

The polynomial $F$ is irreducible over the complex numbers
by Eisenstein in $s$ at $t+u$, since $t^l+u^l$ has a
simple factor $t+u$. Any polynomial vanishing on the real
graph $s^l=-(t^l+u^l)$ is divisible by $F$. Otherwise
a Bézout relation over $\mathbb C(t,u)[s]$ would give 1
equal to zero at general real $t,u$ and their real $s$.
The upper estimate first gives $F\mid G$, then
$F\mid G/F$ and $F\mid G/F^2$ by division away from the
graph and continuous extension. Homogeneity and the lower
estimate therefore imply $G=c F^3$ for $c\ne0$.

This is impossible. The coefficient of $s^{2l}t^0u^l$ in
$G$ must be zero because the rightmost factor $B_u$
acts on $e_0$, and $B_{l,0}=0$ at this earlier odd row.
The coefficient in $c F^3$ is $3c$. Thus (4) cannot occur.

## 5. Consequences

Both obstruction lists are empty. Equation (6) with $k=2$
then gives constancy of every even $P_h^A$ through row 28,
while all odd $P_j^A$ through row 29 vanish. Substituting
back into (6) gives (2). Equivalently the active part of
$A$ is induced by
$$
              \sum_{d\ {\rm even},\ d\le28}
                           \frac{p_d(A)}{d!}\partial_X^d.
$$
Here equality is in rows through 29. The logarithm of this
operator, truncated after order 28, contains only even terms
of order at least two. If $a\le26$ is its least nonzero
order, with coefficient $c$, then the $m$-th power of
$A$, conjugated by $\delta_{m^{-1/a}}$, tends in these
rows to $\exp(c\partial_X^a)$. The last three rows can be
set to zero after each application by the free quadratic
readouts, which preserve the gap and its closure. Thus this
exponential also preserves $B$ modulo those readouts.
Applying this exponential to $\delta_t y$ as $t\to0$ forces
$\exp(c\partial_X^a)X^{32}$ into $B$ modulo readouts.
For $14\le a\le26$ its active coefficients give one ordinary
even axis. At $a=14$ the second-order contribution is only
at the centered quartic, and the ordinary axis inverse allows
every value there. Consequently the ordinary axis certificates
already exclude all such $a$. The remaining cases
$2,4,6,8,10,12$ are excluded by the second check in §6
and the free positive input dilation taking $c$ to the specified
coefficient with its own sign. Hence every coefficient through
order 26 is zero, apart from the identity at order zero.
This proves the theorem.

## 6. The two geometric inputs and verification

**Odd entries.** Use the regular scaled real maps $G_\omega$
of [THIRD-DROP](THIRD-DROP.md), with the explicit chart formulas and
the real-product guards in [the six-product proof](THIRD-DROP-32.md).
At drops 5 and 7 the needed centers are supplied there and in
[SEVENTH-DROP](SEVENTH-DROP.md), respectively. For every other odd
drop $j$ in the theorem we verify a box about
$$
                a X^{29}+X^{32-j}
$$
in the active coordinates of $G_\omega$, for some nonzero
dyadic $a$. Equation (3) uses $c_j=\binom{32}3/(a\binom{32}j)$.
Indeed take the odd scalar of the scaled map to be
$t=\binom{32}3 x_3/a$. With $\omega=t^2$, the divided target
converges to the verified center, all even rows remaining unchanged.
Undo the odd scaling once the true real inverse is obtained.
In all uses $t\ne0$. This gives exactly (3).

**Even differential flows.** For $h=2,4,6,8,10,12$ and each
$\sigma\in\{-1,1\}$, put $b=6$ at $h=2$ and $b=1$
otherwise. With $v=\sigma b(32-h)!/32!$, use the actual targets
$$
 \exp(v\partial_X^h)X^{32}
   =\sum_{j=0}^{\lfloor32/h\rfloor}
         \frac{32!\,v^j}{(32-jh)!\,j!}X^{32-jh}.
$$
For each we check a regular inverse in the ordinary coefficient map,
restoring the four free readouts. A single nonzero $v$ of each
sign suffices by dilation.

**Integer test.** The [odd input data](orbit-32-seeds.txt)
and [even input data](appell-32-seeds.txt) have unit $10^{-16}$.
In each line the chart, drop or order, sign and amplitude precede
the 27 entries. At an odd drop, propose a center by fixing column
23 of A or 19 of B at the recorded sign and replacing the row
at 29. Reinsert that actual row with the dyadic target $a$
before verifying. No row is dropped in the verified map.
The [odd checker](orbit_32.py) and [flow checker](appell_32.py)
use 224-bit dyadic enclosures, including exact rational conversion
with outward rounding at the flow targets. In the maximum norm the
tests give
$$
 \|P\|_\infty<2^{40},\quad
 \|P(F(z_*)-y_*)\|_\infty<2^{-106},\quad
 \sup_{\|z-z_*\|\le2^{-75}}\|I-PDF(z)\|_\infty<1/4 .
$$
Here $P$ is a fixed preconditioner, and $F$ is the full active
map or the scaled map uniformly for $|\omega|\le2^{-165}$.
Only the scaled test varies $\omega$. All guards stay nonzero.
The preconditioned fixed point map sends the closed box into
itself even for target changes of norm at most $2^{-120}$
and contracts there. This proves existence and regularity.

**Independent test.** [The second implementation](orbit_appell_arb.py)
uses 352-bit Arb balls and the [factored polynomials](odd_six_arb.py).
It differentiates by coefficient packing at offset 40 and takes the
first odd variation by interpolation. The exact flow coefficients
are computed by successive differentiation. At the odd centers
it checks the replacement system at $\omega=0$ by contraction
and also verifies invertibility of the full differential throughout
the box, including the restored row. Its exact center need not use
the first implementation's dyadic $a$. This suffices separately
for (3) by the inverse function theorem. The argument for the even
centers uses the original maps. The independent boxes have radius
$2^{-107}$. Both tests cover all 23 specified inputs.
See the [local replay](orbit-appell-replay.txt). All computations
are limited to the orders forced by the semigroup proof and have
no role as samples estimating an error.

The additivity and the exceptional equal powers in §3 were checked
by expanding conjugates on translates of the pure power and
alternatively by differentiation with respect to its shift.
In §4 the estimate must be uniform over the semigroup to remove
negative powers and obtain **three** factors of $F$. Merely
knowing equality of two zero sets would not justify the division.
The proof uses classical mathematics and the indicated finite
interval certificates. It does not assume a nonempty gap as a fact.

**Coordinate audit.** A draft of (6) divided by an extra
$\binom{32}k$ while using normalized binomial coordinates. The
identity operator already detects the error. The displayed equation
and its derivative consequences use the corrected normalization.
[The coordinate check](gap_coordinates.py) verifies the polynomial
identity on every matrix unit by integer coefficients, together with
the ordinary-coordinate form of the first three normalized drops
at each ordered pair. See [its replay](gap-coordinates-replay.txt).
The nonzero tests in the cubic contradiction are unchanged.
