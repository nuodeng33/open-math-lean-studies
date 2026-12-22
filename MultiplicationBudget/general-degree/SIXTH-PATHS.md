# A test by four lifted paths and uniform coverage through degree six at 56

Use the original real same-degree model. All assertions below
use **one** eight-product family, number 56 of
[EIGHT-FLAGS](EIGHT-FLAGS.md). Take the centered monic slice
$$
 Y=X^{56}+\sum_{j=7}^{54} h_jX^j+c_6 X^6+D X^5+A X^4+B X^3+\Pi_2 .
$$

**Theorem.** If $c_6\ne0$ and
$$
            |h_j|\le 2^{-90}|c_6|^{(56-j)/50}
                            \quad(7\le j\le54),                    \tag{1}
$$
then **every** choice of $D,A,B$ and the remaining three
coefficients has an exact real eight-product evaluation.
This includes simultaneous unbounded changes in all those
coefficients. In particular the whole $X^{56}+\Pi_6$ is
attainable. The case $c_6=0$ in this last assertion follows
from [LOW-PLANE-56](LOW-PLANE-56.md).

A consequence for the proposed nonoverlap criterion is that
over (1) **there are no tilted holes to project**, even at
exceptional high data. Section 1 gives a criterion for
arbitrary high data based solely on connected paths and their
end values. Section 2 supplies four such paths over each of
the indicated normalized regions. Section 4 describes a
restriction on the whole remaining gap, independent of the
chosen paths.

## 1. Four paths suffice for a simultaneous test

Fix any block of coefficients of degrees six through 54.
Suppose real programs give continuous families of planes
$$
                 B=p A+q D+c                                        \tag{2}
$$
in the last three active entries. Only continuity of the
plane data is required. Each family is followed from an end
with $|c|\to\infty$, $|p|+|q|=o(|c|)$, to an anchor
plane with finite data. Different families can use different
histories, with the same fixed high block. Write $\eta_i$
for the sign of $c$ at the infinite end of family $i$ and define
at its anchor
$$
        v_i=\eta_i(p_i,q_i,-1),\qquad d_i=\eta_i c_i .
$$

**Criterion.** If some nonnegative weights, not all zero, give
$$
               \sum_i w_i v_i=0,\qquad \sum_i w_i d_i\le0 ,         \tag{3}
$$
then every real triple is covered. For a strict inequality in
(3) one gets opposite **strict** signs at the ends of at
least one of these paths, for each triple. The same test for
limiting planes gives coverage in closure. Conversely if this
finite anchor test fails, there is a triple at which all the
anchor forms $v_i\cdot(A,D,B)+d_i$ are strictly positive.
At most four anchors are ever necessary in (3).

Indeed a target missed by every path would give positive
oriented evaluation at every anchor by continuity.
The converse is the alternative for a finite family of
strict linear inequalities. For instance separate the affine
image of $\mathbb R^3$ from the open positive orthant when
the two are disjoint. The separating functional must have
nonnegative coefficients and be constant on the affine image.
For the size bound minimize $\sum w_i d_i$ at $\sum w_i=1$
under the balance and nonnegativity conditions. If a minimizing
weight of minimal support has more than four positive entries,
a dependence among $(v_i,1)$ permits changes of both signs.
Minimality forces zero objective change. Move until one weight
vanishes. This is impossible by minimal support.

Thus (3) is an exact test of the information in these oriented
anchors. Additional paths or intermediate values can give
coverage when a particular finite list fails. The criterion
uses no general-position hypothesis on the inverse fibers.

## 2. Uniform true paths

By a positive dilation normalize $c_6=\sigma$ with
$\sigma=\pm1$, so $|h_j|\le 2^{-90}$. For $\sigma=1$ use
rows 0 and 1 of the following table. For $\sigma=-1$ use
rows 2 and 3. In a row join consecutive vertices $(C,\sigma d)$
by straight segments. The last two columns are strict intervals
for the terminal parameters of the map in LOW-PLANE-56 (1).

| Path | Vertices $(C,\sigma d)$ | $1000t$ | $1000u$ |
|---|---|---:|---:|
|0|$(1,0),(1,67/100)$|$(324,325)$|$(765,766)$|
|1|$(1,0),(1,1),(-58/100,1)$|$(-104,-103)$|$(190,191)$|
|2|$(1,0),(1,-1),(-36/100,-1)$|$(182,183)$|$(952,954)$|
|3|$(1,0),(1,-1)$|$(-662,-661)$|$(410,412)$|

There is a continuous real inverse on each path for
$$
                    X^{56}+\sigma d X^6+C X^3                      \tag{4}
$$
including **any continuous perturbation** of the 55 coefficients
through degree 54 by at most $2^{-90}$ in maximum norm. The
tabulated bounds apply with the perturbations. All program
charts here have positive spacing. This assertion with its
end-to-end continuity is proved in §3.

Use both choices $\delta=\pm1$ and set
$\lambda=\delta d^{-1/50}$ on the punctured path $d>0$.
Perturb (4) by
$$
                   \sum_{j=7}^{54}h_j\lambda^{j-56}X^j .
$$
The perturbation has the required bound and extends by zero
to $d=0$. Undo the scaling by applying
$P(X)\mapsto\lambda^{56}P(X/\lambda)$ to the output.
Such a real substitution and output scaling are free.
The fourth and fifth readouts give precisely
$$
                B=\lambda t A+\lambda^2uD+\lambda^{53}C             \tag{5}
$$
at the prescribed high data, with the lowest three rows freely
restorable. At the starting end the sign is $\delta$, since
$C=1$ and $t,u$ stay bounded. This gives four paths for
each sign of $c_6$. Notice that $t,u$ at opposite ends
of the same row can be perturbed **independently** within
the given bounds.

Here is explicit balancing. Number the two rows used for
one sign by $i=1,2$ in table order. Put $L_i=d_i^{-1/50}$
at their terminal vertices, writing $d_i$ here for the
positive sixth magnitude, and set
$$
        p_i^\delta=L_i t_i^\delta,\qquad q_i^\delta=L_i^2u_i^\delta,
                \qquad b_i=L_i^{53}C_i .
$$
Then the four oriented normals in (3) are
$(p_i^\delta,\delta q_i^\delta,-\delta)$ with constants $b_i$.
Here $p_1^\delta>0>p_2^\delta$.
On the positive side put mass $w$ on row 1, $1-w$ on row 2,
and on the negative side use $v,1-v$. Match the $q$ coordinates
by taking
$$
               v=\frac{q_2^+-q_2^-+w(q_1^+-q_2^+)}
                              {q_1^--q_2^-}.
$$
For $1/10\le w\le9/10$, $|v-w|<1/50$ by the interval bounds.
In detail each side uses the same $L_i$, each spread in
$q_i^\delta$ is at most $2/1000$ and the denominator exceeds
$1/2$. At the left end of the $w$ interval the total $p$
coefficient is negative and at the right end positive. Indeed
for the positive-six case
$$
       .324<p_1^\delta<.329,\quad -.104<p_2^\delta<-.103
$$
using $1<L_1<1.009$, and for the negative-six case
$$
       .182<p_1^\delta<.183,\quad -.662<p_2^\delta<-.661 .
$$
Use a balancing value of $w$ and write $s=w+v$.
In the positive-six case $s<2(.104)/(.324+.104)<.49$.
The total constant is at most
$$
            1.61s-.58(2-s)<0
$$
since $1.009^{53}<1.61$.
In the negative-six case $s>2(.661)/(.183+.661)>1.56$,
and the total is $-.36s+(2-s)<0$. Thus (3) holds strictly
in both cases. This proves the theorem using actual finite
path points. No count of all possible inverse branches or
compactification of all programs was required.

## 3. Verification of the four continuous inverses

Use [sixth_paths.py](sixth_paths.py), [the seed file](sixth-paths-seeds.txt)
and [the local replay](sixth-paths-replay.txt), with python-flint
and assertions enabled. The chart $\Phi$ returns rows 0 through
54 of LOW-PLANE-56 (1). The script differentiates by a reverse
sweep over scalar and polynomial operations. The coefficient
multipliers in the sweep are polynomials in $X$ because each
input parameter is scalar. Rows 55 and 56 are identically zero
and one. All comparisons for the proof use 192-bit Arb
enclosures. Formatted decimal diagnostics do not enter any
test.

### Polynomial proposals and the certified inequalities

Each input line gives a path, edge (both zero-based), endpoints
in units of $1/64$ of that edge, a sample count $p$ and 55
proposals in units of $10^{-16}$. On this piece use a linear
rescaling to $s\in[-1,1]$ and write the nominal target as
$y(s)$ in the variable rows. At the $p$ roots of the Chebyshev
polynomial $T_p$ use midpoint Newton proposals for the parameters
and the inverse derivative. Interpolate both at these roots,
giving polynomials $Z(s),M(s)$ of degree below $p$.
All further tests are on the polynomials themselves. In
particular the Newton steps need no convergence assumption.

Throughout use the maximum norm and maximum absolute row-sum
matrix norm. Let $r=2^{-50}$. At the $m$ roots of $T_m$,
uniformly for **every** $\|\xi\|_\infty\le r$, the program checks
$$
 \begin{aligned}
  \|M\|&<2^{16},\\
  \|M(\Phi(Z)-y)\|&<2^{-18}r,\\
  \|I-MD\Phi(Z+\xi)\|&<2^{-16}.
 \end{aligned}                                                     \tag{6}
$$
It also checks $Z_{31}>2^{-16}$ everywhere from the constant
Chebyshev coefficient minus the absolute sum of the others.
This is the squared spacing of the two real middle products.
All proposal coordinates have absolute sum of coefficients
less than 64.

All maxima of interval quantities in the proof compare the
exact upper endpoints first. [An independent audit](SIXTH-AUDIT.md)
checks the derivatives against eight raw products, gives an
alternative contour estimate and records an uncentered version.

### Why the nodes suffice

Here are the details since the curves between nodes matter.
For a scalar polynomial use the norm
$\|\sum_j a_jT_j\|_\rho=\sum_j |a_j|\rho^j$ for $\rho\ge1$.
It is submultiplicative by the cosine product rule. For a
vector or matrix use the norm of its array of entrywise
bounds (respectively maximum and maximum row sum). For
a polynomial in $X$ sum the scalar norms over powers of $X$.

For each piece the script either uses $m=15(p-1)+1$, larger
than the degrees in (6), or verifies
$$
        \|Z\|_\rho<127,\qquad \|M\|_\rho<2^{32},\qquad
                        \rho^m\ge2^{256}.
$$
For the latter, $\rho=2^{k/p}$ with positive integer $k$.
Use the upper weights $2^{\lceil kj/p\rceil}$ on coefficient
$j$, bounding even the sum of the individual maximum norms
and using 55 times the largest absolute matrix entry.
The replay gives $k=80$ throughout. Both alternatives have
$2m-1<2^{12}$.

To bound (6) in the weighted norm, dominate all parameters
of $\Phi$ by $R=128$, including $\xi$, and expand with
absolute coefficients. In the notation of LOW-PLANE-56
the following bounds follow by addition and multiplication.

| quantity | bound |
|---|---:|
| $Q,L$ | $2R$ |
| $H$ | $16R^2$ |
| $T$ | $96R^3$ |
| $M$ in the program, not the preconditioner | $150R^3$ |
| $R_0=H+[17]_U$ | $24R^2$ |
| $N,K$ | $24R^3$ |
| $A,B$ in the middle pair | $2^{15}R^7,\ 2^{13}R^6$ |
| $F,G$ | $2^{16}R^7$ |
| output | $2^{33}R^{14}$ |

For example each list of shifts on $(H,L,Q,X^2,X)$ costs
at most $24R^3$. The terminal inputs have total degree at
most seven in the parameters and the output at most fourteen.
The sum of the absolute derivative majorants at $R$ costs
at most $14/R$ times the expanded majorant by counting
occurrences. This bounds the Jacobian in the row-sum norm.
Also $\|y\|_\rho\le 1+\rho$ here since each entry is affine
on its segment and bounded by one. Thus every expression of
(6) has weighted norm less than $2^{170}$.

At the roots of $T_m$, each higher Chebyshev monomial aliases
to zero or to a signed monomial of index less than $m$,
by the cosine formula. Hence the error of interpolation on
the real interval is at most twice the sum of the tails in
each entry, giving at most $2^{-85}$ in the indicated norms.
The interpolant itself is bounded by $(2m-1)$ times the
maximum nodal norm, by the discrete cosine coefficients.
This argument can be applied to each fixed $\xi$ and uses
bounds independent of $\xi$. In the full-degree alternative
there is no tail. Thus on the whole piece we have
$$
    \|M\|\le 2^{29},\qquad
    \|M(\Phi(Z)-y)\|<r/32,\qquad
                    \|I-MD\Phi(Z+\xi)\|<1/8 .
$$
For any allowed perturbation $e$ the map
$z\mapsto z-M(s)(\Phi(z)-y(s)-e)$ is a strict contraction
of the closed radius-$r$ box about $Z(s)$ into its interior.
Indeed $2^{29}2^{-90}<r/1024$. Its unique fixed point is
within $r/4$ of the center. The third bound makes both the
preconditioner and derivative invertible, so this is an
actual regular inverse, varying continuously with $s,e$.

### Joins

At each successive endpoint of a path the program checks
that the two polynomial centers differ by less than $r/8$.
The inverse on either piece therefore belongs to the
uniqueness box of the other one for the common perturbation.
This proves equality through every join. At each terminal
vertex the whole radius-$r$ box gives the slopes in §2.
Thus the paths used in (5) are defined on connected intervals
even with perturbed high coefficients and no common assignment
of the two signs.

## 4. A compact four-coordinate reduction of the nonoverlap problem

At fixed $K=(h_7,\ldots,h_{54})$ write
$$
             S=\max_{7\le j\le54}|h_j|^{1/(56-j)},\qquad
             R=\max_{3\le j\le6}|Y_j|^{1/(56-j)} .
$$
For $R>2^{102}S$, every target has an exact program in 56.
In fact if $|c_6|^{1/50}>2^{45}S$ then (1) applies, since
each exponent $56-j$ is at least two. Otherwise, at
$R>2^{102}S$ we have $R$ attained among degrees three through
five, and
$$
           |Y_j|\le 2^{-100}(R/64)^{56-j}\quad(6\le j\le54).
$$
For $j=6$ this follows using $2^{45}S$ and exponent 50,
and for $j\ge7$ use $S$ and exponent at least two.
This is precisely the three-coordinate exterior of LOW-PLANE-56.
For $S=0$ include the origin by the monomial chain in that note.

Hence the gap of **56 alone** has relatively compact fibers
in four low coordinates, uniformly for bounded $K$. This also
holds after taking the closure of any open gap in the larger
joint problem, by continuity of the bound. It would not follow
from coverage of tails on every fixed line. If looking only
for a nonempty open miss one can take $S=1$ by positive
scaling and the whole problem in the four remaining coordinates
is bounded. The bound is deliberately coarse.

There is an exact three-dimensional version of the interval
test over each fixed $K,c_6$. Take the union of 56 and 57.
Its section in $(A,D,B)$ after joint closure is a closed
union of complete planes by [TILT-WINDING-56](TILT-WINDING-56.md)
or by taking limits of the plane directions and free readouts.
Each complementary component is open, bounded and convex.
In order to miss the full dominant union a point must first
lie in such a component. The other nine tilted histories
still have to miss at that point. The 21 horizontal histories
need only be tested on its $(D,B)$ projection. At each fixed
$D$ the exact open-interval test of
[QUARTIC-COMPETITION §2](QUARTIC-COMPETITION.md) still applies.

The new compactness is useful also for positive tolerance.
For instance take $K$ in any compact set and let $W$ be the
joint dominant closed set in normalized coordinates with the
three free rows suppressed. Then
$$
            \Phi(K)=\sup_{c_6,D,A,B}
                        \operatorname{dist}((K,c_6,D,A,B),W)
$$
is a maximum on a common compact box, is 1-Lipschitz and is
semialgebraic. Distances may move the high entries as well.
Vanishing on a dense subset of the weighted unit boundary
$S=1$ suffices by continuity and dilation for full density.
No such vanishing on that boundary is asserted here.
