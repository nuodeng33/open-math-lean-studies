# How much of the target the third space records across inverse branches

Use the three real charts of [CUBIC-LINE](CUBIC-LINE.md). The obstruction
below allows arbitrary new products after the third, changes of basis
and independent affine input changes. It does not assume a single
preferred inverse.

**Results.** In the centered monic spaces, let the higher target have
degree $r$ and the lower target degree $d$.

| $r$ | $d$ | Higher chart | Lower chart | Minimum number of geometric generic components over the higher target |
| ---: | ---: | --- | --- | ---: |
| 44 | 32 | the unique dominant history | any of A, B, C | 41 |
| 56 | 44 | the specific eight-product chart (4) of CUBIC-LINE | the unique dominant history | 53 |
| 56 | 32 | the same chart (4) | any of A, B, C | 53 |

More precisely take an irreducible complex algebraic family of pairs
of targets, with auxiliary parameters allowed, dominant over both
centered monic target spaces. Suppose that on a Zariski dense subset
one can choose a higher inverse in the indicated chart and a lower
realization with the **same space after three products**, up to an
affine change of input with nonzero slope. The last column is a
necessary condition on this family. It counts components of the
generic fiber of the **family over the higher target**, not real
solutions of either polynomial problem. In particular, a rational
rule producing the lower target from the higher one and independent
auxiliary parameters cannot work this way. Even an algebraic rule
of degree smaller than the indicated prime cannot work.

The 44 to 32 conclusion applies to arbitrary generic actual solutions,
including target-dependent choices of A, B or C. The 56 statements
do not cover all other possible eight-product histories. There is
also a local real analytic obstruction at the monomial in §5.
On an open patch away from the monomial the inverse theorem does
supply branch-dependent maps, as in CUBIC-LINE.

## 1. The invariant and generic finiteness

Write
$$
  U_r=\{X^r+\sum_{i=0}^{r-2}y_iX^i\},\qquad
  V_3=\langle 1,X,X^2,X^4,H\rangle,\qquad
  J=H_5^2/H_6^3.
$$
Here $H$ is the monic octic with zero seventh coefficient.
The octic is determined by $V_3$ modulo the four lower directions.
In centered coordinates a change $X\mapsto aX+b$ taking one such
space to another has $b=0$ by the cubic row of the monic quartic.
Rescaling changes $H_6,H_5$ by weights two and three, hence preserves
$J$. We work on the open set with $H_6H_5\ne0$.

The coefficient maps of CUBIC-LINE are square polynomial maps
after using the identities of (2) there. They have regular points
and are dominant with finite separable function field extensions
in characteristic zero. Write $K=\mathbb C(U_r)$ and let $J$ also
denote the third-space function in the field of the higher chart.
In particular $J$ is algebraic over $K$.

For degree 44, the normalized chart contains all generic realizations
from [SEVEN-FLAG](SEVEN-FLAG.md). To verify this, write the two
raw monic products as $M_\pm^2-N_\pm^2$ with no constant on the
inputs. Their difference has degree 20 with nonzero leading
coefficient. The coefficient of $H$ in $M_+-M_-$ is therefore
nonzero. Order the pair so it is positive and call it $2t$.
Take half sums to obtain $M,N$ and differences divided by $2t$
to obtain $R,K_0$ (the latter is called $K$ in CUBIC-LINE).
Now $\kappa=t^2$, $R$ is monic of degree eight, and the last
two factors with arbitrary readouts have precisely the form (3)
there. The four-product normal form used here is the one in
[PENCIL-44](PENCIL-44.md).

For the lower problem the finitely many possible third-space values
at a general target satisfy a single equation
$$
                  R_d(P,J)=0,\qquad R_d(P,T)\ne0                 \tag{1}
$$
as a polynomial in $T$ at general $P\in U_d$. At 44 this follows
from the preceding paragraph. At 32 the histories in
[SYNTHESIS](SYNTHESIS.md) suffice. In the four-product space
there are eight centered parameters, namely the six free entries
of $H$ and two of $L$ in $HL$. For completeness the normalized
factors at gates five and six have the following numbers of
parameters after removing constants and taking monic heads.

| Ending | Gate 5 | Gate 6 | Nonleading readout | Total including prefix |
| --- | ---: | ---: | ---: | ---: |
| A | 6 | 10 | 7 | 31 |
| B | 7 | 9 | 7 | 31 |
| C | 8 | 8 | 7 | 31 |

All these histories are centered when the target is centered: the
next coefficient of the raw quartic propagates with multiplier
eight to degree 32, since the normalized lower corrections start
at least two positions below their heads. Normalization retains
the actual intermediate spaces. Thus on every dominant chart
the coordinates are algebraic over the target. Multiply the
equations for the different charts and clear denominators.
The excluded histories and vanishing of the guards can be removed
on a proper algebraic subset of targets, by the dimension count.
At either budget $J$ is a function of the space and does not
depend on which of its bases is used.

The same necessary equation works if limits are allowed. Fix
general targets outside these exceptional sets and let realized
targets tend to them. Off the fixed exceptional sets the same
equations apply. To justify a limiting comparison one can use a
monic version of (1) with regular coefficients near the targets
and with nonzero constant term, obtained from the minimal
polynomials. The possible $J$ values stay bounded away from poles
and zero. On the higher side the roots can also be taken from
the minimal polynomial of $J$ alone. A common limit of the
invariants is enough for the argument.

## 2. Cyclic reconstruction of target data

Set $p=r-3$, equal to $29,41,53$ for $r=32,44,56$ respectively.
Let $Z_*$ be the certified regular inverse at $X^r+X^3$.
For each $p$-th root of unity $\omega$, dilate by
$$
       y_i\longmapsto \omega^{r-i} y_i.
$$
On parameters the weight of a coefficient multiplying a degree-$e$
register in a form of degree $D$ is $D-e$. In particular
$\kappa$ has weight eight and the coefficient of $H$ in $K_0$
has weight zero. Write $D_s$ for these actions on both spaces, so
$D_s Y=s^rY(X/s)$. They intertwine the polynomial chart identically
for $s\ne0$. Complex dilation is used only for the inverse-germ
argument. It is never used to evaluate a real target.

The points $D_\omega Z_*$ are regular inverses over the same target.
If $j_0(Y)$ denotes the germ of $J$ from the first one, the other
germs are
$$
                  j_\omega(Y)=j_0(D_{\omega^{-1}}Y).
$$
The [integer check](prefix_orbit.py) verifies at $Z_*$ that
$$
 H_6H_5\ne0,\qquad
 \left|2H_6\,\frac{\partial H_5}{\partial y_i}
       -3H_5\,\frac{\partial H_6}{\partial y_i}\right|>2^{-8}
                    \qquad(5\le i\le r-2).                       \tag{2}
$$
These are inverse derivatives. Since
$dJ=(H_5/H_6^4)(2H_6\,dH_5-3H_5\,dH_6)$, none of the indicated
entries of $dj_0$ vanishes.

Take any $r-6$ of the $p$ germs. On the columns of (2) their
Jacobian at the common target is a column scaling of
$(\omega^{-j})$, with consecutive exponents $2\le j\le r-5$.
It is invertible by the Vandermonde determinant. Thus **any**
$r-6$ of these germs are algebraically independent over $\mathbb C$.
The whole set has rank exactly $r-6$, because four direction
fields change only the free readouts at $0,1,2,4$, and the dilation
direction is also in the kernel. These five directions are
independent near the base point, where the cubic is nonzero.

In particular, at a general point the only infinitesimal motions
of the target invisible to all these observations are the free
readouts and dilation. After fixing these five choices, a list of
$r-6$ such third-space invariants determines the remaining target
coordinates locally. This assertion involves several complex
inverses of the same target. One real program by itself supplies
only one invariant.

## 3. The cyclic action over the function field

Here is a direct field argument, avoiding any assumption that the
entire fiber over the binomial is finite. Let $v_i$ be formal independent
variables for $i\ne3$, $0\le i\le r-2$. Use
$$
 K_0=\operatorname{Frac}\mathbb C(s^p)[[v_i:i\ne3]],\qquad
 K_1=\operatorname{Frac}\mathbb C(s)[[v_i:i\ne3]] .
$$
Embed $K$ by $y_3=s^p,\ y_i=v_i$ otherwise. We have
$K_1=K_0(s)$, since every coefficient of a series splits in
the basis $1,s,\ldots,s^{p-1}$ over $\mathbb C(s^p)$. The coefficient
action $s\mapsto\omega s$ for a primitive root makes this a cyclic
extension of degree $p$.

Let $z_0$ be the local inverse used in §2. Substitute cubic one and
other coefficients $s^{-(r-i)}v_i$ in its Taylor series and apply
$D_s$ on the parameters. This gives a solution in $K_1$ over the
embedded $K$. Its $r-1$ parameter entries must be algebraically
independent over the constants since they recover $r-1$ independent
target entries. Thus we have embedded the chart field into $K_1$.
The $p$ conjugates under the coefficient action of $J$ on this
solution have the independence property of §2. Indeed specialize
their series to $s=1$. Every coefficient in those series is a
Laurent monomial times a complex constant or a finite sum of
such terms. Specializing gives exactly the germs of §2, with cubic
one, so the nonzero minor still applies. A polynomial relation
over the constants would give the same relation after specialization.

In particular the normal closure of the invariant field over $K$
has an element acting on these $p$ conjugates as a $p$-cycle.
For example extend the coefficient automorphism to an algebraic
closure of $K_1$ and restrict to the splitting field of the minimal
polynomial over $K$. There may be other orbits of that element.

## 4. Obstruction to low-degree algebraic correspondence

Let $B$ be the function field of the irreducible family in the
statement and $E$ the relative algebraic closure of $K$ in $B$.
Write $e=[E:K]$. This is finite since $B/K$ is finitely generated.
In characteristic zero it counts the geometric generic components.
Indeed after extension to an algebraic closure of $K$, the finite
separable intermediate field splits into $e$ factors, and $B/E$
is regular. The latter claim can also be seen by intersecting $B$
with each finite Galois extension of $E$: the intersection is just
$E$, giving linear disjointness. Taking their union proves that
each factor remains integral at the generic point.

Let $M(T)$ be the minimal polynomial of the higher invariant over
$K$. Compatibility on a dense subset implies that $M(T)$ and
$R_d(P,T)$ have a common root over an algebraic closure of $B$.
In fact the resultant vanishes on that dense set after the fixed
denominators and leading coefficients have been excluded. Let
$g(T)$ be a monic irreducible common factor over $B$. Its coefficients
are algebraic over $K$ as they are symmetric functions of some
roots of $M$. Hence $g\in E[T]$.

Suppose $e<p$. Embed $E$ and a root of $g$ into an algebraic
closure of $K_1$ over $K$, sending this root to the series of §3.
This is possible by irreducibility of $M$ over $K$. Then
$[K_0 E:K_0]\le e<p$. The cyclic extension of prime degree
$K_1/K_0$ is linearly disjoint from $K_0 E$, since their
intersection has degree dividing $p$ and smaller than $p$.
Consequently the cyclic automorphism extends fixing $K_0 E$.
It fixes $g$ and puts all the $p$ conjugates of §3 among its roots.

Pull back these conjugates over $E$, extending the embedding to
algebraic closures. They are still roots of $g$ and thus roots
of (1) for the very same lower target $P$. Their joint transcendence
degree over $\mathbb C$ is at most $d-1$, whereas §3 gives at
least $r-6>d-1$ in all three cases. This contradiction proves
the table.

The argument only uses that the coefficients of a common lower
equation are in a field of transcendence degree less than $r-6$.
It also applies when different lower histories give different
equations, since their product is a single nonzero equation.
In particular a formula selecting among finitely many rational
substitutions does not avoid the obstruction if each dominates
the required target spaces: one choice must work on a Zariski
dense subset. The bound does not apply to a construction whose
higher targets lie in a proper algebraic subset.

## 5. A local real analytic obstruction

Let $W$ be a small open box around the origin of $U_r(\mathbb R)$
(the monomial), and let $\Psi:W\to U_d(\mathbb R)$ be real analytic.
Assume its image is Zariski dense. It cannot achieve compatibility
as above on a Euclidean dense subset of $W$. Auxiliary variables
in a connected open box are permitted, with the same hypothesis
on the joint image.

Here are the continuation details. Over a generic ball in $W$,
the higher chart has only finitely many analytic inverse branches.
For instance each coordinate satisfies a separable univariate
equation over $K$ and one may avoid leading coefficients and
discriminants. Solve these equations locally and retain tuples that
actually solve the chart. On a smaller ball every retained tuple
is regular: the singular locus in the chart is proper and its
image has smaller dimension. Exclude zeros of the third-space
guards in the same way. The lower target can simultaneously be
required to avoid the exceptional set in §1, by real analyticity
and Zariski density. If compatible choices exist densely, the
finite union of closed branch tests (1) covers a smaller ball
in the joint variables. One of those equations holds on an open
piece, giving an analytic identity on an open subset of the higher
source by local inversion. This works also if lifting is formulated
with limiting realizations, by taking an inverse subsequence in
the finite list on that ball.

Clear the denominator of $J$ in
$$
        R_d\bigl(\Psi(\Phi_m(z)),J(z)\bigr) .
$$
This expression is analytic throughout the real source over $W$
with $\kappa>0$. That source is connected. Given two points,
apply a sufficiently small common positive dilation. Each
dilation path stays over the box. The segment between the two
original parameters has positive spacing and bounded output.
Its image after a sufficiently small dilation therefore lies over
$W$ and connects the two dilated points. Thus the identity holds
on the full source in question, including the connected auxiliary
factor if present.

Apply $D_\epsilon$ to the certified point and its $p$ rotations,
with $\epsilon>0$ tending to zero. All these points tend to the
same real parameter. All positive-weight entries go to zero and
the sole weight-zero entry, the $H$ coefficient of $K_0$ in (2)
of CUBIC-LINE, is unchanged. Here $K_0$ denotes the register
called $K$ there, not the field of §3. The cleared expression
extends analytically across that point because the expanded
coefficient map is polynomial in $\kappa$, and $\Psi$ is
analytic at the monomial. It vanishes there as a complex analytic
identity on a neighborhood, by its real vanishing on an open
subset. All $p$ rotated germs for sufficiently small fixed
$\epsilon$ therefore satisfy (1) at the same variable lower target.

This again contradicts §2. Formally the $p$ meromorphic germs
are algebraic over the field generated by the $d-1$ lower output
germs, as the coefficients of (1) cannot all vanish identically
on an open set. Their transcendence degree is at most $d-1$.
Their Jacobian still has rank $r-6$ since nonzero dilation is an
invertible change of coordinates. This proves the analytic claim.
Analyticity only on a selected open patch away from the monomial
does not suffice for this last continuation.

## 6. Arithmetic verification

Run `python -B prefix_orbit.py` with the standard library.
[Script](prefix_orbit.py) and [replay](prefix-orbit-replay.txt).
At each of the three centers this refines the original integer
seed, checks the closed $2^{-78}$ box again and bounds
$\|I-A_* D\Phi_m\|_\infty<2^{-32}$ and
$\|A_*\|_\infty<2^{10}$. The correction is less than $2^{-150}$.
The inverse derivative differs entrywise from the dyadic matrix
$A_*$ by at most $2^{-21}$ by the geometric series bound. Thus
(2) is certified at the actual root using outward integer intervals.
No numerical root counting or enumeration of inverse branches
is needed. These are classical arguments with integer checks.

**Scope for the real contact question.** A proof of coverage
can still use a special degeneration of the higher target,
a genuinely multivalued correspondence, or a change of the
third space. Failure of a branch-independent transfer gives
no real open hole and no counterexample to convexity.
