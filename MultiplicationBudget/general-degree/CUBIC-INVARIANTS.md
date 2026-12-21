# Which prefix functions stay fixed under a cubic displacement?

Use real centered monic targets in [the three adjacent budgets](CUBIC-LINE.md).
For a centered monic $P$ of degree $n$ write
$$
 p_i(P)=[X^{-i}]\log(P/X^n),\qquad
 [P]=(p_2(P),p_3(P),p_5(P))
     =(P_{n-2},P_{n-3},P_{n-5}-P_{n-2}P_{n-3}).
$$
These three entries add under multiplication. All derivatives below
are on local inverse branches of the actual square coefficient maps.
In particular $\partial_3$ varies the coefficient at $X^3$ alone.

## 1. Statement and scope

Use the coordinates $z_{0:8}$ of the first four products,
$$
 L=X^4+dX^2+eX,\qquad
 H=X^8+uX^6+vX^5+h_4X^4+wX^3+h_2X^2+h_1X,\qquad T=HL .
$$
The first eight entries are $d,e,u,v,h_4,w,h_2,h_1$.
The six-product endings are the three ordered charts of
[POLAR-LIFT §1](POLAR-LIFT.md). For seven and eight use
[CUBIC-LINE (2)–(4)](CUBIC-LINE.md), so the eight-product statement
concerns **history 39**. In those two charts also consider the first
24 coordinates, through the polar pair giving the sixth space.

Write $\Phi$ for the coefficient map, $z=(x,s)$ for the retained
prefix and the remaining coordinates. At a regular point define
$$
                   D(x,s)=\operatorname{pr}_x (D\Phi(x,s))^{-1}e_3 ,
$$
where $e_3$ means the target direction $X^3$. The following ranks
are dimensions of the span of $D(x,s)$ at fixed general $x$, with
$s$ free in **any nonempty open set** of regular suffixes.

| Chart | Prefix size | Rank | Complete list of independent rational invariants |
| --- | ---: | ---: | --- |
| Six A | 8 | 8 | None |
| Six B or C | 8 | 5 | $3[H]+2[L]$ |
| Seven | 8 | 5 | $4[H]+3[L]$ |
| Eight 39 | 8 | 5 | $5[H]+4[L]$ |
| Seven | 24 | 20 | $4[H]+3[L]$ |
| Eight 39 | 24 | 20 | $5[H]+4[L]$ |

More precisely, for a rational function $f(x)$ with no suffix
dependence, $\partial_3 f=0$ as a rational identity if and only if
$f$ belongs to the rational function field in the indicated triple,
or to the constant field for A. For a fixed local $C^1$ function,
if $\partial_3 f=0$ on an open set of regular inputs, then near each
prefix in its projection $f$ is a $C^1$ function of the triple alone,
or locally constant for A. The converse holds too. This applies
in particular to $C^2$ functions.

At prefix size 24 there are **four** independent linear restrictions
on the cubic velocities, but one of them does not yield a first
integral. This difference is essential to the result.

These statements concern a fixed function on a common prefix chart.
The 24 coordinates include the parameters of the two marked products.
A function of the unmarked space can be pulled back to them.
The comparison of suffixes uses different targets in general.
It does not require a particular downstream continuation to be
preserved as the suffix is changed. In particular the assertion
does not concern a choice that depends on the suffix, switches
branches during the comparison or holds only along one isolated
cubic line.

## 2. The three heads and the extra linear restriction

In all rows except A, the displayed triple is $[Y]$ for the
corresponding output $Y$. For B and C the leading product is
$T^2H$ up to relative corrections starting at drop four with no
drop five. For seven and 39 the respective leading products are
$T^3H$ and $T^4H$, in the same sense. These facts also follow from
the computation below. As $[Y]$ is unaffected by the cubic
displacement this gives three independent restrictions. The triple
is a submersion everywhere since
$[H]=(u,v,w-uv)$ and $[L]=(d,e,-de)$. In A there is a further free
quartic $\phi$, and $[Y]=2[H]+2[L]+2[\phi]$ depends on the suffix.

For the longer prefixes let $E^+=\langle X^4,X^2,X\rangle$,
$V=\langle T,H,E^+,1\rangle$, and use
$$
\begin{aligned}
 M&=T+mH+E^+,\qquad N=nH+E^+,\qquad K=kH+E^+,\\
 R&=H+rX^4+x_2X^2+x_1X,\\
 A&=M^2-N^2+\kappa(R^2-K^2),\qquad B=MR-NK .
\end{aligned}
$$
The notation $+E^+$ allows independent entries. In particular
$r,x_2,x_1$ are coordinates 12, 13, 14.
Write $P=AB$ for seven and $P=ABT$ for 39, and put $P_i=p_i(P)$.
For $i=4,6,7,9$ these four entries can be computed as the
corresponding Laurent coefficients of
$$
 j\log(H/X^8)+(j-1)\log(L/X^4)
             +\frac{c}{L}+\frac{rX^4+x_2X^2+x_1X}{H},
 \qquad c=3m-nk,\qquad j=4,5                                      \tag{1}
$$
with $j$ in the same order. Indeed after division by $T^2$,
$A$ contributes $2m/L$ to these rows of its logarithm.
After division by $TH$, $B$ contributes
$(m-nk)/L+(R-H)/H$. All omitted relative terms start at drop
eight with no drop nine, including squares of corrections
starting at drop four with no drop five.

Write the last pair at seven as $A+bB+U,B+V'$ with $U,V'\in V$.
In history 39 use the same notation for the two factors of $Z$
in CUBIC-LINE (4), and denote the coefficient of $H$ in $J$ there
by $\alpha$. Put $\beta=b$ at seven and $\beta=b+\alpha$ at 39.
The four output rows in question are exactly
$$
  (p_4(Y),p_6(Y),p_7(Y),p_9(Y))
      =(P_4+\beta,\ P_6-\beta d,\ P_7-\beta e,\ P_9+2\beta de).       \tag{2}
$$
In fact $B/A$ has the same entries there as $1/L$.
The terms $U/A,V'/B$ start at drops twelve and eight respectively
and have no drop nine. At 39 the same four entries of $J/T$ equal
those of $\alpha/L$, the correction added to $Z$ has relative
drop at least twenty, and the final readout starts at drop twelve.
This proves (2) even with all the suffix entries present.

All four entries on the left of (2) remain fixed under $\partial_3$.
Eliminating the changing $\beta$ gives the additional one-form
annihilating the prefix velocities
$$
   \omega=\mathrm dP_9+2e\,\mathrm dP_6+2d\,\mathrm dP_7
                             +2de\,\mathrm dP_4 .                    \tag{3}
$$
Here $\mathrm d$ denotes differentiation and $d$ by itself is
the coefficient of $X^2$ in $L$.

For independence, use the three heads, $d,e$, and
$P_4,P_6,P_7,P_9$ as part of a rational coordinate system. First
replace $u,v,w$ by the heads, keeping $d,e$. Next replace
$m,r,x_2,x_1$ by the four $P_i$. Holding the other coordinates
fixed, their variable contributions by (1) are
$$
 c+r,\quad -dc-ur+x_2,\quad -ec-vr+x_1,\quad
 2dec+(2uv-w)r-vx_2-ux_1 .
$$
The variation $(\delta r,\delta c,\delta x_2,\delta x_1)
=(1,-1,u-d,v-e)$ holds the first three fixed and changes the
last by $-(w-ue-vd+2de)$. This is minus the coefficient of
$X^{-1}$ in $H/L$, generically nonzero. Thus the coordinate
replacement has a rational inverse and (3) is independent of
the three head differentials. This proves all rank upper bounds.

## 3. Full ranks and the nonintegrable constraint

The [independent modular calculation](cubic_invariants.py) proves the
matching lower bounds. For each row of the table it uses a fixed
prefix and a collection of suffixes of the stated cardinality.
At each sample it solves the square coefficient derivative against
$e_3$. Stack the indicated prefix entries of the resulting vectors.
Here are the columns and determinants modulo 1009, with zero-based
indices.

| Chart | Prefix size | Columns | Determinant |
| --- | ---: | --- | ---: |
| A | 8 | All | 353 |
| B | 8 | $0,1,4,6,7$ | 826 |
| C | 8 | $0,1,4,6,7$ | 712 |
| Seven | 8 | $0,1,4,6,7$ | 371 |
| 39 | 8 | $0,1,4,6,7$ | 404 |
| Seven | 24 | All except $2,3,5,12$ | 122 |
| 39 | 24 | All except $2,3,5,12$ | 670 |

The script uses the following exact conventions. Reset $s_0=1$
for each row of this table and take successive entries
$s_i\bmod1009$, starting with $i=1$, where
$s_{i+1}=48271s_i\bmod2147483647$. Take the prefix once, then
successive suffixes. At six the suffix order is
$(M-T,\phi-X^4,U,V',W)$ in A,
$(M-T,R-H,U,P_0-T,W)$ in B and
$(M-T,R-H,N,r_0,U,W)$ in C, with decreasing basis degrees
as in POLAR-LIFT and CUBIC-LINE. The two factors in C are
$M+N,M-N$. For seven and 39 all coordinates are in the order
of CUBIC-LINE. Derivatives are obtained by interpolating the
coefficient map on each coordinate line at $0,\ldots,11$.
The total degree bound eleven follows from degree at most two
for $T,M,N,R,K$, five and four for $A,B$, nine for $Z$ and two
for $T+J$. The six-product maps have degree at most six.
See [the replay](cubic-invariants-replay.txt).

The nonzero minors prove nonvanishing of rational functions over
characteristic zero. Hence for a general fixed prefix the stated
rank is attained with suffixes in any prescribed nonempty open set
of regular inputs. Indeed a nonzero polynomial in independent
suffixes cannot vanish on their entire product of open sets.
Positivity of $\kappa$ on real programs is compatible with this
argument. No assertion about real signs is made from a residue field.

Let $\mathrm df$ annihilate all these cubic velocities. At prefix
size eight the rank statement gives the result immediately in the
coordinates consisting of the heads and the other five parameters,
or the original eight for A. At prefix size 24 restrict to a head
level. In the coordinates of §2 the differential of $f$ there
must be proportional to $\omega$. Its kernel contains the fields
$$
                  \partial_d,\qquad
                  \partial_{P_7}-2d\,\partial_{P_9} .
$$
Their bracket is $-2\partial_{P_9}$. For $C^2$ functions the bracket
also kills $f$, so the proportionality factor is zero. For $C^1$
one can instead follow the two fields for small times $a,b$, then
reverse them in the same order. The net displacement is exactly
$-2ab$ in $P_9$ alone, leaving $f$ fixed. This gives the same
conclusion. The rational case uses the bracket as a commutator
of derivations. Independence of the remaining rational coordinates
in characteristic zero then places $f$ in the rational field of
the three heads.

For the local statement the argument applies on the general prefix
locus of any open product neighborhood. Annihilation of the entire
head kernel extends by continuity to its other points, since the
head map is everywhere a submersion. The ordinary local coordinate
theorem gives the claimed factorization there too.

## 4. Comparing two budgets

Suppose the **same** prefix function passes the test for two
different budgets on a common open prefix domain, allowing the
suffix neighborhoods to differ. For the eight-coordinate prefix
this forces a locally constant function, and a rational function
must be constant. The same holds for the 24-coordinate prefix of
seven and 39. In contrast B and C at the same budget have the same
three head invariants.

It suffices to compare $I_j=j[H]+(j-1)[L]$ and
$I_i=i[H]+(i-1)[L]$ for distinct $i,j\in\{3,4,5\}$.
Write $f=F(I_j)$ locally. At fixed $I_i$ varying $d,e$ changes
$I_j$ by the nonzero multiple $(j-i)/i$ of the change in
$(d,e,-de)$. Hence $\mathrm dF(I_j)$ kills the two vectors
$(1,0,-e)$ and $(0,1,-d)$. Now at fixed $I_j$ the pair $d,e$
itself varies freely. The same covector must kill those vectors
for an open set of pairs, and so is zero. A involves only constants
already. This proves the assertion without requiring either
budget to supply an inverse at a prescribed target of the other.

## 5. Finite real displacements, without a smooth invariant

There is a stronger local interpretation that applies even to
discontinuous labels. An allowed step starts with a regular real
suffix in an open chart. Move the target only by adding $sX^3$
and lift on that inverse branch for a short interval. Retain the
resulting prefix. In between such steps one may choose a new
regular suffix at that prefix, again in the open chart. Both
directions of each step are allowed. In particular the full target
can change between steps. All intermediate programs are real and
the output degree stays fixed.

**Claim.** At a general real prefix in each row, all nearby prefixes
in the same head level can be reached in this way. In A the level
is the entire open prefix set. At size eight at most eight steps
suffice. At size 24 at most 23 suffice. Steps can be made within
arbitrarily small regular product neighborhoods by shrinking the
endpoint neighborhood. A label preserved by every such move is
locally constant on these levels, even without continuity.
If two different budgets in §4 can both be used, arbitrary nearby
prefixes are reachable on the common general domain. On any
connected region where this local conclusion holds everywhere,
there is only one orbit of such combined moves.

**Proof.** Fix a regular product neighborhood. For each suffix
chosen at the base, on nearby prefixes $x$ let $F_s(x)$ be the
endpoint prefix of the local lift with this initial suffix and
cubic increment $s$. This is a smooth family of local
diffeomorphisms with $F_0$ the identity. Its inverse is allowed
by following the same local lift backwards from its terminal
suffix. Its initial velocity is the corresponding field of §1.
Each step preserves the head. With eight coordinates take a basis
of the available velocities at the point. Composing the corresponding
moves independently gives a map whose differential in the step sizes
is onto the head kernel. The inverse function theorem in the level
proves the assertion.

With 24 coordinates, take twenty velocities forming a frame of
the kernel of (3) within a head level. It remains a frame nearby.
At least one bracket of two of the fields has a nonzero component
transverse to that kernel. Otherwise the bracket formula for
linear combinations of fields would contradict the two explicit
fields in §3. For such a pair with step maps $F,G$, fix a small
nonzero $\lambda$. The initial velocity of
$F_\lambda G_s F_\lambda^{-1}$ at $s=0$ is the pushforward of the
second field. Its derivative at $\lambda=0$ is the bracket up to
sign, by differentiating the composition. Thus for sufficiently
small nonzero $\lambda$ this three-step family supplies the missing
direction. Composing it with the twenty individual steps proves
the claim. No identification of the single steps with time
maps of autonomous vector fields is needed.

Finally take two different head maps $I_i,I_j$ from §4. At fixed
$I_j$ move to two nearby choices of $d,e$ with different tangent
planes to $(d,e,-de)$. These changes can be made inside the
regular locus. Moving at fixed $I_i$ at each choice supplies
two planes of $I_j$ velocities whose sum is the full three-space.
Transport the two moves back by the inverse changes within the
$I_j$ levels, which preserve $I_j$ also on the nearby levels.
As before the inverse function theorem gives the full local
orbit. The case with A is immediate. Disjoint open orbits cannot
partition a connected region into more than one part.

The conclusion rules out a label proving propagation solely by
being constant under all such changes of realization and all
small cubic changes. It does not require a true gap to have such
a label. In particular, changing the suffix in the middle of the
argument generally changes the quotient in a proposed division
test. No step joins a soluble output to an insoluble one at the
same budget.
