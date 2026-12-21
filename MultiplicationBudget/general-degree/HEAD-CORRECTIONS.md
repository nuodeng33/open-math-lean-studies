# Comparing independent targets after the two heads have been matched

Consider the two **adjacent** pairs $(r,n)=(32,44),(44,56)$.
The full targets on the two sides are specified independently.
We measure corrections *in addition* to ordinary degree-12
division. The input polynomials and all program coefficients are
real. We work in centered monic coordinates.

## 1. Sharp number of additional coefficients in this comparison

Let $r=12i-4$, $n=12(i+1)-4$, $E=\langle1,X,X^2,X^4\rangle$ and
$\mathcal J_r=\{3\}\cup\{5,\ldots,r-13\}$.
Write $P_a=a^r P(X/a)$ with $a\ne0$ of either sign. Write brackets
for logarithmic drops $2,3,5$.

**Theorem.** For every general pair $(P,Y)$ there exist a nonzero
real scale $a$, a common real four-product prefix
$V=E+\langle H,HL\rangle$, a centered monic degree-12 element $D\in V$,
and a correction of the following form:
$$
 \begin{aligned}
 [P_a]&=i[H]+(i-1)[L],& [Y]&=(i+1)[H]+i[L],\\
 \pi_D Y&=P_a+e+\sum_{j\in\mathcal J_r} c_j X^j,\qquad e\in E,\\
 Y&=D\left(P_a+e+\sum_{j\in\mathcal J_r}c_j X^j\right)+R,
                       & R&\in\Pi_{11}.                             \tag{1}
 \end{aligned}
$$
The number of $c_j$ is **16** or **28** respectively.
One can require $h=\operatorname{res}(H/L)\ne0$.
For a fixed matching scale every quantity in (1) is determined
uniquely, using $L=X^4+dX^2+e_1 X$ and $H$ with constant zero.

This is the minimum number of extra real parameters beyond the
four free entries $E$ and twelve ordinary remainders, in the
following precise sense. Require the aligned heads in (1), a
common centered monic twelve, and an extra quotient correction
of degree at most $r-13$. Allow an arbitrary semialgebraic family
of such corrections of dimension at most $q$ modulo $E$ for each
fixed $P,a,D$ (including dependence on the matched prefix).
If the resulting pairs contain a nonempty open subset of the
independent target space, $q\ge r-16$. This conclusion is not
a lower bound on other kinds of comparisons or on program cost.

**Proof.** By [the signed quintic](COMMON-HEAD-SECTION.md#5-two-independently-prescribed-targets-using-only-free-input-changes)
there is a real nonzero $a$ with the required compatible heads and
$h\ne0$. Put
$$
              D=[Y/P_a]_+,\qquad B=\pi_D Y-P_a.
$$
The difference $Y-DP_a$ has degree at most $r-1$, hence
$\deg B\le r-13$. Conversely this last bound and (1) force that
same $D$. The pair of head identities gives $[D]=[H]+[L]$.
The quartic $L$ and $H$ modulo $E$ are already determined.

To realize **this very divisor** in the four-product space, write
$$
 D=H(L+u)+f,\quad f\in E .
$$
Choose $H_4,H_2,H_1$ and $u$ from the four unknown rows
$8,6,5,3$. To see the linear solve, start with a representative
$H_0$ of the given octic head. Modulo $E$ the map is
$(p,u)\mapsto p L+uH_0$ on $p\in\langle X^4,X^2,X\rangle$.
The four rows span the entire difference modulo $E$. Its kernel
is zero since division by $L$ and taking the residue give $u h=0$,
and then the positive part implies $p=0$. The correction $up$
is itself in $E$. This gives existence and uniqueness, with the
actual real construction in [CUBIC-LINE](CUBIC-LINE.md).
Finally decompose $B$ in the indicated monomial basis. All
operations work independently of existence of inverses at either
full target. In particular the common prefix need not be the one
used by any inverse there.

For the dimension bound, $P$ has $r-1$ free parameters, the
scale one. Once $P,a$ have been fixed the quartic $L$ has two
entries and determines the three entries of $[H]$ in (1).
Every aligned centered $D$ has $[D]=[H]+[L]$, leaving eight
entries, and it determines the remaining prefix on $h\ne0$.
Including the four free corrections, $q$ more parameters and
twelve remainders gives at most
$$
                 (r-1)+1+2+8+4+q+12=r+26+q .
$$
The dimension of the independent pair space is $2r+10$.
Thus $q\ge r-16$. A component with $h=0$ cannot supply a
general pair by the same signed-quintic incidence argument,
even if it has additional choices of prefix. $\square$

## 2. Exact costs, two independent controls and a limitation

The endpoints in (1) retain their original costs. Indeed $Y$
is unchanged and the dilation of $P$ is invertible and free.
The four entries $e$ are accounted for explicitly in the comparison.
No equality between the costs of $P_a$ and $\pi_D Y$ is presumed.

Fix compatible data at a general pair and vary the two ordinary
cubic coefficients by additions $uX^3$ to $P_a$ and $vX^3$ to
$Y$. All head data, the matching scale and the actual four-product
divisor are unchanged. In (1) just two entries change:
$$
                  c_3\mapsto c_3-u,\qquad R\mapsto R+vX^3 .         \tag{2}
$$
Indeed the quotient by $D$ ignores the upper cubic, and
$\deg(D X^3)=15<r$ so that the division determining $D$ ignores
the lower cubic. Thus even a fixed true divisor and the other
$r-17$ additional coordinates admit independent cubic motions of
the two endpoints.

For example, if both full open gaps exist, start in any two open
patches of them, choose a general pair and match its heads.
The two independent controls give all four pairs of typical costs,
with nonempty open neighborhoods of the corresponding **independent**
pairs in the full spaces. The expensive cases use the original
points of the open gaps. For the cheaper cases move to either
sufficiently large cubic tail by [the cubic-line theorem](CUBIC-LINE.md).
The targets can be chosen with minimum costs exactly the stated
budgets. To see this even on the particular two lines, first
exclude the proper algebraic locus of lines lying entirely in
the exceptional lower-cost closures. It is proper by projection
of a nonzero defining polynomial onto the coefficients in the
cubic variable. A dilation maps cubic lines to cubic lines and
preserves all relative costs. On the remaining lines only finitely
many exceptional cubic values have to be avoided.
The converse is immediate from [the typical cost identity](TYPICAL-COST.md).

All four cost combinations here use a *family of corrections*.
In contrast, a comparison restricted to $\pi_D Y=P_a+e$ has
no open set of independently prescribed compatible pairs. No
argument here converts failure of one full program budget into
failure of another one. A possible proof using special incident
targets, a different change of variables or a singular family is
not excluded.

## 3. One fixed comparison realizing the entire joint typical set

There is a stronger simultaneous assertion. It includes genuine
open chambers of the minimum costs. The actual typical sets
$T_{32},T_{44},T_{56}$ may each have one or two elements.

**Theorem.** There exist two monic centered twelves $D_1,D_2$
and two fixed corrections $B_1\in\Pi_{19}, B_2\in\Pi_{31}$ such
that under the **single** comparison
$$
             Y=\pi_{D_2}N-B_2,\qquad P=\pi_{D_1}Y-B_1              \tag{3}
$$
the set of triples of minimum costs occurring on nonempty open
sets of centered monic $N$ is precisely
$$
                         T_{32}\times T_{44}\times T_{56}.          \tag{4}
$$
At some point and in arbitrarily small ambient neighborhoods of it
all these triples occur. Each of the budgets with an extra typical
cost contributes a smooth separating wall there. The walls pulled
back to the upper space are transverse, and all cost choices are
already visible in the three scalar directions
$$
                  D_2D_1 X^3,\qquad D_2 X^3,\qquad X^3 .           \tag{5}
$$
For each adjacent pair one can maintain its own matched formal
heads and actual four-product divisor throughout this three-dimensional
variation. The two prefixes may differ. No compatibility of these
prefixes with any actual full inverse is assumed.

**Proof.** First work at one degree $m$ among $32,44,56$, and
project along its cubic coordinate. If the expensive typical cost
exists, the projection of its open gap is a nonempty open set.
At general bases of this projection a cubic line meets a smooth
wall where there is an open expensive chamber on one side and an
open cheaper chamber on the other. Moreover the wall is a graph
of the cubic coordinate over a neighborhood in the other variables.

Indeed take a finite polynomial sign description of the exact
cost strata as in [the typical cost proof](TYPICAL-COST.md).
Remove repeated factors from the product of its testing polynomials
and separate the factors independent of the cubic. Outside
a proper algebraic set in the base all constant tests are nonzero,
the remaining univariate factors retain their degrees and the
squarefree product has simple roots. This uses characteristic zero
and the discriminant over the rational function field in the base.
Signs between consecutive roots are locally stable. Every open
sign interval has one of the typical costs by openness in the
whole space. The line meets the expensive chamber, but both ends
are cheap by the cubic theorem and avoidance of the lower-cost
exceptions. Hence at least one pair of consecutive intervals has
different costs. The common root gives the claimed smooth wall.
This selects a **transition of the whole minimum cost**, even in
the presence of exceptional lower-dimensional strata. If there is
only one typical cost, use any open patch of it instead.

Choose the three bases independently and generally in the resulting
open sets. All compatibility and scale guards of §1 concern only
the top entries of the polynomials. Apply §1 to the lower two,
keeping the middle polynomial fixed. Apply it also to the upper
two, this time keeping the middle fixed by a reciprocal signed
dilation on the top member. These operations map the selected
cubic lines onto cubic lines and preserve their chamber and
transversality properties. Choose the indicated wall points or
interior points as appropriate. Apply (1) to them and freeze
both divisors and the two entire quotient corrections, including
the $E$ entries.

Vary $N$ in (3) by $uD_2D_1X^3+vD_2X^3+wX^3$. Then $Y$ changes
by $uD_1X^3+vX^3$ and $P$ by $uX^3$. These changes have zero
effect on all the matched heads and the two formal divisions
$[Y/P]_+, [N/Y]_+$, because their errors before division have
degrees below the corresponding denominator degrees.
For each separating wall take as its signed defining function
the cubic coefficient minus its graph value in the other entries.
On (5) the three functions have triangular derivative with diagonal
entries one, omitting the corresponding row and column for any
single-cost degree. All choices of adjacent sides therefore occur
in arbitrarily small neighborhoods. They are ambient open conditions
by continuity of (3). Conversely the two maps in (3) and their
composite are open surjections onto the respective centered spaces,
so any cost seen on an open set must be typical at that degree.
This proves (4). $\square$

One can use either pair alone by the same proof. For example two
extra typical costs at 32 and 44 coexist exactly when the family of
comparisons of §1 admits a simultaneous transverse pair of complete
cost walls. That necessity does not require knowing any individual
cost-minimizing program.

The parameter count also adds for arbitrary independently prescribed
triples. With the middle scale fixed there are two relative scales.
Starting at the 31-dimensional centered lower space, at each step
add one scale, two quartic entries, eight divisor entries,
four recorded free shifts, twelve remainders and the additional
correction parameters. Equivalently one may keep the lower scale
fixed instead by a common change of variable. The full dimension
$31+43+55=129$ requires at least $129-31-2(1+2+8+4+12)=44$
additional parameters. The two steps of (1) attain $16+28=44$.

This theorem is existential in the comparison, not a claim for a
preassigned pair of divisors and zero corrections. In particular
(4) remains valid whatever the eventual answers to the two local
convexity questions. It does not prove any one-way implication
between the existence of the gaps.
