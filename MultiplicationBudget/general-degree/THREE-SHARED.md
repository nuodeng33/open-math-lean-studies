# Three linked shared readout obstructions in degrees 24, 44 and 56

All norms include the full coefficients of the computed polynomials.
Intermediate degrees are unrestricted, with only the automatic bound
$2^m$ at budget $m$. By the shared cost of a space $S$ we mean
the least number of products whose single linear readout space contains
$S$. Its shared closure cost instead asks for a sequence of such
spaces with maximum distance on the unit sphere of $S$ tending to
zero. The coefficient choices in the final linear combination are
free for each target, but the products in the space are common.

## 1. One explicit flag

Take
$$
 \begin{gathered}
  L=X^4,\qquad H=X^8+X^6+X^3,\qquad T=HL,\qquad R=H+X^2+X,\\
  V=\langle1,X,X^2,X^4,H,T\rangle,\quad
  A=T^2-R^2/4,\qquad G=TR+LX^2,\qquad
  Z=AH,\quad Y=AG,\quad N=TY,\\
  W=V+\langle A,G\rangle,\qquad
  K=W+\langle Y\rangle,\qquad J=K+\langle N\rangle .
 \end{gathered}
$$
The entire flag lives in $\Pi_{56}$. The additional scalar $Z$ of
degree 32 is a separate output of chart C with the same first
five products. It is not included in $K$ or $J$.
The prefix uses four products. Take $X^2,L$, then obtain
$$
       H=(L+X^2-X)(L+X)+X^2 ,
$$
with one product, and form $T$.
Both the exact and closure shared costs of $W,K,J$ are respectively
$7,8,9$. Each of the three gaps for one fewer product is strictly
positive on the corresponding unit sphere. Nevertheless each member of
$W$ has its own actual six-product program, every degree-44 member of
$K$ is interior to the full seven-product closure, and every degree-56
member of $J$ is interior to the history-39 eight-product closure.
Consequently the three **individual** approximation errors at the lower
budgets $6,7,8$ vanish on the corresponding spheres.

For the upper shared bounds take as additional products
$$
                  (T+R/2)(T-R/2),\qquad TR,\qquad LX^2.
$$
They give $A,G$ exactly, then $Y,N$ require one product apiece.
In particular the third additional product over $V$ really is needed
for $A,G$, as proved below. To compute any *one* member of $W$
use the two-product surjectivity argument of [ONE-DIRECTION-SHARED](ONE-DIRECTION-SHARED.md).
The degree-44 and degree-56 generator heads in ordinary descending
order through drop five are
$$
       (1,0,4,0,6,4),\qquad (1,0,5,0,10,5).
$$
After monic normalization every element having the top degree in its
respective space has these same six entries. [THIRD-DROP](THIRD-DROP.md) therefore applies
with $(\beta,\gamma)=(0,4),(0,5)$. The same theorem places $Z$ in
the interior of all three six-product closures with $(\beta,\gamma)=(0,3)$.
The remaining elements of the flag are already
obtainable in the respective number of products by the upper shared
bounds at the previous space. The interior conclusion in THIRD-DROP
does not on its own prove existence of finite regular programs on the
hyperplane itself.

## 2. The actual square calculation

Use the square convention of ONE-DIRECTION-SHARED.
Here $u=H_6-2L_2=1,\ v=H_5-2L_1=0,\ h=1$.
The pencil $A+\lambda G$ has cross vector $\lambda R$, and
$$
        q(\lambda R)-4(-R^2/4+\lambda LX^2)
              \equiv(p,2p,2p,-4\lambda,0,2p),\qquad
                              p=1+\lambda^2 .
$$
In the first term $q$ represents the ordinary square modulo $V$.
The two homogeneous cubic tests give
$$
                    R_1=R_2=-16\lambda(1+\lambda^2)^2 .
$$
Here $\Delta=-2p,\ N_{\rm test}=0,\ W_{\rm test}=-8\lambda p$.
The finite *real* common position is precisely zero, with nonzero
derivative of each cubic and $p(0)=1,\Delta(0)=-2$.
The leading coefficient of each quintic is nonzero.
Equivalently the square vector at zero determines the two opposite
differences $\pm R$, and the derivative of the square map there is
injective. At the infinite position $LX^2\notin\mu(R,U^+)$,
since with $U^+=\langle H,L,X^2,X\rangle$ the $H^2,HX^2,HX$
entries force the other operand to be a multiple of $L$, and
$RL\equiv LX^2+LX$. The latter has both entries equal.

This verifies all real hypotheses actually used in
ONE-DIRECTION-SHARED §§2–4. In particular its escaping-square argument
applies to all real finite limits of the positions. It uses only the
lack of other **real** roots and the preceding simple derivative there.
The complex common roots $i,-i$ of the two quintics in this example
have no role. The conclusion is that no unrestricted six-product spaces
converge to $W$. This proves the lower bound at six.

For the stronger two-output assertion of [PAIR-OBSTRUCTION](PAIR-OBSTRUCTION.md) use $F=A$.
The guards in (1) there are $h=1,\ 2H_3+h-H_6H_5=3$.
The six negative entries denoted there by $A,B,C,D,I,J$
of $F/G$ at $-2,\ldots,-7$ are
$$
                      (-1,-1,3/4,1,-1,0).
$$
Thus $\alpha=\beta=1/2$, $k=-125/512,\ m=-19/32$,
and its determinant (6) is $-87/512\ne0$.
Hence any two independent directions of $W/V$ have strictly
positive two-output distance $\rho_{24}$, with the restriction
to approximating readouts in $\Pi_{24}$ as in that note.
Adding a multiple of the twenty to the twenty-four changes only
the constant entry of the ratio, and the argument of that note
also allows arbitrary old shifts in both outputs. It is important
here to include $X^2$ as well as $X$ in $R$, since $H+X$
alone would lose the first negative guard.

## 3. Why one and two extra products cannot bypass the obstruction

Suppose seven-product spaces tend to $K$, or eight-product spaces
to $J$. If only the errors on the respective unit spheres are
known to vanish, choose convergent approximants to a fixed orthonormal
basis. Each space then has full dimension and converges in the
Grassmannian. Pass to a convergent subsequence of the entire flag of
spaces, using $\Pi_{128}$ or $\Pi_{256}$ as ambient space.

The pivots and the degree bounds after two, three and four products
force the same three limits $E,U,V$ as in ONE-DIRECTION-SHARED,
where $E=\langle1,X,X^2,X^4\rangle$, $U=E+\langle H\rangle$.
After five products the degree bound 32 puts the limiting new line
in $W/V$. The compactness and uniqueness argument of §2 forces
this line to equal the class of $A$. This step uses only the
fifth product and can be applied by adjoining any nearby complementary
line tending to the class of $G$ in the squared fourth space.

The square of the fifth space consequently converges to
$$
       V^2\oplus A\langle T,H,X^4,X^2,X\rangle
                          \oplus\mathbb R A^2 .
$$
Indeed $V_i^2\to V^2$ with constant rank 17 by the first four
steps, and the six additional columns at the limit have distinct
degrees $36,32,28,26,25,48$, all above 24.
The sixth space is contained in this squared space.
Neither 44 nor 56 can be the leading degree of any element of that
limiting square. Its intersection with either $K$ or $J$
is therefore exactly $W$. By dimension the sixth spaces must
converge to $W$, already proved impossible. This works unchanged
with intermediate degrees above the requested output.

In particular for the lower cost at seven or eight no history
classification or numerical search is needed. Every fixed finite
list also has strictly positive error on the respective spheres.
Indeed the Grassmann closures of the available spaces of each
dimension are compact, so a zero infimum for a fixed finite list
size would supply a cover of the whole space by finitely many proper
linear subspaces after intersection. Such a cover is impossible.

## 4. Perturbations with strict individual costs as well

The three positive **shared** errors just proved persist on a
neighborhood of this flag. This follows from compactness of the
Grassmann closures, or from continuity of the orthogonal projectors
in the definition of the unit-sphere loss. The pair guard
nonvanishings and the positive $\rho_{24}(A,G)$ persist too.

In every such neighborhood there are flags with **specified single
outputs** $F,Z',Y',N'$ of exact costs $6,6,7,8$, with strictly positive
distance to all lower-budget readouts, even allowing higher-degree
approximants. These four outputs can all be taken regular at the
indicated budgets. More generally for an arbitrarily large **fixed
bounded set** of additional lower readouts on the top two levels,
the corresponding degree-44 and degree-56 targets all have regular
programs in this perturbation. This last assertion is not uniform
over unbounded sets of coefficients on the monic charts.

Here are details. Perturb in the real irreducible family with the same
four-product prefix type, one actual mark $A'$, an arbitrary monic
twenty $G'\in V^2$, and
$$
 \begin{aligned}
       F&=A'+bG'+u,\qquad Y'=FG'+w,\\
       N'&=D Y'+v+\alpha F+\beta_0 G',
 \qquad D\in T+E+\mathbb R H,\quad u,w,v\in V .
 \end{aligned}
$$
Also take the C output $Z'=(A'+u_C)(H+f_C)+w_C$
with $u_C,w_C\in V$ and $f_C\in E$. The old notation $V,H,L,T$ here means the varied prefix.
The marked factor $A'$ uses monic twelves, including the
particular pair of §1. All three flag spaces still have the
same **upper** shared bounds. To see this, compute $A'$ in
one product and $G'$ in two by writing it as a twelve times
an eight plus an old product modulo $V$.
The degree-24 generator $F$ has an individual six-product
evaluation by the separate argument of §1.
At the two upper levels use
$$
           \beta_{44}=4H_5+3e,\qquad \beta_{56}=5H_5+4e.
$$
The determinant of the two-by-two linear map is one. Thus both
can be made arbitrarily small and nonzero on open sets.
The third drop of $Z'$ is their linear combination
$\beta_{32}=3H_5+2e=2\beta_{44}-\beta_{56}$, and we avoid its
zero line too. The fifth drops at the three degrees are close
to 3, 4 and 5, respectively. All other
entries are bounded on any fixed compact parameter neighborhood,
including with the indicated bounded changes by $W'$ or $K'$.
Thus the strict inequalities of THIRD-DROP hold simultaneously
on nonempty open sets. This gives genuine regular programs in all
three charts at 32 and in the indicated families at 44 and 56. The inputs of these programs need not use the
same prefix as their weak presentations.

The first projection to $F$ is dominant by [PENCIL-SELECTION](PENCIL-SELECTION.md) §4.
The $Z'$ projection is dominant by the C chart of [POLAR-LIFT](POLAR-LIFT.md).
The next two projections to $Y'$ and $N'$ are dominant since
the family includes the standard true seven-product and history-39
charts, absorbing representatives in the stated old readouts.
These are statements on the centered monic targets. The regular
six-product realization of a generic $F$ can also be obtained
by taking the head coordinates and the local analytic product solve
of [PARALLEL-REPAIR](PARALLEL-REPAIR.md) §1. In detail the factorization
$(T+P/2)^2+fg+\text{old}$ is locally analytic in every weak
parameter in a neighborhood where $h\ne0$. At each point with
the projection onto $F$ submersive, its differential gives full
rank of the actual six-product output map in the degree-24 family.
The four-product prefix can be implemented analytically by choosing
distinct quadratic shifts with given sum, then solving the two
linear equations on the linear shifts as in [SEVEN-FLAG](SEVEN-FLAG.md) §2.

Finally the real closures of the smaller-budget outputs intersect
the four corresponding target slices in proper algebraic subsets.
At six and seven this follows immediately from the ambient
parameter bounds $6^2+2=38<45$, $7^2+2=51<57$, even before
requiring degree at most 44 or 56. At five the ambient output
dimension is at most $1+3+6+8+7=25$.
Indeed the second space costs one parameter and its square has
dimension at most eight. The third independent extension is
a line in a quotient of dimension at most four, costing at most
three parameters. The next two gates cost at most six and eight,
then the seven readout entries suffice. Redundant gates need fewer.
For the part with output above degree 24, intersection of the
closure with $\Pi_{24}$ loses at least one dimension, by taking
the semialgebraic frontier of that part. For outputs of degree
at most 24 use the algebraic upper bound $d_{\rm alg}(5)=20$
of [SYNTHESIS](SYNTHESIS.md) together with the lower-degree hyperplane.
The relevant closure intersections are invariant under translation
and nonzero scaling. At degree 32 the same five-product dimension bound already suffices. Consequently on the slices the dimension
drops by another two. Genericity can therefore impose all four
positive lower-cost distances at once, using the four dominant
projections. Their exceptional preimages cannot contain the open
sets from the preceding paragraph. The shared bounds remain
exact by openness throughout these small perturbations.

For the original flag of §1 the claim on the entire sphere is
about individual approximation **in closure**. For the perturbations
of this section the stronger regularity claim concerns the designated
single generators and bounded monic subsets as stated. Neither claim
says that the lower true budget image is dense in the entire ambient
degree slice.

## 5. A nested example for every budget, with exact individual outputs

For an infinite version use $W$ and a different continuation.
For each $m\ge6$ take
$$
 X_6=W,\qquad P_j=GT H^{j-7}\quad(j\ge7),\qquad
 X_m=W+\langle P_7,\ldots,P_m\rangle .
$$
The symbol $X_m$ denotes a real space of polynomials in $X$.
Then
$$
 \dim X_m=m+2,\quad
 \sup_{f\in X_m} {\rm cost}(f)\le m,\qquad
 {\rm shared\ closure\ cost}(X_m)={\rm shared\ cost}(X_m)=m+1 .
$$
In particular on each unit sphere the adaptive worst error is zero,
while any fixed finite number of preselected programs with $m$
products has strictly positive worst error. These statements
hold for any norm on the ambient coefficient space. They concern
actual program spaces, with no imposed labels or divisions into
signs. They separate the two orders of selection even when the
maximum number of available readouts equals the target dimension.

Each new vector $P_j$ is obtained by one further product, and its
degree is $8j-24$. Every polynomial of **exactly** that degree is
obtainable individually with $j$ products by
[the mixed Horner theorem](MIXED-HORNER.md), taking $c=4,k=j-4$.
Apply this to a member with last nonzero term indexed by $j$.
For members already in $W$ use §1. The degree choices therefore
require no monotonicity assumption about which degrees are attainable.

For the shared lower bound, as in §3 the limiting first four spaces
are forced. Although $P_7$ has degree only 32, the limiting fifth
space belongs to $V^2$ of degree at most 24 by rank continuity.
Hence it is $V+\langle A\rangle$. Its square has trivial intersection
modulo $W$ with the added direction space:

* Directions of degree above 48 are excluded. At 48 the monic term
  would have to come from $A^2$, but $P_9-A^2$ has degree 46,
  above the rest of the squared space and all previous $P_j$.
  The degree 40 is missing as well.
* At 32 the only possible direction is $AH$ up to lower terms.
  Subtracting the terms in degrees 32, 28, 26, 25 and 24 leaves
  $$
       P_7-A(H+X^2+X)-A/4
                    =\tfrac14 X^{22}+O(X^{20}).
  $$
  Row 22 is above every remaining pivot. This also verifies
  independence without a rank computation.

The sixth space in any limiting flag would have to equal $W$.
This proves the contradiction at all budgets. Apply the finite
list argument of §3 to finish. The example need not have an
individual member of **minimum** cost exactly $m$ for large $m$.
It does not imply a gap in any of the full scalar degree problems.

## 6. Independent arithmetic check

Run [three_shared.py](three_shared.py) with SymPy. The exact replay in
[three-shared-replay.txt](three-shared-replay.txt) verifies the square pencil modulo $V$,
both cubic identities, the two-output head guards, the three generator
heads and the two high-coefficient exclusions in the nested extension.
