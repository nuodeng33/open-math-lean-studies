# A squared six-product map inside degree 56

Use the centered monic real model. We keep the numbering of the
[full eight-product table](EIGHT-FLAGS.md). History **35** has
pivots $2,4,8,12,24,48,36,56$, the 36 obtained by a second product
of two 24s. Write
$$
 E_0=\langle 1,X,X^2,X^4\rangle,\quad
 V=E_0+\langle H,T\rangle,\qquad T=HL,\qquad
 S\in H+E_0
$$
with the [usual monic octic and quartic](FIFTH-MARK.md).
Write $A$ for a true monic product of two monic twelves in $V$.
The fifth space is $V+\mathbb R A$. The last product uses a monic
octic $S$ after its constant is adjusted. Put
$$
       \mathcal B=V+S V,\qquad
       \mathcal W=V^2+S V^2,\qquad
       \mathcal D=\mathcal W/(\mathcal B+\langle A,AS\rangle).
$$
Here $V^2$ denotes the span of products. Equality through row 27
means equality in every coefficient of degree at least 27.
It will also be used for Laurent series.

**Two results.**

* Through row 27, the attainable degree-56 entries of this
  history are the entries of $Z^2/S$ for a **six-product C output**
  $Z$ with its actual octic operand $S$. This holds on the general
  charts in both directions, with the same first five spaces.
  It identifies the closures of the two projected families.
  On general upper data there are only finitely many candidate
  first five spaces and octics, even if the remaining 27 entries
  are allowed to vary arbitrarily.
* For each candidate the rest has a uniform real test in a
  **13-dimensional quotient**, including an exact quadratic
  discriminant. The low problem is not exhausted by checking
  one possible continuation of the six-product C circuit.

In particular the 56-dimensional uncentered monic problem has a
subfamily whose *upper* map shares the domain of the 32-dimensional
uncentered monic C problem up to three low readouts.
This comparison uses a square and division by a varying polynomial.
No containment of a degree-32 register space inside the original
eight-product execution is asserted. See the
[containment obstruction](SPACE-INCLUSION.md).

## 1. Real normal form

The output of a general program in the history has the form
$$
 N=S(A+P)^2+2(A+P)Q-SD^2-2DE+(cS+e)(Q^2-E^2)+U,\quad
 \begin{array}{l}
   P,Q,D,E\in V,\quad Q_{12}\ne0,\\
   U\in\mathcal B,\qquad e^2+4c>0 .
 \end{array}                                                       \tag{1}
$$
To see this make the two intermediate degree-48 products monic.
An affine combination of them with coefficient sum one is the
48 used in the last product, up to a term in $V+\mathbb R A$.
Absorb the readout in this same direction by the constant of $S$.
The remaining readout on their difference is generically nonzero,
as the two original readouts were free. So the two weights are
$u_i S+v_i$ with $u_1+u_2=1,\ v_1+v_2=0,\ v_1\ne0$.
Choose the unique $l_1,l_2$ with
$\sum u_i l_i=0,\ \sum v_i l_i=1$.
They are distinct. The operand means interpolate as $A+P+l_i Q$
and the half-differences as $D+l_i E$. The degree-36 condition
gives $Q_{12}\ne0$. Put $e=l_1+l_2,\ c=-l_1l_2$.
Since $l_i^2=c+e l_i$, the weighted sum of the two products
is the right side of (1) without $U$. Extra readouts on $A,SA$
can be absorbed by the constants of $Q,P$, with all effects
other than those two readouts in $\mathcal B$.

Conversely take the two distinct real roots of $l^2-e l-c=0$
and form
$$
                   (A+P+l Q)^2-(D+l E)^2 .
$$
Each is one product, and their difference has degree 36.
Interpolate the constant and linear terms modulo $l^2-e l-c$,
multiply the former by $S$ and add the latter. This reproduces
(1) with one last product, since $U\in SV+V$ can be inserted
in the last input and readout. The normal form is exact over
the reals. At a nongeneric zero of the difference readout the
ordered program is approximated by perturbing that readout,
without changing the output degree.

## 2. The eight upper directions

The image of $\mathcal W$ through 27 has the basis given by
$ST^2$ and $SHT$, of degrees 32 and 28. Indeed all other
multipliers in $S V^2$ have degree at most 24. Modulo
$\Pi_{26}$ this is also the span of $SA,A X^4$: the
difference $ST^2-SA$ has degree at most 28 and its
twenty-seventh coefficient is zero by centering.
Thus (1) yields
$$
                       N=SA^2+2A B_0+O(X^{26}),
                 \qquad B_0\in\mathcal B .                          \tag{2}
$$
Here $B_0$ includes the corrections from $\mathcal W$.
It is important **not** to identify this upper representative
with the literal $SP+Q$ of (1).

Every general right side of (2) is attained through row 27.
Write $B_0=SP+Q$ with $Q_{12}\ne0$ and choose any real
$D,E,c,e$ with $e^2+4c>0$. The error from (1) is in the
displayed span of $SA,A X^4$ in the upper rows. Change the
constant of $P$ and the quartic coefficient of $Q$ to cancel
both terms. The changes of the residual quadratic expressions
have degree at most 24 and $Q_{12}$ is unchanged.

The dimension of $\mathcal B$ is at most eleven since $S\in V$.
It contains $\Pi_2$, so modulo $\Pi_2$ only eight parameters are
needed for $B_0$. On general inputs the pivots of $\mathcal B$ are
$$
                   20,16,12,10,9,8,6,4,2,1,0 .                      \tag{3}
$$
For example take $V$ together with $S$ times the five nonconstant
basis elements. The new terms with $H,T$ have degrees 16 and 20.
The terms with $X,X^2$ have degrees 9 and 10. Reduce $SX^4$ by
$T$ and lower pivots to get degree at most six with general
nonzero sixth coefficient. Independence follows also from the
[exact check](square_35.py). In particular $Q_{12}$ is
intrinsic in the decomposition modulo $\Pi_2$: the kernel of
$(P,Q)\mapsto SP+Q$ is spanned by $(1,-S)$.

The upper target has 28 free entries, rows 54 down to 27.
Use eight parameters for the [first four spaces](POLAR-LIFT.md),
eight more for the two monic inputs at the fifth gate with
constants dropped, four for $S$ and eight for $B_0\bmod\Pi_2$.
All changes of the representative $A$ by $V$ are absorbed in
(2) by the same upper reduction. This gives only 28 parameters
for a dominant map, by the full rank of history 35 on complete
outputs. Hence on a general upper target this polynomial chart
has finite fibers. One can choose the eight representatives
$T,H,X^4$ and $S$ times the five nonconstant basis elements.
When uniform guards are needed, clear denominators of the
algebraic coordinate relations and remove the vanishing of their
leading coefficients. The normalized candidate data then stay
locally bounded even when the omitted rows vary without bound.
The exceptional chart loci have lower-dimensional upper image
in this parameterization.

For clarity, the same finiteness bound does not depend on an
independent low readout. For any two ordered products with head
$A^2$, the coefficient of $A^2$ after the last gate and readout
is a monic $S\in H+E_0$. The coefficient of $A$ is always in
$SV+V$ and the remaining terms belong to $\mathcal W$.
This proves (2) even when the two final weights are proportional.
One can also retain the actual fourth space throughout: represent
the reduced octic by its three entries at $6,5,3$, then take the
twelve to be a product of this octic plus three free nonconstant
old entries and a monic quartic with two free entries. This
eight-parameter chart covers the four spaces without a residue
guard, since constants in the factors are immaterial modulo
old registers. It has the same upper reduction: the twelve is
centered, and $T^2-A$ still has degree at most 20 with no row 19.
Thus special choices of the low rows cannot restore a continuous
choice of first five spaces over a general upper target.

## 3. A common domain with the six-product C map

The exact degree-32 C outputs at the same $V,A,S$ are
$$
                        Z=AS+B_0,\quad B_0\in\mathcal B .             \tag{4}
$$
This is just $(A+P)S+Q$. Conversely that expression needs
only one further product after $A$.
Now $Z^2/S=SA^2+2A B_0+B_0^2/S$. The last term, through row
27, is the projection of $SP^2$, since $2PQ$ has degree at
most 24 and $Q^2/S$ has order at most sixteen.
Exactly the same two free changes as in §2 give all upper
data in (2), with the same general guard $Q_{12}\ne0$.
In particular the upper degree-56 image is also given by
$$
                         [\sqrt{NS}]_{\ge3}=Z_{\ge3}.               \tag{5}
$$
The projection (5) is equivalent to agreement of $N$ and
$Z^2/S$ through row 27 by the order of the sum of the two
monic square roots. This is the step where keeping the
actual octic in the lower problem matters.

Changing $Z$ by $\Pi_2$ has no effect on the upper image.
Both constructions are continuous in the original monic chart
parameters. Arbitrary ordered programs are obtained in closure
by approaching their parameters through the general sets, first
using the charts for the ordered inputs before imposing any
nonvanishing guards. The reductions in §§1–3 take place on these
general sets. This proves the asserted equality of the projected
closures. It does not commute an infinite limit with restriction
to an arbitrary exceptional high fiber.

There is a useful common coordinate system for the two questions.
Put $p_i(P)=[X^{-i}]\log(P/X^{\deg P})$. After forgetting the free
$\Pi_2$ rows, the C map in logarithmic coordinates and the
history-35 upper map with its log divided by two are the endpoints
of the single polynomial family
$$
        (V,A,S,B_0)\longmapsto
           \big(p_i(AS+B_0)-s\,p_i(S)\big)_{i=2}^{29},
                        \qquad s=0,\ \tfrac12 .                      \tag{6}
$$
The logarithm in these finitely many entries is a triangular
polynomial change of coordinates. The output factor $1/2$ does not
affect density. Equation (6) is a concrete deformation of two
equal-dimensional real problems. Neither unchanged real degree
nor properness as the weight varies is assumed.

## 4. What remains after all upper entries are fixed

A separate linear projection is needed to recover the literal
coefficients of (1). On general data
$$
 \begin{array}{c|l|r}
  \text{space}&\text{decreasing pivots}&\dim\\\hline
  \mathcal W&32,28,24,22,21,\ldots,0&26\\
  \mathcal W+A\mathcal B&44,40,36,34,33,32,30,28,26,25,\ldots,0&35\\
  \mathcal B+\langle A,AS\rangle&32,24,\text{then (3)}&13 .
 \end{array}                                                        \tag{7}
$$
For the first row the only terms beyond $\Pi_{22}$ are
$ST^2,SHT$ and products at degree 24 with zero next entry.
In the second row the common directions $A,AS$ already give the
upper bound $26+11-2=35$. Above 26 the span is precisely that
in §2. All lower bounds are certified at the single rational
example in §5. In particular
$$
              \mathcal W\cap A\mathcal B=\langle A,AS\rangle .
$$

It follows from (2),(7) that $N-SA^2\in\mathcal W+A\mathcal B$.
Find $P,Q\in V$ by the linear equation
$$
                  N-SA^2=2A(SP+Q)\pmod{\mathcal W}.                \tag{8}
$$
The class of $SP+Q$ modulo $\langle 1,S\rangle$ is unique.
Elimination uses the pivots $44,40,36,34,33,30,26,25,23$
of the second row not in the first. In particular the ninth
condition requires reaching row 23. The difference between
$SP+Q$ in (8) and the upper representative of (2) matters
already at its quartic pivot. The corrections have no influence
on the coefficient of $T$ in $Q$, by (3): the two upper errors
are combinations of $S,X^4$ after division by $A$, and the
other freedom is in $\Pi_2$.

Modulo the separate constants of $P,Q$, the only remaining change
is $Q\mapsto Q+\lambda S$. This follows either from the kernel
in §2 or by writing $S\Delta P+\Delta Q\in\langle1,S\rangle$
and subtracting suitable constants first. Set
$$
          R=N-S(A+P)^2-2(A+P)Q\in\mathcal W,\qquad Q'=Q+\lambda S .
$$
Then the remaining condition for this candidate is exactly
$$
 \boxed{\quad R\equiv(cS+e)\big((Q')^2-E^2\big)-SD^2-2DE
                     \quad\text{in }\mathcal D,\qquad e^2+4c>0 .\quad} \tag{9}
$$
Take $D,E$ modulo constants in $V$. Indeed the effects of these
constants lie in $\mathcal B$, and $2(A+P)\lambda S$ belongs to
$\mathcal B+\langle AS\rangle$. Conversely any solution of (9)
leaves a residual in $\mathcal B+\langle A,AS\rangle$. The
constants of $P,Q'$ remove both $A,AS$ coefficients with pivots
two. No other effect of these corrections leaves $\mathcal B$.
Now (1) realizes the **entire** target. Thus the 13 scalar
coordinates of the target in (9) must be met with
$5+5+1+2=13$ variables and the one strict inequality.
The [three-scalar recovery](THREE-35.md) reduces the remaining
13 equations and the [spectral test](SCALAR-35.md) recovers all
real labels using one algebraic branch and its gradient.
For each fixed general $V,A,S,P,Q$ the class on the left
can be prescribed arbitrarily by adding an element of
$\mathcal W$ to the output. This last observation allows upper
entries at 32 and 28 to move. We do not assert that all such
variations preserve a specified upper target.

All rank conditions and open algebraic guards in this argument
can be imposed on a general target. The chart of (2) is dominant
and of the same dimension as the upper space. Its proper closed
subsets have lower-dimensional image. The excluded loci of the
ordered full program can also be discarded on general outputs
by the dimension count of [EIGHT-FLAGS §6](EIGHT-FLAGS.md).
In particular, at any general upper block, all complete programs
with general full targets over it have to use one of the finite
candidates, irrespective of which upper inverse or real signs
are selected. One may take a smaller general open set throughout.
This does not bound raw weights on degenerate targets. The result
by itself gives neither coverage of (9) nor a gap in the joint
image of all 32 histories.

## 5. Exact checks

In [square_35.py](square_35.py) take
$$
 L=X^4+X^2-X,\quad H=X^8+X^6+2X^5-X^3+X^2,\quad
 S=H+2L+3X^2+X+2,\quad A=(T+H+L+X)(T-2H+X^2-X).
$$
Rational row operations give (3) and (7). The script also
interpolates two genuine degree-48 products at $3,-1$, checks
(1) identically and removes the two upper errors in §3.
Run with python-flint and assertions enabled. See the
[exact replay](square-35-replay.txt).
