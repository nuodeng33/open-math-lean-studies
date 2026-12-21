# Two regular inverses of the same higher target with incompatible limits

Let $W_k$ denote the space spanned by $1,X$ and the first $k$
products of a program. All polynomials and all programs are real.
The spaces are compared in the Grassmannian inside a fixed degree
bound. In particular a statement about a limit of spaces does not
require bounded circuit coefficients. Put $P_k=\mathbb R[X]_{\le k}$.

## 1. An adjacent-budget theorem

Take either $(j,d)=(6,32)$ or $(7,44)$ and put
$m=j+1,\ r=d+12$. Fix a general centered monic $Y$ of degree $d$
and **any given** real $j$-product realization of it, with space
$W_j^*$. For every sufficiently large $|\lambda|$ of either sign
there is a nonempty open set of ten coefficients $a_i$ for which
the *same* target
$$
         Z=X^r+\sum_{i=d+1}^{r-2}a_i X^i+\lambda Y               \tag{1}
$$
has two regular real $m$-product inverses with these properties
as $|\lambda|\to\infty$:

* The first has $W_m$ tending to a space **containing** $W_j^*$.
* The second has $W_{m-1}\to P_m$ and
  $W_m\to P_m+\langle Y\rangle$. Even allowing arbitrary varying
  invertible affine input changes, no limit of this second
  space can contain a $j$-product realization space of $Y$.

The ten open sets can shrink with $|\lambda|$. More precisely
one can choose the open neighborhood at each $\lambda$ so that
the limits hold for every selection from those neighborhoods on
each sign tail. Both inverses can be chosen on the **same**
dominant history, the unique history at 44 or row 39 at 56.
At degree 32 the first inverse may start from A, B or C.

A version with **both** upper budgets is available: by
[POLAR-LIFT §5](POLAR-LIFT.md), for a general attainable $Y$
of degree 32 one can first keep the block $\lambda Y$ at 44 and
then keep the resulting degree-44 block multiplied by $\mu$ at
56. One takes $|\lambda|$ large, then $|\mu|$ sufficiently large
depending on the first choice. The second-step regular lift uses
the selected intermediate inverse. For each fixed first choice
in the indicated open sets, the second step also has a collapsed
inverse as above. The iterated construction does not assert
uniformity of the second threshold in the first parameter.

## 2. Proof for the retained spaces

Use the exact upper extensions in [POLAR-LIFT](POLAR-LIFT.md),
including their ten free slots and regularity. Choose one analytic
extension along each sign tail. Each contains the moving old
prefix, which tends to the given prefix. For B, $G$ in (9) there
tends to the given degree-20 fifth product $MD$. For C the fifth
product $P$ in its extension tends to the specified degree-24 one.
For A, $\epsilon P$ in (7) tends to the degree-16 fifth product
$\phi L$. Each of these vectors is in $W_6$ of the upper program.
In all three cases $Z/\lambda\to Y$ in $W_7$. These limiting
vectors span $W_6^*$ together with the old prefix.

For the second step the first seven products in (12) there have
spaces tending to the prescribed seven-product space. The moving
old parameters are regular at zero, and the retained leading
degrees distinguish the basis vectors. In all cases the analytic
families with possible finite-order poles have a space limit:
take their exterior product and divide by the first nonzero
Laurent power. Any independent list of limiting elements is in it.
An inverse neighborhood for fixed $\lambda$ can be made small
enough to keep the space within $1/|\lambda|$ of this chosen
space and the upper coefficients within 1 of the chosen coefficients.
It therefore suffices to prove existence of the second branch on
these neighborhoods. For the two-step statement one uses the
open condition on the intermediate slice established in
POLAR-LIFT §5.

## 3. The second inverse and its two scales

For B, C and the step from 44 to 56 the ten upper entries stay
bounded. The theorem of [COLLAPSED-FLAGS](COLLAPSED-FLAGS.md)
gives the second branch directly, with scale
$L=|\lambda|^{1/12}$. In the iterated case the chosen intermediate
target is on the slice $[X^{31}]Z=0$. For clarity the proof for
this target only needs that the designated lower space has
intersection dimension four with $P_7$, and that the 44 target
avoids the family of dimension at most 21 in COLLAPSED-FLAGS §3.
The first property follows from the pivots. For the second we
can avoid the Zariski closure of that family in the intermediate
slice since the slice has dimension 42, by the same avoidance
argument as POLAR-LIFT §4. If testing other histories on the slice
one need not assume they are all dominant. The iterated assertion
uses the given intermediate space.

For A a different scaling is essential. In (7) of POLAR-LIFT
with parameters converging as there,
$$
    [Z]_{40}=\epsilon^{-1}b+O(1),\quad
    b=1/\delta\longrightarrow b_0\ne0,\qquad
    |\lambda|=\epsilon^{-2}.
$$
In fact the term of order $\epsilon^{-1}$ and degree 40 comes
only from $b(\phi L+V')F_*$. The product of the two large terms
has degree 32. Rows 41 and 42 are bounded and rows 33 to 39 are
$O(\epsilon^{-1})$. Set $L=|[Z]_{40}|^{1/4}$. Then
$$
           L^{-44} Z(LX)\longrightarrow X^{44}\pm X^{40}.
$$
For example the row at 32 has size $O(\epsilon)$ in this
normalization. This is why the degree-32 normalization need not
supply a second inverse for this family.

The two degree-40 centers satisfy **both** rank properties and
all derivative bounds of [COLLAPSED-FLAGS §1](COLLAPSED-FLAGS.md).
[The new verifier](opposite_lifts.py) uses the same forward dyadic
and reverse real-product tests, with the two additional seeds.
[Reproduction log](opposite-lifts-replay.txt). Thus each center
has an actual analytic inverse on the box of radius $2^{-105}$,
with invertible low projection and Taylor rank at least seven at
every real translation. Undo scaling to get a regular real inverse
of the very same $Z$. The proof of COLLAPSED-FLAGS §§2–3 applies:
the first six products collapse to $P_7$, and $Z/\lambda\to Y$
supplies the last line. For bounded changes of input on the
normalized space with nonzero limiting slope, or for translated
monomial limits, there is no degree-32 pivot. In the other cases
the limiting space meets $P_7$ in dimension at least seven.
The degree-32 realization has dimension eight and meets $P_7$ in
dimension four. Neither case can contain it in dimension nine.

The two limiting spaces differ, since the retained one contains
the original octic and the collapsed one contains no octic at
the first step, and the original degree 12 is absent at the second.
Open neighborhoods in (1) can be restricted as in §2. This proves
the theorem.

## 4. Prescribed high rows without using the lower space

[ASCENT-44-A](ASCENT-44-A.md) gives another family independent
of the ten-slot choice. For **each** A inverse over a general
$Y$ there are centered real $Z\to Y$ with the six highest rows
prescribed exactly as
$$
       (\epsilon t^{121},0,0,0,t^{60},\epsilon t^{118}),
         \qquad\epsilon=\pm1,\quad t\downarrow0 .
$$
These six rows do not require any of the coefficients of $Y$.
Both regular branches exist for the same target. The first
limit is $W_6^*+\langle X^3\rangle$. For the second use
$L=t^{-61/4}$ and scale by $Z_{44}^{-1}L^{-44}$ to obtain
exactly the two limiting centers of §3. Thus its space tends
to $P_7+\langle Y\rangle$, with the same exclusion after affine
changes. The versions in ASCENT-44-A §§5 and 7 also admit the
second branch. In the former, centering and then undoing a
vanishing translation preserves the argument. These latter
versions do not need regularity of the first branch.

## 5. What the theorem excludes

In these families the full coefficient vector of an upper target
admits both a regular realization retaining the specified lower
space in the limit and another regular realization losing it. In particular
one cannot prove the real contact implications merely by producing
a regular upper inverse to (1) and taking its space limit.
The positive statement assumes a real lower inverse to start with.
It cannot be used to prove one exists. No equality of algebraic
and real boundaries or real convexity is assumed here.
