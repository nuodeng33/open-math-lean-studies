# Fixed coefficient maps cannot carry a nonempty gap around a cycle

Use the three full errors and the full real same-degree closures
in [WORST-ERROR](WORST-ERROR.md). At $n\in\{32,44,56\}$ write $H_n$
for the monic open gap and $B_n=\overline{H_n}$ in the monic chart.
Thus $H_n\ne\varnothing$ if and only if the corresponding full error
is positive. Closure of the gap and closure of the attainable set
are different operations.

**Theorem.** Consider a finite cycle of fixed affine maps on monic
coefficient vectors, from degree 32 back to 32, passing through 44
or 56. Include the two-map cycle $32\to44\to32$ as a special case.
At each step suppose the first three descending coefficients below
the leading one depend in triangular order on their counterparts
with nonzero diagonal. All remaining rows of the affine map are
completely unrestricted. If every step maps the entire open gap
into the next open gap, then **all budgets on the cycle are full**.

Two extensions will be useful.

1. One may require membership only in the closure of the next gap
   if the first five descending rows have Jacobian rank five in monic coordinates and
   the first three still satisfy the stated hypothesis.
2. It suffices that each map transport a dense subset of the gap
   in this latter version. More generally it suffices that it
   transport the closure of the gap with the normalized first three
   rows in (1) below. The remaining rows can mix any low and high
   data, including the constant term.

There is no requirement of program containment, dominant history,
selection of inverse sheets, or comparison of their derivatives.
In particular, the theorem is about the obstacles to a **proof
method** for [the two local convexity inequalities](TYPICAL-COST.md).
It cannot rule out an implication proved by choosing different
targets depending on each missing component or by using nonlinear
maps. It also cannot decide any of the three values in isolation.

## 1. Normalize the first three entries

At each degree $a$ use $x_j=[X^{a-j}]\,P/\binom aj$ on monic inputs.
Thus the first entry is $x_0=1$. The free changes are
$P\mapsto P(X+t)$ and $P\mapsto s^aP(X/s)$, denoted $T_t$ and
$\delta_s$, with the relevant degree understood. A monic affine
map is identified with its homogeneous matrix by including $x_0$.

If any gap on the cycle is nonempty then so are the others. This
also holds for the extensions of the statement. Under this
assumption, postcompose each map by a fixed free input change in
the output to obtain
$$
       y_1=x_1,\qquad y_2=x_2+h,\qquad y_3=x_3+3h x_1               \tag{1}
$$
for some constant $h$ depending on the map. Indeed, after normalizing
the nonconstant first row, put
$$
 y_2=d x_2+b x_1+h,\qquad y_3=f x_3+e x_2+c x_1+g .
$$
Take a centered gap point with $x_2=\alpha,\ x_3=\beta$ both nonzero.
Apply $T_u\delta_s$ at the source. The third centered entry at
the destination is
$$
 (f-3d+2)u^3+(e-3b)u^2+(c-3h)u+g+
          (3(f-d)u+e)\alpha s^2+f\beta s^3 .                       \tag{2}
$$
Whenever the first polynomial in $u$ is nonzero somewhere, fix such
a value. The cubic in $s$ has a nonzero real root. Otherwise the same
conclusion holds if the coefficient of $\alpha s^2$ is nonzero
somewhere. But [THIRD-DROP](THIRD-DROP.md) places every such output
in the actual closed attainable set, contradicting open gap transport.
This is the argument of [TRIANGULAR-HEAD](TRIANGULAR-HEAD.md) in
binomial units, applicable in either direction. Vanishing of both
polynomials gives (1).

For transport into $B$ in the rank-five case, perturb the transformed
input arbitrarily little within the open gap while keeping the top
three rows fixed. Full rank lets the centered fifth entry be nonzero.
Then the receiving target is interior to the closed attainable set
by the same theorem, impossible in $B$. Here one first extends any
dense-subset assertion by continuity. This proves the extensions
claimed in the statement.

## 2. A degree mismatch on the cubic

Start at 32 and stop at any different degree $n$ on the cycle.
Call the composition up to this stop $A$, and the return map $D$.
All maps have been normalized as in (1). They map closed gaps into
closed gaps by continuity. In particular for every $s>0$ the
endomorphism
$$
        C_s=\delta_{1/s}^{32}\,D\,\delta_s^n A
$$
preserves $B_{32}$ by inclusion. It has the form (1) on its top
block. [GAP-RIGIDITY](GAP-RIGIDITY.md) therefore implies, in
ordinary polynomial coordinates,
$$
                 C_s X^3=X^3\pmod{\Pi_2}.                          \tag{3}
$$
We evaluate on increments using the linear extension. In particular
the free centered quartic term of that theorem vanishes on $X^3$.

On the other hand
$$
                              A(\Pi_4)\subset\Pi_4 .               \tag{4}
$$
To prove this choose a centered monic $P\in B_{32}$. For every $u$,
the whole line
$$
                      P(X+u)+t(X+u)^4,\qquad t\in\mathbb R ,
$$
belongs to $B_{32}$ by the free quartic of all three dominant
histories, as justified in GAP-RIGIDITY. Its image in $B_n$ has
fixed leading row and center $u$ by (1). After centering, any
nonzero variation in the active rows $3,5,\ldots,n-2$ would put
both tails into a regular open image by [ALL-LINES](ALL-LINES.md).
Hence $A((X+u)^4)\in\Pi_2+\mathbb R(X+u)^4$. The translated quartics
span $\Pi_4$, proving (4). For $n=56$ only the regular tails of
one dominant history are needed.

By (4) the coefficient of $X^3$ in $D\delta_s^n A X^3$
is a linear combination of powers $s^{n-4},\ldots,s^n$.
By (3) it must be $s^{29}$. This is impossible since $n-4>29$.
It finishes the proof. In particular the contradiction needs only the unit diagonal
at the cubic from GAP-RIGIDITY. Its even-flow classification is
an additional conclusion.

## 3. Scope for error comparisons

For example suppose one tries to prove both implications by
assigning affine maps $A,D$ as above and establishing pointwise
estimates with positive exponents
$$
 \operatorname{dist}(p,K_{32})\le c(p)
              \operatorname{dist}(Ap,K_{44})^\alpha,\qquad
 \operatorname{dist}(q,K_{44})\le c'(q)
              \operatorname{dist}(Dq,K_{32})^\beta .
$$
Even allowing arbitrarily large finite factors separately for every
input, this scheme already forces $d(6)=32$ and $d(7)=44$.
The proof does not use the values of the exponents. Conversely
if both cones are full the estimates are trivial. This separates
such pointwise comparisons from the desired inequalities of
**maximal** errors. In particular this result does not exclude
a proof using [joint moment comparison](../../StructureCompetition/MOMENT-COMPARISON.md)
or a choice of a correspondence rather than two fixed affine maps.

For fixed maps satisfying the rank-five version, if a gap is present
somewhere then some step takes a nonempty **open** piece of a gap
into the interior of the next closed attainable set. Otherwise
each open gap maps into the complement of that interior, which
is exactly $B$ on the monic chart. This statement concerns a
whole union. It does not say every point of the open piece has
a regular inverse in some one specified history.

## 4. Removing the triangular hypothesis

For transport of the actual open gaps it suffices throughout the
cycle to assume only that the monic coefficient maps carry the
first entry $x_1$ to a fixed nonconstant affine function of $x_1$.
All other entries, **including the second and third**, are free.
Normalize each first row to $y_1=x_1$. If there is a nonempty
gap, the entire maps $C_s$ in §2 preserve the open gap. The
[compression theorem](ASCENDING-COMPRESSION.md) at 32 now gives
(3) without imposing (1) on the individual arrows. The proof of
(4) needed only the first entry. The same contradiction follows.

For a two-map cycle at 32 and 44 there is a version with **no**
leading-block or triangular restriction. Use full linear maps
on coefficient vectors taking each nonempty exact-degree gap into
the next one, allowing any nonzero leading coefficients. It
suffices that the rank of the composition on $\Pi_{32}$ be 33.
Indeed each map takes $\Pi_4$ into $\Pi_4$ by exactly the argument
of §1 of the compression theorem using the open quartic tails
at these two degrees. That argument works between either pair
of degrees. The exponent of the ratio excluding a nonzero leading
functional on $\Pi_4$ is now the input degree minus four.
The restriction of each map to $\Pi_4$ is consequently invertible.
Thus the resulting quartic slope cannot be constant under
translations, since a fixed centered quartic and $\Pi_2$ would
give only four dimensions. Formula (2) there forces the leading
functional to be a multiple of the input leading functional and
the center to be a nonconstant affine function of the input center.
Normalize them and apply the preceding paragraph.

Hence if both gaps exist, any full linear pair sending the open
gaps into one another must lose rank on the round trip. This
does not apply to arbitrary correspondences or to a bare comparison
of the two global maxima. The rank assertion has only been used
at full rank. When transporting a gap out of 56, the quartic-tail
step cannot be assumed since those low gaps are bounded.
