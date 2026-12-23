# A sharp one-point exponent on the six-product power neighborhood

Use real weights on the two input rows of each of six gates and the
final row, including constants. All norms in this note are maximum
norms. Work on the centered monic slice at degree 32. Write
$$
 E=\langle 1,X,X^2,X^4\rangle,\quad
 Y_*=X^{32}+e_*,\quad e_*\in E,\qquad
 T_sP=s^{32}P(X/s),\quad s>0 .
$$
Let $\mathcal C$ be the [explicit region](PURE-RADIUS-32.md)
over all centered monic quartics $Q\ne X^4$, along with
$X^{32}+E$. Put
$$
 M(Y)=\max_{i=2,3,4}|Y_{32-i}|^{1/i},\qquad
 \delta(Y)=\|Y-Y_*\|.
$$
The weights $\theta_*$ form the B monomial chain
$2,4,8,12,20,32$ with final readout adding $e_*$ directly.

**Theorem.** On $\mathcal C$ there is one choice of exact programs with
$$
        \|\theta(Y)-\theta_*\|\le C\,\delta(Y)^{1/2}
                  \qquad (0\le \delta(Y)\le1).                     \tag{1}
$$
No choice of an anchor at $Y_*$ and exact programs on $\mathcal C$
can replace this by $o(\delta^{1/2})$. Even taking the distance to
any fixed nonempty finite set of anchors over $Y_*$ cannot give this
improvement. The estimates refer to the distance from a fixed point.
[The two-point exponent on open sectors](SIX-HOLDER.md) concerns a
different modulus.

Here is a more precise statement. Intersect $\mathcal C$ with
$$
                  M(Y)^q/2<\delta(Y)<2M(Y)^q,\quad q=2,3,4.       \tag{2}
$$
At each sufficiently small **prescribed** distance $\delta$ the
worst required displacement from $\theta_*$ in this region is
of order $\delta^{2/q}$. More precisely, take the infimum of
displacements among all exact real programs at each $Y$, then the
supremum over the indicated targets of distance $\delta$. This
quantity is bounded above and below by positive constants times
$\delta^{2/q}$. The lower bound survives a finite set of anchors,
even allowing all histories and arbitrary target-dependent choices.

## 1. Upper bounds

[The construction of the section](PURE-SECTION-32.md) uses a finite
cover by bounded normalized B sections and triangular rescaling
of the actual registers. It gives
$$
        \|\theta(Y)-\theta_*\|\lesssim M(Y)^2+\delta(Y).
$$
Here $M\le\delta^{1/4}$ for $\delta\le1$. This proves (1), and on
(2) gives the stated upper bounds.

## 2. A fixed direction with independent lower coefficients

Fix $q\in\{2,3,4\}$. Take a centered monic $P$ whose coefficients
at drops $2,\ldots,q-1$ are zero. Choose it close enough to
$(X^4+X^{4-q})^8$ to lie in the interior of the corresponding
box of $\mathcal C$ relative to the entire centered monic space,
and with the remaining $33-q$ coefficients algebraically
independent over $\mathbb Q$. This is possible since a countable
union of proper polynomial zero sets in that affine slice has
measure zero. On the slice we can arrange
$$
                       M(P)^q=|P_{32-q}|\ne0.
$$
Indeed at the model point the coefficient has magnitude eight,
and for $q=2$ the entry at drop four is $28<8^2$.

For every sufficiently small $s>0$ put $Y_s=T_sP+e_*$. These
targets lie in the relative interior of $\mathcal C$ by weighted
dilation and the four free entries. For small $s$,
$$
              \delta(Y_s)=|P_{32-q}|s^q=M(Y_s)^q .                 \tag{3}
$$
The preceding coefficients vanish, so this is an equality in
maximum norm. These distances cover an interval starting at zero.

## 3. Limits of general programs at a fixed scale

By [the classification and normalization](SIX-HOLDER.md), on a
dense set of monic centered outputs every real six-product program
has history A, B or C, with ordered versions allowing factor exchanges.
In fact this holds first off an algebraic exception among all monic
outputs. Centering by translation preserves the property since
translation is invertible on programs and preserves all input
degrees. Dilation preserves it too.

For fixed $s$ choose such general targets converging to $Y_s$.
For small $s$ the distance at $Y_s$ is achieved strictly at index
$32-q$ by (3). Apply the ordinary dilation $Y\mapsto T_uY$
with $u=(\delta(Y_s)/|Y_{32-q}|)^{1/q}\to1$. For sufficiently
close approximants the same index still gives the strict maximum,
so the new targets have exactly the prescribed distance to $Y_*$
and are general. They remain in (2) and $\mathcal C$.

If a cap on the displacement from a fixed finite set holds at
these general targets, take a convergent subsequence of the raw
weights. The limit at $Y_s$ has the same cap and one of the same
ordered histories by relative closedness in SIX-HOLDER §1.
The limit need not agree with an initially specified selection
at $Y_s$. This step avoids a genericity assumption on the slice
of §2.

## 4. The octic coefficient cannot shrink faster

Use the square maps in SIX-HOLDER §2. Their first coordinates
are $t,a,b,c$ for the reduced quartic and octic
$$
       Q_0=X^4+tX^3,\qquad
       R=X^8+2tX^7+aX^6+bX^5+cX^3.
$$
In a program for $Y_s$, $t=Y_{31}/8=0$. Thus $e_*$ can be
subtracted directly from the first four basis elements of the
normalized final row, without changing the octic. Undoing the
dilation gives a point of the same square chart with output $P$.
The octic coordinate of the original program equals $s^2$ times
the one in this chart for $P$.

At $t=0$ write the smaller fourth factor as $X^4+hX^2+h'X$,
and in A write the smaller fifth factor as $X^4+kX^2+k'X$.
Directly from the input degrees,
$$
  (Y_{30},Y_{29})=
   \begin{cases}
      (2(a+h+k),2(b+h'+k')) & \text{in A},\\
      (3a+2h,3b+2h')        & \text{in B and C}.
   \end{cases}
$$
Indeed, above the first three registers all other lower choices
in factors of degree at least eight drop four degrees or more.
There is no one-degree drop to combine with a two-degree drop.

The monic chart has 32 variables. Eliminate $t$ and as many of
$h,h'$ as the $q-2$ zero conditions require. The $33-q$ remaining
coefficients are polynomial outputs of exactly $33-q$ variables
over $\mathbb Q$, including $a$. For each history the possible
values of $a$ above $P$ form a finite set avoiding zero.
To see this, take a nonzero polynomial relation among these
$33-q$ outputs and $a$. Divide out every common factor $a$,
which is legal as the relation is an identity in the polynomial
ring and $a$ is a free variable. The resulting constant coefficient
as a polynomial in $a$ is nonzero at the independent coefficients
of $P$. This gives the claim, also allowing the history to have
no such points. The finite union over ordered histories still
has this property.

Suppose the lower bound in (2) fails. Along a sequence $s\downarrow0$
corresponding to the distances in question, the preceding approximation
argument gives programs for $Y_s$ at distance $o(s^2)$ from a single
fixed anchor, after passing to a subsequence. We may fix the same
ordered history. The anchor has that history by closedness.
The reduced octic coordinate at these programs is $s^2 a$ with
$a$ in the fixed finite set. Hence the coordinate at the anchor
is zero. The normalization is locally Lipschitz in the raw weights,
forcing $s^2 a=o(s^2)$. This contradicts separation from zero.
The proof gives all three lower bounds. Using $q=4$ proves the
asserted sharpness in (1).
