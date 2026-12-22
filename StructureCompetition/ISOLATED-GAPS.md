# An isolated miss with actual prefixes, real multiplication and joint coverage

**This is a comparison model, not a counterexample for MF-25.**
It has three levels with the same ambient polynomial spaces as
the open comparison. Its original output operator at each level
is a quadratic fold in one coordinate with free old readouts.
A specified prefix uses genuine polynomial products. Every
adjoining multiplication from an available lower state to the
next level is admitted, including a second such step. Even arbitrary two-product continuations
from the first level are allowed in §4. The fold
operator is not required to equal the last product of an MF-25
program. This is the relaxation.

**Theorem.** Any one of the three levels can have positive
joint worst error with zero error on both others. The rule
is the same at all levels, with a center moving affinely
in the budget. It has all the following properties.

* The output cones are real semialgebraic, invariant under
  invertible affine input changes, arbitrary nonzero scaling
  of outputs, and free addition of polynomials through degree
  two. Closures contain the full degree-drop hyperplanes.
* Each level has two competing full-dimensional families of
  final linear spaces, with finite generic choices and dimension
  at most $m+2$ for each space. Neither of the two basic
  families alone is dense. At a zero-error level the union
  covers all targets, even before closure.
* All active axes, both ends of every active line, the centered
  third-drop hyperplane and a neighborhood of every exact
  degree drop by one are covered. The open gap in normalized
  active coordinates, when present, is bounded.
* The actual first four spaces and their head equations are
  shared with the polynomial evaluation problem. Promotion
  by one genuine multiplication has full-dimensional image on
  the second step, even when the destination has a gap.
* Every moment identity that requires only these symmetries,
  free readouts, a closed union of spaces and the usual contact
  balance still applies. Any one of the three proposed
  zero-transmission inequalities nevertheless fails in a
  model of this family.

## 1. The fixed rule

Let $k=3,4,5$, $m=k+3$, $n=12k-4$. Choose a single real
number $m_*$, the location parameter. Work first in centered
monic coordinates of exact degree $n$. If the third descending
coefficient $\beta$ is nonzero, normalize it to one by
$Y(X)\mapsto s^{-n}Y(sX)$ with $s^3=\beta$.
Write $z=Y_{n-2},\ g=Y_{n-5}$ in these coordinates.
There are two signs $\sigma=\pm1$, with $a=1,2$ respectively.
At a given $z,g$ use
$$
\begin{aligned}
 u&=kz+(k-1)(z^2+a),& d&=-(k+1)z-k(z^2+a),\\
 w&=u+(g-z-(k-1)d)/k,\\
 H&=X^8+uX^6+X^5+wX^3,& L&=X^4+dX^2-X,\qquad T=HL,\\
 E&=\langle1,X,X^2,X^4\rangle,& V&=E+\langle H,T\rangle .
\end{aligned}                                                       \tag{1}
$$
The available old spaces $B$ for $k=3,4,5$ respectively are
$$
    V+\langle TH\rangle,\qquad
    V+\langle TH,T^2\rangle,\qquad
    V+\langle TH,T^2,T^3H\rangle .                                  \tag{2}
$$
They require $m-1$ actual multiplications. The first two form
$X^2,X^4$. The third forms $X^4(X^4+uX^2+X)$ only if $w=0$.
In general take
$(X^4+pX^2+qX)(X^4+(u-p)X^2+(1-q)X)$
and choose $p\ne u/2$, solving $p+(u-2p)q=w$.
Subtract the available low terms. Next form $T$. The two
pivots $24,20$ in (2) can also be realized by parallel
products $T^2,T(T+H)$ followed by subtraction. The last
old vector at $k=5$ is their indicated product $T^2\cdot TH$.

The three leading relations are exact:
$$
        [X^{n-2},X^{n-3},X^{n-5}]\,H^k L^{k-1}=(z,1,g).            \tag{3}
$$
Indeed the first two are $ku+(k-1)d=z$ and $k-(k-1)=1$.
The fifth logarithmic drop is
$k(w-u)+(k-1)d=g-z$. These are the same identities that
produce the split quadratic of
[the joint readout directions](../MultiplicationBudget/general-degree/READOUT-RIGIDITY.md#2-the-only-common-quadratic-of-the-directions).

Use the coordinate complement of the pivot rows of $B$.
Let $b$ consist of its coefficients below $n-3$.
In particular $g$ is one of its coordinates, indexed by $n-5$.
Use **all** these real parameters and one further scalar $s_0$.
Choose $z$ by the same rule at every level:
$$
 z=3+\sigma\left(1-
       \|b-2\sigma(m-m_*) e_{n-5}\|^2+s_0^2\right).                \tag{4}
$$
Set $g=b_{n-5}$ and compute (1)–(2). The new vector is
$$
            Y_0=X^n+zX^{n-2}+X^{n-3}
                         +\sum_j b_jX^j .
$$
Read out the **whole space** $W=B+\langle Y_0\rangle$. Any
exact-degree monic readout has the same $z,g$ as $Y_0$, so
membership is tested by removing the pivots of $B$ in descending
order and checking the one square in (4).

When $\beta=0$ allow all centered monic targets at this level
with the same readout convention. Use (2) with
$H=X^8+(g/k)X^3,\ L=X^4+zX^2/(k-1)$. This is again a true
prefix. Include all invertible affine input changes and all
scalings, undoing the normalization. A sign-changing input
dilation merely changes the sign of the real cube root used
to normalize $\beta$. On the zero slice the stated choices
transform by their weights. These rules define semialgebraic
sets by polynomial operations and projection. Finally allow
every extension in §§3–4. Form the extensions of actual states
before closing the output sets. A drop in a Grassmann limit
is not a new free multiplication operand.

## 2. The open miss and compensation

For the two basic families, at fixed normalized data compute
$b_\sigma$ by reduction using the corresponding $B$. A point is
missed by both exactly when
$$
 \|b_+-2(m-m_*)e_{n-5}\|^2<4-z,\qquad
 \|b_-+2(m-m_*)e_{n-5}\|^2<z-2.                                    \tag{5}
$$
Both conditions are strict and continuous. Equality in either one
puts the point in a genuine image of the model. Projecting to the $g$ coordinate and
adding gives $g^2+4(m-m_*)^2<1$. Conversely for
$|m-m_*|<1/2$ take $z=3$ with all lower coefficients zero.
The reductions are both zero, so (5) holds on an open set.
Thus the gap is present precisely for $|m-m_*|<1/2$.
No assumption about convexity enters this construction.

For a fixed normalized target there are at most two values
of $s_0$ per sign and unique readouts in the given bases.
The map in normalized coordinates is a submersion wherever
$s_0\ne0$: take $(z,b)$ first and then add the old readouts.
The pivot elimination is triangular and (4) has nonzero
derivative in $s_0$ there. Restoring the leading coefficient,
translation and nonzero scale adds independent coordinates.
Each basic family misses an open set even with closure. In its
own coordinates take $b=2\sigma(m-m_*)e_{n-5}$ and
$\sigma(z-3)<1$. At $|m-m_*|\ge1/2$ the two families together
give full coverage. This is a strict advantage over a fixed
sign. We do not assign sign labels to other systems without
the two specified fold operators.

In (5) both $z$ and $g$ range in compact intervals after closure.
The two old spaces intersect precisely in $E$. To see this remove
common leading pivots from top to bottom. The drop-two coefficient
of $T^3H$ at $k=5$ is $4u+3d$ and changes with the choice
of $a$ since its slope in $a$ is $4(k-1)-3k=1$ there.
The corresponding coefficients of $T^2, TH,T,H$ have respective
slopes $-2,k-2,-1,k-1$. None is zero. Each drop-two row lies
strictly above the next lower pivot, so equal vectors must have
zero coefficients at every pivot above $E$. Hence the combined
projections to the two complements are injective modulo $E$.
Their least singular value on that quotient is uniformly
positive over the compact range of $z,g$. Both reduced vectors
are bounded in (5), giving the claimed boundedness in normalized
active coordinates.

In particular one active coefficient at a time cannot give a
gap: (5) requires nonzero $\beta$ and positive $z$.
For any centered monic line with active variation, either the
third drop varies, in which case the normalized second drop
tends to zero or is unbounded on both tails, or the third drop
is fixed. In the latter case the zero slice is covered, and
at a nonzero fixed drop the active norm tends to infinity.
This proves the tail claim. At every exact degree drop by one,
the centered second drop of nearby monic targets tends to
negative infinity. Indeed before monic normalization the
negative term proportional to $(Y_{n-1}/Y_n)^2$ dominates
$Y_{n-2}/Y_n$. All these nearby exact-degree targets are covered.
Taking closures supplies the entire lower hyperplane.
The closures are unions of linear spaces by taking limits in
Grassmannians, since every available final space has a monic
representative.

## 3. Every actual adjoining multiplication

From any of the states $W$ at degree $n$ allow arbitrary
multiplication of two elements of $W$, followed by free readout
at exact degree $n+12$. Keep the new state as well. From level
six to level eight allow this twice in succession, first to 44
and then to 56. This describes *all* one-step realizations
between the prescribed degrees, regardless of operand order
or cancellation. The old degree bound is strictly below the
new one, so the new product must have exactly the requested
degree. In each of (2) the only possible pair is $n$ and 12.
The same holds when the old 44 arose by extending the stated
32 state, whose earlier maximum below 32 is 20.

At nonzero normalized third drop one can therefore write the
new centered monic target as
$$
                   N=QD+w',\qquad Q\in Y_0+B,\quad
                     D\in T+\langle H,E\rangle,\quad w'\in B.      \tag{6}
$$
The readout along $Q$ is absorbed in the constant of $D$.
Its third drop is one, since $T_9=0$. Its second drop is
$$
                         z'=z+u+d=-z^2-a<0 .                       \tag{7}
$$
Consequently all these outputs already belong to the next
joint image. For extension twice, the original twelve is still
the available pivot and the second drop at 56 is
$2z'-z=-2z^2-z-2a<0$. At $\beta=0$ each extension preserves
the zero third drop. The gap in (5) is therefore unchanged
by **all** these extensions or their limits. This is where the
choice of a high-coefficient rule in (1) is used.

The dimension of an extension from a basic state with $\beta\ne0$
can be checked in the normalized space.
Here $Q$ has $n-2$ parameters after fixing its
leading, next and third-drop coefficients. The five lower
parameters of $D$ and the $\dim B$ coefficients of $w'$ add
$5+\dim B-1$ parameters after using $Q\mapsto Q+c$ and
$w'\mapsto w'-cD$ to remove the constant of $Q$. Here $B$
depends only on the head. Thus for $n=32$ the count is 41
versus 42 in the destination, and at $n=44$ the count is
54 versus 54. In the latter case all generic choices are finite.
For the twice-extended family the intermediate state carries
the old 32 vector. A count before imposing any equations gives
at most 41 at the intermediate stage after accounting for the
constant, and then at most $41+5+8-1=53$ at the final stage.
The same constant adjustment is available at both stages
because only the intermediate vector modulo the older space is
retained in a state. This count concerns the spaces and
normalized choices, with the indicated redundancy removed.

Here is a verification that the image dimension at $44\to56$
really is full. The two head rows $z',g'$ have derivative
determinant $-2z(1+1/k)$ in $z,g$, since the fifth logarithmic
drop increases by $w-u+d$. At fixed $z,g$, let
$S\subset\Pi_n$ be the space of variations of $Q$ in all
remaining rows. Then $D S$ gives exactly the variations with
these quotient coordinates; it has dimension $n-4$ if the
constant is retained. The missing high rows in the product are
precisely the fixed ones, and the remaining twelve low directions
are measured by the remainders
$$
               \rho_D(B)+\rho_D\big(Q\langle E,H\rangle\big)
                          \ \subset\ \Pi_{11}.                    \tag{8}
$$
Indeed variations of $D,w'$ have degree at most $n+8$ in
the output and so their quotients have degree at most $n-4$.
The fixed fifth-drop row in $Q$ is $n-5$, so one must check
that row too. A lower variation of $D$ has zero coefficient at
seven, and $Q$ and $D$ are centered. Thus the product variation
has zero row $n+7$ and so its quotient has zero row $n-5$.
The readout terms are lower still. This justifies taking (8).

For both values of $a$ take $z=1$, $g=z+(k-1)d+k$, and
$$
 \begin{aligned}
 D&=T+1+X+2X^2+X^4+H,\\
 Q&=X^n+zX^{n-2}+X^{n-3}+gX^{n-5}+X^{11}+X^8+X^2+X .
 \end{aligned}
$$
In (8) use the columns of (2) without $T$, then the columns
$Q,QX,QX^2,QX^4,QH$. For $k=4$ the determinant in increasing
degree order is 267 or 654 modulo 1009. For $k=3$ the analogous
first eleven rows give 532 or 20. See
[the exact script](check_joint_model.py) and [its replay](check-joint-model.txt).
These nonzero polynomials guarantee the same generic ranks in
the open range of each fold even if the particular witness
does not satisfy that fold. Thus the one-step extension at 44
has the full parameter dimension and an actual open image.
It is the requirement (7), not a general loss of dimension in that
extension, that prevents it from entering the possible miss.

## 4. Allowing arbitrary two-step continuations from 32

We can even insert any two actual multiplication gates after
a basic 32 state when the output is required to have degree 56.
There is no need to force the intermediate degree to be 44.
The additional choices can enter (5) but cannot fill any
nonempty open subset of it. Here is the count, including
overshoots and changes of center.

The first state has pivots $0,1,2,4,8,12,20,32$.
It has dimension at most 25 as a family of spaces. Indeed
the 32 coefficients below a monic leading term determine
the state up to the two choices, and seven parameters in the
old readout do not change the space. This bound also covers
the zero third-drop family. For a new product only the
monic operand coefficients below the head and above the
constant are charged, since changing either constant changes
the product by an old vector. The last readout after both
products costs at most nine additional coordinates when
the leading term is fixed.

The new pivot $a$ and the two prices can only occur as follows.

| $a$ | First operands | First price at most | Last operands | Last price at most |
|---:|---|---:|---|---:|
| 52 | $32,20$ | 11 | $52,4$ | 9 |
| 44 | $32,12$ | 10 | $44,12$ | 11 |
| 36 | $32,4$ | 8 | $36,20$ | 12 |
| 28 | $20,8$ or cancellation at 32 | 9 | $28,28$ | 12 |
| 24 | $12,12$ or $20,4$ or cancellation at 32 | 8 | $32,24$ | 13 |

Indeed a new pivot no larger than 20 is insufficient. Between
20 and 32 only 24 and 28 can work, and only an ordinary 32
from $20,12$ can cancel to these. That product costs nine
before cancellation. To descend to 24 the row at 28 must
vanish after subtracting the old monic 32, which fixes the
octic coefficient of the twelve with pivot one. For a new
pivot above 32 the only overshoot is 64. Another $32,32$
then cancels to degree at most 52, and a product using the
64 has degree above 64. The ordinary sums above 32 that
can give 56 are just those in the table.

In every row the two prices plus $25+9$ total at most 55,
strictly below the full monic dimension 56. A semialgebraic
union of these new choices and its closure therefore have
empty interior. Even when the open gap is present, points
of it can be chosen off all these closures. This argument
does not assign (7) to histories moving through a different
intermediate degree.

## 5. Two strengthenings

The conclusions on joint worst errors survive the following
additional requirements, imposed at the same time.

**Arbitrary logarithmic heads.** At all three levels add the
genuine program spaces obtained from
$$
 H=X^8+uX^6+vX^5+wX^3+b_4 X^4+b_2 X^2+b_1X,\qquad
 L=X^4+dX^2+eX,\quad T=HL
$$
with all eight parameters free, using (2) and the actual last
product $H^k L^{k-1}$. At six products this is $(TH)T$,
then $(T^2)(TH)$ at seven and $(T^3H)T$ at eight. The third
product is valid by replacing the coefficient one at $X$ of
the sum of the two quartic corrections by $v$ in §1.
For any specified three drops $z,\beta,g$, there are arbitrary
$u,v$ since we can solve
$$
 z=ku+(k-1)d,\qquad\beta=kv+(k-1)e,\qquad
 g-z\beta=k(w-uv)-(k-1)de
$$
for $d,e,w$. The second and third drops after promotion can
now be arbitrary as well. The new states have dimension at
most nine including translation. Their outputs and all their
permitted promotions have empty interior: the first promotion
needs at most 12 additional operand parameters and ten
readout parameters, and the two-step count in §4 applies
with nine replacing 25. Here a direct one-step promotion
at 44 has ambient monic dimension 44 and at 56 dimension 56.
Thus allowing all these heads on genuine programs and closing
the union still preserves an open subset of any gap. This
addition does not assert that the normalized relation (7)
holds on the other states.

**Moving quartic slopes at 56.** Add four further folds in
the normalized slice at level eight with old spaces
$$
 B_t=\langle1,X,X^2,X^4+tX^3,X^6,X^7,X^{14},X^{21},X^{28}\rangle,
                  \qquad t\in\{-2,-1,1,2\}.
$$
These are true old spaces in seven products. With
$Q=X^4+tX^3$ use
$$
         X^6=(Q+(t^2/2)X^2)(X^2-tX)+(t^2/2)Q
$$
and then the displayed powers, forming $X^{28}$ by squaring
$X^{14}$. In the chart for $t$ use $b$ from the complement
of the new pivots and set $z=4-\|b\|^2+s_0^2$. In particular
$b$ includes $Y_5$ and $Y_3-tY_4$. At the candidate miss
$z=3$ and all lower coefficients zero, each of these four
inequalities still fails strictly. They preserve an open
neighborhood of this miss before removing any thin actual
families. But now even $Y_4$ is bounded on a normalized gap
with the entries through degree two removed. This follows
by testing any two distinct slopes.

For fixed higher rows with nonzero third drop, sufficiently distant triples
$(Y_5,Y_4,Y_3)$ have regular inverses of at least two different
slopes. In fact the two tests from any pair of distinct slopes
can fail together only on a bounded set of triples. At a fixed
quartic and cubic plane, the full closed model consists of
unions of entire lines, including real limits of the other
families. Every component of the complement of such a union
is convex by taking the side of every line. Thus bounded
convex gaps on low planes and multiple competing directions
on their exteriors also do not suffice. This is a comparison
with the geometric properties of
[PLANE-GAPS](../MultiplicationBudget/general-degree/PLANE-GAPS.md),
not an identification of the families.

The slope conclusion can include **every** fixed high block.
For this stronger version also allow $B_t$ with $t=\alpha s$,
$s>|\beta|^{1/3}$, in centered monic coordinates before the
third-drop normalization. Use the new output relation
$$
              Y_3-\alpha s Y_4=\mu s^2 Y_5+\lambda s^{53}
$$
with $\alpha,\mu\in\{-1,1\}$ and
$\lambda\in\{-3,-2,-1,1,2,3\}$. All other coordinates are free.
This is again a family with the full old readouts and finitely
many choices at a generic target. More explicitly, choose the
representative with old pivot coefficients zero and prescribe
the cubic by this formula. The full old readout preserves it.
The weights give signed dilation invariance, with the sign of
$\alpha$ and $\lambda$ reversed under input reflection. It
misses an entire neighborhood of the previous candidate miss:
there $\beta$ is near one and the last term dominates the
other three uniformly for all admissible $s$.

Fix all higher coordinates and put
$R=\max(|Y_3|^{1/53},|Y_4|^{1/52},|Y_5|^{1/51})$.
For $R>0$ and each $\alpha$ at least one of $s=R/4,R/2$ satisfies
$$
                |Y_3-\alpha sY_4|+s^2|Y_5|>3s^{53}.
$$
Indeed division by $R^{53}$ and failure at both points would
bound $|Y_4|/R^{52}$ by $24/2^{53}$, and then both other
normalized entries strictly below one. For large $R$ the two
test scales are admissible. Choose $\mu$ to get the indicated
sum as the absolute value of the left side after moving the
$Y_5$ term over. Choose the sign of $\lambda$ accordingly.
Each of the three magnitudes gives a positive root at or above
the chosen scale by comparison at infinity. A multiple root
would satisfy $53Y_3=52\alpha sY_4+51\mu s^2Y_5$.
That nonzero quadratic or lower-degree polynomial in $s$
can rule out at most two magnitudes. Hence at least one root
is simple, giving a regular inverse in the model for each
slope sign even at $\beta=0$.

### Genuine full-dimensional families with unrestricted prefix data

One can go beyond the thin witnesses above. Include full open
subfamilies of the actual B, seven-product and history-39 charts,
allowing every choice of $H,L$ as above. Here is a single
selection rule that preserves every asserted gap. It is an
extra condition in this example only.

For any centered monic output $Z$ let $p_i(Z)$ be the $i$th
coefficient of the logarithm of its normalized reversal. Put
$I_e=p_7+e p_4$, with $e=L_1$ from its old prefix.
Choose $C>1$ uniformly exceeding the absolute values of $p_4,p_7$
on the three normalized gap candidates (5) for
$|m-m_*|\le1/2$. Such a finite number exists by §2. For
$j=0,1,2$ put $\beta_j=\beta+j(v+e)$. Include the open parts
of the stated actual charts with
$$
 |I_e(Z)|>2|I_e(T)|+
 C\max_{0\le j\le2}
    \big(|\beta_j|^{7/3}+|e|\,|\beta_j|^{4/3}\big).                \tag{9}
$$
Again include their full readouts and all admissible continuations.
The old readouts are at least eight degrees below the current
leading degree. Thus they do not affect (9).
The condition respects signed dilation by the weights.

For each actual added twelve $D=T+cH+E$ the logarithmic
corrections at four and seven from $D/T=1+c/L+O(X^{-8})$
are $c,-ec$. Consequently $I_e(D)=I_e(T)$.
After $j$ adjacent steps the new values are therefore
$I_e(Z)+jI_e(T)$ and $\beta_j$. Each step has a final
readout too low to affect the identities. For a nonzero
third drop, membership in the relevant candidate (5) would
give
$$
 |I_e|\le C\big(|\beta_j|^{7/3}+|e|\,|\beta_j|^{4/3}\big)
$$
by undoing the normalization. This contradicts (9). A zero
third drop was already covered. Non-adjacent two-gate paths
from the added B states are harmless by the same table in §4.
Indeed a B state has the same pivots there, and at most 25
parameters by the ordered chart with its eight free linear
readouts removed.

At fixed $H,L$ the left side of (9) can be made arbitrarily
large without changing the right side. In B vary the
$X$ coefficient of the octic factor in the degree-20 product.
In the two higher charts vary the $X$ coefficient of $R$
in [CUBIC-LINE (2)–(4)](../MultiplicationBudget/general-degree/CUBIC-LINE.md).
It changes row 13 of $MR-NK$ with pivot one. All effects on
the degree-24 factor are below its first seven drops.
Hence it changes $p_7$ with pivot one and preserves the earlier
drops. In B the same conclusion follows by direct multiplication.
The actual square charts are dominant. Their nonsingular loci
are dense in the parameter domains, hence meet these nonempty
open parts. Each added family thus has interior in output space.
The generic finiteness assertions in §3 still hold by the same
price count and the finite real flags of the actual dominant
histories.

This illustrates the distinction between having all compatible
heads at some completions, even on open sets of genuine
programs, and controlling the completions for an arbitrary
common target.

## 6. Consequences and the missing input

For $m_*\in\{6,7,8\}$ exactly the indicated level has a gap.
In order, these refute respectively the following assertions
**for this class of semialgebraic systems**:
$$
 \mathcal E_{32}\le C\mathcal E_{44}^\alpha,\qquad
 \mathcal E_{44}\le C\mathcal E_{32}^\alpha,\qquad
 \mathcal E_{56}\le C\mathcal E_{44}^\alpha,
                 \qquad C<\infty,\quad\alpha>0.
$$
The assertion is about the distinct joint errors at three fixed
degrees. It does not require extending the model to an arbitrary
degree threshold. Replacing $m_*$ by a number outside the
three half-unit intervals gives a system with no gaps.

In actual polynomial evaluation the choice of the old head $u$
is tied to the remaining coefficients by the exact final product,
its real input splittings and all its possible replacements.
One cannot impose (1) or (4) in the original model. In particular
actual degree-44 programs admit families of 56 extensions outside
(7), as the real regular axes of
[history 39](../MultiplicationBudget/general-degree/ALL-LINES.md)
already show. This isolates a property required of any positive
argument: it must use control of the union of compatible
continuations beyond closure under one more product, the
individual logarithmic heads, and the balance identities at a
worst point.
