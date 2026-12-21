# The exceptional projection in the full degree-56 list

This is the all-history counterpart of [the cubic displacement
theorem](CUBIC-INVARIANTS.md). Use the numbering and the exact
same-degree model of [EIGHT-FLAGS](EIGHT-FLAGS.md). We keep the
fourth register **space**, denoted $V_4$, including $1,X$.
A general prefix below is on the actual dominant chart. In particular
there is no demand that two histories use the same real inverse.

**Projection theorem.** Of all 32 dominant histories, exactly one
allows the entire fourth space to be algebraic over the output
coordinates with the cubic coefficient omitted. It is **35**.
In that history even the fifth space is algebraic over the upper
block through row 27. This cutoff is sharp: varying row 27 alone
already moves the fourth and fifth spaces nontrivially.

For every history the span of the fourth-space velocities obtained
by moving just the cubic, at a fixed general prefix but with the
suffix varying, is as large as the span obtained by moving **all**
coefficients through degree 26 from below. The equality holds
even with the suffixes confined to any nonempty open set of
regular parameters. The separate ranks are given in §1.
These are spans using different continuations. One cubic motion
at one fixed program is just one tangent vector.

**Consequence for division tests.** For any fixed monic divisor
of degree 12 or 24, only history 35 can have the complete fourth
space algebraically selected by the quotient alone on an open
family. It does allow that dependence, in the sense of finitely
many algebraic possibilities. This restriction to 35 also holds if the
divisor is itself chosen algebraically from the target entries
at degrees at least 27. No matching of a *lower program* to
one of these algebraic possibilities is automatic. In particular
a fourth space may be free to vary with the remainder even when
some of its scalar entries are determined by the quotient.

## 1. Rank table

Take monic degree 56, initially without centering. Write $\nu_j$
for the coefficient just below the leading one on a monic
degree-$j$ pivot when the old space has no pivot at $j-1$.
In particular $\nu_4$ is the slope of the reduced quartic.
The space dimension $n$ below means the number of continuous
parameters of the family of fourth spaces. At regular points of
the target map, project the velocity of any lift of $X^3$ to the
tangent of the Grassmannian of $V_4$. The velocity is independent
of the lift by finite generic fibers of the register spaces.
Take the span over continuations as above.

| Third and fourth pivots | Histories | $n$ | Cubic rank | Fixed coordinates |
| --- | --- | ---: | ---: | --- |
| 8,12 | 17,18,23,24,25,30,31,37,43 | 9 | 8 | $14\nu_4$ |
| 8,16 | 22,28,29 | 10 | 9 | $14\nu_4$ |
| 6,8 | 32 | 6 | 5 | $7\nu_8$ |
| 8,12 | **35** | 9 | **0** | All |
| 8,12 | 36,38,39,40,41,42 | 9 | 5 | $14\nu_4$ and $5[H]+4[L]$ |
| 8,12 | 44,46 | 9 | 5 | $14\nu_4$ and $6[H]+2[L]$ |
| 8,12 | 45,47 | 9 | 9 | None |
| 8,10 | 48 | 7 | 6 | $4(\nu_{10}+\nu_4)$ |
| 6,8 | 49 | 6 | 5 | $4(\nu_8+\nu_6)$ |
| 6,10 | 52,53 | 7 | 6 | $5\nu_{10}+\nu_6$ |
| 6,10 | 54 | 7 | 6 | $4(\nu_{10}+\nu_4)$ |
| 6,7 | 55 | 5 | 5 | None |
| 5,10 | 56 | 7 | 6 | $4(\nu_{10}+\nu_4)$ |
| 5,9 | 57 | 6 | 6 | None |

In rows with one coordinate this coordinate equals $N_{55}$,
the next entry of the target. In rows with four coordinates,
the last three are the logarithmic drops $2,3,5$ after translating
by $-\nu_4/4$. Here $H,L$ denote the centered octic and quartic
of [the prefix chart](POLAR-LIFT.md). The triple is computed
in the translated input, using
$[H]=(H_6,H_5,H_3-H_6H_5)$ and $[L]=(L_2,L_1,-L_2L_1)$.
The translation can be computed from $V_4$ as well as from
the upper part of the output.

For **centered** monic targets the rank column is unchanged
except at 57, where it becomes **five**. Whenever $N_{55}$ was
already determined by the prefix, setting it to zero removes one
prefix coordinate and one fixed coordinate. This includes 35.
In the last row there is a new fixed coordinate when the output
is centered. Use
$$
 C=X^5+aX^3,\qquad Q=X^4+\nu_4 X^3,\qquad
 T=X^9+jX^8+k X^7+\cdots
$$
for the reduced five, quartic and nine. The invariant is then
$$
                 N_{54}=4(k-j^2+a-j\nu_4).                        \tag{1}
$$

For general real prefixes, the tangent kernel of the indicated
coordinates is exactly the computed span. Thus every local
smooth invariant under the cubic motions and suffix changes
is locally a function of the stated coordinates. The same
conclusion holds for arbitrary labels constant under the finite
steps of [CUBIC-INVARIANTS §5](CUBIC-INVARIANTS.md), by composing
a basis of velocities and applying the local inverse theorem
on the fixed-coordinate level. Where a rectangular raw chart
is used, take a smooth section for the prefix generators and
choose independent columns for the lift of the output. These
choices are available on the regular open sets. No brackets
are needed at this prefix size.

## 2. Upper bounds and centering

For the dimension bounds, the second gate has one parameter.
The third gives eight, six or five with at most three, two or one
additional parameters. For eight, the seventh coefficient is
twice the quartic slope. For six and five just count nonpivot
entries. For the fourth gate use the following bounds in order.

* After eight, a twelve or sixteen adds at most five or six
  parameters by counting the nonconstant lower inputs. A ten
  uses $(H+q Q+s X^2+zX)(X^2+\alpha X)$. Modulo the old space
  the last two entries $s,z$ of the octic correction contribute
  only one cubic, so there are at most three new parameters.
* After six, the new eight and seven add at most three and two
  parameters by counting nonpivot rows. A ten multiplies the
  six by a quartic. The ninth row is fixed by the two initial
  next entries. The remaining nonpivot slots are $8,7,5,3$.
* After five the new ten or nine adds at most five or four
  nonpivot entries. These bounds and the matching ranks of
  the prefix maps are checked in §5.

The next coefficient adds on multiplication of monic pivots.
When the later inputs have the same head and a cancellation is
charged, use
$$
           (P+a)(P+b)-(P+c)(P+d)=P(a+b-c-d)+ab-cd .
$$
This yields the next-entry column. In more detail, for 32 the
sixteen, twenty-four and thirty-two have next coefficients in
ratios $2,3,4$ to $\nu_8$. For 52 and 53 the new sixteen has
next coefficient $\nu_{10}+\nu_6$ and the twenty has $2\nu_{10}$.
The other numerical formulas involving $\nu_{10}$ or
$\nu_8+\nu_6$ use four times the next entry of the fourteen.
All these additions use gaps of at least two to the lower
corrections at the indicated drops.

For the histories with coefficient $14\nu_4$, translate so the
quartic is centered. The regular pivots through the fourth product
are centered. Ordinary continuations among multiples of four
preserve centering, since the starting exponents of the corrections
are separated by four or more. At a cancellation the leading
terms of the difference displayed above are centered as well.
For the exceptional lower cancellation to 28 at 22, use the
identity in [EIGHT-FLAGS §5](EIGHT-FLAGS.md). More explicitly,
writing the 16 and 24 as $P,B$, we have
$$
 P^2-BH=(P-H^2)P-(B-HP)H.
$$
The parentheses have degrees at most 12 and 20 with no
coefficients at 11 and 19, respectively. Thus there is no
coefficient at 27 here either.

For the additional triples, each product of twelves has the
head $2[T]$. At 36 the cancellation to 32 has the head of
the twenty-four times $H$. Its errors at the first relative
drop four are centered. At 38–42 and 44 the cancellation
to 20 has the head $[T]+[H]$. The old terms of degree at most
16 are centered at 16, and adding any lower input to the
twenty does not affect its head. The two resulting final
heads are $4[T]+[H]$ at 36,38–42 and $2[T]+4[H]$ at 44.
At 46 the 20 has head $[T]+[H]$ and the 28 adds another
$[H]$, with centered corrections starting at drop four.
This gives the same triple as at 44. Independence of the
three head equations follows by varying $H_6,H_5,H_3$
in the centered prefix. The slope coordinate is independent
by translation.

In all these cases setting the target center to zero incurs
no change in the velocity ranks. Indeed the center is fixed
as the suffix varies. Translating that common prefix and all
suffixes gives the centered result, since the translation of
$X^3$ differs from $X^3$ by a free readout of degree at most
two. Scaling a nonmonic target to monic also changes the
velocity by just a nonzero scalar.

For 45,47,55,57 the centering equation concerns a later gate
and is imposed separately in §5. In particular at 57 the fourteen
is obtained from
$$
               (T+O(X^5))(C+\alpha Q+O(X^2)).
$$
Its thirteenth coefficient is $j+\alpha$, which has to vanish.
The next coefficient is $k+j\alpha+a+\alpha\nu_4$. The two
squarings give (1) since the 23 lies five degrees below 28.
This explains why a rank test only on the uncentered chart
would miss an invariant.

## 3. The exceptional family and the division consequences

For 35, [the squared six-product theorem](SQUARE-35.md) shows
that all of $V_4$ and the fifth space are algebraic over the
coordinates at degrees at least 27. This proves the rank-zero
assertions. For the fifth space use the same reduction for
the 24 and the same centering argument. Its dimension is at
most 17 before centering by counting two inputs to product
five. The modular check gives 17 and shows that the motion
in row 27 alone has nonzero projections already at the fourth
space. In particular 35 is not simply insensitive to all low
and middle coefficients.

For any fixed divisor of degree 12 or 24 the polynomial quotient
is independent of the coefficient at three. It determines the
target entries at degrees at least 27 by multiplication. For
a divisor varying algebraically with the upper entries, the
independence still holds, but recovery of the upper entries
requires the divisor as well as the quotient. In either case,
an algebraic rule for $V_4$ over the indicated lower data
would have zero cubic velocity by separability. Nonzero rank
on an irreducible chart rules out such a rule on every open set
of outputs: on any regular branch where it worked, the rational
velocity would vanish on an open set and hence identically.
Even allowing a choice among finitely many defined algebraic
rules and histories of nonzero rank cannot cover an open set.
Clearing denominators gives proper subvarieties of the generically
finite incidence of output and prefix space. Their projections
are nondominant. This last dimension argument uses the incidence
of the spaces, not the raw chart with extra parameters.

In particular, insisting on a quotient-selected fourth space
retains at most the exceptional history. This does not prove
that an upper gap can be detected by that history. Nor would
failure of every space selected by that rule exclude inverses
moving with the missing coefficient. These are restrictions
on transfer arguments for the [joint typical costs](TYPICAL-COST.md).

## 4. No fixed division can generically retain a common fourth space

Let $r<s$ be any two of $32,44,56$. Fix **any** monic real $D$
of degree $s-r$ and let $P$ be the polynomial quotient of $N$
by $D$. On the uncentered monic spaces one can equivalently vary
$P$ and the remainder independently and write
$$
                     N=DP+R,\qquad \deg R<s-r .
$$
Then the set of such targets with boundary-budget programs for
$P$ and $N$ having the same fourth space is contained in a proper
algebraic subset. This holds even for complex programs, and also
if the spaces are compared after centering each polynomial
separately. It applies to a finite menu of fixed divisors. In
particular there is an open dense set on which such a rule fails
even in simultaneous limits with unbounded program coefficients.

To see this, a general lower target has only finitely many
possible fourth spaces by saturation. The quotient is unchanged
when only $N_3$ changes. Thus whenever the upper cubic motion of
the fourth space is nonzero generically it excludes agreement
on a dominant component by separability. For upper degree 44
this follows from [the seven-product calculation](CUBIC-INVARIANTS.md)
and the four-product coordinate recovery in POLAR-LIFT. For
degree 56 use the table above. The input translations for
centering are fixed along each such motion. Nondominant histories
at either budget can be removed since the quotient map is onto.

For the remaining upper history 35, fix the center of $N$ and
work in its centered input. This just translates $D$ by a fixed
amount. The center of the lower quotient is fixed as well.
When comparing without separate centering, equality would already
require its quartic to be centered here since the upper quartic is
centered, and then $P$ is centered too. When comparing after the
separate translations, use the resulting centered quotient $P^c$.
In either comparison
$$
 [N^c]=5[H]+4[L],\qquad
 [P^c]\in\{4[H]+3[L],\ 3[H]+2[L],\ 2[H]+2[L]+2[\phi]\} .          \tag{2}
$$
Indeed the common fourth space has unique $H,L$ in the regular
prefix chart. The last option, six A, has one more monic
centered quartic $\phi$. Its two free entries are forced by
the first two equalities of the triple, so its fifth logarithmic
drop is fixed by them.

Vary $H_3$ alone in the upper parameters. All upper entries
through drop four are unchanged: in the monic leading terms
this change starts at drop five, and the available lower
corrections in the program do not move it earlier.
The fifth drop of $\log N^c$ changes with slope five.
Division by the fixed $D$ and constant translation of the
quotient transmit this change with coefficient one, since the
normalized coefficient maps are triangular with diagonal one.
The lower right sides of (2) have slopes four, three or two.
This excludes every equality as an identity of the upper
parameters. Thus no component dominating the upper target can
support a common fourth space in the exceptional case either.
The same argument works on the centered slice, comparing the
actual centered quotient, and for every prescribed center.

These algebraic exclusions concern generically finite normalized
space incidences. Taking the Zariski closures of their exceptional
images before taking complements handles arbitrary selecting
sequences. For a general choice of the coefficients other than
$N_3$, there are at most finitely many cubic values where such a
coincidence is possible. More generally, along such a line every
upper history other than 35 can hit **any prescribed finite list**
of fourth spaces at only finitely many parameters. A nonconstant
algebraic curve in the space coordinates has finite fibers over
points, after removing the finitely many exceptional parameters.

This does not say that the two programs cannot exist at the
same time. They can use different spaces, and a divisor
depending on a branch need not obey the argument, as in
[the joint constructions](JOINT-FIBERS.md). In particular this
is not a counterexample to a gap implication.

## 5. Reproduction of the lower ranks

Run [prefix_56.py](prefix_56.py) with NumPy, python-flint and
assertions enabled. See the [complete replay](prefix-56-replay.txt).
There is one derivative calculation for the full list,
including all nine lower cancellations. It uses the raw
formulas of [eight_flags.py](eight_flags.py) and forward
derivatives on the 57 evaluation points $0,\ldots,56$ modulo
1009. The exact output degree bound is 56 on the entire
chart, so interpolation loses no coefficient. We include the
leading and next output entries in this calculation.

Here are details of how redundant variables are handled.
For a fixed prefix list let $M$ be its ordinary coefficient
matrix with the generators as columns, including 1. Normalize
its pivot rows to an identity matrix, obtaining $\bar M$.
Project each differential column $v$ to $v-\bar M v_{\rm piv}$.
Together these projected changes represent the tangent to the
space, in a generator frame fixed at the sample. They vanish
above their original pivot. A common frame suffices across all
suffixes. Write $U$ for a basis of the rows of this differential
and $J$ for the derivative of the entire output. At a sample
where $J$ has rank 57, select 57 independent columns $I$. Then
$$
                        U_I J_I^{-1} e_3
$$
is the prefix velocity for a valid local lift. Using the same
choice for all $e_j$ gives the full matrix. Over the function
field the omitted columns cannot change the projected motion
by generic algebraicity. As a check at the samples, the script
verifies $U_I J_I^{-1}J=U$. Every nonvanishing assertion only
requires the selected minors.

Use the recurrence $s\mapsto48271s\bmod2147483647$ with residue
modulo 1009 as the parameter. Start at 42 for each prefix and
restart at $271+4829i$ for continuation $i=0,\ldots,11$.
The centered tests at 45,47,55,57 solve the scalar equation
$Y_{55}=0$ by a suffix coordinate. In order these are the
coefficient on $X$ in one input of the first product of twelves,
on $X$ in the quadratic, on the six in a seven, and on the
quartic in a five. Each changes the row 13 of the new fourteen
affinely with nonzero slope and leaves its row 14 fixed. In
45 the $X$ term enters after cancelling the higher powers, in
the product with the common twelve. Thus the calculation is
a specialization of a rational centered parameterization.
The rank and pivot assertions give nonvanishing in characteristic
zero. General prefixes admit the corresponding independent
continuations in every open set of regular suffixes, since a
nonzero polynomial cannot vanish on such a product of open sets.
No sign conclusion is drawn from the finite field.
