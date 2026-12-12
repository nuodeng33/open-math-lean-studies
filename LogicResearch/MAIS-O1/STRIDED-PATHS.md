# O1 — composing clipped paths by reading at an arithmetic progression

Use the [independent streams](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem)
and [literal formula interface](LITERAL-PAIR-FORMULAS.md).
The following construction removes the separate position
or turn-code hypothesis of [ordinary path representatives](SHADOW-PATHS.md)
and [right-turn tables](RIGHT-TURN-TABLES.md) under a condition
on **lengths alone**. It does not require the true paths
to have few turns or the ordinary expansion ignoring cuts
to have accessible occurrences.

Let $m\ge2$ cover the rules, labels, jobs and joint signed
addition graph of lengths, legal cuts and endpoints.
Write $L=\lceil\log_2(m+2)\rceil$. A clipped grammar has
empty and letter rules and
\[
                    Y_i=Y_{a_i}[:L_i]\,Y_{b_i}.
\]
Remove joins with zero left length by aliasing to the
right. A positive left length and empty right word give
a unary prefix rule. Keep only nonempty roots and nodes
as needed. This convention also fixes which paths are
used later. Number children before parents. Choose a
layer size $1\le b\le m$ and split the rules into
consecutive layers of at most $b$ rules.

**Length parameter.** In a layer stop a descent from any
of its nodes the first time it reaches a lower layer.
The exits are prefixes of those lower words. Let $h$
be the joint **nonnegative** addition cost, from zero
and one, of the following lengths over all layers.

* Include all whole word lengths.
* For each positive left cut whose boundary path starts
  in or below this layer, starting in the left child of
  that join, follow its last retained letter only while
  in the join's layer. Include the remaining prefix length
  at the exit, if any. Here each join makes just **one**
  such request in its own layer.

In particular this is a list of $O(m)$ integers. A full
exit costs no extra request. Unit letters in the layer
can be treated as exits of length one. The signed version
of each additional length is obtained by at most $b$
subtractions of earlier cuts from the same layer.
We have not proved that the **nonnegative** version must
be inexpensive. One can always use binary spelling with
the doubling bound, but that can price $h$ quadratically.

**Application.** Suppose one grammar is ordinary and the
other is as above. For arbitrary aligned suffix jobs of
both length orders including all flips the literal cost is
\[
         O\left((m^{19/10}+mb+(m+h)\lceil m/b\rceil)L^4\right).  \tag{1}
\]
In particular $b=\lceil\sqrt m\rceil$, $h=O(m)$ suffice
to keep the first term. The conditional power saving holds
more generally if $b$ lies between $m^\delta$ and
$m^{1-\delta}$ and $h=O(b m^{1-\delta})$ for some fixed
$\delta>0$. The length test is independent of the number
of interval endpoints per root. Section 4 gives cases
where it follows directly from ordinary additions.

## 1. A local grammar for the exits

For each layer make a binary grammar of size $O(m+b^2)$.
Every lower word can serve directly as an exit letter
of its true whole length. For every join in the layer
make the left prefix by following its boundary path.
At a right turn concatenate the already built left piece
of the visited rule, then continue into the right child.
At a left turn just descend. At an exit take the indicated
prefix as a single weighted letter. Thus all leaves have
lengths in the specified list. In this construction a
right turn in the true word is represented by a right
turn at a binary join in the local grammar, carrying the
ID of the true join. A descent represented by an alias
can omit left turns, never a right turn. Indeed when
a partial prefix goes right it includes the full nonempty
left piece followed by a nonempty right prefix. This is
why empty left pieces were removed at the start.

Form the whole word of each layer node by joining its
left piece to its right word when present and retaining
the true ID at this join too. This construction proceeds
in rule order and spends $O(b)$ operations per new node.
The weighted local word lengths are the sums of their
leaf lengths. An exit of length $c$ for a word $v$ sends
its position $x$, $0\le x<c$, to that same local position
in the lower whole word $v$. The construction applies
to all real positions at once.

## 2. A table that carries a right-turn sum

Here is the basic operation. Let $U$ be an ordinary
binary table of length $H\ge1$. Give each original right
turn a nonnegative weight $w_i\le H$. Assume $H,w_i,H-w_i$
have been supplied by nonnegative additions. For a position
$p$ in a word $v$ let $d_v(p)$ be the sum of the right
weights on its true path. We want to read
\[
                           U[z+d_v(p)]
\]
for nonnegative $z$ with $z+d_v(p)<H$.
There is a common stride $J$ and base $P$ and ordinary
tables $I_v$ such that
\[
             I_v[Jp+P+z]=U[z+d_v(p)],\qquad |I_v|=J|Y_v|.     \tag{2}
\]
Both $J$ and $P$ have nonnegative addition graphs and
$P+H\le J$. Beyond the given words, weights and lengths
the entire joint cost is
\[
                         O(mb+(m+h)\lceil m/b\rceil).          \tag{3}
\]

Use $J=H$, $P=0$ and $I_v=U$ on terminal letters at
the base level, with zero path weight. Original letters
can all be treated as lower-layer nodes at this level.
Assume (2) available just below a layer for all earlier
words, including letters. Concatenate the earlier tables
into a **single** word $V$ of length $D$, with origin
$A_v$ for each $I_v$. Include a unit terminal if necessary.
Set
\[
                    J'=2D+J,\qquad P'=D+P .
\]
Use images of length $J'n-H$ for the local words of
true length $n$. At a local exit of length $c$ to $v$
use the following image, where $0$ is a blank bit:
\[
             0^{D-A_v}\ V^{2c-1}\ 0^{A_v+Jc-H}.                    \tag{4}
\]
Its length is $J'c-H$. At a local binary join of true
right weight $w$ use
\[
            \mathrm{image}_{\rm left}\ 0^{H-w}\
            \mathrm{image}_{\rm right}\ 0^w .                 \tag{5}
\]
The length rule holds since the two internal deficits
of $H$ are offset by one added $H$. The right origin
is $J'n_{\rm left}-w$. At every whole root append
$H$ blank positions. Use (4) also on **all earlier
whole words** to give them the common new stride.

To check the read, whenever the position passes into
a right child (5) adds $w$ to $z$. Thus on reaching a
leaf the adjusted $z'$ is $z$ plus all the weights so
far, and still $0\le z'<H$. At local position $x<c$,
subtract the leading padding in (4) from $J'x+P'+z'$.
This gives
\[
                 2D x+A_v+Jx+P+z' .
\]
The last four terms are inside $V$ in the desired
earlier table, because $x<c\le|Y_v|$ and $P+H\le J$.
There are enough copies since $2x\le 2c-2$, and (2) on $v$ gives the result.
This also proves the read stays
inside all the designated images, by reversing the
subtractions of the actual origins. Clearly $P'+H\le J'$.

The use of the **same** $V$ at every exit is essential
in (3). Obtain the positive predecessors $c-1$ together
by following the nonnegative graph with one positive
child reduced by one at every positive sum. This yields
$2c-1$ jointly. Reinterpret its graph with unit $V$ once
per layer. Similarly $Jc-H=J(c-1)+(J-H)$, and
$J'-H=2D+(J-H)$. Suffix sums of the earlier table
lengths give $D-A_v$. Those lengths use one copy of
the given length graph with unit $J$ per layer.
These are references to **already built** tables and
numbers. No substitution into the interior of a previous
layer's construction is needed. Equation (5) uses the
same fixed gap references everywhere. Thus each layer
costs $O(m+b^2+h)$ new grammar and addition nodes, proving
(3). Both final $P$ and $J$ are shared. When multiplying
a family of signed positions by $J$, use $J$ as the
unit in a copy of their original graph.

### A letter lookup special case

With zero weights take $H=1$. Use any desired bit at
each base terminal in place of $U$, with $z=0$. The
proof of (2) now reads the true letter at $p$. Arbitrary
static flips are just as accessible in strict-prefix
parity form. Take two copies of every original word,
one per incoming parity. At a join feed the incoming bit
to the left and its XOR with the static parity of the
retained left piece to the right. At a terminal output
the incoming bit. The length list is unchanged, and we
can process both copies within the original layer.
In particular this gives literal access to compressed
images of clipped words without having to cut the
expanded binary image itself.

## 3. Eliminating the static mask numbers

First let the longer root be clipped, with starting
coordinate $p$, and the shorter one ordinary. Use the
construction in [right-turn tables](RIGHT-TURN-TABLES.md).
We describe both uses there of a graph for the number
$d$ of static turn bits, including its spare digits.
Keep the layer size $b$ here independent of the group
size $B$ there. Use $s(i)$ for the digit of rule $i$,
and $a$ for the total number of digits, $a=O(m)$.

**Selected digits.** For the five probes of the path bits
we want the Thue–Morse bit at $d+t2^e$ for a selected
index $e<a$ and $0\le t\le4$. Use (2) with weights
$2^{s(i)}$ and a Thue–Morse table of length $2^{a+4}$.
The weights and their complements in this length cost
$O(m)$ jointly by doubling and interval suffix sums of
powers of two. The new row is the appropriate $I_v$
at shift $Jp+P$. The columns are exactly the old
$t2^e$ shifts. Every such sum with $d$ is in range.
The [fixed-row padding](DYNAMIC-SHIFTED-TABLES.md#2-one-request-within-a-prescribed-rectangle)
uses the joint image grammar and shift graph once.
Thus the selected-group digit cost beyond (3) is the
same as in the original argument. All other bit gates
locating the winning fork work without change.

**Image reads.** Use hats on the quantities of
[the subset-sum table](RIGHT-TURN-TABLES.md#2-reading-a-subset-sum-in-a-literal-table)
to distinguish those quantities from §2 here. After
the table for each group $g$ has been built, every
required read there takes the form
\[
 \widehat U_g[\widehat J d + z_0],\qquad
 z_0=\widehat J 2^{b_g}\operatorname{slot}(k)+\widehat S+
                       a_X-p+L_k+t .                          \tag{6}
\]
Here $\widehat U_g$ is the entire table of length
$2^a\widehat J$ after its digit construction, $k$ the
selected fork and $t$ the right sibling's first hit.
The ordinal digit positions are those of the original
clipped rules. The only potentially negative term of
$z_0$ is $-p$.

Prepend a run of $M$ zeros to the concatenation of
the $\widehat U_g$, with $M$ the sum of all job
root lengths on the clipped side. Let $H$ now be
the new length, $O_g$ the start of the indicated table
including this padding. Apply (2) with this concatenation
and weights $\widehat J 2^{s(i)}$. The weight complements
in $H$ are available jointly since one full table
length is $2^a\widehat J$, and the remainder is a
sum. For every required read $z=O_g+z_0\ge0$ and
$z+\widehat J d<H$ by validity of (6) in its table.
Consequently (6) is exactly the bit in the new root at
\[
               Jp+P+O_g+z_0 .                                 \tag{7}
\]
The letters $J,P$ now refer to this second application
of (2). There is only a constant number of applications.

In the ordinary short-list cases of
[§3 there](RIGHT-TURN-TABLES.md#3-supplying-the-offset-within-the-winning-piece)
put $Jp+P+O_g$ in the **row** base, with $a_X-p$
and $\widehat S$. The local columns still carry the
fork-slot, cut and listed offset terms of (6).
The one-hot template and short selection need no
change. In the exceptional cases the fork is static
per demand, so use (7) without $t$ as a signed base
for [a modular first-hit marker](MODULAR-HIT-MARKERS.md#1-a-marker-need-only-have-the-right-residue).
The table supplied to that compiler is a finished
root $I_v$. The period belongs to this last collection
of tables. No multiplication of a marker position by
a variable or a dependence on an as yet unbuilt
period is required. This also works on any equal
second interval against an ordinary first prefix.
All uses of $P$ as a path-graph **cost** in the earlier
theorem have now been removed. Its other charges and
(3) give (1).

**Opposite length order.** When the clipped word is
shorter we already have its prefix against the ordinary
longer interval by [the modular prefix comparison](MODULAR-HIT-MARKERS.md).
Use the two hit flags and order in the correct orientation,
exchanging the tie priority if necessary.

**Flips in either length order.** To avoid any dependence
on which word supplied the marker, the preceding proof
gives the following general lookup. The position $T$
of the first hit relative to the interval on **either**
grammar can be used for reads
\[
                       W[A+K T]
\]
with one positive static stride $K$ common to that
batch and an offset $A$ per request. Charge a joint
ordinary grammar for the $W$, a signed graph for the
offsets and a **nonnegative** addition graph for $K$,
each once up to constant factors. In particular this
last graph supplies $K-1$ below. The actual addresses
are in range on the required branches, $0\le A<|W|$
there. For an ordinary
source use the very same proof, with full cuts. Its
exit lengths are ordinary node lengths. We give the
minor modifications for this extension.

* In the subset-sum table use lifted weights for $K L_i$
  instead of $L_i$, and target $a_X+A+K T$ where $a_X$
  now denotes the start of $W$ in the underlying image
  collection. In (6) replace $a_X-p+L_k+t$ by
  $a_X+A-Kp+K L_k+K t$, and take the initial padding
  $M$ multiplied by $K$. This still gives a nonnegative
  outer shift and the same in-range identity. Signed
  graphs are scaled by copying with unit $K$. The
  position graph for the short-list $t$ is copied only
  once. The initial-letter branch just reads at $A$.
* For an exceptional marker, first build its ordinary
  modular word for the period of the final image
  collection. Replace **each** letter, blank or event,
  by that letter followed by $K-1$ blanks, a common
  nonnegative length by the positive predecessor
  recurrence. The first position now agrees with $K t$
  modulo the same period. Use the enlarged template
  lengths in choosing the number of repeated periods.
  The literal first-marker proof is unchanged.

Use this lookup once per possible winning side, with
the **original** first side's prefix parity image
from §2 at its actual aligned start $p_1$. Its stride
is $K=J$ and its shift is $A=Jp_1+P$ for that
letter-lookup construction. Cancel the static parity
before $p_1$, giving precisely the parity before the
winner in the aligned suffix. A double miss takes
the static whole aligned parity. These extra batches
are a bounded number. The scaled numerical graphs
and word references are shared over all uses within
each batch. This proves (1) for either side carrying
the flips. The scaled lookup itself also works between
two clipped grammars satisfying the length condition.
The remaining order test when **both** are clipped
needs a separate argument.

## 4. Conditions on the length data

Full cuts satisfy the length condition with $h=O(m)$.
More generally suppose all original $L_i$ are available
by a linear nonnegative graph. This includes the
whole lengths by the clipped recurrence. For a sharper charge,
let $h_g$ count a joint nonnegative graph for all earlier
whole lengths and just the additional exit lengths of
layer $g$. In (1) and (3) one can replace
$h\lceil m/b\rceil$ by $\sum_g h_g$. Indeed (4) is
constructed once at its own layer with the unit equal
to the previous dictionary. The previous tables are
always referenced as completed words.

* Suppose each partial exit's positive length is at
  least $m^{-C}$ times its **starting cut length** for
  a fixed $C$. In each layer form the at most $b$ sums
  of subtracted cuts with $O(b^2)$ additions, then apply
  [nonnegative padding](SLACK-ADDITIONS.md) just to this
  layer's requests. Then $h_g=O((m+b^2)L)$, which
  suffices with $b$ of order $\sqrt m$. This uses no
  condition on the job paths and allows a cut in every
  rule. It prices the actual lengths, with no approximation
  to a consulted coordinate.
* More generally use this construction for exits with
  such relative slack and direct binary spelling for
  exceptions. Across **all** layers each exceptional
  length is spelled only once. If their total bit length
  is $O(m^{2-\delta})$, $\delta>0$, this still gives
  a power saving with the same layer size. In particular,
  it suffices that there be $O(m^{1-\delta})$ exceptions.
* If all the partial exit lengths have $O(m^\alpha)$
  bits, $\alpha<1$, one can dispense with slack entirely
  by direct spelling at cost $O(m^{1+\alpha})$ across
  layers. The assumption of a linear nonnegative graph
  for all starting cuts can also be replaced in these
  examples by the actual per-layer graph charges.

The construction supplies literal formulas and a bounded
number of ordinary gate layers, using one-row verification
of the **original** clipped calculations when applied
in PA. The many table layers build ordinary static
words by acyclic concatenation, without successive
rounds of literal output vectors. We do not get the
general signed-to-nonnegative conversion or a sharp
joint estimate for the Löb overhead.

## 5. Finite checks

Run `python -B verify_strided_paths.py`. The ordinary
table replay uses exact lengths and descends to the
queried bit, checking that no valid coordinate ends
in padding. It tested 38,736 weighted addresses and
12,912 parity addresses with 590 proper cuts, 2,072
partial exit constructions and 163 empty right children.
Run `verify_right_turn_tables.py` separately for
the inner subset-sum and fork identities. These tests
do not generate PA files or certify asymptotic costs.
Separate AI review checked the constructions here and
in the [two-clipped comparison](CLIPPED-EXIT-ORDER.md),
including the use of the common nonnegative stride.
