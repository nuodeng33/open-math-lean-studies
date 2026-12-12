# O1 — first positions under arbitrary nested prefix cuts

Use the [independent streams](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem).
Write $m\ge2$ for the padded joint size, including a signed
addition graph for the lengths and cuts, and $L=\lceil\log_2(m+2)\rceil$.
All choices of graph, paths, label order and static wiring below
are external. A signed addition graph here uses zero, one, addition
and subtraction. It can store a signed integer as a difference of
two nonnegative parts with bounded overhead per operation.

## 1. A first-occurrence address lemma

**Lemma.** For an arbitrary interval $Y[a:b]$ in a grammar
$Y_i=Y_{a_i}[:L_i]\,Y_{b_i}$, including empty and letter rules,
all first positions of the labels present in the interval,
relative to its start, have a joint signed addition graph of
$O(m L)$ extra nodes given the lengths, cuts and endpoints.
Consequently $r$ specified intervals require $O(mrL)$ extra
nodes. There is no condition on repeated labels, clipping depth,
occurrence rank, relative child lengths or word lengths.

First represent the interval as a whole rule. For a nonempty
interval descend to $a$ with initial surviving end $b$ and
origin zero. At a join with origin $o$, end $e$ and cut
$C=o+L_i$, if $a\ge C$ descend right with origin $C$.
Otherwise descend left with end $\min(e,C)$, setting aside
the prefix of the right child of length $e-C$ if $C<e$.
As in [interval routing](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns)
the answer is the initial letter followed by the set-aside
prefixes in reverse order. Put them together using single
prefixes with empty right children and ordinary joins. These
are $O(m)$ additional rules and signed additions. No original
stream has to be cut into ordinary grammar words.

Order the distinct labels of this whole rule by their first
occurrence. Ignore blanks and treat an always-active letter
as an ordinary additional label for this calculation. At
time $t=0,\ldots,n-1$, erase the first $t$ labels in this
order, keeping **all** copies of every later label.
For every join select the left edge if its left prefix
contains a remaining label, and select the right edge
otherwise. Give a left edge weight zero and a right edge
weight $L_i$ of its join. A choice on a miss is harmless.
The successor of each join changes at most once, since
the remaining labels only decrease. We include a weight
change as an edge change even for equal children.

Following successors from the interval root at time $t$
reaches exactly its $(t+1)$-st new label, and the sum
of the weights is its first position. Indeed if a prefix
hits then its first hit is the first hit of the entire
left child. A right choice on a hitting word means that
its right child hits. This proves the assertion by descent,
including for nested clips. It remains to price all
these sums together.

### Contraction over time

Build a binary subdivision of the $n$ time slots into
halves down to singletons. Add a fixed source edge of
weight zero to the interval root and send all terminal
vertices to a common sink at weight zero. At an interval
of times keep the source and the vertices whose edge
changes **inside** this interval. Every other vertex
has a fixed successor on the interval. Replace any
edge target by the first kept vertex or sink reached
along fixed successors, adding the traversed weights.
Process fixed vertices in successor-first order, saving
each result once, then update each alternative of the
kept vertices. This takes a linear number of additions
in the incoming graph size. The two alternatives of a
kept vertex still switch only at its original time,
since all skipped vertices were fixed over the entire
interval. In particular, the construction does not
acquire extra change times by composition.

Pass this smaller graph to both halves and repeat.
Along any time slot the source-to-sink sum is preserved
by each contraction. At a singleton read the source
weight. At every level after contraction the total
size is $O(m+n)$, because each change belongs to at
most one interval and each interval needs constant
extra space. The incoming size at the next level
is at most twice this amount. The initial graph has
$O(m)$ edges and $n\le O(m)$. This proves the lemma,
including the empty case by omission. All additions
are nonnegative if the whole rule already has
nonnegative cut generators. The reduction of a general
interval to a whole rule may use differences.

## 2. Applying the lemma to a mixed pair

There are $O(m)$ jobs. The first side is an ordinary
binary grammar with interval $X[p:q]$. The second is
an interval $Y[a:b]$ of a possibly **internally truncated**
grammar as in §1. Count the number $r$ of distinct
second-side **root and start** pairs $(Y,a)$, allowing
different ends. The two intervals in each job have
equal length. All endpoints and lengths together have
a signed addition graph of size $O(m)$. The first side
has arbitrary flips. The activated labels are shared
as usual.

**Theorem.** Under [the literal proof assumptions](LITERAL-PAIR-FORMULAS.md)
both output bits, hit order and equality on two hits
are available at cost
\[
                      O((m^{9/5}+mr)L^3)                      \tag{1}
\]
literal proof units. When every $p=0$ this improves to
\[
                      O((m^{3/2}+mr)L^3).                     \tag{2}
\]
Thus every fixed $r=O(m^{1-\delta})$, $\delta>0$, gives
a fixed power saving. In (2) the first side can be the
entire shorter root, so the second side may win at a
nonprefix position and take the first side's preceding
parity. The second-side grammar need not admit small
ordinary spellings of its clipped pieces.

### Reading many images with the same marker

Apply §1 to the whole suffix from each of the $r$
starts. For each such list $v$ make columns $(v,l)$
in **order of first appearance**, storing relative
positions $T_{vl}$ and the corresponding label and
payload. Pad to a common size $N=O(m)$ with zero
offsets and inactive tests. The first active column
is the correct one, provided its zero-based rank is
less than the number of different labels seen through
the prescribed interval. A priority scan per list and
a static cutoff per job determine the second-side hit,
first label and payload in $O((mr+m)L)$ gates. Use a
false bit for each empty or absent case. All subsequent
reads are used only under the appropriate hit guards.

For each job suppose we need several ordinary binary
image words of $X$ at the point $p+T_{vl}$ selected
as above. This includes the image giving the strict
flip parity in $X$ before that point. It uses the
whole parity at the left child to complement the
right image when needed, with both polarities stored.
Cancel the parity before $p$ by a static bit.

Use [the two additive paddings](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions)
with a row per requested image bit at its job offset
$p$, and the columns above with signed offsets $T_{vl}$.
The padded table is read at
\[
                      P+C_0 i+C_1(vN+l)
\]
for row $i$. This costs linear size in the rows,
columns and their joint word and signed offset graphs.
Use rectangular arrays or pad the shorter dimension
at the end. For each $v$ use **one** marker template
with the mask bits at positions $C_1l$ in list order.
The first active marker is all that matters in
[the letter read](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts).
The blank lengths $C_1-1$ are common and available by
nonnegative additions. Precompute row and column
multiples by successive addition. Each row now uses
just the shift $P+C_0i+C_1 vN$ and a reference to
that template. The total price beyond the images
and their rows is $O(mrL)$, including the graphs
of §1. This procedure reads **ordinary** images
only. Its numerical offsets can come from truncated
grammars.

### Leading digits of the selected offset

For (1) we also need the leading $H=B+L+14$ bits of
the selected $T$, with $B=\lceil m^{2/5}\rceil$.
Set $e_{vl}=\max(0,\operatorname{bitlength}(T_{vl})-H)$,
using zero bit length for zero. Store this short
exponent with the label and payload in the priority
scan. Supplying $H$ further bits per column directly
could lose the bound. Instead read a Thue–Morse word
by the same paddings.

For each $t=0,\ldots,4$ use rows $k=0,\ldots,K-1$
with offsets $t2^k$, each referring to the same
Thue–Morse word of sufficient length, and the previous
columns with offsets $T_{vl}$. Here $K=O(m)$ exceeds
every $e_{vl}+H$. This is possible by the doubling
bound for actual word lengths. A word of length
$2^{K+4}$ and the row offsets cost $O(m)$ rules.
Use the strides $C_0,C_1$ and base $P$ for this
particular padding. For list $v$ put its markers at
\[
                        C_1 l+C_0 e_{vl}.
\]
They are strictly ordered. The leading gap is a
multiple of $C_0$, and an intervening blank length is
\[
       (C_1-KC_0-1)+(K+e_{v,l+1}-e_{vl})C_0.
\]
The first term is nonnegative by construction and
has an addition graph from the outer padding sums.
Precompute all multiples through $2K$ by successive
addition. Thus the template takes $O(N)$ further
rules per list. Reading at base $P+C_1 vN+C_0 i$
for $0\le i<H$ returns the bit of the Thue–Morse word
at $T_{vl}+t2^{e_{vl}+i}$ for the first active $l$.
The [five-read identity](SHIFTED-LITERAL-DIGITS.md#2-reading-a-digit-using-the-same-table-for-every-scale)
recovers digit $e_{vl}+i$ of $T_{vl}$. The $O(rH)$
reads and all their shifts fit the preceding costs.
This gives the exact leading mantissa and hence the
downward approximation used in the fork comparison.

## 3. The order test

For arbitrary $p$, apply [the ordinary winner comparison](ORDINARY-WINNER-COMPARISON.md)
on the $X$ side. Its only uses of the opposite grammar are
the individual hit and payload, the first position as a
shifted marker for the group images, and an approximation
to this position in the equal-fork-group case. Section 2
gives all three. The number of possible positions for
fingerprints is still at most the number of labels per
job. Rounding $T$ just once to $H$ leading bits has
error at most $2^{1-H}T$, thus satisfies the original
approximation bound. The same comparison therefore
returns the order including ties in (1). On an $X$ win
use its own one-sided calculation. On a second-side
win XOR its payload with the prefix parity from §2.
On a double miss use the static whole interval parity.

For (2) the $X$ winner on a hit is already a whole
root's first hit. Test its survival by
[the sampled prefix test](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit).
There is **no fork with a starting path**. Take
$B=\lceil\sqrt m\rceil$ and group the ordinary nodes
by consecutive topological index in groups of at most
$B$. No length bands are needed. Use the fingerprint,
entry ID and exit-score images from
[the comparison proof](ORDINARY-WINNER-COMPARISON.md#3-disagreement-outside-the-fork-group).
They cost $O((mB+m^2/B)L)$ rules and image requests
jointly. Compute canonical fingerprints for every
node and group by following winning children, as in
that proof. The highest differing group has the same
entry occurrence for both paths. If there is none
the positions coincide.

For every potential entry in its own group, precompute
the rank of the first exit key whose word hits.
In detail, list the $O(B)$ different exit keys in
first-appearance order, counting a terminal in the
group as its own key. Use the whole-child hit bits
or the terminal test. A priority scan gives the
rank in $O(BL)$ gates per entry. This is the actual
winner's exit rank since it wins in the entire entry.
Route the answer of the common entry by its ID via
[sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly).
The score in the image at $T$ counts the distinct
exits seen through the current one. In a differing
group the exit occurrences differ. Hence the $X$
winner precedes $T$ precisely if this score reaches
the winning rank. This avoids fetching a quadratic
group record at each job. All costs now fit (2).

The construction uses a bounded number of literal
and ordinary layers. The [one-row identification](LITERAL-PAIR-FORMULAS.md#2-using-the-list-in-the-arithmetic-proof)
still uses the original calculations on candidate
bits under the same PA hypotheses. Multiplying by
$O(L)$ for identifiers gives the written charge in
addition to verification. The $mr$ term can be
quadratic with linearly many unrelated starts.
The result does not address arbitrary simultaneous
internal clipping on both sides or determine $F(k,n)$.

## 4. Checks

Independent AI review checked the deletion and
contraction proof and supplied the shared first-marker
and exponent-shift refinements. Run
`python -B verify_first_position_sweep.py` for finite
checks of the address graph, interval conversion,
signed padding and mantissa reads. The replay covered
2,700 interval requests and 18,934 first positions,
18,276 selected mantissa digits and 13,222 checks with
descending exponents. The tests do not
generate Enderton files or certify asymptotics.
