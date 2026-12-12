# O1 — comparing an interval winner with a prefix winner

Use the [literal formula model](LITERAL-PAIR-FORMULAS.md)
and the [ordinary path groups](ORDINARY-PATH-GROUPS.md).
There are $O(m)$ rules, labels and jobs on ordinary
concatenation grammars, with arbitrary ratios of child
lengths. A job compares the first active letter in
$X[p:q]$ with the first active letter in $Y[0:q-p]$.
All endpoints are in range with one joint signed addition
graph of size $O(m)$. The activation mask is arbitrary
and shared, with constant ports allowed. It may consist
of proposed earlier answers as in the independent
reduction. Put $L=\lceil\log_2(m+2)\rceil$.

**Theorem.** The two hit flags, winning labels, individual
payloads and the order of the two hits, including equality,
cost
\[
                        O(m^{9/5}L^3)                          \tag{1}
\]
literal proof units. There is no edge span, tree height
or occurrence rank restriction. Either priority can be
applied on ties. Each side may correct its own first
payload by its own preceding parity. Also, on a prefix-side
win one can apply the preceding parity of the interval side.

Consequently (1) gives all the outputs of
[independent suffix pairs](INDEPENDENT-SUFFIX-PAIRS.md)
for **ordinary** masters without flips, regardless of
which side is longer in each job. With arbitrary first-side
flips it gives all outputs when the first side is at least
as long as the second. More generally the order information
is always available in ordinary suffix jobs. When the first
side is the shorter one and the second side wins, reading
first-side parity at the second side's **nonprefix** winner
is a separate question. The theorem does not allow internal
prefix-truncated grammar rules.

The literal construction will read short static descriptions
of the path to a **dynamic** point in the first word, using
the second word as marker. This use of the Enderton proof
interface does not supply a Boolean gate bound of (1).

## 1. Three paths

Remove empty children and enlarge $m$ by a constant factor
to cover both node counts. Use the bands of
[the group theorem](ORDINARY-PATH-GROUPS.md) with
$B=\lceil m^{2/5}\rceil$. Each group has at most $B$
nodes, with lengths in $[S,2^B S)$, $S=2^s$ for a
nonnegative multiple $s$ of $B$. Groups are ordered with
children first. A path in $X$ visits each group in one
consecutive part, possibly empty. There are $O(m/B)$
groups. We write "above" for groups of larger indices,
encountered earlier from the root.

Compute the two individual winners as in
[§5 of the group theorem](ORDINARY-PATH-GROUPS.md#5-one-sided-decisions-on-arbitrary-intervals).
Compare only on two hits. Let $x$ be the coordinate in
the first master of its first hit in $[p,q)$. Let $T$
be the prefix winner's coordinate, which is the first
active position of its **whole** second root. The order
we need is that of
\[
                            x,\qquad r=p+T .
\]
In particular $p\le r<q$. Letters at $p,x,r$ will always
refer to the first master. The construction does not
print their full binary coordinates for every job.

For an ordinary whole rule on either side, its canonical
path on a hit follows the first hitting child, with a
preference for the left. All such branches are available
in a single bottom-up gate pass. If $x=p$, it suffices
to test $T=0$ from the first letter of $Y$. Otherwise
the path to $x$ has this form.

1. Follow the path to $p$ up to a fork $k$ where $p$
   goes left.
2. Go right at $k$, then follow the canonical path of
   its right child.

In fact the portion after $p$ partitions into right
siblings along the starting path, in order from inside
out, possibly ending with a prefix of a sibling. If
that prefix hits its winner is the whole sibling's
winner. The one-sided calculation already identifies
$k$, including the lowest common join for $p,q-1$
when its right prefix wins. We also need the visit
and turn bits of $p$ in the **entire group of $k$**,
including any higher ancestors in this group. Use
the path theorem on the original $p$ at this chosen
group, without filtering out ancestors. This additional
call still fits (1). Keep also its recovered local
entry coordinate from §§2 and 4 there, as detailed
in §4 below.

## 2. Reading the path of the shifted marker

A static binary table of length $|X|$ can be read at
$r$ by the [shifted literal construction](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts).
Use the actual second root as the marker template,
and shift it by $p$. Its first active marker is the
one used regardless of later activations, as in the
[prefix argument](ORDINAL-ORIGINS.md#3-cases-with-no-occurrence-rank-bound).
Use the zero-sentinel adjacent XOR of the table for
the first-side flips, and the initial bit as the marker
payload. A pair of nonnegative additive parts for $p$
suffices. The padded words always have equal length.
Outside the prefix hit guard the read is immaterial,
even if the first marker would lie beyond the table.
The same marker grammar with a constant choice of
payload can be used for every job and every table bit.

### Fingerprints and exact agreement

A group trace consists of the visited nodes in the
group, with the actual outgoing direction at each
join, including a direction leading out of the group.
Mark a terminal visit too. Its indicator vector on
these node-direction keys determines the ordered trace,
since nodes occur at most once in strictly decreasing
order. Choose $O(L)$-bit fingerprints by XOR of
one short string per key. They may be chosen collision
free on all the traces used here.

Indeed for a fixed job each first hit ranges over at
most $O(m)$ positions as the mask varies. Only the first
occurrence of a label within the relevant interval can
win. This also bounds the possible positions $r$. Across
all jobs and groups the number of possible traces of
$p,x,r$ is polynomial in $m$. Independent uniform
strings give collision probability $2^{-a}$ for any
two distinct indicator vectors at width $a$, since
one key is in just one vector. A union bound gives
the claimed nonuniform choice. No random error on
any activation input remains.

For each group and each fingerprint bit build one
binary image of the first grammar returning this bit
at every coordinate, for each root. At a join inside
the group complement a child image when indicated
by the key of that turn, then concatenate the images.
Outside the group concatenate them unchanged. Use
the terminal key or zero at a leaf, and keep both
versions of every image by complementation. This
uses $O(mL)$ rules per group. Read all groups at $r$
by the shifted marker above. The many different
tables and calls cost $O((m^2/B)L)$ units in total.

Compute the fingerprints of the $x$ path as follows.
Above the group of $k$ they are those of $p$, supplied
statically for all groups and jobs. In the group of $k$
combine the recovered trace of $p$ above the fork
with the right turn and the local canonical continuation.
One can follow the latter inside the routed group by
scanning its nodes in decreasing order. Below the fork
group use the canonical path of $k$'s right child.
For these latter reads precompute the dynamic canonical
fingerprints of **all** whole nodes in **all** groups
by the same XOR recurrence on the chosen branches.
Misses can have default values. Retrieve by right child
and group using
[sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly),
with $O(m^2/B)$ sources and requests of width $O(L)$.
All case distinctions and reads fit $O((m^2/B)L^3)$
apart from the earlier path and group charges.

If all the fingerprints agree then $x=r$, since full
traces specify paths even in a grammar with repeated
children. Otherwise let $G$ be the **highest** group
where they disagree. The two paths reach the very same
occurrence of an entry node in $G$. Indeed the common
trace above it fixes the next child, or both start at
the root. This also rules out an empty trace in just
one path at the first disagreement.

## 3. Disagreement outside the fork group

If $G$ is above the group of $k$, $x$ and $p$ still
follow the same trace there. Thus $x<r$, because $r$
is not before $p$ and already diverges in this group.

Suppose $G$ is below the group of $k$. From the
common entry in $G$, the $x$ path is now the **first
hit in the entire entry word**. To see this, any earlier
active letter inside that entry would also be earlier
in $k$'s right child, contradicting the canonical path
there. We give a rank test requiring only one more
short field of the shifted marker for each group.

From each possible entry $v$ in $G$ unfold its tree
until exiting $G$. Treat an edge leaving $G$ as an
exit with key (last node, direction), and a terminal
in $G$ as an exit keyed by that terminal. Each exit
accounts for its entire child word or its single
letter. The exit occurrences partition the entry word.
Order the distinct exit keys by their first appearances
from left to right, using one-based ranks. At every
letter let its score be the number of distinct keys
seen up to and **including** its own exit.

The exit of $x$ must be the **first** occurrence of its
key. Otherwise a preceding copy of the same exit word
would also contain an active letter. Its rank equals
the score at $x$. The two paths cannot use the same
exit occurrence, since that would give identical group
traces. Therefore
\[
                 x<r\quad\Longleftrightarrow\quad
           \mathrm{score}(r)\ge \mathrm{rank}(\mathrm{exit}(x)).
                                                                  \tag{2}
\]
All later exit occurrences, including repeats of the
same key, have score at least this rank, and all
earlier ones have strictly smaller score.

### Price of the score

For a fixed entry $v$, do a depth-first, left-before-right
traversal, expanding each node in $G$ at most once.
At an exit, update the number of different keys and
append a constant run of this new score, of the length
of the exit word. At a repeated node of $G$ skip the
expansion and append the current score throughout its
word. This is exact since a previous disjoint expansion
has already seen all keys below it. Thus at most $O(B)$
runs are needed per entry even if there are exponentially
many exits.

For each bit of a score, the required constant runs of
either value have the lengths of original nodes. Two
homomorphic copies of the original grammar supply all
of them. For every group replace its entry nodes by
their score words, using the ordinary joins outside
the group with zero defaults if no entry is visited.
That is, stop at the first entry on each path, just
as in [the path-group table](ORDINARY-PATH-GROUPS.md#1-one-table-per-group-with-a-common-coordinate-system).
The result has length $|X|$ for every request root.
The scores at $r$ for all jobs and groups cost
$O((mB+m^2/B)L)$ units, including all replacements
and the shifted reads. The same tables can supply
entry IDs by constant runs.

The static entry-by-exit rank lists have $O(B^2)$
short fields per group. For $G$ below the fork one
needs the actual exit key of $x$. It is obtained by
following the canonical branches from the common
entry, using the records of $G$. Use a single routed
group fetch per job with the static lists, child
pointers, local slots, dynamic whole-rule branch bits,
and the short lengths for §4. A record uses
$O(B^2 L+B(B+L))$ bits. Sorting the $O(m)$ sources
and requests costs $O(mB^2L^3)$ gates. The scan of
the group and direct local rank lookup cost at most
$O(B^2 L)$ gates per job. This finishes (2).

## 4. Disagreement inside the fork group

In this case all three paths enter $G$ at the same
occurrence $v$. Let $a$ be the local coordinate of
$p$ there. The local coordinate of $r$ is $a+T$.
In particular
\[
                    0\le T<|v|<2^B S.                         \tag{3}
\]
Neither $a$ nor $T$ need be given by full digits.

### The marker's last node and a safe direction

The shifted marker supplies for each group the last
visited node $U$ of the $r$ path, its outgoing turn
if any, and one more bit specifying a direction with
distance at least $S/4$ to the corresponding endpoint
of $U$. Distances are in continuous coordinates with
an exclusive right endpoint. For a terminal choose
right. For an edge leaving $U$ to a child of length
at most $|U|/2$, point to the opposite end of $U$
from that child. For a longer child of length $d$,
direct the first $\lceil d/2\rceil$ letters to the
right, the rest to the left. There is distance at
least $d/2$ even to the indicated end of the child.

These are static binary tables. At a node of the
group use the child's corresponding image for an
internal edge, and a constant run or two runs with
the specified split for an outgoing edge. Terminals
are immediate. Outside the group use ordinary joins,
with defaults on paths avoiding it. All blank powers
for $d$, $\lfloor d/2\rfloor$ and $\lceil d/2\rceil$
cost $O(m)$ together. Copy the
length recurrence with stride two, adding one carry
when both children are odd, and add one on odd
lengths to obtain ceilings. Interpret addition as
concatenation of constant letters. Thus all these
additional shifted reads cost $O((m^2/B)L)$.

### Leading digits of the whole hit

For every node of the second grammar compute a
nonnegative approximation to its first-hit offset
on a hit. Use zero at a terminal or on a miss. At a
join select the left child's value on a left hit,
or add the left length to the right child's value
on a right hit. Keep
$H=B+L+14$ mantissa bits and an $O(L)$-bit exponent,
with zero represented separately. A positive integer
uses its highest $H$ bits or all bits if shorter,
dropping low bits. Use the same rounding for static
left lengths. To add two already stored values,
align to the coarser of the two binary places by
shifting down the finer mantissa, then add and
renormalize on overflow. Exponents are nonnegative,
and a nonzero exponent always has a full-width mantissa.

A stored addition loses at most $2^{2-H}$ times
the sum of its stored operands. Indeed if the common
place is $2^e$ with $e>0$, the larger operand has
size at least $2^{H-1}2^e$ and the two roundings
lose less than or equal to $2\cdot 2^e$ in total.
For $e=0$ only overflow can lose one, and then the
sum is at least $2^H$. A static operand has at most
the same relative loss. Since along one selected
path there are at most $m$ additions and errors are
one-sided, the computed $\widehat T$ satisfies
\[
         0\le T-\widehat T\le (m+1)2^{2-H}T<S/256              \tag{4}
\]
by (3). This computation costs $O(m(B+L)^2)$ gates.
Exponent differences and shifts larger than the
mantissa can be handled by comparison and saturation.
No dependence on the expanded length is hidden in
the mantissa cost.

### Local comparison

Use the [rounded descent of the path theorem](ORDINARY-PATH-GROUPS.md#4-descent-in-the-group)
at $p$, retaining the approximate local coordinate of
the entry **before** shifting towards an endpoint.
Write $w=B+7$ and use grid spacing
$\xi=S\,2^{-(w+L+10)}$. In the stretched case the
approximation $\lfloor a/d_v\rfloor d_v$ there has error less than
$S/128$. In the small case it is exact. Rounding
$d_v$ to the grid before the product adds at most
$2^w\xi$ in the stretched case. In the small case
$d_v=1$ and one must keep that product exact if the
grid is coarser than one. Form the exact small integer
coordinate using $O(B)$ bits and round that **result**
to the grid, with error below $\xi$.

Add $\widehat T$ rounded down to this grid, and move
by $S/8$ in the direction read for $U$. This move
lies on the grid. The true point after the move is
at distance at least $S/8$ from both ends of $U$.
Descend from $v$ in the routed group, comparing with
the rounded left lengths and subtracting on right
turns. At a node above $U$ its chosen child contains
the whole occurrence of $U$. Thus the true point
has margin at least $S/8$ at every such comparison.
The combined errors are bounded by
\[
          S/128+S/256+(2^w+2+m)\xi<S/8 .
\]
This proves all these turns correct. Use the supplied
direction of the **actual outgoing turn** at $U$,
distinct from the displacement sign, or stop there
at a terminal. This recovers the $r$ trace.
Grid quantities, after scaling, use $O(B+L)$ bits.
Conversions use shifts of small mantissas by exponent
differences, clipping outside the promised case.
The scan and conversions fit the preceding group cost.

The $x$ trace at this group was computed in §2.
Compare the first different turn in downward order,
taking left before right. A terminal cannot be the
first difference since the paths begin at the same
occurrence and the preceding turns agree. The order
is therefore exact.

## 5. Costs and scope

The shifted tables for all groups together require
$O((mB+m^2/B)L)$ units. Their short reads, selectors
and canonical path comparisons cost
$O((m^2/B)L^3+mB^2L^3)$. The one-sided computation and
the extra path-group call obey (1) for our choice of $B$.
The exponent in the leading-digit computation uses only
the doubling bound on actual grammar lengths. There is
no table of all depths or of all bit coordinates of
the requested paths. This proves (1).

For parity on an interval-side win use the individual
interval result. For parity from $X$ on a prefix-side
win, use the same shifted marker overlay on the original
flip word of $X$ with zero marker payload, then XOR
the static parity before $p$. This reads the strict
prefix up to $r$ after cancelling the part before $p$.
On a double miss the whole parity is static. For a
suffix pair choose the longer root as $X$ and the shorter
as $Y$, exchanging the tie convention if necessary.
The endpoints are signed additive by the root lengths.

All stages above consist of a bounded number of
literal output layers and ordinary bit circuits in
dependency order. The static images, including the
fingerprints, are chosen externally and share the same
mask ports. Thus the [literal totality argument](LITERAL-PAIR-FORMULAS.md#1-a-finite-list-of-literal-formulas)
charges the stated units. When these outputs suffice
for the [aligned proof reduction](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope),
(1) is below the prior single-row verification charge.
That verification still uses the original local
calculation on the candidate bits. The theorem alone
does not establish an unrestricted proof-length bound.

## 6. Finite checks

Independent AI review checked the path fingerprints,
the first-exit rank test and the two rounded position
calculations. Run [`python -B verify_ordinary_winner_comparison.py`](verify_ordinary_winner_comparison.py).
On the small words the script forms the fingerprint
images explicitly and checks the pruned score tables.
For a noninitial interval winner it compared 5,080
target positions, including 1,314 equalities. The
first differing group was above, at or below the fork
in 1,917, 1,590 and 259 comparisons respectively.
It used arbitrary legal positions for the marker,
accessing the images directly in place of a literal
formula parse. Another 13,800 local traces on long
words passed the rounded descent checks, including
1,204 cases of an unscaled entry on a grid coarser
than one. The replay tests these finite identities.
It does not emit PA files or certify the size bound.
