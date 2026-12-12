# O1 — joint first winners in short windows of very long streams

Use the [independent suffix pairs](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem)
with $O(m)$ original rules, labels and jobs. The result
works also on pairs of static equal-length intervals.
Prefix cuts and requests can be arbitrary for this
combinatorial result. It returns both output bits,
including the parity correction at a second-side winner.

In each job choose disjoint nonempty windows of aligned
coordinates, in physical order. Require that they include
the first occurrence of every possible activation label
in the merged job. Count a constant true event as a label.
Never-active positions need none. Gaps can have arbitrary
flips and repeated occurrences. Window choices are static
and independent of the input assignment. Discard windows
containing no first occurrences, so there are at most
$O(m^2)$ windows in all. For each retained window $w$ of
width $d_w$ put
\[
          s_w=\lceil\log_2 d_w\rceil,\quad
          H=1+\max(\{0\}\cup\{s_w\}),\quad
          J=\sum_w(1+s_w).
\]
Here $H=O(m)$ by the doubling bound on stream lengths.

**Theorem.** The joint circuit cost is
\[
                  O((mH^2+J)\log^3(m+2)).                   \tag{1}
\]
In particular taking at most one window per job gives
$O(m(1+\log_2 D)^2\log^3(m+2))$ gates when the maximum
aligned length is $D\ge1$. This is a polylogarithmic
factor over linear for polynomial $D$, even when roots
are exponentially longer. There is no restriction on
recency, density, runs or the pattern of flips.

## 1. Small factors at a split

For each original join $i$ with word $X_i=X_a[:L_i]X_b$
and each $0\le s<H$ keep a word
\[
        V_{i,s}=X_i[\max(0,L_i-2^s):\min(|X_i|,L_i+2^s)].
\]
Keep original terminals at each level as well.
Every nonempty factor of any original word of length
at most $2^s$ (the bound is on the factor) is an interval
of some level-$s$ word. Descend while the factor is wholly
in one child, using the actual surviving range. Reaching
a terminal suffices. If descent stops at a split, the
factor straddles it and both pieces fit the indicated
window. This descent is entirely external.

Level zero has at most two letters per word. At level
$s>0$ divide the two sides of $V_{i,s}$ separately into
at most two pieces each of length at most $2^{s-1}$.
By the preceding fact each nonempty piece is an interval
of some level-$(s-1)$ word. Use one such link for a
singleton terminal at a positive level too. Every word
thus concatenates at most four slices of the preceding
level. There are $O(m)$ words and links per level. Both
sides of a requested window $w$ are likewise static slices
of level-$s_w$ words. All representations use short local
coordinates independently of the original positions.

## 2. Counting partial states under nested clipping

A state is a nonempty static interval in one level word.
Take as seeds the two initial states per window and each
link's full target slice in its child. To decompose a state,
intersect it with the at most four link pieces of the
current word. Use the corresponding child states of the
nonempty intersections, in order, sharing identical states.
At level zero inspect the at most two letters directly.

The total number of distinct states is
\[
                         O(mH^2+J).                           \tag{2}
\]
One must allow for new boundaries introduced by slicing.
For example, if one side of a partial interval reaches
the end of a link, that endpoint can be strictly internal
in the child and can later produce another partial piece.

Here is a global count. For a link putting a child slice
$[\lambda,\lambda+t)$ at parent position $r$, the coordinate
map to the child is $x\mapsto x-r+\lambda$. A descent
translates the incoming interval and intersects it with
the full target slice. Thus at the end of a descent the
state interval is exactly the intersection of the initial
seed and all traversed target slices, each translated to
the final coordinates. Choose a source attaining the largest
left endpoint and one attaining the smallest right endpoint.
Restart the descent at the **earlier** of those two sources
in the path, taking its entire seed. Removing constraints
before this source leaves the final interval unchanged,
since both binding endpoints are retained. Every step of
this restart is legal since the final intersection contains
a letter.

The resulting interval includes the translated first or
last letter of the restart seed, according to which bound
it supplies. That letter has a unique path through the
partition at each level. Thus every state occurs on one of
the two boundary paths of some full seed, counting even
paths through whole links. Each seed at level $s$ costs
at most $2(s+1)$ in this count. There are $O(m)$ link
seeds per level, and window seeds contribute $O(J)$.
This proves (2) with all clipping included.

Build a hit bit for every state bottom up, OR-ing its
child hits. On a hit store the index of the first hitting
link and the corresponding child state ID. Store the word
ID as well. At level zero give the local coordinate in the
word and the payload of the first hit. Defaults suffice
on misses. All IDs have $O(\log(m+2))$ bits by (2), so
building the tables fits (1).

## 3. Reading just the winning windows

At each job choose the first window with a hit on either
side, if any. Scan its initial flags with a short selected
record containing the level, the two state IDs and hit bits,
the window ID and the static first-side parity before its
start. A discarded position cannot be the first active
letter since the same label has an earlier occurrence in
a retained window. Return a false hit and the original full
parity on a miss.

Locate the first active letter on each hitting side of
the selected window. Use a descending sweep of levels
with $O(m)$ query slots at each level. A job enters
at its selected level and uses dummy reads above it.
Use [sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly)
with one source per address. For $N$ sources and queries
in total at a level and record width $b$ including IDs,
$O(N b\log^2(N+2))$ gates suffice. Dummies can have a
dedicated source. Multiple jobs can read one record.

Use **separate tables** for the following.

* A state read gives its short record as in §2. Across
  the levels there are $O(mH^2+J)$ short sources and
  $O(mH)$ queries.
* At level $s$, every word stores the shifts $r-\lambda$
  of its at most four links. These need $O(s+1)$ bits
  each with sign. Read by the word ID, then select by
  link number. A separate initial table keyed by window
  ID at its starting level stores the left endpoints of
  both starting slices in their level words. All these
  wide reads have $O(m)$ word sources and $O(m)$ queries
  per level plus the window sources, each only at its
  own starting level. Their total width including IDs
  is $O((mH^2+J)\log(m+2))$.

For each hitting side start a signed accumulator at
minus its initial left endpoint. Add the selected shift
at each descent and the final level-zero letter coordinate.
This gives the position relative to the common window
start. Indeed each child coordinate plus the shift is
the parent coordinate even under partial intersection.
All sums fit $O(H)$ bits, as the shift bounds form a
geometric series. This arithmetic costs $O(mH^2)$.
Compare the two positions when both hit, giving the
first side priority on equality. Retain the winning
coordinate and payload.

## 4. The parity query

Make another descending sweep at the winning coordinate,
this time in the first word regardless of which side won.
Add the first starting slice's left endpoint and XOR the
static parity of the word before that endpoint, converting
a prefix query on the slice into one on the word. For a
level word $W$ write $P_W(x)$ for the parity of letters
strictly before $x$. If the link covering $x$ uses child
$U$ as above then
\[
 P_W(x)=P_W(r)\ \mathrm{XOR}\ P_U(\lambda)\
                     \mathrm{XOR}\ P_U(x-r+\lambda).
\]
Use the link with $r\le x<r+t$. Its two constant parities,
starts, ends and child ID fit the same wide word table.
Level zero is direct. Apply also the static parity before
the window from §3 and XOR with the winning payload.
In particular a first-side flip at the winning position
is never counted. The sweep has the same wide read and
arithmetic costs. This proves (1).

## 5. Consequences and limits

Under the [aligned conversion hypotheses](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope),
with $L=\log_2(m+2)$, the resulting charge in written
symbols is
\[
              O(m^{79/40}L^3+(mH^2+J)L^4).
\]
The chosen covers must apply to all the required batches.
For example, even with unrestricted original lengths, if
all first occurrences per job fit a constant number of
windows of width at most $2^{m^{1/2-\delta}}$ for fixed
$0<\delta<1/2$, this gives a power saving. No new PA
claims about layer tables are used. The original single
row is still verified under the circuit laws.

The cover can also use many short windows along with
a few long ones. For singleton windows $J$ can be
quadratic. A single window across the entire job can
have $H$ of order $m$. We have no universal power saving
from (1). The [binary column family](BINARY-COLUMN-SUFFIXES.md)
shows why arbitrary unpriced long cuts require care.

## 6. Checks

Independent AI review checked the split windows, global
boundary count under clipping, coordinate shifts, parity
and the separate read costs. The [finite replay](verify_window_suffix_pairs.py)
uses one maximum level per batch and an extra top link
for each requested slice. Run
`python -B verify_window_suffix_pairs.py`. It compared
9,216 job-mask outputs with literal scans, including 4,372
ties and 1,639 misses. All 3,076 constructed search states
were found on the full seeds' boundary paths. It checks
sorting-based reads and signed shifts. It does not test
variable starting levels within one batch, generate PA
proofs or establish the size bound by experiment.
