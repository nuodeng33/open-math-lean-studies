# O1 — recovering cross-stream parity from sparse occurrence addresses

Use the [ordinary interval pair model](NEAR-DYADIC-SHIFT-OBSTRUCTION.md)
with arbitrary first-side flips, a shared activation mask
and $O(m)$ rules, labels and jobs. In this note the
starts $p_X,p_Y$ and ends $q_X,q_Y$ have one joint
signed addition graph of size $O(m)$. In particular,
true root suffix alignments of ordinary words meet this
address condition. Put $L=\lceil\log_2(m+2)\rceil$.
The additional proof resource here is the
[literal formula interface](LITERAL-PAIR-FORMULAS.md).

## 1. Addresses of selected rule occurrences

In any ordinary concatenation grammar with $O(m)$ rules,
a request names an actual occurrence of a grammar node
in the unrolled tree of a specified root. It asks for
the zero-based starting position of that occurrence in
the root. Empty children are removed. Count occurrences
of the **same node**, not all occurrences of the same
word. Assume each requested occurrence ranks at most
$R$ counting from the left or from the right among
occurrences of that node in the root. The direction may
vary from request to request.

**Lemma.** Given $Q=O(m^2)$ such requests, all their
answers together have a nonnegative addition graph of
size
\[
                O(m+Q s + (m^2 R/s)L),\qquad 1\le s\le m.     \tag{1}
\]
There is no dependence on the lengths of the answers.
All choices in this lemma are made externally.

Use lengths of the original nodes by the addition
recurrences. At a single pivot node list the positions
of the first $R$ occurrences of **each** node below or
at the pivot. To do so traverse the unrolling in preorder,
left to right. Whenever a node has already been expanded
$R$ times, skip its subtree at this visit. Otherwise
record the current origin and continue, adding the
whole left length to obtain the right origin. The left
origin is unchanged. There are $O(mR)$ recorded visits
and at most two children inspected per recorded visit.

No required occurrence is missed. On its path every
ancestor is among the first $R$ copies of its own node.
Otherwise $R$ earlier disjoint ancestor copies each
contain the requested descendant at the very same
relative location in the tree. They precede this
occurrence. Acyclicity ensures that equal-node copies
are disjoint. The reverse visitation order of children
gives the last $R$ occurrences at the same cost, using
the same nonnegative origin calculation.

Choose $O((m/s)L)$ pivots meeting the first $s$ nodes
starting at the root of every requested path with at
least $s$ nodes. This uses sampling at rate
$\min(1,6\ln(m+2)/s)$, the union bound on $Q$ paths
and twice the expected size. On each request follow
at most $s$ steps explicitly up to a pivot or all
the way to the occurrence. Inside a reached pivot
the relative rank in the requested direction can
only decrease. Use the corresponding precomputed
relative position. Addition to the pivot origin
proves (1). The lemma also allows an arbitrary request
on a path of length at most $s$, without a rank bound
for it.

## 2. Applying the addresses to first-hit comparisons

Let $H$ be the sum over all edges of both grammars
of $\log_2(\text{parent length}/\text{child length})$.
First suppose $H=O(m)$. Use the [two threshold partitions](NEAR-DYADIC-SHIFT-OBSTRUCTION.md#4-two-arbitrary-length-partitions-for-periodic-flips)
with $4t<T\le m$. This gives a fine exponent in
$[t,2t]$ and a coarse exponent $u\in[T,2T]$.
On both sides keep the at most two partial blocks
and only the first complete block of each type fully
inside the interval at each scale. These occurrences
retain their actual coordinates. Across the jobs the
coarse retained count is $Q=O(m^2/T)$.

The ordinary gates in that construction through
**comparison** do not need the periodicity condition.
The same two scans identify the same first event on
each side, once in its fine block and once in its
coarse block. The coarse origin modulo four times the
fine length threshold and the difference of the two
local offsets give the fine origin to this modulus.
Ranks suffice on disjoint fine blocks, and the residue
of the difference gives the exact shift when they
intersect. This gives both winner flags with ties
resolved, payloads and the IDs of the winning coarse
records, at total gate cost
\[
                   O((mT^2+m^2t/T+m^2/t)L^3).                \tag{2}
\]
On a first-side win one can already get its strict
prefix parity by the same short-window calculation
in the selected first-side block, correcting for the
original parity at the block start. The missing
information is on a **second-side** win, when the
corresponding first-side block need not have been
retained at all.

Assume that every retained **complete second-side
coarse block** satisfies §1 at rank $R$, with the
option of either direction or a short path. There
is no analogous rank hypothesis on the first side.
Then for $1\le R\le T$ the additional cost in literal
proof units is
\[
                     O(m^2\sqrt{R/T}\ L + m T^2 L^3).         \tag{3}
\]
In particular with $T$ of order $m^{2/5}$, $t$ of order
$m^{1/5}$ and $R=O(1)$ this is $O(m^{9/5} L^3)$
including (2). A fixed power saving remains available
for $R=O(m^{1/2-\delta})$ with any fixed $0<\delta<1/2$
by taking $T$ of order $m^{1/2-\delta/2}$ and $t$ of
order $\sqrt T$. The condition involves the actual
choice of coarse threshold. It suffices to have the
rank bound at any such threshold with the stated
crossing count.

To see (3), take $s=\lceil\sqrt{RT}\rceil$ in (1).
For each record let $a$ be its absolute start inside
the original second root, using just the retained part
on a clipped boundary block. The complete records'
$a$ are now available at the first cost of (3).
A partial record touching the left endpoint starts
at $p_Y$, including one that contains the entire
interval. A partial touching only the right endpoint
starts at $q_Y$ minus its supplied length, even if
all preceding blocks are complete.

For clarity, all these partial records can indeed be
supplied jointly as **ordinary grammar roots** at
$O(mT^2)$ rule cost. Apply the [local window representation](WINDOW-SUFFIX-PAIRS.md#1-small-factors-at-a-split)
with one window per partial record, of length at most
$2^u$. Its [global state count](WINDOW-SUFFIX-PAIRS.md#2-counting-partial-states-under-nested-clipping)
is $O(mu^2)$ since there are only $O(m)$ such records.
Each static state spells the concatenation of its at
most four child intersections, with a literal word
of length at most two at level zero. Decreasing levels
give an acyclic ordinary concatenation grammar. The
lengths follow by the same additions. This argument
is needed only for partial records. A complete record
uses the original rule directly.

For each retained second-side record with word $V$
prepare a shifted letter query at offset
\[
                         p_X+a-p_Y                             \tag{4}
\]
in the original first master. Use the original
first master with its flips unchanged and all activations
disabled as the first word before padding. The template
is $V$ itself, using its actual shared activation bits
and zero payloads. The [shifted letter construction](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts)
applies directly with that first word: its strict prefix
parity is already the desired table value. It uses
only the **first** active marker. Thus multiple
active markers are allowed if the answer is used on
a hit, and its output on a miss can be ignored.
Whenever the template hits, (4) plus the first local
hit position is in range by the original alignment.
Use nonnegative pairs for (4) and the two blank pads
of the cited construction.

This gives one bit per coarse record at linear
additional cost in the joint sizes of the words,
shifts and records. Select the bit at the actual
winning second-side record by the earlier priority
scan. XOR the static first-side parity before $p_X$
and the second winner's payload. A first-side flip
at the simultaneous coordinate is excluded, as
required. A double miss uses the static whole parity.
All overlays use a bounded number of stages, with
the intermediate bit vector charged once per slot
as in the [literal totality proof](LITERAL-PAIR-FORMULAS.md#1-a-finite-list-of-literal-formulas).
This proves (3).

## 3. Cases with no occurrence-rank bound

If each second interval is a **prefix of its original
root**, use that entire root as the second template
at offset $p_X$. Whenever the prefix has a hit it is
the first hit of the whole template. Ignore the answer
otherwise. Thus the additional cost beyond (2) is just
$O(m)$ literal units, and no rank assumption is needed.
In a right-aligned suffix job this applies whenever
the first root is at least as long as the second.
It also covers the two-period family in
[the counting obstruction](NEAR-DYADIC-SHIFT-OBSTRUCTION.md#5-independent-bits-from-two-nearby-periods)
**when** the selected shifts are supplied in a joint
linear addition graph. The unpriced arbitrary shifts
of its lower bound need not have that property.

More generally the same simple part works if after
dropping the rank-restricted and partial records, the
remaining second-side candidate positions are covered
by ordinary words in which their first possible hits
occur at the correct aligned shifts. One must actually
justify this first-hit property and the joint size of
the required shifts. In an arbitrary suffix the first
activation of the whole word may precede the start of
the requested interval. A block can also have many
earlier **and** later copies in the master.

The [conditional aligned conversion](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope)
therefore incurs only its existing one-row order
$O(m^{79/40}L^3)$ in written symbols if these estimates
in units fit its one-row budget. For example this holds
in the $H=O(m),R=O(1)$ case just proved. The passage uses
the literal output interface on all candidate inputs and
verifies the original local equations, with the same PA
assumptions as there. No such rank, span or ordinary
master condition has been proved for the general
prefix-truncated problem.

## 4. Finite checks

Independent AI review checked the two directions of
the traversal, sampling costs and shifted markers.
Run `python -B verify_ordinal_origins.py`. The
[finite replay](verify_ordinal_origins.py) tested 13,220
ranked occurrences at randomly chosen intermediate
pivots, with 203,544 pruned visits in these repeated
traversals. It parsed the literal overlays at 3,214
hits, including 2,023 with multiple active markers,
and 1,026 misses. The gate and proof estimates are
analytic. This does not generate PA files.
