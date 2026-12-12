# O1 — comparing two internally clipped masters by first exits

Use [the independent suffix problem](INDEPENDENT-SUFFIX-PAIRS.md)
and the [literal proof interface](LITERAL-PAIR-FORMULAS.md).
Both grammars may use arbitrary prefix joins
$X_i=X_{a_i}[:L_i] X_{b_i}$. Let $m\ge2$ bound the
combined rule, label, job and signed addition data as
there, $L=\lceil\log_2(m+2)\rceil$. As in
[the arithmetic progression construction](STRIDED-PATHS.md)
remove empty left pieces by aliasing, retaining unary
prefixes when only the right side is empty. For each
grammar choose any layer size $b$. Write
\[
        C_X=mb+m\lceil m/b\rceil+\sum_g h_g
\]
using the nonnegative length costs of
[the layer test](STRIDED-PATHS.md#4-conditions-on-the-length-data).
Use $C_Y$ for the analogous quantity on the second
grammar. All descriptions have polynomial size, using
direct binary spellings if necessary.

**Theorem.** All hit flags, orders, ties and final
answers with arbitrary flips cost
\[
             O\left((m^{19/10}+m^{1/10}(C_X+C_Y))L^5\right)   \tag{1}
\]
literal units. In particular the square-root layers
with the relative-slack condition in the cited test give
$O(m^{19/10}L^5)$ on two clipped grammars at once.
More generally any fixed power saving on $C_X+C_Y$
below quadratic suffices for a power saving by
[adjusting the groups](#5-prices-and-scope).

No graph of job-path codes, order-preserving approximation
of the cuts, or ordinary grammar of the exact clipped
letter words is assumed. The nonnegative length cost can
still be large. The distinction between ordinary and
signed lengths in this condition matters.

## 1. The exit sequence of a group

For a given orientation write $X$ for the shorter word,
$Y$ for the longer one. It suffices to compare the whole
winner of $X$ to the relative first hit position $T$
on $Y[p:]$, $p=|Y|-|X|$, on two hits. The endpoints
are available by signed operations. Use the true tie
priority in this orientation. The shorter root can also
be a prefix ending at the comparison length, testing
survival by the [whole-hit calculation](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit).

Partition the rules of $X$ in topological order into
consecutive groups of size at most $B=\lceil m^{9/10}\rceil$,
independently of the layers of $C_X$. Use a power of
two for $B$ by rounding up if desired. For an entry
node $v$ in a group follow each branch until it leaves
the group, or ends at a terminal of the group. This
partitions its true word into successive nonempty
**exits**. Each is a prefix of a particular lower
word, or a terminal. A key specifies the word and
retained length, or the terminal ID. Identical keys
give identical letter strings with identical masks.

There are only $O(B)$ keys and an $O(B)$-rule
prefix-truncated grammar for the key sequences of
**all** entries in one group. Treat a reference to
a lower whole word as one exit letter. At a join
take a prefix of the left child's exit sequence
through all its completely retained exits. If the
cut is strictly inside the next exit, append just
one new letter for its shortened prefix. Append the
right sequence. These are at most a constant number
of rules per node. This procedure uses only true
positions and external static choices. A proper
shortening gives another prefix of the same underlying
word even when the previous exit was already shortened.
A letter inside the group cannot be partially retained.
The counts of complete exits may be large. No unsigned
length arithmetic on those counts will be used.

Number slots in the group from $0$ to $B-1$ in rule
order. For each exit occurrence from $v$ let $d$ be
the integer with bits at the slots of all right turns
within the group en route to that exit, **including**
a right edge out of the group. Every position of the
exit has the same code. In one entry these codes are
strictly increasing from left to right. At the first
divergence of two exit paths the earlier exit takes
the left turn, the later the right, and below it all
slot numbers are smaller. Paths to different exits
cannot be proper prefixes of one another.

## 2. A short graph of the first codes and their gaps

At an entry $v$ list the distinct keys by first
appearance and let $d_1<\cdots<d_r$ be their first
codes. We need a static table on $[0,2^B)$ returning
\[
     \operatorname{score}(d)=\#\{j:d_j\le d\},\qquad
     \operatorname{first}(d)=\mathbf1_{\{d_1,\ldots,d_r\}}(d).
\]
Both fields together have $O(L)$ bits. The aim is
$O(B^2 L^3)$ ordinary grammar size across an entire
group. Writing out even just all the first codes for
each entry separately in binary could exceed that price.

### Recording turns on the key grammar

Label the left selection at a join by zero and the
right one by the corresponding power of two. Auxiliary
joins for adjoining a partial letter have zero edge
weights. The partial letter carries the **suffix of
turns** followed from the true left child to the cut
exit, restricted to the group. Its weight is the
corresponding sum of powers of two. Use the precise
path of the last retained letter inside the group.
A direct exit letter needs no such suffix when it
represents an entire lower word reached by an edge.
Use separate letter occurrences for the recorded
suffixes even if the activation key is the same.
A true terminal also has zero weight.

Inductively the sum of edge and final letter weights
is $d$ for every retained exit. Complete left exits
keep their old turns. The partial letter supplies
all turns below the join instead, and a right subtree
adds exactly this join's right turn. On any traversed
path nonzero contributions are disjoint digit sets,
in strictly decreasing significance, allowing a
recorded suffix at the end. There are only $O(B)$
suffixes to prepare at $O(B)$ bits each in the group.

### Deletion sweep with binary trees of digits

For one entry delete keys in order of first appearance
as in [the first-position sweep](FIRST-POSITION-SWEEP.md#1-a-first-occurrence-address-lemma).
Use the key grammar, with **all** copies of a key
deleted together regardless of the recorded suffix.
The selected successor at each join changes at most
once. Follow the left child when its retained prefix
still hits, the right otherwise. Send letters to a
sink by edges carrying their recorded weights. Thus
at successive times the sum from the source to the
sink is exactly $d_1,\ldots,d_r$. Only the path sums
matter, and the sweep's contraction needs $O(BL)$
path concatenations per entry.

Represent an edge by a persistent binary tree on the
fixed $B$ digit slots, padded by zeros to a power of
two if needed. At each subtree keep the sum of its set
powers and the sum of its **unset** powers, both at
their original places. Use the all-zero tree for an
empty contribution. When composing two paths, all
set bits of the first lie above those of the second.
Choose a separating index externally. Take the higher
part from the first tree and the lower from the second.
Only the $O(L)$ ancestors of the separation need new
tree nodes and additions. Empty contributions use
the other tree unchanged. All precomputed suffix trees
and all single-power trees are shared across entries.
The contraction works also on intermediate edges
created on unused paths, since any downward path in
the auxiliary grammar respects the ordering of its
true joins and a terminal suffix ends that path.

For two consecutive codes $d_j<d_{j+1}$ choose the
highest differing bit $h$. Their intervening run has
length
\[
 d_{j+1}-d_j-1
    =\sum_{\substack{i<h\\(d_j)_i=0}}2^i
      +\sum_{\substack{i<h\\(d_{j+1})_i=1}}2^i .
\]
Each sum uses $O(L)$ tree blocks by the stored
complements. The leading length $d_1$ and trailing
length $2^B-1-d_r$ are obtained directly. No signed
subtraction needs to become a string length. For
each bit of the fields concatenate the constant
runs in order, separating them by the single letters
at $d_j$ themselves. There are $O(B)$ entries with
$O(B)$ keys each, so the claimed $O(B^2L^3)$ price
holds, including generation of the constant runs
by replacing one in the addition graph by the
respective bit.

## 3. Reading the correct entry from a clipped root

For one group and one field bit concatenate its tables
in entry order, using slots $1,\ldots,B$ for the
entry IDs, with dummy spaces as needed and a dummy
initial slot zero. Each slot has length $2^B$, so
the dictionary has length $H=(B+1)2^B$. We need its
value at
\[
                        2^B\,\mathrm{ID}(v)+d                 \tag{2}
\]
along the path to an arbitrary position of a full
root of $X$. A path missing the group takes slot
zero. A path entering the group has one contiguous
visit by topological ordering.

Give each true edge into this group from above
weight $2^B$ times the ID of its child. Give each
right edge **from** a node of the group the power of
two of the parent slot used in §1. All other edges
have weight zero. Add a starting offset $a$ of
$2^B$ times the root ID if the root itself is in
the group, and zero otherwise. This computes (2)
as an additive path sum, including a terminal entry.

To reduce to right weights only, let $f_i$ be the
sum on the all-left path from node $i$, zero at
terminals. For an edge $i\to j$ of weight $c_{ij}$
replace the weight by $c_{ij}+f_j-f_i$. The left
weights are zero. Add $H$ to each new right weight,
and use starting offset $a+f_{\rm root}$. The total
is (2) plus $H$ times the number of right turns.
In particular it is a valid address in $m+2$ copies
of the dictionary. Each $f_i$ is zero or one entry
multiple, since all-left paths have no right bits.
All new right weights are nonnegative and at most
$3H$, and their complements in $(m+2)H$ are available
jointly for $O(mL)$ nonnegative additions or less.
For example write the weight as
$(H-f_i)+c_{ij}+f_j$, and the complement as
$(m-1)H+f_i+(H-c_{ij})+(H-f_j)$. Entry multiples,
powers and their complements use shared sums.

Apply [the arithmetic progression table](STRIDED-PATHS.md#2-a-table-that-carries-a-right-turn-sum).
Each bit of each group now has an ordinary image of
every $X$ root at a common stride $J$, and offset
$P+a+f_{\rm root}$ on that root. The stride and $P$
depend only on the original true lengths, layers and
base table length $(m+2)H$, the same for every group
and bit. Indeed at each layer the dictionary length
is the previous stride times the sum of the earlier
word lengths. The cost beyond §2 is $O(C_X+mL)$ per
group and bit. The chosen $b$ in $C_X$ need not have
any relationship to $B$.

Use [the scaled lookup](STRIDED-PATHS.md#3-eliminating-the-static-mask-numbers)
on $Y[p:]$ for all these images at the actual relative
hit position $T$. Every required offset is nonnegative
and the address is valid because $T<|X|$ on the hit
branch. This computes all scores and first bits at $T$,
including when the marker arises from an exceptional
right sibling. Initial-letter wins use the same static
images at position zero.

## 4. Comparing without any long position digits

Compute the whole hit and chosen branches for $X$
by [the sampled boundary proof](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit).
Include the hit flags of all distinct exit keys,
which are prefixes of lower words or terminals.
There are $O(m)$ such tests overall, one possible
new proper prefix per original cut, and the flags
need no arithmetic description of those prefix
lengths. For every entry $v$ use a priority scan on
its first-key list to obtain the rank $j_v$ of the
first hitting key if $v$ hits. On a whole hit this
rank's **first occurrence** necessarily contains
the true winner inside $v$. Indeed all occurrences
of any one key have identical activation behavior.

For each group and root compute whether its canonical
first-hit path enters the group, and the rank at that
entry. At a node in the group use its own rank. At a
node above the group copy the selected child's result,
with defaults below the group and on a miss. This
is valid even with cuts, since a first hit in a
surviving left prefix is the first hit in the whole
left child. In particular the true winner from every
visited node agrees with the canonical continuation
there, including after a partial exit.

Compare only on two hits. Scan the groups from larger
indices downwards, skipping groups not visited by the
canonical path. As long as every group so far agrees,
the paths to the first winner and to $T$ have the same
entry into the next visited group. At this entry $v$
use the fields at $T$ from §3.

* If the first bit is set and the score is $j_v$, the
  two paths follow the same exit occurrence. Continue.
* Otherwise the canonical winner precedes $T$ exactly
  when the score is at least $j_v$.

For the second assertion all earlier occurrences
have code below $d_{j_v}$ and all later ones above.
Equality to that code would have passed the first
test. The first case fixes the entire local path
since exit codes at one entry are strictly ordered.
Therefore even a missed group cannot be the first
place of disagreement between visits. If no difference
appears the paths agree down to a common terminal,
which is an exact tie.

Use [both parity orientations](STRIDED-PATHS.md#3-eliminating-the-static-mask-numbers)
with the original first word's strict parity at
the winning position. The same lookup theorem works
for a clipped table grammar and a clipped source.
Apply the actual tie and double-miss conventions.
Return the individual payloads from the whole-hit and
interval-hit computations. This covers empty suffixes
by the zero-answer convention.

## 5. Prices and scope

There are $O(m/B)$ groups. Their dictionary and
routing costs in §§2–4, including the $O(m)$ hit
tests, are
\[
 O\left(\left[mB+(m/B)(C_X+m)+m^{3/2}\right]L^4\right).
\]
In particular the full $B^2$ charge per group is
affordable. There are $O((m/B)L)$ image bits per job.
The marker construction on $Y$ in §3 costs
$O((m^{19/10}+C_Y)L^4)$ beyond the supplied images,
by the scaled lookup proof. Its original group size
for locating the fork is of order $m^{3/10}$.
Its budget permits $O(m^{3/20}L)$ image bits per
job, so the choice $B=\lceil m^{9/10}\rceil$ fits.
These costs, the extra parity calls and the exchanged
orientation yield (1). For $C_X+C_Y=O(m^{2-\xi})$
with fixed $\xi>0$ take $m/B$ of order
$m^{\min(\xi/2,1/10)}$. Every exponent is then
strictly below two.

In [the aligned application](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope)
one must impose the length condition on the actual
batches used there, including the adjacent-letter
transformations. Under the earlier PA assumptions the
one-row term remains $O(m^{79/40}L^3)$ in written
characters, and (1) requires one further $O(L)$
identifier factor. This gives the one-row order in
the stated square-root and slack case. It is a
classical proof-cost argument. There is no general
power bound here for the nonnegative graphs, no
construction of actual complete arithmetic proof
files, and no sharp joint estimate for $F(k,n)$.

## 6. Finite checks

Run `python -B verify_clipped_exit_order.py` with assertions.
The replay constructs weighted key grammars, uses the
deletion contraction on them and checks first codes,
gap lengths, right-only weights and comparisons against
expanded paths. It tested 9,070 first codes, 993 proper
exit shortenings and 6,496 orders, including 906
comparisons where equality of scores alone would give
the wrong continuation. The complementary
`verify_strided_paths.py` replay checks the table
stride and padding. These are local finite checks.
