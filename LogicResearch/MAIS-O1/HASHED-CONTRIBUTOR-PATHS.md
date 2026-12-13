# O1 — locating a winning fork by comparing endpoint paths

Use the [cut-suffix locator](CUT-SUFFIX-LOCATOR.md) setting.
Let $m\ge 2$ bound the number of rules, jobs, activation labels
and signed addition nodes, increasing it by a constant factor
if necessary. Put $L=\lceil\log_2(m+2)\rceil$. The grammar
has joins $Y_i=Y_{a_i}[:L_i]Y_{b_i}$ in children-first order.
Eliminate empty left prefixes by aliasing and allow an empty
right child. Terminals are letters or empty. Requests are
static intervals $Y_v[p:q]$. Use the common signed graph
for the cuts and starts. The ends may be arbitrary static
choices. Each label has one common arbitrary activation bit,
and the payload belongs to the occurrence. Ignore blanks.

**Theorem.** In the [literal formula model](LITERAL-PAIR-FORMULAS.md)
the hit flags, first winning labels and payloads, winning
contributing turns $k$ and their next larger contributors
$h$ (or absence flags) cost
\[
                       O(m^{5/3}L^4)
\]
units jointly. There are separate initial-letter and miss
cases. The number of interleaved literal and ordinary
stages is bounded. This theorem does not return the wide
coordinate of the winner. Applying it to the
[paired comparison](TRIE-FORK-OFFSETS.md) still requires
the offset and image calculations there.

Two facts reduce the price. The same traversal supplies a
whole list of prefix flags at a cut. The next lower contributor
can be recovered on *each* prospective path using only one
longest common prefix search. All those searches can run in
parallel, even at slots that are never true contributors.

## 1. Prefix flags by unwinding the boundary path

Take a power of two $b\asymp m^{1/3}$ and $D=b^2$.
For a nonempty job follow the path to $p$. Its
[contributing left turns](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns)
supply nonempty prefixes of right siblings in increasing
rule order, immediately after the initial letter. At an
occurrence with absolute origin $o_i$ write $B_i=o_i+L_i$.
Contribution means $p<B_i<e_i$ where $e_i$ is the exclusive
surviving end, initially $q$. Descending left replaces $e_i$
by $\min(e_i,B_i)$, descending right preserves it. A piece
has the prefix hit flag of $Y_{b_i}[:e_i-B_i]$ at its turn.

At each join $h$ take the path in $Y_{a_h}$ to position
$L_h-1$. If $k<h$ are consecutive contributors, this path
turns right at $k$ and the prefix needed there ends just
after that path's endpoint in $Y_{b_k}$. Indeed $p$ and
$B_h-1$ make identical intervening choices after $h$ until
the left turn of $p$ and right turn of $B_h-1$ at $k$.
An intervening left turn must have cut at least $B_h$.

For **all** $h-k\le D$ compute the corresponding flags
as follows. For each $h$, descend that one boundary path
while the current join has index at least $h-D$, then
stop at the first lower index or terminal. At the stop
ask one static prefix query through the endpoint in this
remaining word. In the reverse traversal keep the hit flag
of the current prefix. A left descent preserves that flag.
At a right descent through $k$ record the current flag as
$F(k,h)$, then OR it with the fixed left-piece hit flag at
$k$. This gives the required prefix flag in the parent.
Only $O(mD)$ gates and records are needed beyond $O(m)$
prefix requests. Store false for unused pairs. The same
paths supply the right-turn indicators used in §3.

The gaps $h-k>D$ have at most $O(m/D)$ incidences per job
by the sum of successive differences. Give them job-specific
prefix requests. Also include one for the largest contributor
in each job, which can have no partner. These and the
preceding requests cost
\[
                O(m\sqrt{m+m^2/D}\,L)=O(m^{5/3}L)
\]
by the [prefix circuit](PREFIX-UNION-DECISIONS.md#1-a-circuit-lemma-with-dependencies).
All query endpoints here only choose static wires. In
particular we need no long arithmetic fields per near pair.

## 2. Bracketing and reading a short block

Use [the sampled suffix brackets](CUT-SUFFIX-LOCATOR.md#1-bracketing-a-first-hit)
with the new $b,D$. For completeness select $O((m/b)L)$
rule indices meeting every length-$b$ window of consecutive
contributors in every request. Each window has distinct
indices. Sampling at rate $\min(1,6\ln(m+2)/b)$ and allowing
twice the expected size suffices by the union bound over
$O(m^2)$ windows. Start a block at every selected contributor
and include the initial nonempty block if needed. Each block
has at most $b$ indices.

The part of the job strictly before a selected contributor
$h$ is a suffix of the fixed word $Y_{a_h}[:L_h]$. At this
cut list distinct labels by last occurrence from right to
left and take cumulative ORs. Each required suffix hit uses
one such value. This costs $O(m^2 L/b)$ across the selected
indices. Include the whole request flag at the last boundary,
using [static interval unions](STATIC-INTERVAL-UNIONS.md)
in $O(m^{5/3}L)$ gates. After handling an empty request,
a miss or an active initial letter separately, the first
block with true end flag contains the winning piece.

Store each nonempty block's lowest and highest indices
$\ell,H$, the true prefix flag for $H$ from §1, and the next
larger contributor after $H$ or its absence. The number of
blocks across all jobs is $O(m(1+(m/b)L))$. A priority scan
and selection with short fields fit the theorem. For a long
block with $H-\ell+1>D$ retain all at most $b$ contributors
with their individual flags and partners. Block spans in a
job are disjoint, so there are only $O(m^2/D)$ long blocks
in total. Priority on these explicit lists costs
$O((m^2/D)bL)$ gates.

A selected short block lies in the window of $2D$ indices
beginning at $D\lfloor\ell/D\rfloor$, using zero-based rule
indices. Retrieve the right-turn bits of the path to $p$
in these two aligned groups, with zero for left or unvisited.
Use the [shared group marker](TWO-GROUP-FORKS.md#2-locating-the-winner-using-the-large-groups)
and the [boundary-leaf charge](BOUNDARY-LEAF-CHARGE.md).
The price is
\[
                    O((m^{5/3}+m(D+m/D))L^3).
\]
The two group IDs are determined by $\ell$. Dummy indices
can pad the last group. Write $d_i$ for the resulting
right-turn indicators of this job. They depend only on its
static path. The choice of window can depend on activations.

## 3. Recovering all links in the selected block

For a prospective join $h$ in $(\ell,H]$ let $e_{h,i}$
be the right-turn indicator at $i$ of the boundary path
from §1, zero for an unvisited rule. Compare
\[
        d_{h-1},\ldots,d_\ell
        \quad\text{with}\quad
        e_{h,h-1},\ldots,e_{h,\ell}.
\]
For a **true** contributor $h>\ell$ the first mismatch is
exactly its next lower contributor $k$ in this block.
Before the mismatch the two paths visit the same nodes,
as proved in §1. Other intervening slots are zero in both
strings. At the mismatch the two bits are zero and one.
This also explains why there is no need to encode visits
separately. Equality of a cut with the current end produces
two left turns and is harmless.

### Collision-free tests on the finite set of paths

Fix integer weights $w_i$ from $[0,2^{5L})$ for the global
rule slots so that in every job for every $h$ and
$\max(0,h-D)\le a\le h$, equality of the two sums
\[
       \sum_{a\le i<h} w_i d_i,\qquad
       \sum_{a\le i<h} w_i e_{h,i}
\]
is equivalent to equality of the corresponding substrings.
For this choice use the job's **whole** static path to $p$,
whether or not it visits $h$. Independent uniform weights
miss an unequal comparison with probability at most
$2^{-5L}$ by conditioning on all but one differing slot.
There are at most $m^2(m+1)$ comparisons. Hence suitable
weights exist and can be chosen externally. Integer sums
need $O(L)$ bits without modular reduction. No promise is
needed on words other than the stated paths.

Store one array of cumulative sums per $h$ on its at most
$D$ lower slots. All such arrays use $O(mDL)$ bits. In a
selected window compute the analogous cumulative sums of
$w_i d_i$ once, routing the $2D$ weights for that window.
For example form requests by the computed absolute slot
indices and use [sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly).
There are $O(mD)$ requests over all jobs, with short keys
and values. All prefix sums for a window require just
$O(DL)$ gates.

Compute the longest agreeing prefix independently for **all**
prospective $h$. Start with length zero. In decreasing
powers of two through $D$, add the power when the enlarged
length fits $h-\ell$ and the corresponding sums agree.
The test is monotone by the weight choice, and each sum
uses two cumulative values. In one round retrieve all
required values together by sorting, with keys consisting
of the job and window slot, or of $h$ and the absolute
boundary index. There are $O(mD)$ static records and
requests per round. Use in-range defaults on unused slots
or invalid candidate lengths. A sorting network with
$O(N\log^2(N+2))$ comparators, $O(L)$ bits per item, and
the forward and reverse routing of equal keys costs
$O(mDL^3)$ gates per round for $N=O(mD)$. The $O(L)$
rounds therefore fit $O(mDL^4)$. This is a single ordinary
circuit following the path-bit reads.

For agreed length $s<h-\ell$ take $k=h-1-s$. Set the link
from $h$ to $k$ if the mismatched bits have the prescribed
order and $k$ is a join, and otherwise use a sentinel.
Use the sentinel also at $\ell$, at nonjoins and on a
complete agreement. Route the required bits and flags
$F(k,h)$ in one more batch. Every nonsentinel link decreases
the rule number. Only links on the chain from $H$ matter,
and they are all correct by the mismatch argument.

### Selecting the winning edge

A link from $h$ to $k$ carries $(k,h)$ if $F(k,h)$ is true
and a missing value otherwise. At each slot store the
destination and the least hit pair by first coordinate
along that one edge. Give the sentinel a missing self-loop.
To double the number of edges covered, fetch the same two
fields at the current destination, keep the lesser hit
and take the fetched destination. One routing round
suffices for each doubling, using keys of job and absolute
slot. After $O(L)$ doublings the record at $H$ covers
its whole chain. Compare with the separate top record at
$H$ from §2. The least hitting index is the winning fork,
and its partner is returned as well. The extra routing and
doublings fit $O(mDL^4)$.

Finally retrieve the first label and its actual payload in
the **whole** right child of that fork via the
[whole-stream calculation](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit).
The hit survives its prefix because that prefix hits.
Selecting by fork ID and handling the separate branches
use only short fields. The costs in §§1–3 give the theorem.

All path comparisons and the sampling are external arguments
for correct wiring. For every assignment of the common
activation bits, the selected window on each used branch is
one of those already covered by the weight choice. The
literal interface needs total gate and formula evaluations
and the original one-row implication, with the same guards
as in the [signed assembly](SIGNED-SUFFIX-BOUND.md#3-from-the-jobs-to-a-proof-length-estimate).
There is no additional arithmetic proof of collision freedom
and no verification of sampled sets by PA.

## 4. Finite checks

Run `python -B verify_hashed_contributor_paths.py`. The
[replay](verify_hashed_contributor_paths.py) checks unwinding
at every near boundary, comparing weighted sums against true
path comparisons, recovering the whole selected chain, doubling
and the final label, payload and partner. One run checked
47,113 hash tests and 53,358 winning forks, with 2,053 short
blocks crossing an aligned boundary and 3,638 long blocks.
The small-instance samples are filled to cover any missed
windows. The replay does not test the asymptotic sampling
argument, circuit sizes or PA proof files.
