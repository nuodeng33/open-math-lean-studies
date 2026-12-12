# O1 — using the binary masks of static right turns

Use [independent activations](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem)
and [literal proof units](LITERAL-PAIR-FORMULAS.md).
An ordinary first prefix $X[:q-p]$ faces an arbitrary
interval $Y[p:q]$ of an internally clipped grammar
$Y_i=Y_{a_i}[:L_i]Y_{b_i}$. The size $m$ bounds the
rules, labels, jobs and joint signed addition graph for
lengths, cuts and endpoints. Use children-first indexing
starting at zero, pad when needed and write
$L=\lceil\log_2(m+2)\rceil$.

Form groups of $B$ consecutive indices, with $B$ a power
of two of order $m^{3/10}$. In a binary address put one
digit for each rule, least significant first in rule order,
and insert $\log_2 B$ spare zero digits after each group.
For each nonempty job form the **static** number $d$ with
a one exactly at the joins where the true path to $p$
in $Y$ turns right. This is independent of all activation
bits. Let $P$ be the size of a joint signed addition graph
from zero and one for these $O(m)$ numbers.

**Theorem.** All answers including order, ties and first-side
flips cost
\[
                         O((m^{19/10}+P)L^4)                  \tag{1}
\]
literal units. There is no bound on the number of left
turns, contributing intervals, repeats, distinct endpoints,
or internal clips. A power saving on $P$ suffices. For
example $P=O(m+R)$ when there are $R$ right turns in total,
by precomputing powers of two. Long runs of ones **within**
groups cost only two powers per run using differences.
The number of such runs can be subquadratic by a power
even when both left and right visit totals are quadratic.
One can also share repeated binary blocks by shifts when
their starting positions agree.

The condition on $P$ is additional. The input signed
graph for actual coordinates does not supply the graph
for these binary masks by the proof below. In particular
this is a different sufficient condition from
[pricing all prefix pieces](MODULAR-HIT-MARKERS.md).

## 1. Locating the winning fork

Split the interval as in [the consecutive-turn lemma](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns).
The first letter is followed by nonempty prefixes of
right siblings at contributing left turns, in increasing
rule order. For each job and group the union of these
pieces is a single interval or empty. There are
$G=O(m/B)$ groups. Test these $O(mG)$ intervals by
[static interval unions](STATIC-INTERVAL-UNIONS.md),
at cost $O(m^2 B^{-1/3}L)$. Check the first letter
directly. Find the first hitting group by priority.
A miss and a win at the first letter need no further
location work. The hit at that letter has offset zero.

For the selected group recover the $B$ right-turn bits
of $d$. This costs $O((P+m^{3/2}B)L^2)$ jointly.
Indeed each desired binary digit is given by
[five probes](SHIFTED-LITERAL-DIGITS.md#2-reading-a-digit-using-the-same-table-for-every-scale)
at $d+t2^i$ on an ordinary Thue–Morse table with
$O(m)$ grammar rules. Here $i$ is the selected digit
position and $0\le t\le4$. For each probe use the
[fixed-row version of the two-index construction](DYNAMIC-SHIFTED-TABLES.md#2-one-request-within-a-prescribed-rectangle).
The $O(m)$ rows have shifts $d$, with $O(m)$ static
columns of shifts $t2^i$. The padding costs $O(P+m)$
once for each of five tables, then each of the $O(mB)$
requests costs $O(\sqrt m+L)$ by the low-index marker
and high-index reads. This use does not replicate $P$
at each digit or group.

For each job and group store the **largest contributing
index** in that group, or none. Retrieve one of these
$O(mG)$ short fields by the group index. From that
largest index descend left, following the obtained
right-turn digits thereafter within the group. This
recovers every visit needed below it. A zero digit
at an unvisited node causes no spurious left turn
since we follow actual child pointers.

More precisely, after a contribution at $h$, a visited
lower left turn $i$ before the next contribution is
marked as the next contribution exactly if the static
path to $L_h-1$ in $Y_{a_h}$ visits $i$ and turns
right there. Indeed the surviving end is then the
cut of $h$. The paths of $p$ and the last surviving
letter agree up to the first such separation. This
includes the case of a redundant cut at equality.
Update $h$ at every mark. Thus the order and the tests
of the marked turns are available using one group
record. Within a group the prefix of $Y_{b_i}$ at a
mark depends only on $(i,h)$, by the same lemma.
For the largest index in each group supply its actual
prefix separately per job and group.

There are $O(mB+mG)$ such prefix tests. Even using the
general static interval bound for them fits (1).
Prepare the group records with the pointers, paths
of the cut endpoints and prefix flags, $O(B^2L)$
bits per group. Route one record per job by
[sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly).
A direct descending scan of $B$ slots with a lookup of
$h$ among $B$ options at each slot, maintaining the
innermost hitting mark, suffices. This costs
$O(mB^2L^3)$ including routing, plus $O(mGL)$ for the
job-specific fields. On a hit in a marked piece, its
whole right sibling has the same winning label and
payload. These are computed for all original roots by
[the whole-hit circuit](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit)
and retrieved by ID. Denote the winning fork by $k$
and the first active offset in $Y_{b_k}$ by $t$.

## 2. Reading a subset sum in a literal table

We will need $O(B^{1/2}L)$ ordinary binary image reads
per job at the true second winner offset. Concatenate
all the images, including any repeated references, and
a final zero into $U$ of length $H$. Write $a_X$ for
an individual image origin. The sizes of the images are
priced in §4. Whenever the requested hit is in fork $k$,
its true relative position is
\[
          T=-p+L_k+t+\sum_{i>k}d_i L_i ,                      \tag{2}
\]
where $d_i$ refers to the rule digit, excluding spare
bits. Indeed each ancestor turning right pays its cut.
We want $U[a_X+T]$. The difficulty is that the subset
sum in (2) is different for each fork. We do not supply
all those sums.

For each join choose $w_i\ge L_i$ congruent to $L_i$
modulo $H$ by the signed lift of
[modular markers](MODULAR-HIT-MARKERS.md#1-a-marker-need-only-have-the-right-residue).
If $L_i=A_i-B_i$ with nonnegative parts, take
$A_i+(H-1)B_i$, using the shared addition graph with
unit $H-1$ for the second term. All nonjoins and spare
digits have weight zero. Let $S=\sum_i w_i$,
$F=H(1+S)$ and $J=F+S$. Both products with fixed unit
are graph reinterpretations costing linear size.
Use $U^{1+S}$ as a leaf word of length $F$.
If $H$ itself is built using $U$, this means taking
a new copy of the **completed numerical** graph for
$1+S$ with unit $U$, without any recursive references.

Here is an ordinary table for a given group $g$. Set
the spare digits after $g$ to the zero-based slot
of the desired fork $k$ in $g$, obtaining the integer
$d'=d+2^{b_g}\operatorname{slot}(k)$, where $b_g$ is
the first such spare digit position. The table read at
\[
                  Jd'+S+a_X-p+L_k+t                           \tag{3}
\]
returns $U[a_X+T]$. Its size beyond shared lengths is
$O(m+B^2)$, even though $k$ has $B$ choices.

To prove this, first consider a fixed $k$ and each
digit of weight $w$ in increasing significance. Put
$\ell=w$ at rules above $k$ and $\ell=0$ otherwise.
At digit number $h$ let $R$ be the sum of the weights
from $h$ onwards, **including** its own. The word
before this digit has length $2^hJ-R$, starting with
the leaf word at $h=0$. Form the next word as
\[
       0^w\, W_0\,0^{R-\ell}\, W_1\,0^\ell .                 \tag{4}
\]
Here the two subwords initially denote copies of the
previous word. The length becomes $2^{h+1}J-(R-w)$.
The two origins are $w$ and $2^hJ+w-\ell$.
The gap $R-\ell$ is either $R$ or the next suffix sum,
so all runs are available jointly by nonnegative
additions.

For all choices of $k$ in one group the stages below
the group are identical. Make $B$ variants over the
$B$ group digits. At its spare digits combine the
variants by a binary tree of (4), using for $W_0,W_1$
the variants selected by the corresponding digit,
lowest selector digit combined first. These words
have equal lengths since those lengths are independent
of the $\ell$ choices. Above the selector use the
common recurrence with $\ell=w$. This proves the price.
Other groups' spare digits read zero. A padding slot
may have any consistent variant.

In the resulting word of length $2^{\#\text{digits}}J$
the chosen leaf begins at $Jd'+S-\sum_{i>k} d_i w_i$.
Thus (3) has local offset
\[
     a_X+T+\sum_{i>k}d_i(w_i-L_i)\in[0,H+S)\subseteq[0,F).
\]
The last interval inclusion uses $H\ge1$. Reduction
modulo $H$ proves the desired read. This is why extra
padding in the subset sums costs no carries on the
true positions. No claims are needed at unused indices.
The numerical graph for $Jd$ uses $P$ additions with
unit $J$, not a copy per group.

## 3. Supplying the offset within the winning piece

For one job, at each marked fork let its fresh set be
the labels of its surviving right prefix absent from
the part from $p$ up to that prefix. Include constant
true among labels and ignore blanks. A winning label
must be fresh. Fresh sets of different pieces in one
job are disjoint. Declare a mark exceptional if it is
the largest in its group, or has more than $B$ fresh
labels. There are $O(mG+m^2/B)$ exceptional job-mark
pairs.

For each exceptional pair and image read (3) with the
specified $k$ by using the whole $Y_{b_k}$ as marker
for $t$. Apply [the modular marker compiler](MODULAR-HIT-MARKERS.md)
to the tables of §2 themselves, with the signed base
in (3) excluding $t$. This new period can differ from
$H$. All table grammars in §2 are already finished.
The construction charges $O(m^{3/2}L^2)$ in addition
to their joint grammar, the shift graph and the number
of reads. Use one formula per exceptional demand, then
select by the actual fork ID. On that branch the true
whole hit lies in the marked prefix, so the address
is valid. This adds $O((m^2/\sqrt B)L^2)$ units for
the enumerated reads and selection.

For each other mark the next larger contributor $h$
is in the same group. For fixed $(k,h)$ the surviving
right prefix is fixed and the preceding part is a
suffix of the fixed left piece $Y_{a_k}[:L_k]$.
The fresh sets therefore form a nested family as the
start varies. The union over the nonexceptional ones
has at most $B$ labels. Give each $k$ up to $B^2$
labels, taking the union over at most $B$ choices of
$h$. The known winning label identifies $t$ as its
first position in $Y_{b_k}$. Use one list per $k$
with distinct labels and a flag on padding. Route
one such list per job in $O(mB^2L^3)$ units. If a
winning label also occurs in an exceptional pair,
give the exceptional branch priority.

**Sparse first positions.** All these $O(mB^2)$
positions have a joint signed graph with
$O(m^{3/2}B L^2)$ additional operations. For $M$
requests choose pivots on the first
$s=\max(1,\lceil m/\sqrt{M+m}\rceil)$ join visits
of the static paths to the indicated occurrences,
whenever that many visits exist. The sampling argument
of [the boundary lemma](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit)
gives $O((m/s)L)$ pivots. Inside any visited child
the occurrence is still a first occurrence of its
label. An earlier copy would survive every prefix
cut through which this one survived. At each pivot
use [the deletion sweep](FIRST-POSITION-SWEEP.md#1-a-first-occurrence-address-lemma)
in $O(mL)$ operations for all its labels. For each
request sum at most $s$ right-turn cuts before the
first pivot or terminal and append the pivot position
if needed. The claimed price follows.

**Joint reads for the short lists.** Use a row for
each job, image and group, with the appropriate table
and base $Jd+S+a_X-p$. A column for group $g$, fork
slot and label slot has shift
$J2^{b_g}\operatorname{slot}(k)+L_k+t$. All the
slot multiples can be generated by successive
addition after the shared doublings. There are
$B^3$ padded columns per group. Use
[the two additive paddings](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions)
to encode these indices with strides $C_0,C_1$.
For each job decode its one selected **local** column
in $[0,B^3)$ to a marker at the corresponding multiple
of $C_1$, sharing the blank run $C_1-1$. This marker
is used for every row of that job, adding the static
column offset $C_1 g B^3$ in the base. Select the group
after the reads, as in [grouped occurrence tables](ORDINARY-SUFFIX-PARITY.md#23-indices-and-joint-reads).
Only the selected group on the nonexceptional branch
needs to return its intended value. All unselected
literal pairs still spell actual formulas. The total
additional cost, including the tables, is bounded by
\[
     O((P+m^2/\sqrt B +mB^3 + m^{3/2}B)L^3).
\]

## 4. Comparison and scope

Apply the [first-prefix comparison](FIRST-POSITION-SWEEP.md#3-the-order-test)
with consecutive first-side groups of size
$\lceil m/\sqrt B\rceil$ instead of $\lceil\sqrt m\rceil$.
There are $O(\sqrt B)$ groups. The score images and
whole-entry rank tables together cost
$O((m^2/\sqrt B + m\sqrt B)L^3)$, and the paths to
the two winners have only polynomially many possible
traces. The $O(\sqrt B L)$ image reads per job in
§§2–3 suffice for all fingerprints, entry IDs and
exit scores at the second winner. No approximation
to its long offset is needed for a first prefix.
Include the strict parity image among these words.
Use the first prefix's own answer on its win and the
static total parity on a double miss. These are a
bounded number of literal and ordinary layers. With
$B$ as above, the largest powers are $m^2 B^{-1/3}$
and $mB^3$, both $O(m^{19/10})$. This proves (1).

The argument concerns the cost of the answers under
the literal totality assumptions. It does not construct
a general power-saving graph for the static right turns,
replace a clipped first table by an ordinary one, or
determine the joint growth of $F(k,n)$.

## 5. Finite checks

Run `python -B verify_right_turn_tables.py`. The script
builds the table as a directed acyclic graph with exact
integer lengths and reads it by descent. It compared
2,750 intervals and 8,575 contributing turns against
expanded words. Of 5,129 fresh-label reads, 4,734 had
nonzero interval start and 3,656 used a nonzero selector
slot. It also checked 5,945 nested-set comparisons.
The small examples use different nonnegative lifts of
the same residues. The checks concern the path and
address identities, without generating Enderton files.
