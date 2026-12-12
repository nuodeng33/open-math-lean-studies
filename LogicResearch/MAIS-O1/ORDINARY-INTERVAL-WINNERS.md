# O1 — arbitrary independently shifted intervals on ordinary masters

Use [literal output formulas](LITERAL-PAIR-FORMULAS.md).
A job gives two equal-length intervals
$X[p_X:q_X]$, $Y[p_Y:q_Y]$ in ordinary binary
concatenation grammars. The two starts are independent.
The endpoints have a joint signed addition graph.
There are $O(m)$ rules, activation labels, jobs and
addition nodes. Use the common arbitrary activation
mask, constant ports, first-side priority on ties,
arbitrary payloads and first-side flips of
[independent suffix pairs](INDEPENDENT-SUFFIX-PAIRS.md).
Write $L=\lceil\log_2(m+2)\rceil$.

**Theorem.** All answers, including order and equality
on two hits, cost
\[
                        O(m^{63/32}L^3)                        \tag{1}
\]
literal proof units. No child length ratio, occurrence
rank, flip schedule or density condition is required.
Thus for this ordinary interval model the new charge
in written symbols is $O(m^{63/32}L^4)$, below the
existing $O(m^{79/40}L^3)$ one-row verification
bound under the [aligned proof hypotheses](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope).
The theorem does not assume that arbitrary internal
prefix clips have such a representation.

The main new requirement beyond
[ordinary suffix parity](ORDINARY-SUFFIX-PARITY.md)
is reading **many** images of one master at the other
winner. On small label lists the very same local
marker can select all the reads. On large lists
we use overlap of sibling intervals to pick the
needed probes before seeing any activation bits.

## 1. Forks and parameters

Use the [one-sided result](ORDINARY-PATH-GROUPS.md#5-one-sided-decisions-on-arbitrary-intervals)
for both intervals, including the first labels,
payloads and each side's own preceding flip parity.
Empty intervals and hits at their first letter are
immediate for order, resolving ties correctly. When
a letter later than the first wins on one side, its
fork is the known left turn on the path to the initial
letter at which the hit moves right. Even when the
job ends inside that right sibling, the hit is the
first of the entire sibling. Equivalently, a hit in
an interval is the first hit of the suffix with the
same start, conditional on coming before the end.

Use the following scales, rounded up. All groups have
padding conventions for missing slots.
\[
 \begin{gathered}
  B=m^{1/32},\qquad E=m^{1/8},\qquad
  A=m^{5/16},\qquad D=m^{1/16},\qquad
  V=m^{2/5}.
 \end{gathered}
\]
For a fork occurrence with left and right child words
$P,Q$, at initial local offset $j$ in $P$, call the
occurrence large if $Q$ has more than $E$ labels absent
from $P[j:]$. Use the **whole sibling** for this
condition. As in [the nested lists](ORDINARY-SUFFIX-PARITY.md#3-why-short-lists-suffice),
there are $O(m/E)$ large occurrences per side per job,
since their fresh labels are disjoint. For a fixed
node the sets for all other occurrences across the
batch are nested and have union size at most $E$.
Their labels' first positions in its right child have
a joint addition graph of $O(m^{3/2}\sqrt E\,L+mL)$
nodes. Scan the large lists by fork ID and obtain
the selected slot in the other cases as there.
Hereafter "small" and "large" refer to the selected
occurrence, not to the physical length of a word.

For the order problem let one side act as a marker.
Write $Y$ for that side and $X$ for the opposite
master in §§2–5, exchanging them for order if needed.
Let $T$ be the hit coordinate relative to $p_Y$.
The point queried in $X$ is $r=p_X+T$.
We need the order of $r$ and $x$, the actual first
hit position in $X[p_X:q_X]$. Both points are in
this interval on the two-hit branch.

## 2. The images needed to compare two positions

We give details of the use of the
[ordinary comparison proof](ORDINARY-WINNER-COMPARISON.md)
when the marker comes from an arbitrary interval.
Partition the $X$ rules into **fine groups** of
parameter $A$ as in [the path theorem](ORDINARY-PATH-GROUPS.md).
They consist of at most $A$ consecutive nodes within
a length band $[S,2^A S)$ for a power of two $S$.
Their number is $O(m/A)$.

Build a hierarchy on this ordered list. The root is
the entire list. Subdivide a nonsingleton node into
$D$ as nearly equal consecutive nonempty parts as
possible, or into singletons if there are fewer than
$D$ groups. Stop at individual fine groups. This has
bounded depth since $D\ge m^{1/16}$, and $O(m/A)$
nodes. Call the union of fine groups at a nonroot
node a piece. At any depth the total number of grammar
vertices in the pieces is $O(m)$, and each piece has
$O(m/D+A)$ vertices.

For every piece use static binary images of $X$
giving at a queried coordinate the following fields.

* The fingerprint of its path trace on the piece,
  including outgoing directions and any terminal.
* The first visited node in the piece and the score
  of its exit, with defaults on empty visits.
* For a fine group also the last visited node, the
  outgoing turn if any and the safe displacement
  direction of [§4 of ordinary comparison](ORDINARY-WINNER-COMPARISON.md#4-disagreement-inside-the-fork-group).

These fields require $O(L)$ bits per piece. For
fingerprints take XORs of short node-direction strings.
There are polynomially many possible traces since
each winning position, and therefore each shifted
marker position per job, has $O(m)$ possibilities.
The same union bound as in the comparison proof makes
all relevant fingerprints collision free, including
at coarse pieces. The score counts the number of
distinct exits encountered up to and including the
queried exit. Its static images use the pruned
traversal in [§3 there](ORDINARY-WINNER-COMPARISON.md#3-disagreement-outside-the-fork-group).
For a piece of $d$ nodes all possible entry words
cost $O(d^2 L)$ rules for scores and entry IDs,
since each entry requires $O(d)$ runs. All images
also allow $O(mL)$ rules per piece for the outer
grammar copies. Thus the total grammar size is
\[
                O\big((m^2/A+m^2/D+mA)L\big).                 \tag{2}
\]
Terminal runs, whole node lengths and their halves
are supplied as in the comparison proof. All the
images preserve actual word lengths.

### What is computed on the winner's own path

For every job we can compute the fingerprints of
$x$ on **all** pieces. Compute them on the fine
groups first by [§2 of ordinary comparison](ORDINARY-WINNER-COMPARISON.md#2-reading-the-path-of-the-shifted-marker).
The path follows $p_X$ above its fork $k$, turns
right there and then follows whole-rule first-hit
branches. Retrieve the trace of $p_X$ on the group
of $k$ by the path theorem, and precompute canonical
fingerprints on all whole nodes per fine group.
Combine by XOR over the hierarchy. These costs are
\[
      O\big((m^2/A+m^{3/2}\sqrt A +m A^2)L^3\big).
\]
Use the same node-direction salts throughout this
hierarchy so that child fingerprints combine exactly.

Also compute for every entry in every piece the exit
rank of its **whole** first hit, or a default on a
miss. In the order of first appearance of the exit
keys use a priority scan with their actual hit bits.
This takes $O(d^2 L)$ gates per piece on $d$ nodes,
and all pieces satisfy the bound (2). Route
the short answer for a requested entry by
[sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly).
At each depth there are $O(m)$ possible entry records.
After identifying the first differing piece one read
per job suffices for its entry's canonical rank.

### Resolving the order

It suffices to know the fields at $r$ on the
**children of the ancestors of the fine group
containing $k$**, including the root's children.
If the hierarchy has one fine group, use this single
group as a child of an artificial root, allowing
$O(A^2 L)$ extra rules. Begin with the highest
child whose fingerprint differs, in order from the
root end of a grammar path. Equality on every child
at the first comparison means $x=r$. Otherwise
all turns above the first disagreeing child agree.
Thus the two paths reach the same occurrence of
its entry. There are three cases.

1. The disagreeing piece is above the fork group.
   Since $x$ and $p_X$ still agree and $r\ge p_X$,
   we have $x<r$.
2. It is below the fork group. The path to $x$
   gives the first hit in the entire entry, so
   $x<r$ exactly when the score at $r$ is at least
   the precomputed first-hit exit rank of that
   entry. The different traces cannot use the same
   occurrence of its exit. In particular a repeat
   of the winning exit key later in the entry
   produces the correct strict order by this rule.
3. It contains the fork group. Refine to its
   children and repeat, or at the fine group
   use the local comparison in §3 below.

Induction preserves agreement of all higher turns,
and refinement is needed only along the ancestors
specified above. All these tests after reading the
fields use ordinary gates. Even direct selection
from all $O((m/A)L)$ image bits per job fits (1).

## 3. The equal-fork-group case needs only leading bits

At the first disagreeing fine group containing $k$,
the paths to $p_X,x,r$ share the entry occurrence.
Here $T<2^A S$, since $p_X$ and $r$ are inside that
one occurrence. The rounded descent in
[§4 of the comparison proof](ORDINARY-WINNER-COMPARISON.md#4-disagreement-inside-the-fork-group)
only requires an approximation $\widehat T$ from
below with error less than $S/256$. Its other inputs
are the original path query at $p_X$ and the last
node, turn and safe direction on the $r$ path.
Both were included above. The true shifted test
point has margin $S/8$ and the same accumulated
rounding bound in that proof applies.

For this approximation make an **independent**
partition of the marker grammar into ordinary
path groups of parameter $V$. For each job and
each marker group store a static leading approximation
to one plus the sum of the lengths of the right
siblings of the left turns on the path to $p_Y$
in all strictly lower groups. There are $O(m^2/V)$
records. This is the displacement past the initial
letter and all earlier whole siblings before this
group, irrespective of the activation input.

Query the marker group containing its own winning
fork by the path theorem at parameter $V$. Add to
the preceding displacement the lengths of the right
siblings of left turns at lower indices within this
group, then the canonical first-hit offset in the
winning right sibling. These are exactly the terms
of $T$ before rounding, since all siblings that
precede the winning one fit entirely before $q_Y$.
The canonical offsets are calculated on all whole
rules with the same leading arithmetic. Use
$A+L+18$ mantissa bits and $O(L)$ exponent bits.
The floating additions of the comparison proof
have one-sided relative error at most $2^{2-(A+L+18)}$
per operation, including static truncations. Along
the selected computation there are at most $2m+3$
successive rounding losses, taking $m$ to bound
the node counts. The total error is therefore
less than $S/256$ in the required case.

The record scan costs $O((m^2/V)(A+L))$ gates.
The selected group uses a routed record of width
$O(V(V+L))$ as in the path theorem. Each floating
addition on $O(A+L)$ bits costs $O((A+L)L)$ gates
by aligning the two operands with a barrel shift
and adding, with a single renormalizing shift.
The exponent difference need not be converted to
a long unary shift. Thus the local additions take
$O(mV(A+L)L)$ gates. The path calls, canonical
pass, routing and these terms cost at most
$O((m^{9/5}+m^2 A/V)L^3)$, within (1).
The separate larger parameter $V$ is what allows
the stored approximations to have enough bits.

## 4. Small marker occurrences and shared probes

For a small marker fork on $Y$ obtain all image bits
of $X$ at $r$ for every piece. There are
$N=O((m/A)L)$ images, including the strict first-side
parity word when needed. For a **single** static image
per job, the construction is exactly
[the grouped occurrence tables](ORDINARY-SUFFIX-PARITY.md#2-a-table-construction-given-a-short-list-of-offsets)
with parameter $B$ on the $Y$ grammar. We detail how
to share that construction over the different images.

Form its common word $U$ by concatenating the $X$
root words of all jobs in order, one layer per image.
Use the same order within each layer, whose length
is $W=\sum_{\rm jobs}|X|$. Unused image bits can
have blank images. Write $a_X$ for the root's
position in layer zero. Use $a_X+p_X$ in place of
$a_X$ in the cited formulas, and $p_Y$ as their
second-side start. To get image $h$, add $hW$ to
the queried coordinate, **outside** the stride
$K=|U|+1$. The index within one copy of $U$ is now
\[
                           hW+a_X+p_X+T .
\]
This lies in its intended root since the aligned
marker hits. Consequently both cases of the grouped
construction, including the packed sections for
frequent nodes, use the same copy numbers and
the same local shift choices for all $h$.

There are $G=O(m/B)$ marker groups and the local
shift list length is $R=O(B^4 E)$ per group. Treat
the two cases in separate lists. One table word is
supplied per case, with $O(mG)$ rows and $GR$
columns. By (7) of the cited construction, the
desired address after the two additive paddings is
\[
            P+C_0(jG+g)+C_1(gR+l)+hW                         \tag{3}
\]
for job $j$, selected group $g$ and its local slot
$l$. This last extra term is an ordinary address
increment. In the [padding calculation](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions)
the row and column pads are unchanged, so adding
$hW$ within the underlying row word adds exactly
$hW$ in the final word. For the selected combination
we already checked it lies in that word. To ensure
that unused padded pairs also have an in-range
address append $NW$ blanks to the final table.
Before this extra shift every padded pair is in
range by the padding construction. All row offsets
use a signed copy of the endpoint graph, with unit
$K$ for the marker coordinates and unit one for
$p_X$. All $hW$ use successive additions. We do not
make new copies of the marker grammar for each image.

### Number of formulas

Let $M=\lceil m^{23/32}\rceil$ and pad $G$ to a
multiple of $M$, still $O(m^{31/32})$. Write
$g=dM+z$, $0\le z<M$. For each job decode $(z,l)$
to one hot, and make **one** marker template at
\[
                   (C_0+C_1R)z+C_1l .
\]
The gaps use $C_1-1$ or $C_0+C_1-1$ blanks,
both available by nonnegative additions in the
padding construction. This costs $O(MR)$ gates
and references per job. Use this same template
in [literal letter reads](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts)
at all the static bases
\[
                  P+C_0 jG+(C_0+C_1R)dM+hW.
\]
Choose the answers for the true $d$ with ordinary
selectors. In particular this does not make a new
decoder or marker template for each image. All bases
use three progressions and their sums. The table
word's adjacent-XOR grammar and the blank padding
for its length are shared by all these reads.

Here
\[
  R=O(m^{8/32}),\quad MR=O(m^{31/32}),\quad
  N G/M=O(m^{30/32} L).
\]
The price of the templates, probes, bases and selectors
is $O(m(MR+N G/M)L)$. For the prior table construction
the bound (3) in the grouped occurrence proof is
\[
 O((m^2/B+mB^4E+mB^5+m^{3/2}\sqrt E\,L)L^3).
\]
The last term covers the offset graph. Add the size
of the image grammars in (2) and the $mN$ references
in $U$ just once. This is legitimate even though
$U$ is larger than in the single-read statement since
its powers for all marker nodes are built by mapping
a marker terminal to the **same** $U$, and all blank
powers of stride $K$ share the same unit. No copy
of the grammar for $U$ is needed per group. All
the stated costs fit (1).

## 5. Large occurrences on both sides

For the two-hit order problem, use a small marker
on either side when one is available. If both
selected occurrences are large, consider all large
right siblings of the starting paths on both sides
in the job. Clip each physically to its interval
and use positions relative to the corresponding
start. Discard empty pieces. On each side these
are disjoint intervals of letters. Hence the number
of pairs with nonempty intersection is at most the
sum of the two list sizes, by a sweep ending at
least one interval per intersection. A pair with
disjoint intervals has fixed order. Static ranks
of the endpoints, with equal ranks for equal
coordinates, suffice for these decisions. Across
all jobs the number of records and intersecting
pairs is $O(m^2/E)$.

For each intersecting pair choose the second side
as marker. The first-side fork $k$ is now fixed,
so only $O(DL)$ image bits are needed, covering the children
of the ancestors in §2. These choices are static
**per pair**, before seeing any mask. For every such
bit use [the reversed-anchor read](REVERSED-ANCHOR-PARITY.md#2-reading-a-parity-without-the-occurrence-origin)
on the entire right sibling of the marker fork.
The anchor is the fork itself and the shift is
that sibling's length. Use the same image word $U$
and origin $hW+a_X+p_X$ as in §4. Equation (5) of
the anchor proof then reads exactly the coordinate
$hW+a_X+p_X+T$ in a copy of $U$. On the actual
pair it is valid even if the marker sibling is
only partly inside the job. Other reads may see
a later active marker, including one past the job
end, or see no hit. Their outputs are not used.
All padded formulas have equal side lengths
regardless of the input.

The total number of such reads is
\[
                Q=O((m^2/E)D L)=O(m^{31/16} L).
\]
The candidate marker templates are references to
whole right children with the common activation
mask. They and the relative shifts have linear
joint size, apart from the $O(Q)$ template, layer
and job references. Apply the grouped isolation
argument of the anchor proof with stride
$\max(1,\lceil m/\sqrt{Q+1}\rceil)$.
The charge is $O(m\sqrt{Q+1}+Q)$ beyond the shared
image grammar and its length graph. As before the
width of the marker grammar determines the cost of
the transformed outer roots, while $U$ and the
extended layer shifts are supplied once. Scan by
the two actual fork IDs to take the corresponding
block of short answers, at most $O(QL)$ gates.
This proves the required cost for these orders.

## 6. Parity, assembly and limits

On a first-side win use the one-sided parity
already computed. For a second-side win at a
small fork use the extra strict prefix image in
§4 with the original second side as marker. For a
large second-side fork add one extra reversed-anchor
read per large marker occurrence as in §5,
**regardless** of the first-side hit or its type.
This adds only $O(m^2/E)$ demands. In both cases XOR
the returned strict parity with the original parity
before $p_X$ and the winning payload. On a second-side
win at the initial letter the required preceding
parity is zero. A double miss uses the static whole
first-interval parity.

Use two orientations at constant cost to support
the exchange in the order test. No dependency
requires a new literal layer at every grammar level.
All probes within a family use one set of decoder
laws, the calculations on the individual winners
precede their selections, and a bounded number of
gate and literal stages suffice. The
[literal totality argument](LITERAL-PAIR-FORMULAS.md#1-a-finite-list-of-literal-formulas)
uses a bounded number of records per output slot
also for a polynomial number of slots.
The largest displayed terms cost at most (1).

The intervals can have exponentially long repeated
prefixes and suffixes outside the queried portions.
No ordinary grammar for those exact cuts has been
constructed. A use in proof conversion still checks
one original row on the original data. Internal
prefix cuts in every rule, or endpoints without the
joint additive description, are not covered.

## 7. Finite checks

Run [`python -B verify_ordinary_interval_winners.py`](verify_ordinary_interval_winners.py).
The replay passed 5,964 orders between noninitial hits,
including 924 comparisons with two large overlapping
siblings and 1,600 exchanges of the marker side.
It tested 1,710 long approximations, with nonzero
rounding error in 1,176, and 4,337 valid padded
reads including 239 with a negative shift before
adding the image layer. It uses exact indicator
fingerprints for the hierarchy and direct word reads
for the padded layouts. The grouped marker and
reversed-anchor identities have their own earlier
replays. These tests do not generate PA files or
prove the asymptotic charge by computation.
