# O1 — reading ordinary tables at first hits of clipped grammars

Consider [independent activations](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem)
and the [literal proof interface](LITERAL-PAIR-FORMULAS.md).
Let $m\ge2$ bound the number of rules, labels and jobs,
and $L=\lceil\log_2(m+2)\rceil$. One side $X$ is an ordinary
concatenation grammar. The other side $Y$ can have **arbitrary**
internal cuts
\[
      Y_i=Y_{a_i}[:L_i]\,Y_{b_i},\qquad a_i,b_i<i .
\]
Empty words, blanks and singleton events are allowed.
Use a joint signed addition graph from zero and one for
lengths, cuts and interval endpoints. All static choices
of paths, positions and wiring are external.

**Prefix theorem.** For $O(m)$ jobs comparing
$X[p:q]$ with $Y[:q-p]$ and a graph of size $O(m)$,
all hit orders including ties, hit flags and the answers
with arbitrary first-side flips cost
\[
                  O(m^{9/5} L^3)                              \tag{1}
\]
literal proof units. For $p=0$ in every job this becomes
$O(m^{3/2}L^3)$. There is no bound on the number of
different $Y$ roots beyond the size parameter. This removes
the potentially quadratic list charge for prefixes in
[the deletion sweep](FIRST-POSITION-SWEEP.md#2-applying-the-lemma-to-a-mixed-pair).

**Extension.** In place of each $Y$ prefix allow a list of
prefixes of original $Y$ rules, together forming the desired
second interval, still of length $q-p$. Count their total
number with multiplicities as $Q\le O(m^2)$. Allow a joint
graph of size $O(m+Q)$ for the additional prefix lengths.
The bounds are respectively
\[
       O((m^{9/5}+m\sqrt{m+Q})L^3),\qquad
       O(m\sqrt{m+Q}\,L^3).                                    \tag{2}
\]
More generally one can replace $Q$ in the price by $Q$
plus the additional graph size up to $O(m^2)$. In particular
an arbitrary second interval can be supplied by following
its starting path and setting aside surviving right prefixes
as in [interval decomposition](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns).
An initial terminal counts as a prefix of length one.
The extra graph size is then at most linear in the total
number of visited nodes, including noncontributing turns.
A fixed power saving on that total suffices.

## 1. A marker need only have the right residue

Suppose we need bits of static **ordinary** binary words
$W_d$ at $b_d+T_j$, where $T_j$ is the first hit coordinate
of a second interval, starting at zero. There can be many
requests $d$ for one job $j$. Require the address in range
only on the branches using the bit. Concatenate the requested
words in a fixed order, with a final zero, forming $U$ of
length $H>0$. Let $u_d$ be the start of the copy for $d$.
The cost includes the joint table grammars, the number of
requests and the signed graph for the shifts $b_d$. All
these costs will be **additive**, with no multiplication
by the marker construction cost.

A marker for a word of true length $n$ is an ordinary
grammar word with activation ports and blanks. We require

* its length is congruent to $n$ modulo $H$,
* it contains exactly the same **set** of labels, with
  their first occurrences in the original order,
* for each label, its first marker has the true first
  payload and its coordinate agrees with the true first
  coordinate modulo $H$.

An always-active letter uses one constant label. Different
occurrences of one label may carry different payloads.
The three properties are preserved by concatenation.
Indeed on first appearance in the right component the
coordinate is shifted by the left length, whose residue
is correct. There is no promise about later occurrences.

Here is how to supply the necessary blank lengths, without
having to spell subtractions in an ordinary grammar.
Given a signed addition graph make two nonnegative outputs
per vertex for its value and its negative **modulo** $H$.
At zero use $(0,0)$, at one use $(1,H-1)$. Add components
at sums and swap the subtrahend's components before adding
at differences. The length $H-1$ is available directly
from the concatenation before the final zero. This uses
linearly many additions. Do not reduce any intermediate
value. Interpret a nonnegative output as a run of blanks.
Even a gap of true length zero may be spelled by a positive
multiple of $H$.

For request $d$ use the nonnegative lift $A_d$ of $u_d+b_d$.
Take the ordinary table $W=U^D$, where
\[
                D=1+\sum_d A_d+\sum_j |M_j|
\]
and $M_j$ is the constructed marker for job $j$. A copy
of the length graph for this number, interpreting one as
$U$, builds $W$ by ordinary concatenations. In particular
all intermediate marker lengths can be obtained by one
addition per marker join. There is no cycle since only
$U$, not $W$, entered the definition of the lifts.

Apply the [shifted letter read](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts)
with shifts $A_d,0$ and marker $M_j$, replacing every
payload for this read by $W[0]$. The paired formula stops
at its **first** active marker. Later hits do not affect
that formula, so uniqueness of the active marker is
unnecessary. On a hit at marker coordinate $t$ one has
$0\le A_d+t<DH$ and
\[
       A_d+t\equiv u_d+b_d+T_j\pmod H .
\]
Periodicity now returns exactly the requested bit on every
required branch. A miss has its own guard. A singleton
period, an empty requested word on an unused branch and
a marker longer than many copies of $U$ cause no issue.

## 2. Compiling all prefixes jointly

Include a prefix request for the left piece of **every**
original join as well as the supplied prefixes. Let
$h=m+Q$. Take $s=\lceil m/\sqrt h\rceil$, at least one.
For every nonempty request follow the original static
path to its last included letter. Choose
$O((m/s)L)$ pivot nodes hitting the first $s$ join
visits of every path having at least $s$ such visits.
The [sampling proof](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit)
applies with a larger constant in the logarithm since
the number of paths is polynomial. Shorter paths can
be traversed in full.

At each pivot compute the ordered first positions of
all its labels using
[deletion and contraction](FIRST-POSITION-SWEEP.md#1-a-first-occurrence-address-lemma).
This costs $O(mL)$ signed additions per pivot on the
**original** grammar. For positions $x_1<\cdots<x_n$
make a chain of markers, retaining every intermediate
version. Before the first event use the lift of $x_1$
blanks. Before each following event use the lift of
$x_i-x_{i-1}-1$ blanks. Use the true label and payload
of that occurrence. For a pivot prefix of true length $c$
take the chain through the last $x_i<c$, then append
the lift of $c-x_i-1$ blanks. If there is no such event
use only the lift of $c$ blanks. The index $i$ is chosen
statically. All versions together need $O(m)$ marker
rules per pivot beyond the address graph, and each
prefix at that pivot costs a constant number of further
operations given $c$. This works because taking a prefix
cannot turn a later copy into the first copy of a label.

Process original rules in topological order. To construct
a nonempty prefix with remaining length $c$, stop at a
pivot as just described, or use the letter if at a leaf.
At any other join $i$ with $c\le L_i$ descend left with
$c$ unchanged. If $c>L_i$, append the already constructed
marker of $Y_{a_i}[:L_i]$ and descend right with $c-L_i$.
The prefix for the left piece of a join starts this
procedure in its earlier left child. Thus every reference
to a left piece is available when required. Empty prefixes
use the empty word. This never cuts a **marker** at a
true coordinate. Concatenation and the pivot construction
prove all three invariants by induction. Finally concatenate
the pieces in each job.

The joint charge for markers and additional signed addresses is
\[
        O\left(hs+(m^2/s)L^2+h\right)=O(m\sqrt h\,L^2).
\]
All ordinary images, shifts and reads of §1 are extra
only at their own linear cost. For example hit flags,
labels and payloads of the markers can be obtained by a
bottom-up first-hit scan with $O(L)$ gates per marker
rule, with a default label on a miss. If one's own strict
parity is needed, keep the true total parity as a static
annotation, and XOR it into the right child's payload
correction when joining. For a pivot list store the true
strict parity at each recorded event, available statically,
and annotate the resulting prefix with its actual total
parity. No parity of the lifted blank distances is used.

## 3. Approximating the true coordinate

For $p=0$ this section can be omitted. For general starts
the ordinary comparison also needs leading digits of $T_j$.
The marker's absolute coordinate must **not** be used here.
Set $B=\lceil m^{2/5}\rceil$, $w=B+L+18$. We may pad $m$
to bound each original path depth. Work on actual hits.

First compute the [whole hit and branch bits](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit)
for all original $Y$ rules. On a left win the true offset
is the whole left child's offset, since that hit survives.
On a right win it is $L_i$ plus the right child's offset.
Thus [the downward mantissa recurrence](ORDINARY-WINNER-COMPARISON.md#4-disagreement-inside-the-fork-group)
with $w$ bits, using the **cut** on right turns, costs
$O(m(w+L)^2)$ gates for all roots. Every exponent has
$O(L)$ bits by doubling of actual lengths. This step
uses no mantissa per lifted rule.

In a job choose the first hitting piece by its marker
flag from §2, including each possible prefix length.
The winning point there is the whole original root's
winner. Retrieve that root's approximation by
[sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly)
on $O(m)$ sources and requests. Selection of the root ID
costs $O(hL)$ gates and routing costs $O(m(w+L)L^2)$.
For one prefix per job this already suffices.

For a list, let $C_l$ be the true starting offset of
piece $l$ in the list. Their joint graph uses $O(h)$
additional operations by prefix sums. We need the top
$w$ digits of only the selected $C_l$ per job. To avoid
$Qw$ gates, use the
[packed leading digits](FIRST-POSITION-SWEEP.md#leading-digits-of-the-selected-offset)
with columns enumerating the pieces in list order.
Here are details for unequal list sizes. For each of
the five probes $t=0,\ldots,4$, use $K=O(m)$ rows with
shifts $t2^k$ on a common Thue–Morse word of length
$2^{K+4}$. Choose $K$ greater than every $e_l+w$,
where $e_l=\max(0,\operatorname{bitlength}(C_l)-w)$.
This is possible since the complete list in each job
has length at most $|X|$. Use the
[additive padding](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions)
with these $K$ rows and all $Q$ columns of offsets $C_l$.
The construction takes the actual row count $K$ in the
length of the inner table, independently of how many
column blocks are concatenated. Write its base and
strides as $P,C_0,C_1$.

For a list starting at global column $d$ use markers
at $C_1 l+C_0 e_l$ for local indices $l=0,1,\ldots$,
with activation the corresponding piece hit flag.
The gap between markers is
\[
       (C_1-KC_0-1)+(K+e_{l+1}-e_l)C_0.
\]
The first term is the outer sum of offset parts and
all needed multiples through $2K$ are prepared once.
From base $P+C_1d+C_0 i$ for $0\le i<w$, the first
marker now reads the Thue–Morse bit at
$C_l+t2^{e_l+i}$. The [five probes](SHIFTED-LITERAL-DIGITS.md#2-reading-a-digit-using-the-same-table-for-every-scale)
recover digit $e_l+i$. Route the short exponent during
the priority scan itself. The charge for all probes,
including wiring, is $O(hL+mw)$, also for lists of very
different lengths. Empty lists and misses are bypassed.

Add the selected rounded start and whole offset by the
same downward recurrence. At most $m+2$ rounding levels
on any summand give relative loss at most
$(m+2)2^{2-w}$, with zero exact. In particular for
$T_j<2^B S$ the absolute error is below $S/256$.
This is the precision required in the common fork group.

## 4. Applying the comparison

Use the [ordinary interval comparison](ORDINARY-WINNER-COMPARISON.md)
on the first side. Its ordinary images return path
fingerprints, entries, scores and endpoint directions
at $p+T_j$. Section 1 reads these at their joint linear
cost beyond §2. The comparison still has only polynomially
many possible traces since each job's first hit comes
from the first occurrence of some label. The true zero
offset test is the activation of the first real letter
on a nonempty interval. Section 3 supplies precisely the
other needed numerical input. The argument for equal
fork groups and the other trace comparisons are unchanged.
If all $p=0$, use instead the
[whole-entry comparison](FIRST-POSITION-SWEEP.md#3-the-order-test),
which needs no fork group and no leading digits.

For a second-side win read the ordinary image of strict
prefix parity at $p+T_j$ and cancel the static parity
before $p$. A first-side win uses its own one-sided
answer. A double miss takes the static interval parity.
These operations give (1) and (2), including all ties.
The ordinary gates and literal queries use a bounded
number of layers. Semantic verification still concerns
the **original** calculation by
[one-row identification](LITERAL-PAIR-FORMULAS.md#2-using-the-list-in-the-arithmetic-proof).
Identifier charges multiply the displayed bounds by $O(L)$.

This is a literal proof cost, not a bounded-fan-in gate
bound for the table reads. A quadratic total for the
starting paths can still occur. Also the modular marker
construction does not build arbitrary clipped **table**
images, and does not compare two positions simply by
comparing their lifted integers. It leaves the general
two-sided problem and the joint growth of $F(k,n)$ open.

## 5. Finite checks

Run `python -B verify_modular_hit_markers.py`. The replay
compares the lifted first-record maps against expanded
true words, using the contraction routine for the pivot
addresses. It checked 9,130 prefix requests, 42,240
job-mask pairs and 66,362 shift computations, including
a unit-period control. In 10,521 hits the selected
marker was at least a period beyond the actual first
position. The tests check congruences, payloads, parity
and the resulting periodic addresses. They do not expand
the large lifted blank words. The separate
`verify_first_position_sweep.py` and
`verify_ordinary_winner_comparison.py` replays exercise
the packed mantissas and fork comparison. These are
finite checks, with no Enderton file generation.
