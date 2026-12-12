# O1 — recovering a requested part of an arbitrary ordinary path

Use the [literal output interface](LITERAL-PAIR-FORMULAS.md).
In an ordinary binary concatenation grammar allow arbitrary
ratios of the two child lengths. There are $O(m)$ rules,
$O(m)$ requests and a joint signed addition graph of size
$O(m)$ for the requests' static letter positions. A request
has a fixed nonempty root $X$ and a position $0\le p<|X|$.
The paths to the requested letters are static. We want to
read different parts of them selected by **input bits**.
Reading the whole paths explicitly would cost up to
quadratically many bits.

Let $L=\lceil\log_2(m+2)\rceil$. Remove empty children by
aliases and increase $m$ by constant factors so there are
at most $m$ nodes and word lengths are at most $2^m$.
Number children before parents. Fix an integer $1\le B\le m$,
put $w=B+7$, and use the length bands
\[
             2^s\le |X_i|<2^{s+B},\qquad s=0,B,2B,\ldots .
\]
Within each band split the node list in topological order
into groups of at most $B$ consecutive entries, the last
possibly shorter. Use increasing band, then increasing
group order. This is still a child-before-parent ordering
since the children of every join are shorter. There are
$O(1+m/B)$ groups. A path meets any one group in a
possibly empty consecutive part of the path.

**Theorem.** On one independently chosen group per
request, all the path visits and turns in those groups
are available at joint cost
\[
    O\big((m^2/B+m^{3/2}\sqrt B+mB^2)\, L^3\big)                 \tag{1}
\]
in literal proof units, including the graph totality
argument. In particular $B=\lceil m^{1/3}\rceil$ gives
$O(m^{5/3} L^3)$. The output can be given by the turn
and visit bits in the $B$ local slots plus the group
index. Padded slots never report a visit. The exponent
is for the specific proof model with raw string
abbreviations, not a bounded-fan-in gate estimate.

## 1. One table per group with a common coordinate system

For a fixed group $G$ stop the expansion of every root
at the first visit to this group on each branch. A
stopped node of length $x$ will be replaced by a binary
word of the **same length**. Other terminal letters are
replaced by zero. Outside $G$ retain the original joins.
This costs at most $O(m)$ joins per group besides the
replacement words. All ancestors and all other pieces
preserve their lengths. In particular the whole interval
occupied by the entry node on the true path to $p$
survives in this spelling, even if an earlier branch of
the same root stops elsewhere.

For $s\ge 2w$ define
\[
          d_i=\lfloor |X_i|/2^w\rfloor,\qquad
          e_i=|X_i|-2^w d_i
\]
for each $i\in G$. Its replacement spells the first
$2^w$ values of the binary digit-sum parity $T$, each
repeated $d_i$ times, followed by $e_i$ copies of
$T(2^w)$. The truncated lengths $d_i$ for **all** nodes
are generated together in $O(m)$ additions, using the
original length recurrence shifted by the same $w$
digits and one fixed carry per join. Each $e_i$ costs
at most $O(w)$ additions by binary spelling. Starting
with the constant zero and one runs of length $d_i$,
doubling with the complementary word in the other half
takes $O(w)$ more rules per replacement. Each node
requires a replacement for only its own group. For
$s<2w$ take $d_i=1$ and use the unscaled word
$T[0:|X_i|]$. Its length has at most $2w+B$ bits, so it
costs $O(B)$ rules as well. Descend the doubling grammar
to the prefix boundary and concatenate the left pieces.

For each $G$, concatenate all the transformed request
roots, including repetitions, in one fixed order. The
result has a common length $H$, and root number $j$
has a common starting coordinate $P_j$ regardless of
the group. Concatenate these long words in group order,
using group numbers starting at zero. The resulting
table has an ordinary grammar of size
$O(m^2/B+mB)$. The base addresses $P_j+p_j$ are
jointly signed additive with $O(m)$ nodes. This is the
step where the cost model for the original query
positions matters.

## 2. Finding an approximate local coordinate

For each request and group, keep a short static record
of the entry node $i$ and last node $U$ visited in that
group, or an absence flag. Include the outgoing turn at
$U$ if it is a join. The additional constant-size choices
specified below also go in this record. One scan per
request selects the record for its input group, costing
$O((m^2/B+m)L)$ gates jointly.

Write $a$ for the position of $p$ within its actual
entry node $i$, and put $S=2^s$. All positions in the
replacement have value $T(\lfloor a/d_i\rfloor)$ at
local position $a$, since $e_i<d_i$ in the stretched
case. Let $q=\lfloor a/d_i\rfloor$ and
\[
      k=\begin{cases}
        \lfloor\log_2 |X_i|\rfloor+1 & s<2w,\\
        w+1 & s\ge2w.
      \end{cases}
\]
In both cases $q<2^k$ and $k=O(B)$. Supply its highest
$\min(k,5)$ bits in the short record, along with the
choice of one of the two directions along the entry
word, pointing to its farther endpoint. To recover each
remaining bit $r\le k-6$ read
\[
        P_j+p_j+G H\ \mathbin{\pm}\ t\,2^r d_i,\qquad
                                 0\le t\le4 ,                 \tag{2}
\]
where a read specifies a coordinate of the table of §1.
The largest displacement is at most $|X_i|/8$:
$4\cdot2^{k-6}d_i\le |X_i|/8$. Thus every read is inside
this very occurrence of $i$. The values are
$T(q\pm t2^r)$. In particular no absolute origin of
that occurrence is needed.

Use the [five-letter identity](SHIFTED-LITERAL-DIGITS.md#2-reading-a-digit-using-the-same-table-for-every-scale).
For the forward sign an equal pair at slots $t,t+1$
gives bit $1-(t\bmod2)$ of $q$ at position $r$.
For the backward sign it gives $t\bmod2$, since the
smaller high quotient is $\lfloor q/2^r\rfloor-t-1$
and is odd. The common low digits only complement all
the values together. Hence all $q$ digits are available,
including when a tail cell has index exactly $2^w$.

## 3. Paying for all digit probes together

In (2) the group number is determined by the entry $i$.
Take separate tables for the bounded choices of sign
and $t$. Each table has a fixed row per request and
columns $(i,r)$ ordered first by node, then by digit
padded to a power of two $R=O(B)$. Their signed shifts
$G H\pm t2^r d_i$ require $O(mB)$ additions altogether,
using the joint $d_i$ graph and successive multiples
of $H$. Pad missing queries with any fixed node.

Use [the two additive paddings](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions)
to convert these requests to addresses of the form
\[
                  P+C_0j+C_1(iR+r).
\]
The construction allows different row and column counts:
make the row word $U$ with the actual number of rows,
then one padded copy per column. Alternatively pad both
counts to $O(mB)$. This costs $O(m^2/B+mB)$ jointly
including the table in §1. Even unused addresses land
inside the outer padded table. Only the requested digits
of actual visited groups need to have the interpretation
in (2).

For clarity, split $i=fJ+z$ with $J$ a power of two
of order $\sqrt{mR}$ capped at the padded node count
of order $m$. Use one [marker template](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts)
per request at position $C_1 R z$. The low-address
decoder needs $O(J)$ gates, and all marker gaps have
the same blank length $C_1 R-1$, available by
nonnegative sums. Pad the node count to a multiple
of $J$ in the address construction. For each possible
$f$ and each $r$ read using the same template, at
the static base $P+C_0j+C_1(fJR+r)$. Ordinary selectors
choose the correct $f$. All bases form arithmetic
progressions within the two indices, requiring bounded
work per base after common setup. Thus the total for
the requests, beyond this shared construction, is
\[
    O\big(m(J+(1+m/J)R)\big)=O(m^{3/2}\sqrt B).
\]
It is important that the choice of entry $i$ is the
**same for all digit probes** of one request. A separate
template per requested bit is unnecessary. As in the
literal interface use one decoder stage, the literal
formulas and subsequent ordinary gates. The high
digits and direction from §2 are selected separately
from the short records.

## 4. Descent in the group

For a nonempty visit take an occurrence of the last
node $U$ as in §2. It contains the requested letter
and has length at least $S$. Move the letter's coordinate
towards a farther endpoint of **this** occurrence by
$S/4$, using continuous coordinates with an exclusive
right endpoint. Choose the sign by one advice bit,
independent of the choice of direction in (2).
The resulting test point is at distance at least
$S/4$ from both ends of $U$. The proof is the same
interior-point principle as in [the name descent](FIRST-DIFFERENCE-BANDS.md#3-rounded-descent-with-exact-restarts).

Use the recovered $q d_i$ in place of $a$ when
forming the test point. In the unscaled case it is
exact, and in the stretched case the absolute error
is less than $d_i\le S/128$ since $|X_i|<2^{s+B}$.
Use a local grid of spacing
\[
                   \delta=2^{s-(w+L+10)}
\]
and store all left lengths in that group rounded down
to this grid. Store integer grid units, requiring
$O(B+L)$ bits including sign and headroom. In the
stretched case store $d_i$ rounded down too. Here
$q\le2^w$, so the product with $q$ has additional
error at most $2^w\delta$. In the unscaled case form
$q d_i=q$ exactly in $O(B)$ bits and round **this
coordinate** down to the grid, at error below $\delta$.
Rounding the unit itself would incorrectly give zero
when $\delta>1$. The shift $S/4$ is represented exactly.
During descent the accumulated error on any split
from rounding left lengths is at most $m\delta$.
These errors together are strictly below $S/4$.

Fetch the selected group's records for each request,
using one source per group and one read per request
in [joint sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly).
Each record has $O(B(B+L))$ bits, including child IDs,
local indices and lengths. Select the entry's rounded
$d_i$ inside this record and use schoolbook integer
multiplication in the stretched case. In the other
case shift the exact $q$ into grid units. Start with this approximate shifted
coordinate relative to the entry. In descending group
order skip any node other than the current one.
At each visited join **above** $U$, compare the local
coordinate with the rounded left length and subtract
the latter on a right turn. These choices are exact:
the whole occurrence of $U$ belongs to the true chosen
child, so the split has the required margin from the
test point. At $U$ itself use the recorded outgoing
choice, or end at a terminal. No address or comparison
below $U$ is needed. Acyclicity prevents reaching an
earlier copy of the same last node on the path.

This takes $O(m B^2 L^3)$ units including routing.
Combining §§1–4 gives (1). The role of the small-band
replacement in §1 is essential: even one length band
can have $m/B$ groups, so writing an exact $B$-bit
coordinate for each small-band visit need not save
any power over quadratic.

## 5. One-sided decisions on arbitrary intervals

Here is an application without any balance, flip or
sparsity restriction. For $O(m)$ intervals $X[p:q]$
in an ordinary grammar with a common label mask and
jointly additive endpoints, return the first active
letter's label, hit bit and payload corrected by the
preceding flip parity. On a miss return the full parity
and a default label. Under the same literal assumptions
these simultaneous outputs cost
\[
                        O(m^{9/5} L^3)                        \tag{3}
\]
units. The activation bits may be arbitrary candidate
bits. As in the [one-row interface](LITERAL-PAIR-FORMULAS.md#2-using-the-list-in-the-arithmetic-proof),
external formula construction does not replace the
separate numerical verifier when applied to PA syntax.

Handle empty and singleton intervals directly. For
a longer one take the lowest common join of $p,q-1$.
The interval is the suffix in its left child starting
at $p$, followed by the prefix in its right child ending
at $q-1$. These are actual whole child occurrences in
an ordinary grammar. Compute the prefix hit by the
[sampled endpoint test](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit),
using only its externally selected boundary path.
On a prefix hit the first event is the whole child's
first event, with the same preceding parity inside it.
For all whole nodes readouts, first labels and static
parities use one topological circuit on the common mask.
In particular a first hit on the right child at a join
has its corrected payload XOR-ed with the whole left
parity when the left child misses. A fixed parity before
the right prefix accounts for the preceding suffix.

In the suffix use the initial letter separately, then
the complete right siblings of left turns on the path
to $p$ strictly **below** the common join, in increasing
node order. Group them as in the theorem. Each group
uses the trace inside the left child only, so one
additional static cutoff per request suffices when a
group also contains the common join or ancestors.
There are $O(m^2/B+m)$ traces across all requests.
The OR of the sibling hits on one trace is all that
is needed to find a winning group.

To price these ORs, select pivots meeting the first
$u=\lceil\sqrt B\rceil$ visits from the top in every
trace of length at least $u$. Rules on a trace are
distinct. Sampling with probability
$\min(1,6\ln(m+2)/u)$ and a union bound give a choice
of $O((m/u)L)$ pivots. At each pivot word list the
labels in order of last appearance from right to left,
and compute cumulative ORs along the list. Siblings
from a pivot **inclusive** through the end of the
trace form exactly a suffix of that pivot word.
Indeed descending while setting aside those siblings
leaves the exiting child, or the final letter, followed
by the set-aside pieces up to the right end of the
pivot. Any initial part before the exiting child is
irrelevant. Thus a static wire gives the suffix OR
by the [last-occurrence rule](STATIC-INTERVAL-UNIONS.md#1-two-orders-of-occurrence).
Above that pivot or on a short trace, inspect up to
$u$ sibling flags directly. Total cost, including a
scan for the first successful group and its static
preceding parity, is
\[
             O((m^2/u)L+(m^2/B+m)(u+L)).
\]
Ignore traces with no contributing siblings.

Apply (1) once per batch to the selected group using
the **original** $p$ in the original word. No relative
address at the common join is supplied. Filter by the
common-join cutoff, read the whole right-child flags,
labels, corrected payloads and static parities from
the routed group, and find the first successful left
turn in increasing order. The preceding flip parity is
the stored parity before that group XOR the whole
parities of the earlier contributing siblings in the
group. This includes even siblings on which every
activation is false. The first letter and the final
prefix have the priority given above. With
$B=\lceil m^{2/5}\rceil$ all these costs fit (3).

For a two-sided pair this gives both **individual**
first labels and values in ordinary master words.
A selected sibling ID does not locate its occurrence
inside a long word. In particular comparing the two
relative first positions, and obtaining first-side
parity at an earlier second-side winner, are separate
obligations. Also, arbitrary internal prefix clipping
would interrupt a replacement word in §1. The
construction assumes ordinary joins, not merely a
joint addition graph for arbitrary clips. No general
asymptotic for the original Löb overhead follows here.

## 6. Checks

Independent AI review checked the stretched probes,
corrected a possible overcharge for small bands by
using unstretched prefixes there, and supplied the
shared digit-template and suffix-pivot refinements.
Run `python -B verify_ordinary_path_groups.py`.
The [finite replay](verify_ordinary_path_groups.py)
tests local positions by accessing the transformed
grammars directly. It checked 3,353 unscaled and
5,946 stretched group requests, 25,836 visits, 36,266
forward and 36,252 backward digit probes, and 3,584
one-sided answers against literal scans. A separate
four-position regression on a doubling grammar with
$B=36$ and $s=72$ failed with the previous unit-rounding
rule and passes after the coordinate correction. The
asymptotic costs are unchanged. The replay
tests index and decision semantics, not the total proof
cost or an emitted PA certificate.
