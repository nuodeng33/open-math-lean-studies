# O1 — ordinary paths carrying clipped right-turn weights

Use [the right-turn problem](RIGHT-TURN-TABLES.md).
Each job compares an ordinary first prefix $X[:q-p]$
with a second interval $Y[p:q]$ in a grammar
\[
                    Y_i=Y_{a_i}[:L_i]\,Y_{b_i}.
\]
All static lengths, legal cuts and endpoints have one
joint signed addition graph. Use the same arbitrary
shared activations, constant ports, payloads, first-side
flips, ties and miss values. We count
[literal proof units](LITERAL-PAIR-FORMULAS.md).

A **shadow** is an ordinary binary concatenation grammar
with nonempty words, with some joins marked by IDs of
joins of the clipped grammar. For each nonempty job
specify a shadow root and a static position $p'$ in it.
The following is the path requirement.

> Follow the shadow path to $p'$. Keep just the marked
> joins, reading their IDs and turns. The resulting list
> must be exactly the list of joins and turns on the
> true path to $p$ in $Y$, in order from the root.

The positions, even on different uses of one root, may
differ. A true node may have several representatives
in the shadow. This condition concerns paths only.
The shadow's own letters and lengths need not implement
the clipped streams.

Take $m\ge2$ bounding the numbers of rules, labels and
jobs, the original signed graph size and the shadow
rule count, enlarging by constants as necessary.
Write $L=\lceil\log_2(m+2)\rceil$. Let $P$ be the
additional joint signed addition graph size of the
shadow positions $p'$, assumed polynomial in $m$.

**Theorem.** With this data, the two hit flags, hit
order, ties and final answers together cost
\[
                      O((m^{35/18}+P)L^4)                     \tag{1}
\]
literal proof units. In particular any fixed power
saving for $P$ suffices. An ordinary path can have
arbitrary branch-dependent weights at its marked
joins. There is no congruence assumption relating
them to shadow lengths.

The result does not prove that good shadows always
exist. A direct construction and its cost issue are
given in §6. It does not convert arbitrary internally
clipped **first-side tables** into ordinary words.

## 1. Selecting the fork

Use shadow groups as in [ordinary path groups](ORDINARY-PATH-GROUPS.md).
Take
\[
          B=\lceil m^{1/6}\rceil,\qquad E=\lceil m^{1/9}\rceil,
                     \qquad N=\lceil m^{1/18}\rceil .
\]
Order the shadow rules by length bands of $B$ binary
digits, then topologically within each band, and divide
each band into consecutive groups of at most $B$ nodes.
This is a child-before-parent order with $G=O(m/B)$
groups. Every path visits a group on one consecutive
portion. We use $E$ as a label cutoff and will need
$O(NL)$ first-side image reads per job.

The true interval consists of its first letter
followed by nonempty prefixes of right siblings at
contributing left turns, in order from inside out.
At a join with absolute origin $o$, cut $C=o+L_i$
and surviving exclusive end $e$, the turn contributes
if $p<C<e$, and its prefix has length $e-C$.
Start with end $q$ and clip on each left turn.
See [the interval decomposition](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns).
Throughout, a mark on a shadow node specifies a
true join. Whether the true join contributes is a
separate test.

Those pieces belonging to a single shadow group form
a contiguous interval or the empty set. The
[static interval theorem](STATIC-INTERVAL-UNIONS.md)
tests the $O(mG)$ group intervals. Test the initial
letter separately. Choose the innermost hitting group
on a hit among the remaining pieces. Get all visits
and turns of the chosen shadow group on this path
with one call of the ordinary path theorem. For
each job and group give the highest contributing
index, or none, as a short static field.

Starting with this highest contributor, recover the
others in downward order using only the path through
the group. When the current contributor represents
true join $h$, a lower visited true left turn at $i$
before any intervening contribution contributes
exactly when the path in $Y_{a_h}$ to $L_h-1$ visits
$i$ and turns right. The
[consecutive-turn argument](RIGHT-TURN-TABLES.md#1-locating-the-winning-fork)
also gives that the prefix length at such $i$ depends
only on $(i,h)$. Thus one can precompute all possible
local pair tests and corresponding prefix hit bits,
as well as the actual prefix hit at each group's
highest contributor for each job. Impossible pairs
take defaults. Helper nodes do not participate.

Together there are $O(mB+mG)=O(m^2/B)$ static
interval and prefix tests, costing $O(m^2 B^{-1/3}L)$
gates. These use the original clipped grammar.
Routing $O(B^2 L)$-bit group records, scanning
and finding the lowest successful contributor takes
$O((mB^2+mG)L^3)$ gates. Use the original
[whole-word branch circuit](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit)
to give each whole right child its first hitting
label and payload. On a prefix hit this is the
correct event in the prefix. On the branch requiring
a noninitial hit we now know the **shadow** fork ID
$k$ and its true ID $i$. We still need the position.

### Why the path call adds only the size of the position graph

For clarity, [§§1–4 of ordinary path groups](ORDINARY-PATH-GROUPS.md#1-one-table-per-group-with-a-common-coordinate-system)
use the static positions at two places. First the entry
and exit IDs, end directions, upper digits and absence
flags are short choices for each job-group pair. These
cost $O(mG L)$, even though a position can have $O(m)$
digits. Second the literal shifted probes use the
position plus the fixed beginning of the job's copy
as a **row** shift, and a group and digit dependent
**column** shift. The joint signed graph for the row
shifts costs $O(m+P)$.

For each of the bounded choices of probe sign and
multiplier make the two additive paddings once.
The row padding sums and blank runs are linear in
the joint graph and the number of rows. The large
table length and the address strides are then fixed
shared values. The low-index decoder, high-index
read bases and their progressions reuse these
values, without new copies of the position graph
for individual digits or possible groups. The
rounded descent uses only short local data. In
the unscaled case round the product with unit
length after taking the exact small coordinate,
as in the path theorem. Thus this call costs
\[
       O\big((m^2/B+m^{3/2}\sqrt B+mB^2+P)L^3\big) .           \tag{2}
\]
The $P$ term does not involve multiplying the number
of positions by their bit width. The bound on
position width in the local calculation follows
from the ordinary shadow length, even if the
nonnegative parts of signed expressions are larger.

## 2. Charging turns by shifts inside an ordinary image

We use the [first-prefix comparison](FIRST-POSITION-SWEEP.md#3-the-order-test)
on $X$ later. Concatenate all its required ordinary
binary images and the strict parity images, keeping
the job references, then append a zero. Call this
word $U$, of length $H\ge1$, and let $a_X$ be the
start of a requested copy. The image budget is
included in §5.

Number the shadow nodes in the group order from §1.
Write $n_v$ for a shadow node's length. For each
marked join $v$ representing $i$ give the right turn
a nonnegative weight $w_v\ge L_i$ congruent to $L_i$
modulo $H$. Use the
[signed lift](RIGHT-TURN-TABLES.md#2-reading-a-subset-sum-in-a-literal-table):
if $L_i=A-D$ use $A+(H-1)D$. This is a joint
nonnegative addition graph by substituting the unit
$H-1$ in a copy of the original nonnegative graph.
Give every other edge weight zero, and set $w_v=0$
at unmarked nodes and terminals. Put
\[
 \begin{gathered}
    S=\sum_v w_v,\qquad Q_v=\sum_{j>v} w_j,\qquad
    C=H(1+S),\\
    F=C(2+\textstyle\sum_v n_v),\qquad J=F+C .
 \end{gathered}
\]
Both $F$ and $J$ are multiples of $H$ and
$C\ge H+S$. Products of static quantities here are
made by reinterpreting units in **completed**
addition graphs. For example $F/H$ uses $1+S$
as the unit in a graph for $2+\sum n_v$. We build
these graphs in the displayed order after $U$.
There is a bounded number of such substitutions.

The building blocks are binary images of lengths
$Jn_v-Q_v$. At an ordinary join $v=(a,b)$, to
charge the right turn by $w_v$, concatenate
\[
             I_a\ 0^{Q_a-w_v}\ I_b\ 0^{Q_b-Q_v+w_v},           \tag{3}
\]
where $I_a,I_b$ are the child images. In particular
the right origin is $Jn_a-w_v$ and the left origin
zero. The two gaps are nonnegative since both
children precede $v$. They are sums over intervals
of nodes with a possible extra single weight. For
example $Q_a-w_v$ omits just $v$ among the indices
above $a$. A binary range tree of weights and
$O(L)$ canonical blocks per interval generate all
gaps with $O(mL)$ nonnegative additions. Formula
(3) preserves the announced length exactly.

A stop at a node $v$ uses instead the image
\[
             U^{(F/H)n_v}\ 0^{Cn_v-Q_v}.                       \tag{4}
\]
It has that same length. For
$0\le j<n_v$ and $0\le\delta<H+S$ the read at
$Jj+\delta$ returns $U[\delta\bmod H]$. Indeed
$Cj+\delta<C n_v\le F$, so the read lies in the
initial $F n_v$ slots, and $J$ is a multiple of $H$.
For nonnegative generation of the blank tail use
\[
       C(n_v-1)+H+(H-1)S+(S-Q_v).
\]
The lengths $n_v-1$ use the usual length recurrence
with one child reduced by one. Use (4) also at
unmarked terminal leaves when appropriate. The
powers of $U$ are shared over all $v$ by first
building $U^{F/H}$ and then interpreting each shadow
terminal as this same word.

Let $t$ be the actual first hit offset in the
right child $Y_{b_i}$ of the true fork. Let $W_>$
be the sum of the charged right weights on the
shadow path strictly **above** $k$. Then
\[
 \delta =a_X-p+L_i+t+W_>
     =a_X+T+\sum_{\rm above\ right}(w_v-L_{\rm true(v)}),
       \qquad 0\le\delta<H+S ,                                \tag{5}
\]
where $T$ is the actual hit coordinate relative to
$p$, and the sum uses only marked right turns.
This follows from the true path position formula.
The sum of the unlifted cuts above the fork is its
absolute origin. On this branch $a_X+T$ lies in
$U$, and the added differences are nonnegative
multiples of $H$ with sum at most $S$. We need
to realize (5) at a stop using just $Jp'$ and
short choices.

## 3. Two images per group

Apply the [grouped occurrence construction](ORDINARY-SUFFIX-PARITY.md#2-a-table-construction-given-a-short-list-of-offsets)
to the **shadow** with the weighted images above.
For each group $g$ make two images of all shadow roots
by (3), stopping at the first node of $g$ on each
branch and substituting a replacement of length
$Jn_v-Q_v$ at this entry $v$. Nodes below $g$
can use blank words of the specified length, which
are available by mapping the bits of (4) to zero.
The joins above the group always use (3).

### Before a frequent node

Relative to a given entry $v$ call a group node
frequent if it has at least $4B^2$ occurrences
inside this $v$. Stop the traversal from $v$ at
the first frequent node or upon leaving the group.
There are $O(B^3)$ records per entry, because each
infrequent type occurs fewer than $4B^2$ times
and each expanded record has at most two children.
Record on each visited occurrence the ordinary
origin within $v$ and the sum of right weights
above that occurrence within $v$. Both use
constantly many additions per record. Include
the first frequent occurrences as stops.

For the first outer image use (4) at $v$. When
$k$ occurs before any frequent node on the
selected path, let $\lambda$ be its recorded
right-weight sum within $v$. Read at
\[
                   Jp'+a_X-p+\lambda+L_i+t .                  \tag{6}
\]
The ordinary global origin of $v$ is $o_v$.
Its image origin is $Jo_v$ minus the accumulated
right weights above it, by (3). Thus (6) is at
local coordinate $J(p'-o_v)+\delta$ in (4),
which gives exactly the desired bit by (5).

### At or below a frequent node

For the second image, in the replacement at $v$
pack one section of length $Jn_u$ for each frequent
$u$ and each potential fork $k$ of the group.
Make that section by (3) from $u$, stopping at
$k$ with (4), and pad on the right by $Q_u$ zeros.
Subtrees below the group can use the full blank
images, since no descendant there can return to
this group. Each section costs $O(B)$ new rules.
Write $J\sigma$ for its origin in the replacement,
where $\sigma$ is the sum of earlier sections'
ordinary lengths $n_u$.

The total packed length at $v$ is at most
$Jn_v/4$. Indeed copies of $u$ in $v$ are disjoint
by acyclicity, so $n_u\le n_v/(4B^2)$ and there are
at most $B^2$ sections. The available length
$Jn_v-Q_v$ is at least $2Jn_v/3$ since $J\ge3C$.
Use the [slack lemma](SLACK-ADDITIONS.md) with
relative slack $1/2$ to generate the remaining
blank length by nonnegative additions. Both sides
are supplied nonnegatively, the available length
by (4). This is one shared application on the
numerical graphs for all entries.

On the chosen path let $u$ be its first frequent
node at or before $k$, with ordinary origin
$\beta$ relative to $v$ and recorded weight sum
$\alpha$ there. Read the second outer image at
\[
            Jp'+a_X-p-J\beta+\alpha+J\sigma+L_i+t.            \tag{7}
\]
Subtract the origin of the replacement and $J\sigma$.
In the selected section this leaves
$J(p'-o_u)+a_X-p+L_i+t$ plus the weights above $u$.
Subtract the origin of (4) at the actual occurrence
of $k$ inside this section. The result is
$J(p'-o_k)+\delta$ as required. No other occurrence
of the same $k$ can contain it. The formulas do
not need that a real clip contain any part of
these artificial image words.

### Records, addresses and charges

As in [the occurrence directory](ORDINARY-SUFFIX-PARITY.md#23-indices-and-joint-reads),
for each job and group store its entry and last
stopped traversal record for the path to $p'$.
If it stops at a frequent node this also identifies
$\alpha,\beta$ before any choice of $k$.
When $k$ lies above the stop or there was no such
frequent node, a directory by the last record and
$k$ gives its enumerated occurrence in the first
case. In the second case the entry, $u,k$ identify
the section. The short directory needs $O(B^5 L)$
bits per group and routing costs $O(mB^5 L^3)$.
These records are wiring, independently chosen on
the specified static paths.

The total outer grammar charge is $O(mG+mB^3)$
beyond shared words and numerical graphs. The
enumerations, inner sections and their prefix sums
are included. Formula (6) uses a job-group base
$Jp'+a_X-p$ and a local shift $\lambda+L_i+t$.
For (7) the base also includes $-J\beta+\alpha$,
and the local shift is $J\sigma+L_i+t$.
All products by $J$ use a common copy of each
necessary graph with its unit reinterpreted.
In particular the graph for $Jp'$ costs $O(P+m)$
in addition to the graph for $J$, **once**,
even if many images will be read. The slack
construction for the replacements has no use
for $p'$.

## 4. Supplying the offset

The fork and activation choices refer throughout to
the clipped grammar. For a contributing occurrence
define its fresh set to be the labels of its surviving
right prefix not previously seen in the job interval.
Include the constant true label if needed and ignore
blanks. The fresh sets in a single job are disjoint.
A winning label must be fresh.

Use the [exception and nesting rule](RIGHT-TURN-TABLES.md#3-supplying-the-offset-within-the-winning-piece)
with threshold $E$. The highest contributor in each
shadow group and every occurrence with more than $E$
fresh labels are exceptions. Their number is
$O(mG+m^2/E)$. The whole right child of the true
join can serve as marker for each such demand. The
winning hit of a clipped prefix is still its whole
right child's first hit.

For clarity about the period in this use of the
[modular marker theorem](MODULAR-HIT-MARKERS.md#1-a-marker-need-only-have-the-right-residue),
take as its tables the **finished outer images**
of §3. Each exceptional occurrence is static.
For each requested first-side bit use the base (6)
or (7) excluding $t$, specifying its true right child
as marker root. The marker compiler uses only the
$O(m)$ clipped whole roots. The new periodic dictionary
is the concatenation of the requested outer images
with a final zero. Its grammar
charges each image by one reference after the shared
constructions. Its signed lifts and marker lengths
are built after the dictionary. Applying the modular
test gives the required bit whenever that occurrence
wins, since then (5) proves the **true** address is
in range. Other outputs can be ignored. This step
charges $O(m^{3/2}L^2)$ plus the common graphs,
the number of demands and the selection by fork ID,
with $O(L)$-bit IDs. The new signed lifts use a
bounded number of shared
copies of the shift data, including $Jp'$.

For any other contributor the next higher contributor
is in the same group. With this pair of shadow IDs
fixed, the true IDs $(i,h)$ are fixed, hence so is
the length of the surviving right prefix of $i$.
The earlier part of the job is a suffix of its fixed
true left piece. Thus the fresh sets of this pair
are nested as the starting offset varies. The union
over nonexceptional occurrences has at most $E$
labels. Taking the at most $B$ possible higher
contributors gives a list of at most $BE$ distinct
labels per shadow node. The actual winning label
identifies one slot, except when we already gave
priority to the exceptional case.

The [sparse first-position argument](RIGHT-TURN-TABLES.md#3-supplying-the-offset-within-the-winning-piece)
gives the first positions of these $O(mBE)$ labels
in their respective true whole right children with
$O(m^{3/2}\sqrt{BE}\,L^2)$ signed additions. Indeed
sampling on each first-occurrence path can restart
at a pivot because every earlier occurrence in the
pivot would survive the cut retaining this one.
This works irrespective of the shadow tree.
The lists with label IDs can be routed and searched
at $O(mBE L^3)$ cost.

For the two cases of §3 the nonexceptional local
shift lists have at most
\[
                            R=O(B^5 E)
\]
slots per group. The first case has $O(B^4)$
records across the entries in a group, each with
at most $BE$ slots. The second has $O(B^3)$
entry-section choices, again with $BE$ slots.
Pad their lists, with defaults on unused requests.
Use [the two additive paddings](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions)
on the signed shifts. Make one row for each job,
image and group using the appropriate outer word and
base. The columns are the shifts in group order.
All $GR$ columns reuse the positions and numerical
graphs above. For strides $C_0,C_1$ and base $P_0$
the resulting address has form
\[
                    P_0+C_0 r+C_1 gR+C_1 l
\]
for row $r$ of group $g$ and local slot $l$.
Use one marker per job with the one-hot decoder of
$l$ at its $R$ possible positions spaced by $C_1$.
The gaps use the shared $C_1-1$ blanks. Read with
that same template for all its rows, at the indicated
static bases without $C_1 l$, then select the correct
group and case. This is the
[grouped slot lookup](ORDINARY-SUFFIX-PARITY.md#23-indices-and-joint-reads).
It charges $O(mR)$ gates and template references,
and linear cost in the number of rows and columns
before the short selections. No list of $O(L)$-bit
positions is assumed to contain the long digits of
$t$. The position graphs are used in the padding.

## 5. Order, parity and assembly

For the ordinary first prefix use consecutive groups
of size $\lceil m/N\rceil$ in the
[whole-entry comparison](FIRST-POSITION-SWEEP.md#3-the-order-test).
The first hit on this side is the whole root's
first hit if it survives the prescribed end. Its
path can be compared with the position $T$ from
the other side by fingerprints on these groups and
the first-appearance exit scores. At the first
different group the path to the first-side hit is
canonical from its common entry, so the exit score
at $T$ decides the order. No displacement mantissa
is needed. The image grammar and whole-entry costs
are $O((m^2/N+mN)L^3)$ with $O(NL)$ *bits* to
read for each job. Include the strict first-side
parity image for a second-side win. On other branches
use the first-side answer, the static miss parity,
or the direct initial-letter comparison as appropriate.
The order test and all literal read families use
a bounded number of literal and ordinary layers as
in [the literal proof interface](LITERAL-PAIR-FORMULAS.md#1-a-finite-list-of-literal-formulas).

In addition to $P$ the powers charged above, suppressing
logarithms, are bounded by a constant times
\[
 \begin{aligned}
   &m^2 B^{-1/3}+m^{3/2}\sqrt B+mB^5
       +m^2/N+mN\\
   &\quad + (m^2/B+m^2/E)N + mR
       + m^{3/2}\sqrt{BE}.
 \end{aligned}
\]
The image grammar and numerical data each enter only
a bounded number of subsequent constructions. In
particular the slack calculation can use a shared
length graph for $H$ obtained by summing the lengths
of the original image roots in list order. It does
not require a separate copy of the whole image
grammar per length. All these terms fit (1) with
the indicated $B,E,N$. The logarithmic allowance
includes the routing, numerical list and slack costs.
The one-row arithmetic identification, when needed,
still concerns the original clipped grammar. For
the [aligned reduction](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope)
the resulting written cost for jobs under these
hypotheses is
\[
             O\left(m^{79/40}L^3+(m^{35/18}+P)L^5\right).
\]

## 6. Obtaining the shadow positions

A direct choice uses the original DAG, ignoring all
clips, with an empty leaf represented by a dummy
letter. At every join one can optionally add a fixed
nonnegative blank length after the shadow left word.
Include its addition construction in the shadow rule
count. More explicitly, the new main join has the
padded left word and the ordinary right child, and
only the main join is marked. Denote its left length
by $A_i$, and put $\Delta_i=A_i-L_i$.
For a given valid true path to $p$, following its
turns in this grammar gives position
\[
                     p'=p+\sum_{i\text{ turning right}}\Delta_i.
                                                                    \tag{8}
\]
The additions are exact path lengths. Taking residues alone would be insufficient.
On following the prescribed path the left turns
never need to enter the padding. This proves the
shadow condition. No powers of two are required for
these $\Delta_i$.

For example the following suffice to give a power
saving in (1).

* There are $O(m^{2-\delta})$ right-turn incidences
  in (8) with $\Delta_i\ne0$ for some fixed $\delta>0$.
  All the other left and right visits remain unrestricted.
  Use the length graph once and a direct sum per job.
* For each job the difference between its shadow position
  and a given jointly additive approximation has
  $O(m^{1-\delta})$ bits. The approximation graph may
  itself have size $O(m^{2-\delta})$. Add the signed
  errors by binary spelling.
* Assign an integer potential $f_i$ to each true node,
  with the potentials supplied jointly by a linear
  signed graph. On a transition $i\to j$ let $e_{ij}$
  be the discrepancy of its shadow and true edge
  shifts (zero on the left and $\Delta_i$ on the
  right in (8)), minus $f_i-f_j$. Parallel edges
  retain their directions. Suppose outside
  $O(m^{2-\delta})$ exceptional **visits**, all the
  remaining $e_{ij}$ lie in the integer span of
  $O(m^{1-\delta})$ fixed jointly additive values
  with coefficients bounded in absolute value by
  a fixed polynomial in $m$. Then telescope the
  potential and supply the total coefficient of each
  generator per job. There are at most $m$ visits
  on a path, so binary doubling and addition cost
  $O(m^{2-\delta}L)$ jointly. Add the exceptional
  discrepancies directly. This is a condition on the
  actual data and does not require verifying any
  uncharged numerical assertions inside PA.

On irregular ordinary shadows one need not reconstruct
the original masks as a list of integers at all. For
instance if the original masters are already ordinary,
$p'=p$ is sufficient even when arbitrary unused rule
IDs intervene throughout the indexing. The point of
(1) is to allow path information to reside in the
ordinary tree structure as well as in a signed graph
of its coordinates. Merely lifting every discrepancy
to a multiple of the period does **not** establish
a small $P$. One must still locate the correct
occurrence by a genuine shadow path.

## 7. Finite checks

Run [`python -B verify_shadow_paths.py`](verify_shadow_paths.py).
The replay used 3,200 intervals, including 3,068
paths with a changed coordinate, 774 proper internal
cuts and 3,165 unmarked helper joins. It passed
7,320 group decodings and 7,136 tests of the weighted
address at first occurrences of fresh labels. These
included 314 uses of frequent-node sections, 289
with a further descent inside the chosen section.
It reads the weighted images by their exact length
and origin formulas. The test does not build PA
files, price optimal shadow positions or verify the
asymptotic estimate by timing.
