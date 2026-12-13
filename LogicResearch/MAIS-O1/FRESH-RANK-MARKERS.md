# O1 — decoding fresh-label ranks in clipped suffix tables

Use the [independent suffix problem](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem)
and [literal PA interface](LITERAL-PAIR-FORMULAS.md).
The number of rules, labels, jobs and nodes of the joint
signed addition graph of lengths and cuts is $O(m)$, with
$m\ge2$ and $L=\lceil\log_2(m+2)\rceil$. Children precede
parents. Both streams permit arbitrary prefix clipping.
Activations are independent bits shared by all occurrences
of the same label, as in that problem.

**Theorem.** All simultaneous answers with the original tie,
miss and strict prefix parity conventions cost
\[
                         O(m^{87/50} L^5)                     \tag{1}
\]
units in a bounded number of ordinary and literal layers,
including their totality charge under the stated assumptions.
The result uses string abbreviations for formula fragments.
It does not establish (1) for ordinary Boolean circuits alone.
The price of the separate one-row calculations is unchanged.

The [neighbor table](TRIE-FORK-OFFSETS.md) identifies the
next contributing turn $h$ given the winning turn $k$.
Here some tables must identify **both** turns. We use the
fact that in a suitable label order, having sufficiently many
fresh labels is one comparison against a fixed path.
The cost of the corresponding physical offsets is reduced
independently by [blocking the cut paths](DENSE-PREFIX-POSITIONS.md).

## 1. Sizes, incidence lists and inherited calculations

Take $b$ a power of two with $b^{50}\asymp m$, large enough
that padding the counts to $b^{50}$ suffices. We count powers
of $b$, so the target power is $87$. Use the following sizes.
\[
 \begin{array}{c|r}
  \text{shorter-side exit group} & b^{37}\\
  \text{coarse group on the longer side} & B=b^{26}\\
  \text{table group for the final branch} & D=b^{17}\\
  \text{basic group and fresh-label cap} & A=b^{13}\\
  \text{low label slots} & F=b^{11}\\
  \text{small window} & J=b^4\\
  \text{ordinal cap} & s=b^2
 \end{array}
\]
All groups and windows are aligned intervals of rule indices,
starting at zero. In particular $J$ divides $A$, which divides
both $D$ and $B$. Pad by dummy slots. Use $X$ for the shorter
word and $Y[p:q]$ for the matching interval of the longer
word. The remaining orientation is handled by exactly the
same computation, with its prescribed priorities and parity.

Use [the packed shorter-side word](PACKED-EXIT-MARKERS.md#1-a-single-sampled-word-for-all-shorter-side-fields)
with the stated exit size. There are $O(b^{13}L)$ image
bits per job at cost $O((m b^{37}+m^{5/3})L^3)$.
Within each of a bounded number of batches the ordinary
images can be concatenated with a final zero into a word
$U$ of length $H$. For job $j$ and field $f$ the required
letter is
\[
                   U[\alpha_{jf}+K T],
\]
where $T$ is the relative winning position on $Y[p:q]$ and
$K$ is a common positive stride. The shifts include the image
origins. The required indices are in range, $\alpha_{jf}\ge0$,
and the ordinary graphs for the fields, strides and shifts are
charged as in the packed construction. This includes a separate
strict parity image when needed.

On $Y_i=Y_{a_i}[:L_i]Y_{b_i}$ remove empty left parts by
aliasing. By [the hashed locator](HASHED-CONTRIBUTOR-PATHS.md)
in $O(m^{5/3} L^4)$ units obtain the winning fork $k$, its
next larger contributor $h$ when present, and the winning
label and payload. Handle no hit or a winning initial letter
separately. A winning label is fresh in its piece, since an
earlier occurrence would already have hit. Let $f_k$ count
fresh labels in the piece of this job, ignoring blanks and
including a constant active label when necessary.

### Tops and sparse incidences

A top at any scale is the largest contributor of a nonempty
group of that size in the job. First give every $B$-top
its own whole-sibling marker per field. Then put all remaining
$A$-tops and all remaining incidences with $f_k>A$ on the
job's single sparse list in increasing order. There are
$O(m/B)$ first cases and $O(m/A)$ sparse entries per job,
since fresh sets are disjoint. Test membership by ordinary
scans. For these branches keep the
[one-marker construction](PACKED-EXIT-MARKERS.md#3-one-marker-for-a-sparse-list-of-surviving-prefixes)
with $B$-groups for the right-turn tables. Its joint table
charge beyond the supplied images is $O((m/B)(m+B^2))$.
The per-field top reads cost $O(m^2 b^{13}L/B)$ slots.
Every sparse entry has a next larger contributor in the same
$B$-group, even when the entry is an $A$-top. Its marker must
use its actual retained prefix.

Here it would be too costly to apply the generic prefix
compiler separately to all the possible pairs with gap at
most $B$. Instead use [the boundary path argument](HASHED-CONTRIBUTOR-PATHS.md#1-prefix-flags-by-unwinding-the-boundary-path)
with modular markers in place of OR flags. For each $h$
follow $L_h-1$ in its left child through the preceding $B$
slots. The one residual prefix per $h$ has a signed length
obtained by subtracting the traversed right cuts. Compile
these $O(m)$ prefixes and all retained left pieces by
[the pivot construction](MODULAR-HIT-MARKERS.md#2-compiling-all-prefixes-jointly)
modulo the finished table period. Besides the $O(mB)$
signed graph this costs $O(m^{3/2}L^2)$. Unwind every
path. At a right turn $k$ the current prefix marker is the
required one for $(k,h)$, then prepend the fixed left-piece
marker. A left turn leaves it unchanged. Concatenation
preserves the modular first-occurrence property. This adds
$O(mB)$ rules. Now use the original stretching by $K$,
front shifts and final padding to zero total residue. The
$O(m^2/A)$ sparse concatenations are shared by all fields,
which require just one read per job and field on this branch.
The first active sparse piece is correct whenever the true
winner belongs to that list. All these costs fit (1).

### Dense incidences

Each remaining incidence has $k,h$ in one $A$-group and
$f_k\le A$. For each such used pair, keep the union of its
dense fresh sets in order of increasing last occurrence
in $P_k=Y_{a_k}[:L_k]$, absent labels first with a fixed
tie order. Their true fresh sets are initial segments,
so at most $A$ slots suffice. Write $r$ for the winning
label's zero-based slot. Route the selected list by
$(k,h)$ using [sorting with reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly)
and compare with the known label to find $r$. Even the
whole list inventory has only $O(mA^2)$ entries. The first
position $t_{k,h,r}$ in $Y_{b_k}$ of each listed label is
supplied by [the dense-prefix bound](DENSE-PREFIX-POSITIONS.md)
with $U=A$ there and slot blocks of size $b^6$. This costs
$O(b^{85}L^2)$ signed additions. Slots have flags and
dummy defaults. If $d_i^R$ is the right-turn bit at $i$ on
the path to $p$, the required position is
\[
                 T=-p+L_k+t_{k,h,r}+\sum_{i>k}d_i^R L_i .   \tag{2}
\]

## 2. Reading a table controlled by a finite scan

Here is the precise table convention for the remaining
branches. Each branch has its own fixed digit layout. The
digits encode the path to $p$, additional static data of
the job and zero selector fields. A path symbol is 1 for
a left turn, 2 for a right turn, and 0 for no visit.
A layout can include repeated copies in specified orders.
Only one original copy per slot has a nonzero right-bit
weight. In each chosen table group a spare selector at
the high end of its digits specifies a variant. All selector
fields of unchosen groups stay zero. Write $a$ for the
total number of digit bits and $d'$ for the resulting
integer. In every branch groups are ordered by increasing
significance with rule index. The scan reads most significant
bits first.

The purpose of a chosen variant is to identify $k,h$ on
its promised branch and apply the shifts in (2). In the
scan, enable the weight of an original right bit when its
index exceeds $k$. An online decision to enable it before
knowing the final $k$ is sufficient if it gives the right
answer on used inputs. At one stage spend an extra reserve
to apply the chosen offset $L_k+t_{k,h,r}$. This stage can
depend on the state, with the convention below. All controls
are over static finite lists used to build ordinary words.

### Padding and state transitions

Use nonnegative lifts $w_i\ge K L_i$ congruent to $K L_i$
modulo $H$ for the original right bits. Likewise use
$u_{k,h,r}\ge K(L_k+t_{k,h,r})$ with the same residue as
this expression. For a signed value $x-y$ with nonnegative
parts use $x+(H-1)y$, copying its graph with the corresponding
unit. The value $H-1$ is the ordinary length before the
last zero of $U$. Take
\[
 E=\sum_{k,h,r} u_{k,h,r},\quad
 S=E+\sum_i w_i,\quad F_0=H(1+S),\quad J_0=F_0+S .
\]
Missing offsets use zero. All omit-one sums are available
by two cumulative sums. The common leaf is $U^{1+S}$,
using the completed numerical graph of the repetition
count with unit $U$.

Use [the padded digit rule](TRIE-FORK-OFFSETS.md#3-inserting-a-label-offset-in-the-subset-table).
At digit position $l$ of weight $w$ (possibly zero) let
$R$ be the still unspent reserve in the **low-to-high**
construction, initially $S$. Use two words of length
$2^lJ_0-R$ from the states reached on the two bits. For a
state before the digit in scan order make
\[
                  0^w W_0\,0^{R-e}\,W_1\,0^e
\]
with $e=w$ when enabled and zero otherwise. Its length is
$2^{l+1}J_0-(R-w)$ and the origins are $w$ and $2^lJ_0+w-e$.
A control bit with zero weight can still select the next
state. A fixed number of bit transitions reads a path symbol.

For a reserve operation of size $E'$ insert
$0^{E'-u}W0^u$ with a prescribed $0\le u\le E'$, reducing
$R$ by $E'$ without spending a digit. This permits a separate
target state. One can use a single such operation of size
$E$ once the selected offset is known. For a scan discovering
the winning pair at a variable slot use one operation per
possible discovery slot $i$ in the chosen group, with size
$E_i=\sum_{h,r}u_{i,h,r}$, and one further operation for
the rest of $E$ with applied shift zero. Only the actual
discovery uses $u_{i,h,r}$, with zero applied at other slots.
The discovery operation goes immediately after the slot in
scan order, before dropping its state information. The
remaining reserve and each padding length have constant
cost per transition, using suffix sums in layout order
and the omit-one sums within each reserve. Every variant
spends the full $E$ inside the chosen group, before reaching
its selector in construction order. Thus construction
lengths agree at the selector merge even if the insertion
positions depend on the variant.

For each chosen group use the common lower digits with
weights disabled, the variants on its own digits, a binary
tree on the spare bits choosing a variant, and then common
higher digits with original right weights enabled. Selectors
in other groups have zero weights. At the top this gives
a word $U_g$ of length $2^a J_0$. The total origin of the
selected leaf on a promised input is
\[
                 J_0d'+S-\sum_{i>k}d_i^R w_i-u_{k,h,r}.
\]
Consequently the intended bit is
\[
                          U_g[J_0d'+S+\alpha_{jf}-Kp] .       \tag{3}
\]
Indeed the local offset equals $\alpha_{jf}+KT$ plus the
excesses of the selected lifts over the true scaled values.
Those excesses are multiples of $H$ with sum at most $S$.
The offset is in $[0,H+S)\subseteq[0,F_0)$, so the address
lies inside that leaf. This also justifies following the
specified digits in the presence of padding. On unused
inputs allow arbitrary deterministic defaults and legal
reserve choices.

### Reading duplicated symbols and static tags

Concatenate the $U_g$ with initial blank padding $K2^{m+1}$
using $m$ enlarged to bound the original number of rules.
It dominates $Kp$ by doubling. Write $H_*$ for this dictionary
length and $O_g$ for a group's origin. Use $m+2$ copies.
For each edge $i\to j$ sum the powers $J_0 2^l$ of all set
bits of its path symbol, including every duplicate, to obtain
the edge amount $c_{ij}$. These bit sets are disjoint along
a path, since each rule has its own positions. Let $c_i^0$ be
the all-left path sum from $i$, zero at a terminal. As in
[the original path reading](TRIE-FORK-OFFSETS.md#4-reading-the-packed-address-and-selecting-the-column)
put zero on left edges and $H_*+c_{ij}+c_j^0-c_i^0$ on right
edges. The complement in $3H_*$ is
$c_i^0+(H_*-c_{ij})+(H_*-c_j^0)$. The sums and complements
have nonnegative graphs of $O(a\log(a+2)+mL)$ nodes beyond
the given words. In a persistent binary tree of the digit
slots store both set and unset sums in each subtree.
Update the left child's tree by setting the rule's left
bits and use the same construction from the zero tree for
single edges. There are $O(a)$ insertions. An unset sum
plus $J_0$ complements in $2^aJ_0$ and the remaining lengths
and padding extend it to $H_*$. This also supplies the
complement in the repeated dictionary. All $a$ below are
polynomial in $m$.

For job $j$, let $z_j$ be its integer of static tags, with
zero path and selector bits. There are $O(1+m/A)$ tags
per job, each of $O(L)$ bits. Form $J_0z_j$ by summing
the corresponding powers once for each tag. This costs
$O(m(1+m/A)L)$ over the jobs. The term for selecting a
variant $v'$ in group $g$ is $J_0 2^{e_g}v'$ for the
lowest selector position $e_g$. These multiples use
successive sums. All three sets of digit positions are
disjoint, so their addition creates no carries.

Apply [signed dispatch](BOUNDARY-LEAF-CHARGE.md) to this
repeated dictionary. At the root $v$ the right weights
plus $c_v^0$ telescope to the path part of $J_0 d'$ plus
one $H_*$ per right turn. The unshifted input offset to
the dictionary is nonnegative by its initial padding,
and after the path shifts it is in range by (3) and
the extra copies. With $A_v,J_*$ the returned base and
stride, the final ordinary word is therefore read at
\[
 \underbrace{A_v+J_*p+c_v^0+J_0z_j+S+\alpha_{jf}-Kp}
          _{\text{row }(j,f)}
       +\underbrace{O_g+J_0 2^{e_g}v'}_{\text{column }(g,v')} .       \tag{4}
\]
There is no $k$-dependent shift outside the table other than
the chosen column. The extra dispatch charge is $O(m^{5/3}L^3)$
per construction. Its grammar parameter counts the original
$Y$ and cut graph. The supplied dictionary and edge-weight
graphs are additional shared inputs. Even with repeated
digits one uses the same original $Y$ rules. All signed
graph copies with a common positive stride as unit are
made once per construction.

### Column allowance

We can afford $O(b^{61})$ selectable columns per job
provided they are given by a common inventory and the
block copies specified below. Apply [two-index padding](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions)
to the $O(m b^{13}L)$ rows and the inventory once.
With the common padding constants this makes one block
of a common stride $C_1$ per column and a fixed inner
address per row. A block copy retains all its original
padding, so a per-job dictionary can concatenate whole
inventory ranges in another order by reference, as in
[the block copying rule](SPARSE-FORK-BLOCKS.md#3-static-columns-can-be-copied-in-whole-blocks).
All padding sums and origins use the shared graphs.
Pad each applicable dictionary to a fixed capacity of
$O(b^{61})$ with dummy blocks, using shared doubled copies.
For a common dictionary one copy suffices.

Write the selected local index as $b^{37}u+v_0$ with
$0\le v_0<b^{37}$. Build one marker per job at $C_1v_0$
by ordinary one-hot selection of this low part. Use
the [same marker](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts)
for all its fields and all $O(b^{24})$ possible high parts
at their respective static shifts, then select the true
high part. All these reads and selections cost
\[
            O\big(m(b^{37}+b^{13}L\, b^{24})L^2\big)
\]
units. Off the used branches the addresses may give
arbitrary bits. All literal formulas remain well formed.

## 3. Low slots and large gaps

**Low slots.** If $r<F$ use the [neighbor patterns](TRIE-FORK-OFFSETS.md#2-recovering-the-neighbor-from-the-path-digits)
in $A$-groups to recover $h$ inside the table from the
true path symbols, with variants $(k,r)$. Use the full
remaining part of the $A$-group as candidate range.
The largest matching candidate is $h$ by the consecutive
turn property. Apply (3) with one offset insertion using
the recovered state. There are $O(mF)=O(b^{61})$ columns.
The table grammar costs
\[
                 O((m/A)m + mF(A+A^2))=O(b^{87}).
\]
The two-bit path symbols need no extra copies or tags here.

**Large gaps.** Now let $r\ge F$ and $h-k\ge J$.
Select by the aligned $J$-window of $k$ and by $r$,
using $A$-groups for the tables. There are
$O((m/J)A)=O(b^{59})$ columns. In the static tags of
each job put the largest actual contributor of each
$A$-group, or absence, immediately above that group's
original path symbols in significance, below its selector.

For each variant scan the $A$-group in decreasing index
order. Start with this top and recover each next lower
contributor from the previous one $h'$ by the usual
endpoint test. At a visited left slot $i<h'$ it is a
contributor exactly when the path to $L_{h'}-1$ in
$Y_{a_{h'}}$ turns right at $i$. Before the first
separation the path to $p$ and that endpoint path agree,
which proves the test inductively. Among contributors
in the selected $J$-window with partner in this group and
gap at least $J$ there can be at most one. For if two
occurred, the smaller's gap could not exceed their
difference, which is below $J$.

Thus on the requested branch the scan discovers $k$ and
its previous $h$ exactly. Apply right weights until the
discovery, then disable the rest. The discovery itself
is a left turn. Use the per-slot reserves in §2. A
state carries the last contributor, an initial skip
to the known top or a finished flag. At a discovery
the slot number is already fixed, so $O(A)$ states
per slot suffice even for the offset insertion. Reading
the top tag uses a binary tree of $O(A)$ nodes. The
table price is
\[
             O((m/A)m+(m/J)A\cdot A^2)=O(b^{87}).
\]

## 4. Splitting the small gaps by fresh count

It remains to treat $r\ge F$, $h-k<J$. For a given job
call a turn a **candidate** if it is a contributor with
next larger contributor in the same $A$-group, gap below
$J$ and $f_k\ge F$. Count also candidates with $f_k>A$
even though a winning one of these uses the sparse branch.
The present winner is a candidate since $r$ is zero-based.
There are at most $m/F$ candidates up to fixed factors,
by disjointness of fresh sets. Call a $J$-window crowded
in this job when it contains more than $s$ candidates.
There are $O(m/(Fs))=O(b^{37})$ crowded windows per job.
Store their sorted indices and locate a winning window
and its list position by a scan at total price $O(b^{87}L)$.

For a **crowded** window use the neighbor construction
with all variants $(k,r)$ in an $A$-group but only the
next $J$ slots as the candidate range for $h$, clipped at
the end of the group. The largest-match rule is still
valid on this branch since the true $h$ lies in the range.
This costs
\[
            O((m/A)m+mA(A+J^2))=O(b^{87}).
\]
The inventory has $mA$ columns up to padding. In the column
padding concatenate all $JA$ columns of each $J$-window into
one block and, for each job, concatenate only the blocks of
its crowded windows. This costs one reference per crowded
window after building the block inventory, including
padding by a dummy window when needed. Its per-job column
count is $O(b^{37}JA)=O(b^{54})$, within §2. Both the
block inventory and the copies fit (1).

For a **thin** window $W$ of size $J$ select the window,
the ordinal of $k$ among its candidates in increasing
order, and $r$. The column count is now
\[
                         O((m/J)s A)=O(b^{61}).                \tag{5}
\]
The rest of the proof implements that ordinal without
putting an arbitrary list of indices into each job's
static data.

## 5. Local truth of the candidate test

Fix a window $W$ starting at $u$ in an $A$-group starting
at $v$. Let $W^+=[u,\min(u+2J,v+A))$. Thus every true
candidate in $W$ has its partner in $W^+$.

### A local enumeration with harmless extra entries

Consider the visited left turns in $W^+$ from highest
index down. At each such occurrence use its absolute
split coordinate, the occurrence's origin plus the
retained left length. Keep the first turn, then keep
precisely the strict record minima of the split coordinates.
Call these the local turns. This computation is available
without the long split coordinates. Use the first visited
left turn as the starting top, then use the endpoint test
of §3 at each later visited left turn. Indeed a current
record split $B'$ leaves the two positions $p,B'-1$
following identical paths until the next strict decrease
of split. Every intervening right turn keeps both positions
together, as does every left turn at a split at least $B'$.
This argument uses the two positions **inside** the
current record's left word. It remains valid when its
end was clipped higher up.

At entry to this window on the true descent there is
an external surviving end, determined by the job end and
the earlier turns above the window. The actual contributors
in $W^+$ are exactly the local turns with split strictly
below that external end. In **increasing** index order they
are an initial segment of the local list. A visited left
turn with an empty right sibling can be a local turn, but
cannot be a true contributor.

For each local turn $i$ in $W$ with next larger local
turn $j'$ in $W^+$ and gap below $J$, use the endpoint
at $L_{j'}-1$ to specify the piece as in §1. Compute
the fresh count for that piece against the suffix of
$P_i$ beginning at the local position of $p$. Retain
it if that count is at least $F$. On actual consecutive
contributors the test is exact. In particular, for an
actual candidate $k$ all local retained indices below it
are actual candidates too, since their partners are at
most $k$. Every actual candidate in the window occurs
in this local enumeration. Its increasing ordinal is
unchanged even if extra retained indices occur at the end.
This is why the small-window calculation need not know
the external surviving end.

### Freshness by a threshold comparison

For each possible short pair $(i,j')$ use the labels
of its **whole piece**, regardless of which dense lists
were kept, in increasing last-occurrence order in $P_i$.
A pair without a valid endpoint path turning right at $i$
can be assigned a false test. If the piece has fewer than
$F$ labels the test fails. If its $F$-th label in that
order is absent from $P_i$, the test succeeds. Otherwise
let $c$ be that label's last position in $P_i$. The test
succeeds exactly if the local position of $p$ in the left
child of $i$ is strictly greater than $c$. Positions at
$c$ itself still see that label.

Write $\theta_{i,j'}$ for the right-turn mask in $Y_{a_i}$
at $c$. As integers, with higher rule indices more
significant, the two paths satisfy
\[
            \text{test succeeds}
      \quad\Longleftrightarrow\quad
              (d_\ell^R)_{\ell<i}>\theta_{i,j'} .            \tag{6}
\]
Indeed $i$ was visited and went left, so all lower right
bits are exactly those of the path from that child. At
first divergence the earlier position turns left and
the later one right. Every subsequent slot has smaller
index. The threshold masks need only be prepared externally
for choosing wiring.

There are $O(AJ)$ such tests per $A$-group and $O(J^2)$
for one $W$. In the job's one static tag for this $A$-group
store the number of distinct threshold masks **restricted
to indices below $v$** strictly below the corresponding
restriction of $d^R$. A threshold's lower part is strictly
smaller precisely if its one-based rank among these distinct
restrictions is at most the tag. Equality need not be
distinguished from greater for this strict test. There is
no physical digit list of $d^R$ printed per job.

### Supplying the ordinal to the selected column

At the actual winning $k$ the ordinary circuit needs its
ordinal in order to request (5). Use the
[shared group marker](TWO-GROUP-FORKS.md#2-locating-the-winner-using-the-large-groups)
for its $A$-group at total cost
$O((m^{5/3}+m(A+m/A))L^3)$. Retrieve both left and
right bits. For left bits use the all-left potential
and period correction of §2 on the path integer with
one bit per visited left turn. The five Thue–Morse probes
are applied at that integer plus the original probe shifts,
using the same table repeated $m+2$ times with period
$2^{m+4}$ for $m$ bounding all rule indices. The correction
adds a whole period per right turn, and the extra four
high bits leave room for the probe shifts. The power and
complement graphs are as in §2. This costs a second
constant-size family of dispatches. Alternatively use
the two-bit path symbols and probe both positions.

Route the selected group's tag and all the selected
window's tests and endpoint bits by sorting. Each test
stores the lower-part rank, its constant flags and at most
$A$ explicit right bits for (6) at slots from $v$ through
$i-1$. The $W^+$ endpoint bits for every proposed top
cost $O(J^2)$ more bits. With the tag lists this costs
$O((mJ^2 A + m(1+m/A))L^3)$ gates, including all source
records. Use one descending scan with at most $2J$
choices of the current top per slot to mark consecutive
local pairs. Perform the $O(J^2)$ comparisons and count
the successful local candidates in $W$ below $k$. On a
thin winning branch this is the requested zero-based
ordinal below $s$. Other branches can truncate or default.
This supplies every dynamic choice in (5) by a bounded
number of literal stages and ordinary gates.

## 6. Decoding the ordinal inside the ordinary word

This time use the larger table groups of size $D=b^{17}$.
Each consists of $D/A$ basic groups. As in §2 the selector
identifies a variant within this table group. The variant
now specifies the $J$-window $W$, the ordinal and the
label slot. In decreasing significance order give **each**
basic group the following layout, using the same layout
irrespective of the variant.

1. Give the tag from §5, then one copy of the original
   right bits of this group in **increasing** rule order.
2. For each $J$-window in the group, make $J$ copies of
   its extended window of at most $2J$ path symbols in
   decreasing rule order. These are separate occurrences
   of the same path digits. The copies are for testing
   successive indices in increasing order.
3. Finally give all original two-bit path symbols for
   this basic group in decreasing index order.

Only the right bits in step 3 carry weights. Thus the
layout contains $O(AJ+L)$ bits per basic group and
$a=O(mJ)$ overall including selectors. Its projection
back from $Y$ was priced in §2.

For each variant only the basic group containing its
window needs a stateful calculation. Higher basic groups
in the same table group apply the ordinary right weights,
lower ones apply none. Other copies and tag bits in
those groups have no effect. At the chosen basic group
use the following deterministic finite scan.

**Step 1.** The tag has $O(AJ+1)$ values and is read
with a binary tree of this size. Among the $O(J^2)$
nonconstant thresholds for $W$ retain those whose lower
part so far is strictly below the corresponding path
bits. The initial set is determined by the tag. Scan the
right bits in increasing order from $v$ through $u-1$,
ignoring the rest of this copy. On reading a more significant
bit, a threshold with a smaller new bit now qualifies, a
larger one fails and a tie retains its earlier comparison.
At every step the set is an initial segment of the thresholds
in order of their parts read so far. Equal parts have the
same status. Thus its cardinality suffices to encode the set.
Each of the two transition targets for that count at that
slot is static. Use a default on any impossible count. This
needs $O(J^2+1)$ states per digit after the tag. It leaves
the exact lower comparisons through slot $u-1$.

**Step 2.** Ignore copies for the other windows.
Keep the set count and a remaining ordinal in $[0,s)$.
At the copy for $i\in W$ perform the local descending
test through $i$ from §5, carrying the previous local turn
among $O(J)$ choices. At $i$ decide if the indicated
short pair exists. Its additional threshold bits from
$i-1$ down to $u$ can now be checked in this very copy,
using three comparison states and falling back to the
saved lower comparison on a tie. All threshold bits at
the current slot and the membership decisions from a
saved count are fixed transition data. When this is a
qualifying candidate and the remaining ordinal is positive,
decrease it. When it is zero at a qualifying candidate,
save the two indices $(i,j')$ and ignore the remaining
copies. On a used branch the saved pair is exactly $(k,h)$
by §5. Before selection the number of states is $O(sJ^3)$
per slot in the chosen copies, including the count,
ordinal and previous turn. After selection it is $O(J^2)$.
On copies for other windows only the count and ordinal
or the selected pair need be kept.

**Step 3.** Use one offset insertion for the saved pair
and the variant's $r$, with zero for a missing slot or
a failed choice. On the original weighted slots apply
the right weights exactly above the saved $k$. This uses
at most $O(J^2+1)$ states per slot. The weight-enable
condition and the extra shift in (3) are therefore
correct at the chosen column. On unpromised inputs all
transitions can be completed with the stated defaults.

### Cost of the scan

Each state at a particular digit costs a bounded number
of word operations, by the construction from the lower
words of the target states. No transition lookup network
is needed inside the word. The common higher and lower
digits cost
\[
                  O((m/D)mJ)=O(b^{87})
\]
over all table groups. In one variant $DJ$ slots cover the
other groups, $AJ$ nodes suffice for the tag and $AJ^2$
covers the initial
comparisons and the final scan. On unchosen windows the
ordinal is still fixed by the variant before the chosen
window. After that window keep just the selected pair
or a failure state. Hence at $O(AJ)$ skipped symbols
in the selected basic group only $O(J^2)$ states are
needed. Only $O(J^2)$ symbols pay for the full
$O(sJ^3)$ states of the chosen window. The resulting
charge is
\[
               O\big(DJ+AJ+AJ^2+AJ^3+sJ^5\big)=O(b^{25})
\]
per variant. By (5) this totals $O(b^{86})$. The selector
trees add $O(b^{61})$ operations. The choice of $D$ larger
than $A$ is important for the price of the common digits.

## 7. Assembly and scope

Use (4) on the selected dense branch, the sparse markers
on their own branches, and position zero on an initial
letter win. Use the original [comparison at the highest
differing exit group](CLIPPED-EXIT-ORDER.md#4-comparing-without-any-long-position-digits)
and the [signed assembly](SIGNED-SUFFIX-BOUND.md#2-comparing-the-two-hits).
In particular the strict parity image, the order at ties,
the payloads and the miss value are unchanged. There is
a bounded number of layouts, strides and orientations.
Static tags, sharing of shifted powers, all table grammars
and the numerical graphs have been charged. Literal totality
and ordinary routing use the same fixed families of
templates as before. This proves (1) with logarithmic
allowance for those charges.

As in the earlier assembly, all path, offset and ordinal
arguments are external. They establish actual Boolean
implications on the promised branches for arbitrary
activation bits. PA uses the same single-row tests and
the totality of the generated formula and gate layers.
There is no implicit PA assertion of correct sampling,
or evaluation of an arbitrary compressed formula by a
short arithmetic run. Under the original aligned assumptions
and the [rectangular multiplication input](GEOMETRIC-REPRESENTATIVES.md#1-a-pool-with-a-quarter-power-of-requests),
the [one-row calculation](SECOND-ANCHOR.md) costs
$O(m^{1.734}L^4)$ units. Since $1.734<87/50$, the
conversion costs $O(m^{87/50}L^6)$ written
symbols, hence $O((k+2)^{87/50}\log^{213/50}(k+4))$
uniformly in $n$. This does not supply an implementation
of those arithmetic templates or a matching lower bound.

## 8. Finite checks

Run `python -B verify_fresh_rank_markers.py`. The
[finite replay](verify_fresh_rank_markers.py) tests the
rank update, the ordinal with extra local candidates,
the large-gap discovery, the selected pair and the
shifted leaf calculation on actual clipped paths. A run
covered 1,612 extra local candidates, 1,817 thin wins,
410 large-gap wins and 571 padded addresses. The
[separate position test](verify_dense_prefix_positions.py)
checks the offset reduction. The earlier tests for
[trie offsets](verify_trie_fork_offsets.py) and
[packed markers](verify_packed_exit_markers.py) cover
the underlying digit and modular constructions. These
tests do not generate asymptotically sized grammars or PA files.
