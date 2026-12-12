# O1 — dynamic row and column requests with additive shifts

Use the [literal formula interface](LITERAL-PAIR-FORMULAS.md)
and [shifted letter queries](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts).
Both the row and column can be chosen **independently at
every request**, with arbitrary repetitions and concentration.
The row can choose an entire compressed word. The columns
may be arbitrarily far apart on that word.

Let $W_i$ be static binary words in a common ordinary
concatenation grammar. A joint addition graph from zero and
one gives nonnegative $A_i,B_i,D_k,E_k$. Let $m$ bound
the combined grammar and graph size, numbers of rows and
columns, and number of requests, up to fixed padding.
Each request supplies two binary input indices $(i,k)$.
Its answer is
\[
                   W_i[A_i-B_i+D_k-E_k] .                      \tag{1}
\]
Require the queried coordinate in range, zero-based. There
is no promise about unused pairs. Signed additions and
subtractions can use pairs of nonnegative parts throughout.

**Theorem.** All answers have a bounded number of literal
formula and ordinary circuit stages of total cost
\[
                          O(m^{3/2}\log^3(m+2))                 \tag{2}
\]
in finite-slot units, including totality of the output graph.
With the identifier costs this is $O(m^{3/2}\log^4(m+2))$
written symbols. Out-of-domain requests may have arbitrary
outputs. Semantic identification in PA still needs the
appropriate one-row verification when the graph is applied.
The result uses Enderton tautologies with literal fragment
abbreviations. It gives no such bound here for ordinary
bounded-fan-in circuits alone.

In particular one can request arbitrary bits of arbitrary
rows of a static table of integers with a joint signed addition
graph. This strengthens the range of requests of
[the fixed-row construction](SHIFTED-LITERAL-DIGITS.md)
at a cost in logarithms. The proof below can also handle
a different static column word instead of a different static
row word, by exchanging the indices.

## 1. Encoding both indices as equally spaced positions

Round $m$ up to a power of two at least two. Pad each array
to $m$ with zero offsets and single zero letters as needed.
We first construct a single ordinary word $W$ of grammar
size $O(m)$ such that a valid answer (1) equals
\[
                        W[P+C_0 i+C_1 k].                      \tag{3}
\]
We may choose any ordering of the rows and columns and use
their new indices in (3). In particular each permutation
pair will need just one such construction for all queries.

Put $N_i=|W_i|$, $P_0=\sum_i A_i$ and
$C_0=1+\sum_i(N_i+A_i+B_i)$. Make row block $i$ by placing
$W_i$ after $P_0-A_i+B_i$ zeros and appending
$1+\sum_{j\ne i}(N_j+B_j)+A_i$ zeros. The length is $C_0$.
Concatenate the blocks into $U$ of length $mC_0$.
Put $P_1=\sum_k D_k$ and $C_1=mC_0+1+\sum_k(D_k+E_k)$.
Column block $k$ is the **same whole** $U$ preceded by
$P_1-D_k+E_k$ zeros and followed by
$1+\sum_{l\ne k}E_l+D_k$ zeros. Concatenate these blocks
to obtain $W$ and set $P=P_0+P_1$.

Indeed (3) lands at coordinate $C_0i+P_0+D_k-E_k$
in the copy of $U$, and hence at (1) in $W_i$ whenever
(1) is in range. Even an invalid pair of padded indices
$i,k<m$ has its address in $W$, since $P_0<C_0$ and
$P_1+mC_0<C_1$. Its value need not have any particular
interpretation. Each subtraction in the padding can be
written as an omitted sum by prefix and suffix additions.
Word lengths use the original grammar's addition recurrence.
A nonnegative addition graph spells zero runs by interpreting
one as a zero letter, zero as the empty word, and addition
as concatenation. This proves the claimed size, with $P,C_0,C_1$,
$C_0-1$ and $C_1-mC_0$ all available by nonnegative additions.

## 2. One request within a prescribed rectangle

Write $L=\log_2 m$ and $h=2^{\lfloor L/2\rfloor}$.
Consider any consecutive row interval of size $u=2^a$
and consecutive column interval of size $v=m/u$ in
the chosen orders. In this rectangle a request with
dynamic local indices costs $O(\sqrt m)$ units beyond
the common construction of §1. We detail the literal
string charge.

Let $i_0,k_0$ be its initial indices. If $u\le h$, write
the column within the rectangle as $q(h/u)+s$ with
$0\le s<h/u$. Use the entire local row as $r$. Otherwise
$v\le h$, so write the local row as $q(h/v)+r$ and
use the entire local column as $s$. These are bit splits.
In both cases there are $m/h$ possible values of $q$.
The address in (3) has the form
\[
           P+C_0i_0+C_1k_0+Jq + p_{rs},\qquad
                      p_{rs}=C_0r+C_1s ,
\]
where $J=C_1(h/u)$ or $C_0(h/v)$, respectively.
The lower rectangle of $(r,s)$ has $h$ entries and
row count $w\le u$.

Build one marker template for this request with a sole
active letter at $p_{rs}$. A binary decoder of the low
indices supplies its $h$ possible activation bits with
$O(h)$ gates. Visit the possible positions by increasing
$s$ then increasing $r$. Consecutive blank lengths are
$C_0-1$ or $C_1-(w-1)C_0-1$. The latter equals
\[
       (C_1-mC_0)+(m-w)C_0+(C_0-1).
\]
Only nonnegative sums occur. There is no leading gap and
one can stop at the last marker. All multiples needed
once per rectangle cost $O(L)$ additions by doubling.

For each of the $m/h$ possible high indices use the
[single-template letter query](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts)
with the corresponding static offset and the very same
template. The offsets advance by $J$, with a constant
number of additions per value. Select by the actual $q$
using a binary multiplexer tree. The total cost is
$O(h+m/h+L)$. All such reads over all rectangles can
use one literal stage, keeping an earlier stage for the
low-index decoders and a later one for the selection.
For a single prescribed row per request, $u=1$ already
gives $O(m^{3/2})$ jointly, even with arbitrary prescribed
signed column shifts. The problem for dynamic rows is
to avoid concentrating too many requests in one rectangle.

## 3. A family of partitions

Here is a finite nonuniform choice used for routing.
For every divisor $b$ of $m$ we can choose
$d=32(L+1)$ permutations, each partitioning $m$ items
in order into $b$ consecutive bins of size $m/b$.
Bins in different permutations are considered distinct.
Each item has one incidence to each of its $d$ bins.

For **all** weights $0\le x_i\le1$, $\sum x_i=X\le b$,
mark every bin of total weight greater than $\Gamma=256$.
Then the total weight of incidences in marked bins,
counting each incidence with its item's weight, is at
most $d X/4$.

To prove existence, put $\gamma=1/\Gamma$. For every
subset of $k$ items with $1\le k\le b$ and every set
of at most $\gamma d k$ bins, require at most $dk/8$
incidences between the two sets. Choose independent uniform
permutations. For fixed sets let $Z$ be the number of such
incidences, with $a_j$ selected bins in permutation $j$.
The probability that $t$ specified distinct items land
in the selected bins of this permutation is at most
$(a_j/b)^t$, by sampling without replacement. Expanding
$(1+\lambda)^Z=\prod(1+\lambda\mathbf1_{\rm success})$ yields
\[
  \mathbb E(1+\lambda)^Z
       \le \prod_j(1+\lambda a_j/b)^k
       \le \exp(\lambda\gamma d k^2/b).
\]
With $\lambda=b/(32\gamma k)$ the failure probability
is at most
$\big[e^{1/32}(k/(8b))^{1/8}\big]^{dk}$.
The number of bin sets is at most
$(e b/(\gamma k))^{\gamma d k}$ by bounding the binomial
sum with $(1+\gamma k/b)^{db}(\gamma k/b)^{-\gamma d k}$.
Thus, for a fixed item set, the probability of any failure
is at most $2^{-dk/4}$. Indeed the base is largest at
$k=b$, where $e^{1/32}8^{-1/8}(256e)^{1/256}<2^{-1/4}$
already by $e<4$.
Summing $m^k 2^{-dk/4}$ over $k$ gives less than one.

For the weighted claim, the case $X<1$ is immediate.
Otherwise set $k=\lceil X\rceil\le b$. There are at most
$\gamma d X$ marked bins. The weighted incidence count
into this set is bounded by the unweighted count from
the $k$ items with the most incidences into it, since
each weight is at most one. This gives at most
$dk/8\le d X/4$. The same permutations therefore work
for every configuration encountered by the circuit.

## 4. Distributing the requests

Sort the input pairs and temporarily suppress duplicates,
saving their positions for copying the answer back.
There are at most $m$ distinct pairs. Group the nonempty
rows by the least power of two $u$ at least their number
of pairs. In a group every row has at most $u$ pairs
and strictly more than $u/2$. Thus there are at most
$2m/u$ rows, and every column has at most $2m/u$ pairs
in that group. Use separate constructions for the $L+1$
possible groups.

Fix a group. The first distribution uses §3 on rows
with $b=m/u$ bins per permutation. Repeat the following
round $L+1$ times on the remaining pairs, using the same
permutations and the same output bins across rounds.
Give each pair its $d$ candidate row bins. An incidence
is unusable if either condition below holds among **all
candidate incidences** of this round.

* its bin has more than $\Gamma u$ incidences in total,
* its bin has more than $2\Gamma$ incidences with its
  own column.

The first test discards at most one quarter of the incidences
by §3 with item weight the remaining row count divided by $u$.
For the second, fix one column and give every incident row
weight $1/2$. Distinctness of pairs and the column count
bound make these valid weights of sum at most $m/u$.
At most one quarter of these incidences fail the second
test, hence at most one quarter in total. Each pair with a
usable bin takes its first such bin, permanently. At most
half the pairs remain, because a pair left over had all
$d$ incidences discarded. Thus no pairs remain after
the prescribed rounds.

For each output bin, both the total number of assigned
pairs and the number per column satisfy the stated bounds
**over all rounds together**. Look at the first round
in which the bin receives a pair. Every pair that will
ever be assigned to the bin is a candidate for that bin
in this round, when its total count is at most $\Gamma u$.
Apply the same argument to the first round when the bin
receives a pair of a particular column for the $2\Gamma$
bound on that column. The candidate permutations are fixed.

Now apply §3 to **columns**, using $u$ bins per permutation,
of size $v=m/u$. Use the same family of column permutations
in every output bin of this group. Within each output bin
repeat $L+1$ rounds on its remaining pairs. Mark a candidate
column bin unusable when it has more than $2\Gamma^2$
incidences. Indeed the weights given by remaining counts
per column divided by $2\Gamma$ have sum at most $u$
and each is at most one. Again at least half the pairs
can be permanently assigned each round. The first round
assigning to any column bin again bounds its total receipts
over all rounds.

The output now assigns each pair to one of a static
list of rectangles with a dynamic local row and column. Its name
consists of the group, both permutation numbers and the
two bin numbers. Each possible name has capacity
$2\Gamma^2$, an absolute constant. The row and column
orders for that name are the permutations of its two
bins. Hence the assigned positions are in precisely
the rectangle of §2. Distinct bins can overlap as sets
of original indices. The algorithm needs just one
assignment per input pair.

## 5. Gate and formula costs

There are at most
\[
                (L+1)d^2 m = O(m L^3)
\]
rectangle names over both permutation choices
and all groups. The number of permutation pairs including
the group is $(L+1)d^2=O(L^3)$. Prepare §1 once per such
pair, with the same row and column orders for every round
and bin of those permutations. This costs $O(mL^3)$ units.
Apply §2 to each slot of each rectangle with safe defaults
for empty slots. This costs $O(m^{3/2}L^3)$ units.
The permuted row and column indices returned on assignment
determine the local indices by their low bits.

For precision, all choices during distribution are ordinary
bounded-fan-in gate operations. Use
[sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly)
on records with $O(L)$-bit keys, IDs, counts and indices.
A batch of $N$ polynomially many such records costs
$O(NL^3)$ gates. Equal-key counts and ranks are obtained
by scans of sorted records in both directions, resetting
at a key change. This supplies the duplicate and group
tests as well. For each permutation, use one source per
item to look up its bin and local index for all requests.
An active candidate is compared with the load threshold
using a sort by bin, and in the first distribution also
by bin and column together. In the second distribution
include the entire previously assigned row-bin name in
the key. Inactive candidates use separate flags. Return
these tests to their pairs and choose the first passing
candidate by a scan.

Thus each round of either distribution in a group uses
$O(md)$ records in a bounded number of sorts. For the
second distribution carry the previous row-bin name on
each pair and run all bins in parallel on the one array
of at most $m$ pairs. No stage uses $m$ records separately
for every possible bin. The $O(L^2)$ rounds and groups
cost $O(mL^6)$ gates. Finally sort by rectangle name and
rank within the name to attach the requests to the static
slots, then return the selected bits by the saved switches
and copy to the duplicates. Including the empty slots
this costs $O(mL^6)$ gates, within (2) since
$L^3=O(\sqrt m)$.

The distribution, decoder, literal and selection operations
are a fixed number of stages in the sense of the
[literal graph proof](LITERAL-PAIR-FORMULAS.md#2-using-the-list-in-the-arithmetic-proof).
The rounds inside the first stage form one acyclic gate
list. The literal stage may have polynomially many bit
slots. The prefix-extension and agreement proofs there
use a bounded number of records per slot, and the variable
names and indices still fit the $O(L)$ character charge.
The permutations and their incidence guarantee are used
externally to choose the wiring and prove correctness
on all input assignments. They are never assumed as
unproved arithmetic facts about the input. These arguments
prove (2).

## 6. Dynamic integer digits

Suppose $m$ also covers the bit width $n$ of the
nonnegative rows $y_i=A_i-B_i<2^n$. A request chooses
both $i$ and $0\le k<n$ at runtime. Use five instances
of (1) with the same word on every row, the first
$2^{n+4}$ letters of the binary digit-sum parity word
$T$. Its grammar and the column offsets $t2^k$, for
$0\le t\le4$, take $O(m)$ rules by doubling.
All five coordinates are in range. By the
[five-letter identity](SHIFTED-LITERAL-DIGITS.md#2-reading-a-digit-using-the-same-table-for-every-scale)
the resulting bits determine bit $k$ of $y_i$.
Indeed they are five consecutive letters starting at
$\lfloor y_i/2^k\rfloor$ up to common complementation.
There is an equal adjacent pair and every such pair
begins at an odd absolute index. This gives the required
parity in bounded gates. The same graph works for
two's-complement low digits of signed rows in a given
signed range after adding $2^n$ to every negative row
by an external choice of static offsets.

This construction does not require the requested rows
to be distinct or the requested column to be common.
It assumes the additive shift structure in (1). No
representation of arbitrary
[clipped two-color searches](COLOR-PAIR-REDUCTION.md)
in this form is proved here.

## 7. Finite checks

A separate AI review checked the two paddings, the
weighted incidence bound, the fixed-bin assignments
over all rounds and the literal gate costs. Run [the replay](verify_dynamic_shifted_tables.py) with
`python -B verify_dynamic_shifted_tables.py`.
It checks the signed two-stage placement, the literal
marker reads inside both shapes of rectangles, the bin
assignments under concentrated and duplicate requests,
and dynamic digit selection with large integer offsets.
The routing stress tests also use smaller thresholds
to exercise rejection and reassignment. The run passed
96 literal reads, 5,428 virtual reads and 476 dynamic
digit checks. Among the routing cases there were 438
duplicate requests, 32 rejected row bins, 16 rejected
column bins and four pairs reaching later rounds.
The replay does not prove the nonuniform sampling bound
or emit arithmetic proof files.
