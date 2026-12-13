# O1 — one path code for all exits and one marker for sparse prefixes

For the [two clipped suffix jobs](SIGNED-SUFFIX-BOUND.md)
with arbitrary signed cut graphs, independent label activations,
payloads and flips, the simultaneous literal cost is
\[
                         O(m^{9/5}L^5),                       \tag{1}
\]
where $L=\lceil\log_2(m+2)\rceil$. This is the finite-slot
charge, including totality of the output graph. It uses a
bounded number of ordinary circuit and literal formula
stages. No claim on the minimum ordinary Boolean circuit
size is intended.

Take a power of two $b\asymp m^{1/5}$ with $m\le b^5$.
Allow padding at constant cost factors. On the shorter
side $X$ use exit groups of $C=b^4$ rules. On $Y[p:q]$
use locator groups of $D=b^3$ and subset groups of $B=b^2$
rules. Use children-first numbering as in
[the two-group construction](TWO-GROUP-FORKS.md).
Thus the budget ignoring logarithms is $b^9$ and there are
$O(bL)$ images to read per job. All job endpoints, paths,
pair incidences and static grammar choices below are
external wiring data. The activation values are not.

## 1. A single sampled word for all shorter-side fields

We need the two [exit fields](CLIPPED-EXIT-ORDER.md#2-a-short-graph-of-the-first-codes-and-their-gaps)
(score and first-occurrence flag) for each group at the
position $T$ selected on the longer side. The fields have
$O(L)$ bits. The local tables cost $O(m C L^3)$ in total.
Compiling one sampled image per group separately would
also charge $O(b m^{5/3})$ before logarithms, which exceeds
our target. Instead we put a whole path into one address.

In each group reserve $w=C+\lceil\log_2(C+1)\rceil$ bits,
the low $C$ for the right turns and the others for its
entry in $1,\ldots,C$, with zero for no visit. Use $r$
groups and period $H=2^{wr}$. Number groups from zero.
A starting vertex $v$ contributes the entry tag of $v$
in its own group. Each edge contributes

* the entry tag of the child if its group differs from
  the parent's, and
* the parent's own turn bit if this is a right edge.

Call the contributions $a_v$ and $e_{ij}$ respectively.
The sum on any path is the packed address $d<H$:
group visits are contiguous, including a terminal group,
so every digit field is used at most once. This holds
also for a right edge leaving its group. For all-left
path sums $f_i$ (excluding the starting tag), use right
weights
\[
                  H+e_{ij}+f_j-f_i
\]
and initial offset $a_v+f_v$. Left weights are zero by
telescoping and $f=0$ at terminals. The resulting address is
$d+H\,\#\{\text{right turns}\}$. It fits in $(m+2)H$
after accounting for the padded rule count in $m$.

All the weights and their complements in the dictionary
length below have short **nonnegative** graphs. In particular
$f_i$ uses at most $r$ local tags and no turn bits. Sum
the complementary local digits of $H-1-f_i$ and add one
to get $H-f_i$. Use the same method for $H-e_{ij}$.
The powers are shared. This takes $O(mr L)$ plus the
powers, since a whole unused field and the local $C$-bit
complements of a single power have shared geometric sums.
Thus both the right weight $(H-f_i)+e_{ij}+f_j$ and
its complement in $3H$, namely
$f_i+(H-e_{ij})+(H-f_j)$, are available. Pad $m\ge2$.

For a local bit table of group $g$ pad to $2^w$ letters,
stretch each letter to a run of length $2^{wg}$ and
repeat the result $2^{w(r-1-g)}$ times. At $d$ this
returns exactly the desired local bit. Make $m+2$ copies
of this period. Substitution on the table grammar and
doubling cost the original grammar size plus $O(m)$
per field, since $wr=O(m)$. Concatenate these extended
words for all fields. Add their respective origins to
the initial offsets. The same right weights now work
for **every** field, and the dictionary only adds a
nonnegative multiple of $H$ to the complement calculation.
Apply [signed dispatch](BOUNDARY-LEAF-CHARGE.md) once
to this dictionary. The extra price is $O(m^{5/3}L^3)$.
The validity of each used address follows from that of
its local read in its own copies. The sampled positions
have form $A+K_0T$ with one positive stride and with
each field's origin already in $A$. The first-hit
comparison itself is unchanged, including equal scores
at a repeated exit.

## 2. Locating the winning contributor

Use [interval unions](STATIC-INTERVAL-UNIONS.md) for the
$O(m+m^2/D)=O(b^7)$ group intervals. The cost is
$O(m^{4/3}(b^7)^{1/3}L)=O(b^9 L)$. Retrieve the
$D$ digits of the winning group using the
[shared marker](TWO-GROUP-FORKS.md#2-locating-the-winner-using-the-large-groups)
at cost $O((m^{5/3}+m(D+m/D))L^3)$.

In [sparse recovery](SPARSE-FORK-BLOCKS.md#1-sparse-recovery-within-a-locator-group)
change the local distance threshold to $b$, so that the
selected record costs $O(D b L)$ bits per job. Keep the
actual consecutive in-group contributor pairs of greater
distance by job, at most $m/b$ per job. A critical saving
is to compute their flags only once **per pair** $(i,h)$
of rule indices. The surviving right prefix depends only
on this pair by the [pair property](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns).
There are $O(mD)$ possible pairs over all groups. The top
per group and job still needs its own flag, so there are
$O(m D+m^2/D)=O(b^8)$ distinct prefix requests. The
[prefix circuit](PREFIX-UNION-DECISIONS.md#1-a-circuit-lemma-with-dependencies)
costs $O(m\sqrt{b^8}L)=O(b^9 L)$. A large-gap record may
simply reference this shared wire. Routing and recovery
cost $O((m D b+m^2/b)L^3)$. This gives the winning fork
$k$, with the initial letter handled separately.

## 3. One marker for a sparse list of surviving prefixes

Use the [scaled address](SIGNED-SUFFIX-BOUND.md#1-the-interface-supplied-by-exact-dispatches)
and put the subset table origin in the column as in
[the additive decomposition](SPARSE-FORK-BLOCKS.md#3-static-columns-can-be-copied-in-whole-blocks).
In the finished ordinary word $W$ the requested address is
\[
 \begin{split}
       R_{j,f}+C_k+K_0 t,\qquad
       R_{j,f}&=A_v+Jp+\widehat S+a_X+A-K_0p,\\
       C_k&=O_{g(k)}+\widehat J2^{b_{g(k)}}
                   \operatorname{slot}(k)+K_0 L_k .           \tag{2}
 \end{split}
\]
Here $j,f$ are job and field, $t$ is the winning offset
in the right sibling, $g(k)$ is its subset group and
$b_g$ is the spare-bit position, unrelated to $b$.
Crucially $R_{j,f}$ is independent of $k$ and $C_k$ is
independent of $j,f$. The positive root padding of the
cited address construction is retained. The subset
tables cost $O((m/B)(m+B^2))=O(b^8)$ beyond the common
words. The sampled longer-side dictionary costs another
$O(m^{5/3}L^3)$.

Split the contributing forks of each job into three
static classes:

1. Tops are the largest contributors within each nonempty
   subset group.
2. Of the rest, put a fork on the sparse list if the next
   larger contributor $h$ has $h-k>b$ or the surviving
   prefix at $k$ supplies more than $b$ fresh labels.
   These labels were absent between $p$ and the beginning
   of the piece, with the letter at $p$ included.
3. The remaining forks form the dense class.

There are at most $O(m/B)$ tops and $O(m/b)$ sparse
incidences per job. This uses the total gap bound and
disjointness of fresh sets. Identify the class of the
winning $k$ by scans of these two lists. For tops use
the original [whole-sibling marker](RIGHT-TURN-TABLES.md#3-supplying-the-offset-within-the-winning-piece)
per incidence and field. Its first active label really
does occur in that prefix on a winning branch. The price
is $O((m^{3/2}+(m^2/B)b)L^3)=O(b^9L^3)$ beyond shared data.

For a sparse incidence we need its **actual surviving
prefix**, since an earlier whole sibling could report a
false hit outside its piece. There are $O(m B)=O(b^7)$
possible prefix types $(k,h)$ because the pair lies in
one subset group. Their true lengths have a signed graph
of size $O(mB)$: for each $h$ descend from the left
child to $L_h-1$ while still in the group. At a right
turn $k$ subtract $L_k$ from the running coordinate.
The resulting coordinate plus one is precisely the
required length by the pair property. These paths visit
at most $B$ internal group slots each. No arithmetic
for arbitrary job-specific top lengths is needed.

Set $N=|W|+1$ and use the period $W0$. Construct the
[modular prefix markers](MODULAR-HIT-MARKERS.md#2-compiling-all-prefixes-jointly)
for the sparse types modulo $N$, at cost
$O(m\sqrt{m+mB}L^2)=O(b^{17/2}L^2)$ plus the shared
graph. Stretch their letters by appending $K_0-1$ blanks
each, as for the tops. Each type now has the desired
first event at coordinate congruent to $K_0 t$ on a hit.
The positive stride has a nonnegative predecessor graph
by the dispatch construction.

Give each such marker a front gap congruent to $C_k$,
and an end gap making its entire length zero modulo $N$.
Both are nonnegative lifts made using the signed graph
of the shift and the ordinary length graph of the stretched
marker. These lifts cost only the graph size as in
[the residue construction](MODULAR-HIT-MARKERS.md#1-a-marker-need-only-have-the-right-residue).
Now concatenate **in increasing fork order** just the
sparse types of a job. All pieces start at residue zero.
A hit in this list has coordinate congruent to
$C_k+K_0t$ for its first hitting piece $k$. If the true
winner is sparse, this piece is exactly the winner,
even when labels occur in more than one piece.

Use this one template for every field of the job, with
the nonnegative lift of $R_{j,f}$ and enough repeats
of the completed period to cover all shifts and template
lengths. On the selected branch (2) is in range in $W$,
so the bit is exact. Other branches need only well-formed
formulas. No $b$ factor multiplies the $O(m^2/b)=O(b^9)$
concatenations. Each field only adds one read per job.

## 4. Dense columns and assembly

On dense incidences the [nested fresh sets](RIGHT-TURN-TABLES.md#3-supplying-the-offset-within-the-winning-piece)
give a list of at most $b^2$ labels per $k$: at most $b$
possible $h$ and a nested union of size at most $b$ for
each. The winner must be fresh. Route the list of the
selected $k$ and look up the winning label supplied by
the whole-sibling hit circuit. The $O(m b^2)$ possible
first positions $t_{k,\ell}$ in the right siblings have
a joint graph of size $O(m\sqrt{m+m b^2}L^2)$ by the
sparse first-position construction in the same reference.

Make rows $R_{j,f}$ and columns $C_k+K_0 t_{k,\ell}$ by
[two-index padding](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions).
There are $O(b^7)$ columns globally. Decode the low part
of the selected column modulo $b^4$ to one marker per
job. Use it for every field and $O(b^3)$ possible high
parts, then select the correct high part. The cost is
$O(m(b^4+bL\,b^3)L^2)=O(b^9L^3)$. No per-job far
dictionary is needed.

As in [the signed assembly](SIGNED-SUFFIX-BOUND.md#2-comparing-the-two-hits),
handle strict parity by another image with its own stride
if necessary. A bounded number of orientations suffices.
Use the original first-letter case, whole-hit comparison,
priority on ties, miss guards and payloads. The exit
dictionary cost is $O(mC L^3)=O(b^9 L^3)$ and all other
displayed costs fit (1), including the original allowances
for routing, scaling and literal graph totality. This
establishes the literal estimate independently of the
single-row arithmetic proof cost.

## 5. Conditional written bound

Combining (1) with the [pooled path checks](POOLED-PATH-CHECKS.md)
in the [original assembly](SIGNED-SUFFIX-BOUND.md#3-from-the-jobs-to-a-proof-length-estimate)
uses $O(m^{9/5}L^3+m^{9/5}L^6)$ written symbols. The
input and output laws of one arbitrary row are unchanged.
Only the simultaneous literal spelling on independent
candidate bits and the one-row verification cost have
changed. Under the same aligned quotation and PA assumptions,
substitution of $m=\Theta((k+2)/\log(k+4))$ gives
\[
          F(k,n)=O((k+2)^{9/5}\log^{21/5}(k+4))
\]
uniformly in $n$, also with the actual reflection cutoff
$R(k,n)$ replacing $k$. The [quotation transfer](QUOTATION-TRANSFER.md)
applies under its one-way hypothesis. The joint lower bound
still has a different power, and the PA templates remain
implementation assumptions.

## 6. Checks

Run `python -B verify_packed_exit_markers.py` for packed
addresses, the shared prefix lengths and the aligned
sparse templates. The replay uses both signed dispatches.
It checked 2,120 packed fields and 1,592 composed reads,
including 18 winners in later sparse pieces. In 30 tests
using whole siblings in place of surviving prefixes would
have selected an incorrect sparse fork or reported a false
hit. An independent AI audit checked §§1–4. The separate
replays `verify_signed_suffix_bound.py`,
`verify_sparse_fork_blocks.py` and `verify_clipped_exit_order.py`
test the preceding components. No replay compiles a PA file.
