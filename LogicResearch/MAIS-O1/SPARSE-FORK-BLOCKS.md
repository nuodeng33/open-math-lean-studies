# O1 — reusing padded column blocks on sparse contributor lists

In the [two-group suffix problem](TWO-GROUP-FORKS.md)
one can achieve
\[
                          O(m^{11/6}L^5)                       \tag{1}
\]
finite-slot units for all the simultaneous answers with
arbitrary signed cut graphs, activations, payloads and flips.
Here $L=\lceil\log_2(m+2)\rceil$. Use literal formulas and
a bounded number of ordinary circuit stages as before.
The ordinary bounded-fan-in circuit minimum is a separate
question.

Under the [aligned implementation assumptions](SIGNED-SUFFIX-BOUND.md#3-from-the-jobs-to-a-proof-length-estimate)
and [spectral verification bound](SPECTRAL-PATH-COUNTS.md)
this gives the conditional uniform estimate
\[
      F(k,n)=O((k+2)^{37/20}\log^{23/20}(k+4)).               \tag{2}
\]
The power in (2) now comes from verifying one arbitrary row.
The same transfer to
[finite-state quotation schemes](QUOTATION-TRANSFER.md)
holds under the one-way coding hypothesis there.

Take a power of two $b\asymp m^{1/6}$ with $m\le b^6$,
absorbing absolute factors by padding. On the side $Y[p:q]$
use locator groups of size $D=b^3$ and subset groups of
size $B=b^2$. On the shorter side $X$ use exit groups of
size $C=b^5$. These are all consecutive in rule order.
For every job there are $O(bL)$ image bits to read.
We describe two uses of gaps between consecutive contributing
turns, with **different** thresholds.

## 1. Sparse recovery within a locator group

Find the winning locator group, if needed, by
[static interval unions](STATIC-INTERVAL-UNIONS.md).
There are $O(m+m^2/D)$ intervals, costing
$O(m^{11/6}L)$ gates. As in the
[shared group marker](TWO-GROUP-FORKS.md#2-locating-the-winner-using-the-large-groups)
obtain all rule digits in the selected group by ordering the
columns by slot first. This costs
$O((m^{5/3}+m(D+m/D))L^3)$ using the
[boundary-leaf bound](BOUNDARY-LEAF-CHARGE.md).
The first-letter case and misses are decided separately.

In recovering contributors from largest to smallest,
let $h$ be the most recent one, initialized to the supplied
largest contributor in this group for the job. Retain the
endpoint-path membership and corresponding prefix hit for
a prospective next index $i<h$ only when $h-i\le B$.
This uses $O(DBL)$ bits in each locator-group record,
including child pointers. For every job also retain the
actual consecutive contributing pairs with gap greater than
$B$ within the group, over **all** its locator groups.
Their number per job is $O(m/B)$ since consecutive gaps
sum to at most $m$. For each such pair retain its two
indices and the hit flag of the corresponding right prefix.

All the retained prefix flags, including the largest-turn
pieces, number
\[
                  O(mB+m^2/B+m^2/D)=O(m^{5/3}).
\]
Use the [prefix bound](PREFIX-UNION-DECISIONS.md#1-a-circuit-lemma-with-dependencies)
with this number of requests, for $O(m^{11/6}L)$ gates.
They really are prefixes of particular right siblings.
The pair property only needs the chosen static wiring, so
no new joint arithmetic graph of all these lengths is required.

Route the selected locator-group record for each job. For
each slot in that record retrieve also the job-specific
large-gap partner and prefix bit, or an absence flag, by
sorting the $O(mD)$ requests and the $O(m^2/B)$ large-gap
records by job and lower index. A slot has at most one such
partner per job. During the descending scan carry the next
visited index and $h$. On a visited left turn $i<h$ within
distance $B$, use the original test against the path to
$L_h-1$ in the left child of $h$. At greater distance
mark $i$ exactly if its retrieved partner is $h$.
The tests are correct inductively, since $h$ is then
known to be the previous true contributor. In either
case use the associated prefix bit and update $h$ on a
contribution. There is no lookup into a length-$D$ list
at every step. Process slots in descending order, compare
the current index to the slot number, and use a multiplexer
over at most $B$ distances in its own row. After a child
leaves the group all remaining slots are skipped. These
routings and scans together cost $O(mDBL^3)=O(m^{11/6}L^3)$.

## 2. Two different lists of offsets

For a hit in a right prefix let $k$ be its winning fork,
$h$ the next larger contributor if one exists. Retrieve
the whole right sibling's winning label by the original
hit circuit. Denote its first position in that sibling
by $t$. As in [the short-list proof](RIGHT-TURN-TABLES.md#3-supplying-the-offset-within-the-winning-piece),
an incidence of job and contributor is exceptional if
the contributor is the highest in its subset group or
has more than $B$ fresh labels in that job. Exceptional
reads through the whole sibling marker cost
$O((m^{3/2}+(m^2/B)b)L^3)$ beyond the shared words,
which fits (1). Exceptional status and the gap class
below are static per incidence. At the actual winner
one can test membership in the exceptional list and
the far list by scanning their job-specific entries.

On nonexceptional incidences $h$ exists in the subset
group of $k$. Split as follows.

* If $h-k\le b$, take the union of fresh labels over
  these incidences of $k$. There are at most $bB=b^3$
  labels. Indeed for fixed $k,h$ the surviving prefix is
  fixed and the preceding part is a suffix of a fixed
  word. The fresh sets are nested with maximum size $B$.
* If $h-k>b$, the analogous union has at most $B^2=b^4$
  labels per $k$. For this class **each job** uses at
  most $O(m/b)=O(b^5)$ different $k$'s by the same gap
  sum as in §1, now with the smaller threshold.

Use distinct labels within each list and include a padding
flag. For each job route the two lists of its selected $k$
and identify the slot of its actual winning label. The label
is fresh at its position since earlier copies would have
won. Hence it occurs in the selected list on the corresponding
branch. The far list of incident $k$'s per job also supplies
the ordinal of $k$ in that list. This costs
$O((m B^2+m^2/b)L^3)$ gates. All $O(m B^2)$ static
positions $t_{k,\ell}$ have a joint signed graph of size
$O(m^{3/2}B L^2)$ by the sparse first-position construction
of the cited proof. The charge is $O(m^{11/6}L^2)$.
Unused list slots and invalid selections may be set to
harmless defaults, with all decoded indices in range.

## 3. Static columns can be copied in whole blocks

Use the [scaled signed address](SIGNED-SUFFIX-BOUND.md#1-the-interface-supplied-by-exact-dispatches).
The small-group subset tables and the combined dictionary
containing them are already finished. In particular $O_g$
is the origin of the table for subset group $g$ in the
padded input to the signed lookup. At the desired hit the
address in the final sampled word has the form
\[
 \begin{split}
  R_{j,f} &= A_v+Jp+\widehat S+a_X+A-K_0 p,\\
  C_{k,\ell} &= O_{g(k)}+
     \widehat J\,2^{b_{g(k)}}\operatorname{slot}(k)
                               +K_0 L_k+K_0 t_{k,\ell}.
 \end{split}                                                   \tag{3}
\]
Read at $R_{j,f}+C_{k,\ell}$, where $j$ names the job
and $f$ the requested image. The $b_g$ in this expression
is the first spare digit of group $g$, not the group-size
parameter $b$. As before this is the actual sampled address
because the dictionary supplies the path-mask shift at $p$,
and the selected subset table adds the true ancestral cut
sum modulo its base table length. Levels, padding, positive
strides, and stretched exceptional markers remain as in
the cited proof. The change in (3) is to put $O_{g(k)}$
in the column, leaving one row per job and image.

Apply the [two-index padding](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions)
once to all these rows and the common inventory of columns,
including both lists and dummy columns. To be precise let
$U$ be its row master of length $n_0 C_0$ for $n_0$ rows,
and write $D_i-E_i$ for column shift $i$ in nonnegative
parts. With $P_1=\sum_i D_i$, the column block is
\[
      0^{P_1-D_i+E_i}\ U\ 0^{1+\sum_{l\ne i} E_l+D_i}.
\]
Its length is $C_1=n_0 C_0+1+\sum_i(D_i+E_i)$.
All subtractions are omitted terms, and the row count may
be padded independently of the column count. The internal
address for row $r$ is $P_0+P_1+C_0 r$. It therefore has
the same interpretation wherever this entire block is
placed. In particular it lies inside the block even for
a row and column whose intended sum is invalid. Use the
**original common sums** in every copy. Permuting, omitting
or repeating whole columns does not recompute the padding.

Make a single near dictionary, all $m$ padded fork slots
with $b^3$ columns each. In the far case first concatenate
the $b^4$ columns of each fork into one block and retain
its grammar root. In each job's far dictionary concatenate
only its $O(b^5)$ incident fork blocks, each by one reference,
in the order of §2. Pad by a dummy block if necessary.
The joint grammar charge beyond the one application of
padding is $O(m b^4+m b^5)$. Either dictionary for a
given job has at most $O(b^9)$ columns. Concatenate the
dictionaries into one word and obtain their origins by
prefix sums. Each requested origin is static for that job
and branch.

Write the selected local column as $b^5 u+r_0$ with
$0\le r_0<b^5$ and $O(b^4)$ possible $u$. Make one
marker per job per branch at $C_1 r_0$, with $b^5$
candidate positions. Reuse the marker for every image
and every high part $u$ on this branch. The static address
is the dictionary origin plus $P_0+P_1+C_0 r+C_1 b^5u$.
All multiples are short-index multiples, available by
doubling or successive addition. The [single-template read](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts)
followed by choice of $u$ gives cost
\[
                 O(m(b^5+bL\, b^4)L^2)=O(m^{11/6}L^3).
\]
For example padding the near dictionary up to $b^6$ fork
slots and every far dictionary to $b^5$ fork blocks gives
exactly $b^9$ columns in each. The full row and column
masters cost only their joint graph plus the inventory
and output counts. This block reuse is essential. Making
a fresh block of $b^4$ individual columns per far incidence
would exceed the bound.

## 4. Assembly

The subset tables use $O((m/B)(m+B^2))$ nodes.
There are a bounded number of signed lookup constructions
on $Y$ at $O(m^{5/3}L^3)$ beyond supplied words.
On $X$ the first-code dictionaries and flags cost
$O(m C L^3)$ and the sampled images cost an additional
$O((m/C)m^{5/3}L^4)$. Both powers are $11/6$.
Their $O(bL)$ bits per job are exactly the requests priced
above. Use the same score and first-occurrence comparison,
strict parity, tie priority and miss convention as
[the earlier assembly](TWO-GROUP-FORKS.md#4-shorter-side-and-assembly).
This proves (1), including a spare logarithm for the
totality and offset routing.

No new one-row check is needed, since the computation on
independent inputs has the same literal output interface.
The signed fields and hypotheses of the previous assembly
therefore give the written bound
\[
     O(m^{37/20}L^3+m^{11/6}L^6)=O(m^{37/20}L^3).
\]
The exponent gap is $1/60>0$. Substitute
$m=\Theta((k+2)/\log(k+4))$ to obtain (2).
As before, one can use the actual reflection cutoff
$R(k,n)$ in place of $k$. This does not establish a
matching joint lower bound, cover arbitrary numerical
radix bridges or compile the PA implementation.

## 5. Checks

Run `python -B verify_sparse_fork_blocks.py` for sparse
contributor recovery, the two distinct gap thresholds and
copies of common padded blocks in different orders. Use
`python -B verify_two_group_forks.py` and
`python -B verify_signed_suffix_bound.py` for the slot-major
locator and sampled addresses used in (3). The sparse replay
checked 251 large-gap hits, 571 skipped candidates, 2,489
near reads and 780 far reads. An independent AI audit also
checked gaps equal to the two thresholds. The finite tests
do not by themselves certify any uniform size bound.
