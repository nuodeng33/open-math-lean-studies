# O1 — first hits by sampled suffixes of the cuts

In an internally prefix-clipped grammar of $O(m)$ rules
with $O(m)$ shared activation bits, take $O(m)$ static
queries $Y[p:q]$. Assume the cuts and starting positions
$p$ have a joint signed addition graph of $O(m)$ nodes.
The ends $q$ can be arbitrary static choices. Use the
[finite-slot literal model](LITERAL-PAIR-FORMULAS.md)
and $L=\lceil\log_2(m+2)\rceil$.

**Theorem.** All first winning labels, payloads, hit flags
and winning fork indices, with separate initial-letter
cases, cost $O(m^{7/4}L^4)$ units. There is no need to
return the long positions of those winners. The result
prices the locator alone, thus it does not lower the
[combined bound](PACKED-EXIT-MARKERS.md) by itself.
It uses a bounded number of literal stages interleaved
with ordinary gates.

Take a power of two $b\asymp m^{1/4}$ and $D=b^2$.
Recall the [contributing turns](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns)
on the path to $p$ in a nonempty interval. They give
successive prefixes of right siblings in **increasing**
rule order following the letter at $p$. Test that letter
first. The argument below concerns a winner in a piece.

## 1. Bracketing a first hit

Choose a fixed set of $O((m/b)L)$ rule indices meeting
every contiguous window of $b$ contributing turns on
every one of the requested paths. The rule indices
in each window are distinct. Sampling at rate
$\min(1,6\ln(m+2)/b)$ and using the union bound over
$O(m^2)$ windows gives such a set, allowing twice the
expectation for the size. It suffices to consider large $m$.

For each selected contributing turn $h$ test whether
anything hits **before** its piece in the query. This
part is a suffix of the fixed word $Y_{a_h}[:L_h]$,
by [the fixed-cut observation](STATIC-INTERVAL-UNIONS.md#1-two-orders-of-occurrence).
One list of distinct labels in right-to-left order of
last appearance and its cumulative ORs serve every
request at $h$. This costs $O(m^2 L/b)$ together.
The entire query flag costs another $O(m^{5/3} L)$
over the jobs by the interval-union theorem.

Start a new block of contributors at each selected
turn, with a possible initial block before the first
one. Each nonempty block has size at most $b$. For each
job test its block boundaries by the above flags and
the query flag at the final boundary. After ruling out
a winning initial letter, the first block with a true
flag at its **end** contains the desired winner. Use
priority circuits over $O((1+m/b)L)$ blocks per job.
The largest and smallest indices in each block are
static. The span of a block means the inclusive index
length between these two indices. All spans within
a job sum to at most the rule count.

Compute in advance the prefix flag of every piece that
can arise, once per applicable type as follows.

* If $k,h$ are consecutive contributors with $h-k\le D$,
  there are $O(mD)$ possible types $(k,h)$. Their
  prefix flags are shared by the pair property.
* Greater gaps occur at most $O(m/D)$ times per job.
  Give them job-specific flags, as well as the largest
  contributor in the entire job if present.

Thus $Q=O(mD+m^2/D+m)=O(m^{3/2})$ flags cost
$O(m\sqrt{m+Q}\,L)=O(m^{7/4}L)$ by the
[prefix circuit](PREFIX-UNION-DECISIONS.md#1-a-circuit-lemma-with-dependencies).
The largest contributor of **each block** can therefore
reference its actual flag even when its successor is
in the next block. No prefix endpoint graphs are needed.

## 2. Recovering short blocks only

If a block has span greater than $D$, record all its
at most $b$ indices and their prefix flags explicitly
by references to the preceding circuits. Such long
blocks number $O(m/D)$ per job. Priority over the pieces
and selection of the winning block cost $O(m^2b L/D)$
in total, within budget.

Otherwise the selected block lies in an aligned window
of $2D$ rules starting at the aligned $D$-group that
contains its smallest index. Use the
[shared group marker](TWO-GROUP-FORKS.md#2-locating-the-winner-using-the-large-groups)
to obtain the true path digits at $p$ in both groups.
The shifts use $p$ and the actual root, independently
of $q$. Use dummy slots beyond the last rule.
The [boundary-leaf charge](BOUNDARY-LEAF-CHARGE.md)
gives $O((m^{5/3}+m(D+m/D))L^3)$ for this stage.

Use [sparse recovery](SPARSE-FORK-BLOCKS.md#1-sparse-recovery-within-a-locator-group)
on this window with threshold $b$. Keep child pointers,
the endpoint-path comparisons and associated pair flags
for distances at most $b$ in each aligned window record.
For larger gaps keep the actual partner and flag by job
and lower index, $O(m/b)$ per job. Route the window record
and the requested larger-gap records to the selected slots.
Include the selected block endpoints and its top flag
from §1. Start at the supplied largest contributor and
stop at the smallest. The descending scan therefore needs
no additional contributions outside the selected block.
The next contributor within it is also the next true
contributor on the downward path. Use the small-gap
endpoint test or the stored true partner as appropriate.

The charge is $O((m D b+m^2/b)L^3)$ for the records,
routing and comparisons. Take the smallest hitting
index and retrieve the whole right sibling's first label
and payload from the [whole-hit calculation](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit).
These agree with its winning prefix. Short and long
branches, empty queries and misses use ordinary guards.
All charges fit the theorem.

Run `python -B verify_cut_suffix_locator.py`. The finite
replay checks the boundary suffix flags, long and short
blocks, two-group reads and large gaps, comparing with
the first literal occurrence of each candidate label.
It obtained 35,334 suffix flags, 13,704 short blocks
and 2,922 long blocks. It uses explicit small-word
digits, with the marker compiler tested separately in
`verify_two_group_forks.py`. The sampling and size
bounds are analytic.
