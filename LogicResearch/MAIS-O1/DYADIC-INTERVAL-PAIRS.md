# O1 — arbitrary intervals of dyadic words, including offset pairs

Take two families of words in ordinary grammars with
$O(m)$ rules in total. Each nonempty rule is a terminal
or concatenates two equal-length earlier rules. Thus
a nonempty word of height $d$ has length $2^d$. There
are $O(m)$ jobs and $O(m)$ activation labels as in the
[independent suffix problem](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem).
A job gives two arbitrary equal-length static intervals
of two words. Their heights and **starting offsets are
independent**. In particular no common dyadic grid on
the two intervals is assumed. Use the original payloads,
ties, first-side flips and miss rule.

**Theorem.** The hit flags and value bits on all activation
inputs have a nonuniform bounded-fan-in Boolean circuit
of size
\[
                        O(m^{3/2}\log^3(m+2)).                \tag{1}
\]
There is no arithmetic-description assumption on any
endpoint for this circuit bound. Section 4 improves the logarithmic factor to one power.
The theorem permits
exponentially long words and arbitrary repetitions.
It uses no literal formula gate or additional arithmetic
witness. In particular a quadratic-size list of independent
endpoint digits cannot force the [unpriced-cut obstruction](BINARY-COLUMN-SUFFIXES.md#2-what-arbitrary-cuts-can-encode)
on this class of masters.

## 1. A common block size with few types

Write $m_t$ for the total number of rules of height $t$
on both sides. There exists $1\le t\le\lceil\sqrt m\rceil$
with $m_t=O(\sqrt m)$ by summation. Fix this $t$ and
$B=2^t$. Every word of height at least $t$ consists
of complete $B$-blocks from those $m_t$ rules.
For shorter queried roots pad on the right with blanks
to length $B$, without changing the queried intervals.
This takes at most $O(mt)$ additional equal-halves
joins using common blank powers. Each such padded root
is just one block in its job, so the possible growth
in the **global** number of block types at height $t$
after padding is harmless. Words of height exactly $t$
need no padding. Empty jobs give fixed zero outputs.

On each side of a job keep the at most two partial
$B$-blocks met by its interval, and only the **first**
complete occurrence of every block type met in full
inside the interval. This gives $O(1+m_t)$ blocks on
that side. Any removed block would repeat the same
activation list seen earlier in the very same interval,
so it cannot supply a first active letter. Partial
blocks are not used as evidence to remove later ones.
Deletion here never changes physical coordinates or
prefix parities.

Use the maximal dyadic nodes inside each partial block
range as pieces and use the whole block as a piece
for each kept complete block. An interval of a complete
binary tree has at most two maximal inside nodes per
height, apart from its possible root. Indeed each
parent of such a node crosses either the left or the
right boundary, and has at most one full child.
The number of pieces on all jobs is therefore
\[
                       O(m(1+m_t+t)).
\]

## 2. Finding a candidate within one side

Calculate the hit flag and the selected branch for all
nodes of height at most $t$, including the padding.
At a join take the first child on its hit, otherwise
the second child if it hits. At leaves use the actual
activation. This is a bottom-up computation costing
$O(mt+m)$ gates. Static parities of all these words
are available externally. On each side of a job one
priority scan of its piece flags chooses the earliest
hitting piece and its short record, or a miss. Its
record contains the root ID, the local height $d$ and
the information described below and in §3. All indices,
including IDs of padded nodes, cost $O(\log(m+2))$ bits.

Recover the offset of the selected piece **inside its
containing block** without storing a separate $t$-bit
value per piece. A complete block starts at zero.
For a proper maximal node of length $2^d$ that is a
right child, its parent's left end must be strictly
before the partial range's left endpoint $l$, while
the right child starts at or after $l$. Thus its start is
\[
                            2^d\lceil l/2^d\rceil .
\]
For a left child its parent's end must be strictly
past the exclusive right endpoint $r$, and its start
is $2^d(\lfloor r/2^d\rfloor-1)$. Here $l,r$ are
coordinates inside the block. A possible start-side
or end-side partial block, or their coincidence, needs
only a constant number of choices. Store their $t+1$
bit endpoint coordinates once per job side. The piece
record only needs the partial block choice, child side
and level. These formulas use binary shifts, rounding
and addition at $O(t\log(m+2))$ gates per selected
piece by ordinary barrel shifts.

Follow the selected branches from that piece, placing
the successive branch bits in the corresponding levels
of the answer. This gives its first payload and the
$t$-bit offset $x$ of its first hit inside its physical
block after adding the piece's local start. At each
height use [sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly)
with one source per node at that height and one query
per job side. A job enters at its selected level, with
dummy requests above it or on misses. Multiple jobs can
request the same node. All records in this traversal
are short, containing IDs, branch bits and leaf data.
In total there are $O(mt+m)$ records, since each
source occurs at only one height. The cost of the
traversal is $O((mt+m)\log^3(m+2))$. Neither long
starting offsets nor physically expanded strings have
been passed through the network.

## 3. Comparing the sides and recovering the original parity

Let the interval start on side $X$ be $p_X$, and write
$r_X=p_X\bmod B$. Relative to the block containing
$p_X$, let $\nu$ be the physical block number of a
candidate piece, starting at zero. The aligned hit
coordinate is $\nu B+x-r_X$. Within each job give
common short ranks to the integers $\nu,\nu-1$ for
all pieces on **both** sides, with identical ranks
on equal integers. Store both ranks in the piece
record. The comparison key is exactly
\[
      \big(\operatorname{rank}(\nu-\mathbf1_{\{x<r_X\}}),
                                    (x-r_X)\bmod B\big) .
\]
Indeed this is quotient order followed by remainder
order, and the residues cost only $t$ bits per job side.
Use the smaller key, choosing the first on equality.
A single hitting side wins unconditionally.

Write $U$ for the first side and $V$ for the second.
If $V$ wins, the corresponding offset in $U$ is
$(x+r_U-r_V)\bmod B$ and its relative block number is
\[
                 \nu+\left\lfloor(x+r_U-r_V)/B\right\rfloor .
\]
The correction is zero or the sign of $r_U-r_V$.
In every second-side piece record include the IDs of
both possible **actual** first-side blocks, including
blocks omitted as repetitions. Give a dummy ID for
a nonexistent possibility, which cannot be selected
by an actual winner. With each ID include the XOR
of two static prefix parities of $U$, one before its
block and the other before $p_U$. When $U$ wins use
its own containing block and the analogous bit.

On the selected first-side block descend at the
$t$-bit offset just calculated, using $x$ itself on
a first-side win. XOR the left child's whole static
parity at each right turn, with no contribution at
the terminal. This uses another traversal of the same
size as in §2 and returns the parity strictly before
the letter in its block. XOR with the stored bit
and the winning payload. This works also when the
physical block starts **before** $p_U$, since the
extra prefix cancels. On a double miss use the static
parity of the full original first interval. This
completes the proof of (1) since $t,m_t=O(\sqrt m)$.
Neither actual offsets between two distant kept blocks
nor the paired word are needed in the circuit.

## 4. A logarithmic refinement

In fact (1) improves to $O(m^{3/2}\log(m+2))$ gates.
Here are the implementation details. Put $L=\log_2(m+2)$
and select the common height as in §1, now from
$1\le t\le T=\lceil\sqrt m/L\rceil$. Thus
$m_t=O(m/T)$ and there are $p=O(T+m/T)$ pieces per
job side. For this refinement regard the right padding
of a shorter root as virtual. Its selected pieces lie
inside the original root and their local starts relative
to the virtual block are unchanged. The first-side
parity descent in such a job may begin at the original
root with no leading levels, since only a coordinate
of a genuine first-side letter is queried. Consequently
there are only $O(m)$ actual nodes in the two grammars.

Get the relative index of the first hitting piece in
$O(p)$ gates by a priority tree. At height $j$ there
are $O(p/2^j)$ selections of $O(j+1)$ bits after
padding. Read its $O(L)$-bit header by the
[packed lookup](SMALL-RESIDUES-AND-SAMPLED-RANKS.md#2-packed-tables-and-monotone-maps)
at cost $O(p+m^{1/4}\operatorname{poly}(L))$ per job
side. The total is $O(m^{3/2}L)$. The local offset
masking and comparison operations at the original
per-job cost also fit.

Set $b=\max(1,\lfloor L/4\rfloor)$, and group the
$t$ branch bits numbered from zero at the low end
into successive chunks of $b$ starting at bit zero.
Sweep the chunks from high to low. A node at height
$d>0$ belongs to the chunk of bit $d-1$. Its jump
record follows the path down to the lower edge of
that chunk, using $1$ to $b$ branches.

* For first-hit descents, build one such record per
  actual node by direct bounded-fan-in selections,
  in increasing height order. Use the selected child's
  record when it is in the same chunk. The jump
  contains the next ID and the chosen address bits
  placed in the corresponding slots of the chunk,
  with zeros higher up for a partial first jump.
* For parity descents, store all at most $2^b$ jumps
  per actual node indexed by a chunk of the requested
  address. Ignore the higher unused bits of a partial
  first chunk. Each record contains the destination
  and XOR of the skipped left-subtree parities. Its
  contents are static.

A source occurs only in its own chunk, and there
are $O(m)$ query slots per chunk in each sweep.
The number of records summed over sweeps is
$O(m2^b+m(1+T/b))$. With $O(L^3)$ gates per record
for routing, this is $O(m^{3/2} L)$ gates. Leaf
payloads use one more short lookup. This proves
the refinement without changing the selection rules.

## 5. A matching exponent for unpriced intervals

For **arbitrary unpriced endpoints**, the worst-case
gate cost is at least $\Omega(m^{3/2}/\log(m+2))$.
This holds even if the two intervals always have
identical starts and ends in equally long masters.

Take $n$ a power of two and the words $U_i$ of
[binary column selection](BINARY-COLUMN-SUFFIXES.md#1-one-binary-word-for-all-rows).
Use $W_i=U_i(-)^{n-i}$ of length $n2^i$, with $W_0$
consisting of $n$ blanks. To construct $W_i$, concatenate
two versions of $W_{i-1}$. In the first version replace
slot $i$ of its last $n$-block by $a_i$, and in the
second by $b_i$. This slot was blank. The two letters
are activated by the same bit, with payloads one and
zero. Each replacement copies one root-to-leaf path
of $O(i+\log(n+1))$ dyadic joins, sharing unchanged
subtrees. Thus $O(n^2)$ equal-halves rules suffice.

For any binary matrix with $n^2$ rows and $n$ columns
interpret row $j$ as an integer $y_j$, low bit first.
Use $n^2$ jobs, each with an arbitrary suffix of $W_n$
of length $n(y_j+1)$ and the same suffix of an equally
long blank master. On the input with just bit $i$
active the outputs give column $i$, by the binary
column identity. The $2^{n^3}$ matrices give distinct
functions even on these inputs. There are at most
$2^{O((s+n^2)\log(s+n+2))}$ descriptions with $s$
bounded-fan-in gates over a fixed basis and $n^2$
named output bits. Hence $s=\Omega(n^3/\log(n+2))$
in the worst case. This gives the claimed exponent
at $m=\Theta(n^2)$ and in between by padding.

## 6. Application and limitations

In the [aligned conversion](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope)
one can use the upper bound whenever the required
job functions are obtainable as these dyadic interval
pairs of linear total grammar and job size. The original
one-row verification still uses the actual streams
and their joint additive data. The dyadic masters and
intervals can be chosen externally to implement the
outputs on all input bits. The written cost for such a
witness is $O(m^{79/40}\log^3(m+2))$ under the stated
finite-slot assumptions.

There is no claim of a small dyadic representation for
every original stream. In particular a general unbalanced
join can place a new short word alongside a child of
arbitrarily large height. Such a word need not pass
through the common height used in §1. The counting
lower bound in §5 charges no bits for choosing the
intervals, and does not give this lower bound with
jointly additive endpoints, for literal proof sizes or
for the original Löb overhead.

## 7. Checks

Independent AI review checked arbitrary-offset alignment
and the parity address, and contributed the dyadic
lower-bound construction and logarithmic refinement.
Run `python -B verify_dyadic_interval_pairs.py`.
The [finite replay](verify_dyadic_interval_pairs.py)
compares 28,800 job-mask and chunk-size combinations with
a direct scan, including 6,228 ties, 153 forward and
69 backward block corrections. It checks 4,681 column
digits separately. It tests the indexing and branch
rules with direct array access. The sorting networks,
size bounds and lower-bound count are mathematical
arguments, not conclusions from these tests.
