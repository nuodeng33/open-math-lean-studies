# O1 — aligning sparse events by ranks of internal differences

Consider [independent suffix pairs](INDEPENDENT-SUFFIX-PAIRS.md).
This is a deterministic Boolean circuit construction on arbitrary
activation inputs. It makes no assumption on the numerical sizes of
the original cuts, suffix lengths, or gaps between events. The bound
uses a count of events **after** suppressing some repeated labels.
In particular it applies to unboundedly large suffixes of a common
root paired with different streams under the event condition below.

Let $m$ cover both stream grammars, jobs, and labels. In the first
stream choose one common baseline flip bit $\phi$, either zero or
one. Store a flip discrepancy at a position if its flip differs
from $\phi$. There are no flips or discrepancies on the second
side. Fix a nonnegative integer $R\le m$. On **each aligned suffix**
start an empty list of the last $R$ distinct activation labels,
most recent first. Ignore never-active positions for this list.
Treat an always-active position as having a constant true label.
For each labelled position retain its activation only if its label
is absent from the list, then move its label to the front,
evicting the oldest label on overflow. A retained position is one
with a retained activation, a flip discrepancy, or both. Its
original coordinate is unchanged. Let $D$ be the total number
of retained positions in all jobs on both sides, counting
multiplicity. For $R=0$ this simply counts all potentially
active and discrepancy positions.

**Theorem.** For an integer $1\le h\le m$, the simultaneous hit
and value outputs in the suffix problem have bounded-fan-in
Boolean circuits with
\[
        O\left(\big(m(1+R)h^3+m+D/h\big)\log^3(m+2)\right)       \tag{1}
\]
gates, or the earlier $O(m^2)$ by direct lists if smaller.
For example $R=O(1)$ and $D=O(m^2)$ give
$O(m^{7/4}\log^3(m+2))$ with $h=\lceil m^{1/4}\rceil$.
More generally for any fixed $0<\xi\le1$ a fixed power
saving holds when
\[
            (1+R)\le m^{1-\xi},\qquad
            D\le m^{2+\xi/8}
\]
by taking $h$ of order $m^{\xi/4}$.
One may choose $R,\phi$ externally. All positions and the
orders specifying wiring are also chosen externally.

The application in the [nonrecursive reduction](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope)
keeps the same one-row correctness tests on the original
streams in PA. In the first example the circuit cost in (1)
is lower order than the one-row verification budget.
Nothing here bounds $D$ as required for every grammar.

## 1. Retention and a dictionary of blocks

A suppressed activation is preceded in this suffix by the same
label, so it cannot be the first active event under any input.
All actual flips remain accounted for, including those at
suppressed activations. On a miss the value is static.
On a hit at zero-based suffix coordinate $x$ the parity is
\[
           \phi(x\bmod 2)\ \mathbin{\mathrm{XOR}}\
       \big(\#\{\text{first-side discrepancies strictly before }x\}
                                                  \bmod 2\big).
                                                                  \tag{2}
\]
On a tie the first side wins. If only a second-side activation
wins, a first-side flip at that same position is still excluded.

A block of $h$ consecutive retained positions has a **shape**
given by the $h$ records (activation label or absence, payload,
discrepancy bit) and their physical offsets from the first
position of the block. We claim there are at most
\[
                              O(m(1+R)h)                       \tag{3}
\]
different such shapes across both sides of the jobs. This is
independent of the number of events in the expanded streams.

To prove this, perform the same retention on each whole rule
starting with an empty list. On a prefix the result is exactly
the restriction of the whole result because updates use
preceding letters only. At a join $X_a[:L]X_b$ start the right
part with the list left by the prefix. Relative to starting
the right part with an empty list, the activation records
can change only at the first visits to the first $R$ distinct
labels in $X_b$. Indeed a repeated label is retained exactly
when at least $R$ other distinct labels intervene since its
preceding occurrence. A new label after $R$ distinct labels
has no surviving incoming occurrence. There are at most $R$
changed positions. The argument includes $R=0$.

Thus a join can introduce at most $h-1$ shapes by crossing
the join itself and $O(Rh)$ more within its right part. For
the latter charge each new block to an altered record in it
or to a deletion between two consecutive retained records
of the block. At a given physical coordinate or gap this
charges at most $h$ blocks. Blocks with unchanged records and
no such intervening deletion have the very same physical
offsets as in the earlier stream. Empty pieces and the
one-letter rules cost at most one shape per rule. This proves
the claim for the whole rules. Restarting an empty list
on a job suffix changes at most $R$ first visits by the
same argument, now possibly inserting retained positions.
The same $O(Rh)$ estimate per suffix proves (3).
This is a counting argument. No online computation of
the recency lists occurs in the Boolean circuit.

In each job on each side divide the retained records into
blocks of $h$ and one possible short final block. The short
blocks add $O(m)$ shapes. Assign every shape a short ID.
If no retained positions occur, use a dummy empty shape.
Numerical offsets may be exponentially large. The next
construction does not store their full bits in the circuit.

## 2. A static comparison rank for each overlapping pair

Give every nonempty block its own physical interval. The
first starts at suffix coordinate zero, and a later one
starts at its first retained record. End each at the start
of the next one, or the suffix end for the last. A side
with no retained records has one empty-record block covering
the whole suffix. Intersect the two interval partitions,
keeping only pieces of positive length. The number of pieces
is at most the sum of the two block counts. Thus in all
jobs it is $O(m+D/h)$. A zero-length job has no pieces.

For every piece record the two shape IDs, the contiguous
index ranges of their records in the piece, and the parity
of the first-side discrepancies before the piece. Store
also the parity of the first physical record of each
nonempty block relative to the suffix start. Empty ranges
and dummy blocks get flags. These data take $O(\log(m+2))$
bits per piece. To compare positions in the piece we need
one more short record.

Suppose the physical coordinates in the two blocks are
$\alpha+a_i$ and $\beta+b_j$, where the offsets are in the
two shapes. We want to compare $a_i-b_j$ to the shift
$\beta-\alpha$. Give the piece two static integers
\[
     l=\#\{(i,j):a_i-b_j<\beta-\alpha\},\qquad
     u=\#\{(i,j):a_i-b_j\le\beta-\alpha\}                      \tag{4}
\]
over the entire two shapes. Both are at most $h^2$.
These, too, are chosen externally. We can now answer all
comparisons in this piece by a shared dictionary.

For every shape store the global ordered ranks of all
its **internal** signed differences $a_i-a_k$ or $b_j-b_t$,
using equal ranks on equal integers across all shapes and
both sides. There are $O(m(1+R)h^3)$ slots including padding
for shorter shapes. Each rank uses $O(\log(m+2))$ bits for
the stated parameter ranges. Store each offset parity as
well. After obtaining the records for the chosen shapes use
\[
       a_k-b_t<a_i-b_j
                 \quad\Longleftrightarrow\quad
                        a_k-a_i<b_t-b_j .                      \tag{5}
\]
The right side needs two ranks in the dictionary. Therefore
one can count $v_{ij}=\#\{(k,t):a_k-b_t<a_i-b_j\}$ using
the internal differences only. Then
\[
 \begin{split}
     \alpha+a_i<\beta+b_j&\quad\Longleftrightarrow\quad v_{ij}<l,\\
     \alpha+a_i\le\beta+b_j&\quad\Longleftrightarrow\quad v_{ij}<u.
 \end{split}                                                     \tag{6}
\]
For instance when the candidate lies strictly below the
shift, (4)'s strict count includes this entire equality
class and hence exceeds its starting rank. Otherwise it
does not exceed the starting rank. The weak comparison
is analogous. This handles repeated differences and exact
coincidences. No rank list for a Cartesian product of
two *different* shapes has been stored.

## 3. The joint circuit

At every shape attach each activation field to its actual
input bit or a Boolean constant. Compute all contiguous
subrange ORs on its positions by extending the right end
for each possible left end. There are $O(h^2)$ gates per
shape. A flip-only record never activates. At every piece
a pair of static references now tests whether either of
its two subranges has an activation. Find the first hitting
piece in each job and select its short record, at a total
cost $O((m+D/h)\log(m+2))$. An ordinary scan maintaining
the first success and its record suffices. On a miss return
the static whole parity and a false hit flag.

Fetch both complete shape records of the winning piece
of each job, including their dynamic activation bits.
This requires two reads per job, independent of the
number of pieces. Use the
[sorting and reverse routing construction](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly)
with one source per shape and two query records per job,
using dummy reads on misses. Each record has
$O(h^2\log(m+2))$ bits. The sorting network uses
$O(N\log^2(N+2))$ comparators on $N=O(m(1+R)h)$ records,
each comparator and reverse switch linear in record width.
The propagation of the most recent source in sorted order
has no larger cost. In particular several jobs can read
the same shape. This accounts for the first term of (1).

On this one piece per job, find the first active candidate
on each side by a local scan in its recorded range. If
both hit use the weak comparison (6) to select the first
side on equality. For a first-side winner count the
discrepancies preceding its index in the piece. For a
second-side winner use the strict comparison (6) for
every first-side index in the piece to count just the
preceding discrepancies. This and the stored earlier
parity and origin and offset parities give (2). XOR
with the winning payload. If one range has no record,
there is no comparison against it. The winning piece has
a hit by the scan, so only the specified winning cases
can occur.

To spell out the cost, for the selected second-side index
$j$ select the column of $b_t-b_j$ ranks by multiplexers
in $O(h^2\log(m+2))$ gates. For each possible first-side
$i$ do the $h^2$ comparisons in (5) and count successes,
excluding padding but using all genuine entries of the
shapes. Use the thresholds (4) and only then mask to the
recorded ranges. The required first-side candidate can
be selected from these same answers. Thus all local work
is at most $O(mh^3\log(m+2))$ gates. Combining the bounds
proves (1). Even if $D$ is large, one can choose direct
decision lists when the expression in (1) exceeds the
quadratic bound. Hence the record addressing need only
be used for polynomially many pieces.

## 4. Consequences and examples

With $R=0,\phi=0$ the result covers **all** pairs whose
total aligned length is $O(m^2)$, and also arbitrarily
long suffixes when gaps containing no possible event or
flip predominate. The two sides need not have synchronized
block cuts or the same activation labels. Dense constant
flips can use $\phi=1$. More generally if the two projections
have $D=O(m^2)$ after the recency test even at
$R=O(m^{1-\xi})$, choosing $h$ of order $m^{\xi/4}$
gives $O(m^{2-\xi/4}\log^3(m+2))$. The guarantee is per
whole batch and is independent of the number of repeated
uses of any root.

Here is an example with one common root, exponentially long
suffixes and quadratically many runs in the direct priority
descriptions. Take $P=2^n$ and independent labels
$a_1,\ldots,a_n,b_1,\ldots,b_n,c,d$. The first stream
concatenates the $n$ blocks $a_j c^P$ in order. The second
side supplies all suffixes of the block list $d^P b_j$
starting at a block boundary. Pair these roots with the
common first stream, so the two sequences of blocks are
aligned. The two repeated constant-letter words are each
constructed once by doubling, and all second-side suffix
roots by prepending one block. Thus $m=O(n)$. Give every
first-side letter payload zero, every second-side letter
payload one, with no flips. In a job starting at block $i$
the labels $a_j,b_j$ for $j>i$ appear in alternating order
as new labels, unaffected by the earlier first occurrences
of $c,d$. In the decision lists retaining both simultaneous
letters in priority order these alone give $\Omega(n^2)$
runs in total. But with $R=2$ only the first $c,d$ per
job can be retained, besides the individual $a_j,b_j$.
Thus $D=O(n^2)$ although the physical inputs are exponential.
This is an example about the given priority descriptions,
not a lower bound for all other ways to evaluate them.

At present (1) does not give a fixed power saving in full
generality. Long intervals can contain many repeated cycles
on more than $R$ labels. Such cycles need not lose any events
under this particular test. A first-side flip pattern with
many discrepancies can also make $D$ large even when almost
all activations are suppressed. We do not assume that a
compressed stream of first events has small grammar size.

## 5. Repeated words with independent internal labels

The same comparison also gives a bound in a different regime.
Suppose the first-side flips are constant $\phi$. Suppose
each **aligned suffix** can be written as a concatenation of
whole words from a common dictionary of at most $p$ words
on the two sides, together with arbitrary gaps without
activation. A word is specific to a side. Each can have
arbitrarily many occurrences of any of the $O(m)$ independent
labels, with arbitrary payloads, and can be used arbitrarily
often. This condition is on the actual suffixes. For example,
if a start cuts one of the desired words, the resulting
partial word may be included in the count $p$.

For $1\le p,h\le m$ the cost is
\[
         O\left(\big((p(m/h+1)+m)h^2 +mp(m/h+1)\big)
                           \log^3(m+2)\right).               \tag{7}
\]
Thus when $p=O(m^{1/2-\eta})$ for some $0<\eta\le1/2$,
take $h$ of order $m^{1/2-\eta/3}$ for
$O(m^{2-2\eta/3}\log^3(m+2))$. There is no bound
on $D$ from the original label-recency rule in this claim.

Indeed, in each job and on each side leave all but the
first copy of each word blank, retaining only the original
physical coordinates. In the first copy keep only the first
occurrence of each label. This preserves every possible
winner, since a dropped activation is preceded by the same
label. No flip discrepancies need to be preserved. Split
the retained records **within each word** into $h$-blocks
plus the possible shorter last block, reusing this same
partition everywhere the word is kept. There are at most
$O(p(m/h+1))$ shapes, since each dictionary word supplies
$O(m)$ records. Assign physical intervals between successive
block starts as before, absorbing all intervening blank
positions and handling empty sides separately. At most
$O(mp(m/h+1))$ pieces over the whole batch suffice.

Use exactly the gates of §§2–3 with this shape count and
piece count. A job now requires just one comparison (6),
since there are no discrepancies. Select the columns for
the two candidates and count the $O(h^2)$ comparisons in
(5), in $O(h^2\log(m+2))$ gates. The parity in (2)
uses the winner's coordinate parity alone. The range ORs,
sorting, and local comparisons fit the first term in (7),
and the piece scans fit the second. This proves (7).

In particular, both sides can use repeated cycles of
$\Theta(m)$ independent labels with unrelated spacings.
Even the number of repetitions in one job may be exponential.
One common root can supply suffixes at arbitrary word
boundaries, paired against different roots on the other
side. The condition on the word dictionary, like the
earlier condition on $D$, is sufficient only.

## 6. Finite checks

Independent AI review checked the retention count, comparison
ranks, tie rules, routing costs and the dictionary variant.
[The replay](verify_sparse_event_differences.py) compares
the construction to a literal scan, including all masks
on four variable labels, constant labels, zero-length
suffixes, simultaneous hits, both flip baselines, and
the sorting-network reads. It separately tests the factor
bound at random prefix joins and all their suffix starts,
and repeats the comparison using the within-word partition
in §5. Running `python -B verify_sparse_event_differences.py`
with assertions enabled passed 2,688 joins, 11,104 suffix
starts, and 26,624 job-mask comparisons, including 4,096
word-dictionary comparisons, 6,370 simultaneous wins and
5,546 misses. These finite checks do not generate PA proofs
or certify the asymptotic estimates.
