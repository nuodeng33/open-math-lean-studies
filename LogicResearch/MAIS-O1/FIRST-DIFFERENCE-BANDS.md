# O1 — the first difference of compressed names by length bands

Use the [circuit interface](CIRCUIT-INTERFACE-CONVERSION.md)
with its charged PA assumptions. We remove the charge for
$C_D$, the deterministic table of first differing positions
of adjacent name representatives. The replacement is a **total
verifier** with auxiliary bits. It applies to any list of
$O(m)$ pairs of distinct equal-length words in a common
ordinary concatenation grammar of $O(m)$ rules, even with
exponential lengths. Pairs need not be disjoint.

**Result.** For one arbitrary input index of a pair, the verifier
has a unique accepted answer, its zero-based first discrepancy.
Its Boolean size and the conditional PA cost in units for all
name comparisons together are at most
\[
                        O(m^{79/40}\log^2(m+2)).                \tag{1}
\]
In particular under the earlier hypotheses the conversion
cost becomes
\[
            O\big((m^{79/40}\log^2(m+2)+C_F+C_B)\log(m+2)\big)
\]
written symbols, with $C_F,C_B$ as in that note.
The other two circuits are separate issues. We neither assume
a deterministic first-difference circuit of size (1) nor
supply a uniform proof search bound.

The proof uses two path descents through the ordinary grammar.
When the discrepancy is close to the later of the two current
origins, little advice is needed to advance the descents.
When it is far away, a split of one path inside the matched
part of the other supplies a repeated prefix. Periodicity lets
us share descriptions in this second case. Arithmetic at the
original full bit width is needed only at infrequent restarts.

## 1. A shared formula for overlapping comparisons

Let $X$ be a fixed word with a distinguished internal split.
Take its coordinates relative to the split, so the leftmost
letter is at a nonpositive coordinate. Let $Y$ be another
fixed word starting at zero. Suppose a finite family of
comparisons starts $Y$ at different coordinates $a$ of $X$.
For each member there is a first difference
\[
  X[a+i]=Y[i]\quad(0\le i<q_a),\qquad X[a+q_a]\ne Y[q_a].
\]
All compared positions must exist. Suppose $Q$ is a power
of two, $Q\le q_a<2Q$, and all the $a$ lie in a common
interval of width at most $Q/4$.

There are at most **three** constants shared by the family
such that each $q_a$ equals either a constant or a constant
minus $a$. One bit pattern of bounded size records which
formula is used. Repeated starts can be collapsed since they
have identical first differences.

For a single start this is immediate. Otherwise every positive
difference between two starts is a period of $Y[0:Q]$ by the
overlap in $X$. Their gcd $g$ is a period too. Indeed for two
periods $0<u<v\le Q/4$, the difference $v-u$ is a period.
To compare letters at $i,i+v-u$, first shift by $v$ and
back by $u$ if $i+v<Q$. Otherwise $i\ge u$, so first shift
back by $u$ and forward by $v$. Subtracting repeatedly proves
the gcd assertion.

Let $a_0$ be the least start. All copies of the length-$Q$
prefix agree with the repetition of its first $g$ letters,
with phase zero at $a_0$. Their union is a single interval.
Let $E_X$ be the absolute coordinate relative to the split
of the first deviation of $X$ from this repetition starting
at $a_0$, or its exclusive end if none. Let $E_Y$ be the
corresponding first deviation or end of $Y$ starting at zero.
At any start with $E_X-a\ne E_Y$,
\[
                         q_a=\min(E_X-a,E_Y).                  \tag{2}
\]
Until that point the two periodic portions agree. The earlier
deviation forces a mismatch. If the earlier boundary were
an end with no deviation, there would be no mismatch before
that end, contrary to the hypothesis. Equality of the two
distances is possible at just one start. Retain its actual
$q_a$ as the third constant if needed. All three numbers
are bounded in bit length by the word-length widths plus
constant sign headroom.

## 2. Descents at geometric scales

After removing empty children take $m\ge2$ large enough to
bound the numbers of grammar nodes and comparisons, up to
fixed padding. All lengths are at most $2^m$. Use the width
$w=\lceil m^{1/8}\rceil$ and bands of lengths
\[
                  [S,2^w S),\qquad S=2^{jw},\quad j\ge0 .
\]
There are $O(m^{7/8})$ nonempty or intervening bands.
We describe the external data for a given comparison.
Write $d$ for its actual first difference. Start at the
two word roots, with absolute origins zero. Follow the paths
to position $d$ in decreasing band order. An ordinary band
advance follows all nodes of this band on each path and
enters a shorter node, or ends at a leaf. A path entering
below this band needs no advance. The two absolute origins
$x,y$ at entrance to a band are the numbers of letters
before the current occurrences in the two original words.
Both current intervals contain $d$ and each has length
less than $2^w S$. Write
\[
                         t=\max(x,y),\qquad q=d-t .
\]
Thus $0\le q<2^w S$.

### A comparison opportunity

Suppose $q\ge S$. Both entrance nodes are then in the band.
Call the earlier path the first one, resolving ties
arbitrarily, and denote the later entrance word by $Y$,
with origin $t$. On the earlier path to $d$, find the first
right turn whose split has absolute coordinate $B>t$.
There is such a turn **in this band**. Otherwise the earlier
path enters a node of length below $S$ with origin at most
$t$, which cannot contain $d$. At the bottom band the same
contradiction holds on reaching a leaf with origin at most
$t$ since $q\ge1$.

Let $X$ be the rule at this turn. Its origin is at most $t$,
and $t<B\le d$. Hence $Y$ starting at coordinate $a=t-B$
of $X$, relative to its split, agrees for exactly $q$ positions
and then differs. Set $Q=2^{\lfloor\log_2 q\rfloor}$, so
$S\le Q<2^w S$, and $0<B-t<2Q$. Group the opportunity by
\[
   \left(X,\ Y,\ \log_2 Q,\ \left\lfloor4(B-t)/Q\right\rfloor
                                                        \right).
                                                                  \tag{3}
\]
There are only eight final buckets. Each such group satisfies
§1, even across different requested pairs. In absolute
coordinates the first difference can therefore be written
\[
                d=t+E_Y,\qquad d=B+E_X,\qquad
                   \text{or}\quad d=t+q_{\rm exceptional}.    \tag{4}
\]
At a single start use the last form. We will explain how
to reach the occurrence of $X$ **without knowing $d$**.

### Sampling and the total advice

Call a band heavy if it contains more than $m^{1/4}$ rules.
There are $O(m^{3/4})$ heavy bands. For a light band containing
$n_j$ rules there are at most $8w n_j^2$ possible groups (3).
Over all light bands the total is therefore $O(m^{11/8})$.

Let $R=\lceil\sqrt m\rceil$. Select a fixed set of
$O(m^{7/8}\log(m+2))$ light groups meeting the first $R$
light opportunities of each pair having that many.
Indeed those $R$ groups are distinct since their bands are
different. Independent sampling at rate
$\min(1,3\log(m+2)/R)$, with natural logarithm here, misses
each such pair with probability at most $(m+2)^{-3}$.
The union bound and a bound of twice the expected sample
size give a suitable choice. Store the at most three exact
$O(m)$-bit constants for each selected group. This costs
$O(m^{15/8}\log(m+2))$ bits.

For each pair stop at the first selected opportunity, if
any. Before stopping store the integer
\[
                           c=\lfloor q/S\rfloor
\]
for each heavy band and each earlier light opportunity.
It has at most $w$ bits. At every other earlier light band
$c=0$. The number of paid digits per pair is bounded by
$O(m^{3/4}+R)$, so their total width per pair is $O(m^{7/8})$.
A pair with no selected opportunity has fewer than $R$ light
opportunities and the same bound applies. In addition use
$O(\log(m+2))$ bits per band per pair for node indices,
flags, small offsets below, and at the stopping band the
group pointer, choice of formula, orientation, exponent and
rule index $X$. Reading the entire advice for **one** input
pair by a one-hot scan costs $O(m^{15/8}\log(m+2))$ gates.
Use a packed list of the paid digits with an index per band.
Even a separate linear scan of its $O(m^{7/8})$ bits for
each band to obtain $c$ fits (1). Padding and default
records make every lookup total.

## 3. Rounded descent with exact restarts

Use groups of $a=\lceil m^{39/40}/w\rceil$ consecutive
bands, called batches, starting at exponent zero. A batch
covers $b=aw=O(m^{39/40})$ binary length exponents. The
number of batches is $O(m^{1/40})$. Work from longer to
shorter lengths as above. At entry to a batch we have a
current root on each path and the right-turn bits already
chosen. Each true absolute origin is a selected sum of
the corresponding left lengths. Obtain the two origins by
the [exact path-count verifier](SUBQUADRATIC-PATH-COUNTS.md),
with one unary copy per possible left sibling, at a cost
of $O(m^{39/20})$ per sum. The verifier is total even for
arbitrary input masks.

Let $2^u$ be the bottom length of this batch. Use a grid
of spacing
\[
            \xi=2^{u-p},\qquad p=\lceil\log_2(128(m+1))\rceil.
\]
Subtract one common exact origin from both origins and
round them down to this grid. The difference of the origins
has absolute value below $2^{u+b}$ because both intervals
contain $d$. During this batch store only grid integers,
using $b+O(\log(m+2))$ bits, including sign and headroom.
For every rule in the batch store its left length rounded
down to this grid as a static constant. Each rule needs
this constant at just one batch. The origin on a right
turn increases by the rounded left length. On a left turn
it stays the same. Until a wrong decision, the error in an
origin or a split boundary is at most $(m+1)\xi\le S/128$
in each band. The deleted common offset is understood in
all comparisons. Forming initial grid coordinates from the
two exact positions costs $O(m+\log(m+2))$ per batch by
subtraction and a fixed binary shift.

### A band before stopping

For a path having any node in this band, record in its
advice the **last** such node on the true path, and the
outgoing turn toward the next band if it is a join.
Call this occurrence $U$. It contains $d$ and its length
is at least $S$. One of the two directions from $d$ to
an endpoint of $U$ has distance at least $S/2$, using
exclusive right endpoints. There is an integer
$-2\le h\le6$ such that
\[
                         t+cS+h S/4                           \tag{5}
\]
lies inside $U$ at distance at least $S/8$ from **both**
ends. Indeed take the direction of distance at least $S/2$
and look between $S/8$ and $3S/8$ along it from $d$. This
interval has the grid spacing $S/4$ as its length, and
$0\le d-t-cS<S$. Store such an $h$ separately for each
path. The probe point may be nonintegral. The grid
$\xi$ represents all the indicated shifts exactly.

Use the larger of the two rounded entrance origins in
place of $t$ in (5). At each join strictly above $U$ follow
the child containing this probe, using the rounded boundary.
The entire occurrence $U$ lies in the true chosen child.
Hence the true split is at least $S/8$ from the true probe,
which exceeds the sum of both rounding errors. All choices
are correct. The designated node index uniquely identifies
the stop on this descent because the grammar is acyclic.
At $U$ itself use the stored outgoing turn, independent of
the probe. This deals also with a path skipping many bands
on one step. Below-band paths use a skip flag. At a terminal
of the bottom band no turn is needed.

### The stopping band

The two entrance intervals have already been reached. Leave
the later one unchanged. To reach $X$ on the earlier path
use the probe
\[
                              t+Q/2 .
\]
It is at distance at least $Q/2$ from both endpoints of
the desired occurrence, since it starts at or before $t$
and contains $d\ge t+Q$. Hence the rounded choices strictly
above $X$ all agree with this occurrence by the same argument.
The probe need not be on a prescribed side of the split
**at** $X$. Use the actual right turn there. The origin of
that right child is $B$. Retain the two path masks as they
are now and freeze the calculation on every remaining band.

After the last batch obtain the required absolute base,
either $B$ or $t$, from its right-turn mask by one more
exact sum. Select the indicated constant by a **single**
lookup in the whole sampled table. Add it to the base
as in (4). For a pair which never stopped, both paths have
reached the actual discrepancy leaves, and the origin of
either gives $d$ without a correction. In particular no
long lookup in the sampled table is required per band.

### Size and adaptive queries

Within a band use one fixed scan of its vertices in decreasing
topological order on each path. Keep the current small node
index, the grid origin and a completion flag. At a vertex
matching the live current index compare with its rounded
split, unless it is the prescribed final vertex of this
band. Then take the supplied turn and finish that path's
band. The other vertices do nothing. Expose the chosen
right-turn bit at each join. There is no variable-address
lookup of a grid length at every possible node. A vertex
is scanned exactly once in the whole descent for each path.
Per band the variable $Q/2$ can be built by comparing the
supplied exponent with all grid bit offsets, at
$O((b+\log(m+2))\log(m+2))$ gates. The shifts for (5) are
fixed in that band. The total cost of scans and grid
arithmetic is $O(m^{79/40}\log(m+2))$ gates.

The exact restarts cost $O(m^{1/40}m^{39/20})=O(m^{79/40})$
units. Copying $O(m)$ turn bits across each batch boundary
and selecting inputs also fits (1). Off its promised inputs
every ordinary Boolean calculation can truncate out-of-range
results and use safe default array indices. The fixed
$O(m)$-bit exact sums already allow all masks. At a valid
index, induction through the batches in the **external**
argument above shows that every accepted numerical witness
yields the same correct answer. Combined with §2 these
charges give (1).

## 4. The PA proof and the name comparison

Use the finite gate lists and the bit-law argument of
[the circuit interface](CIRCUIT-INTERFACE-CONVERSION.md#2-verifying-a-circuit-by-a-single-choice-of-row).
One point needs care because the number of adaptive restarts
grows. Model a run as a list of stages in the stated order.
Each stage reads the previous state, performs total Boolean
operations on fixed-width words, and invokes a bounded
number of exact selected sums on previously determined masks.
If necessary separate the sum and Boolean portions into
successive stages. The calls use the same certified graph
of the lengths. The first state uses the one-hot input
and reads the advice once.

In PA a stage's ordinary gate list is total by the fixed
induction on an acyclic list. Each numerical call has a
passing witness on **all** masks by the totality proof in
the path-count theorem. Consequently every preceding state
has an extension through this stage. Concatenate the
stages by the fixed finite-sequence induction on this
transition relation. For explicit charging, store the
static stage lists, their port identifications and dimensions
and certify these by the concrete gate and slot projections.
An ordinary stage uses a constant number of projections
per wire. The interface between stages can use the full
$O(m)$-bit state, including both turn arrays and the selected
advice, or references to unchanged input slots. The selected
advice has $O(m^{7/8}\log(m+2))=O(m)$ bits. Each exact
call may be charged its full proof of totality and correctness.
A bounded universal over the stage indices can be built
by one extension per stage. No step uses a fresh proof
of the previous stages' bit laws. In particular PA does
not need to determine which band will be the stopping
band to obtain a passing run.

Fix the resulting run before querying digits. Use a single
copy of its full gate laws per required universal implication,
including the numerical acceptance guards and the one-hot
domain conditions. The claims that the reported position is
in range, that all earlier corresponding digits agree and
that the two digits at this position differ follow from
the actual laws for every assignment by §§1–3. For a
length-then-lexicographically ordered list of representatives
the last test can require strict increase instead. Use
ordinary structural paths to compare the two digits at
a requested position. The positions are again exact selected
sums. For the PA argument use the range implication first,
then the existence of genuine paths at this and every earlier
position. These implications and the comparison tests use
a bounded number of full runs, and no occurrence of all
the stage laws is printed per queried index. This proves
the arithmetical first-difference assertion including
uniqueness of the numerical answer.

For a true name partition include **every** consecutive
equal-length pair in the chosen representative list. Its
members are distinct externally. Their distinctness is
a conclusion of the comparison in PA. For different lengths
use the existing length comparisons. All matches to a
representative use the positive equality tests of the
circuit interface. This handles the name step at (1).
The proof is conditional on those arithmetic and syntax
templates, and no PA file is generated. The cost excludes
the simultaneous free-bit and Boolean-value circuits of
the full conversion.

## 5. Finite replay

Run `python -B verify_first_difference_bands.py`.
The replay checked 55,071 comparisons under different
stopping choices. There were 9,292 early stops and 45,779
complete descents. It checked the periodic formulas including
both affine bases and the exceptional shift, skipped bands,
genuine rounding of lengths, and resets at different batch
widths. In these tests full words are used to prepare the
nonuniform advice. The trajectory calculation uses the recorded
choices, rounded splits and exact masked-sum restarts. It
does not test the asymptotic sampling bound by timing.

Independent AI review checked the period argument, the
stopping probes, the signed rounding margins, advice
sizes and the cost of the adaptive PA totality proof.
