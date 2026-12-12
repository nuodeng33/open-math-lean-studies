# O1 — a first hit on a dynamically chosen interval

Use [the prefix-truncated streams](RANK-MAP-DECISIONS.md)
with empty and singleton terminals and concatenations
$X_i=X_{a_i}[:L_i] X_{b_i}$, $a_i,b_i<i$. There are at
most $m$ rules and labels after padding, and each event label
has one input activation bit. At a terminal the label (or a
no-event flag) and a bounded tag are fixed.

**Result.** For one arbitrary input root and **input** positions
$0\le p\le q\le |X_{\rm root}|$, one can test for a hit in
$[p,q)$ and on a hit obtain the exact position and terminal
label of the first active event. There is a Boolean verification
circuit with auxiliary inputs, with totality and unique answers,
and under the same finite-slot assumptions a PA correctness
certificate, both costing
\[
           O(m^2/\sqrt{\log(m+2)})                            \tag{1}
\]
gates or PA units respectively. An arbitrary activation vector
is allowed. A constant number of such tests can be used in the
same universal implication. The earlier
[static interval theorem](INTERVAL-RANK-ROUTING.md) instead
handles $O(m)$ simultaneous *prescribed* intervals. It does
not suffice to plug input endpoints into its precomputed
pair thresholds.

The main issue in the dynamic problem is comparing the first
active position of many right siblings with their surviving
prefix lengths. We use lexicographic comparisons of paths.
No table of long numerical thresholds indexed by pairs is
stored in the proof.

## 1. Path and boundary data

Use [the full-stream circuit](RANK-MAP-DECISIONS.md#2-the-boolean-circuit)
to compute hit and selected-branch bits at all nodes. It costs
$O(m^2\log\log(m+4)/\log(m+2))$ gates and the earlier
correctness proof gives (1) in PA units. In PA every hitting
node therefore has a genuine selected path to its first active
terminal, obtained by descending along those branches.

An empty interval immediately misses. In the other case take
a genuine path to $p$ and one to $q-1$ in the root. The two
paths are supplied as auxiliary bits checked by the structural
and clipping guards and the equality of their position sums
to the requested coordinates. Write $l_i,r_i$ for the left
and right turns of the path to $p$, with both zero off the
path. Work in descending rule order. At each left turn set
\[
             B_i=L_i+\sum_{k>i}r_kL_k.
\]
Start with exclusive end $E=q$. At a left turn mark $i$
exactly when $B_i<E$, in which case replace $E$ by $B_i$.
At all other steps preserve $E$. The marked turns are precisely
the contributing turns of the
[interval decomposition](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns).
In increasing order they describe the nonempty surviving
right siblings after the initial terminal. A boundary equal
to the current end is **not** marked.

### A guarded description of the marks

Use guessed marks and a guessed incoming $E$ at each group
of $b=\Theta(\sqrt{\log(m+2)})$ consecutive indices as in
[the tile construction](RANK-MAP-DECISIONS.md#4-charging-many-selected-fixed-lengths).
All endpoints are bounded by the raw position sum width.
The guard forbids a mark off a left turn, checks the initial
$q$, and requires the next group's incoming end to be this
one's incoming end if no marks occur, otherwise the boundary
of the last marked turn in descending scan order. The index
of that turn is selected by a local priority circuit.

Within one group $G$, put $P_G=\sum_{k\text{ in earlier groups}}r_kL_k$
and $d_i=L_i+\sum_{k\in G,k>i}r_kL_k$. The boundary is
$P_G+d_i$. For each left turn use the proposed previous end
$E_i$, either the incoming end of $G$ if there was no earlier
local mark, or $P_G+d_j$ for the nearest earlier local mark
$j$. Require the tests
\[
   \begin{array}{ll}
   P_G+d_i<E_i &\text{at marked turns},\\
   P_G+d_i\ge E_i &\text{at unmarked left turns}.
   \end{array}                                                \tag{2}
\]
It suffices to test **four** selected turns per group. Split
these two kinds according as $E_i$ is incoming or local.
In each incoming class select a maximum $d_i$ for the strict
tests or a minimum for the weak tests. In each local class
select a maximum or minimum respectively of $d_i-d_j$.
These choices depend only on the local turn and mark bits
and fixed lengths. The unknown $P_G$ and incoming end cancel
from the choice. Empty classes impose no comparison.

Use a truth table on $O(b)$ bits per group for these selectors.
All tables together cost $O((m/b+1)2^{O(b)}\operatorname{poly}(b))$
gates. Use actual eligibility flags and find the preceding
local mark by ordinary local Boolean gates. A selector can
be interpreted with an implication guard, testing a comparison
only when its chosen index is eligible in the given class.
Use a power-of-two group size and zero padding. For the
previous-mark and outgoing last-mark indices, keep a flag
and a local index starting with absence and zero. At each
local slot replace both by presence and this index on a mark,
otherwise preserve them. Observe this state before the slot
for its predecessor, and after the last slot for the outgoing
end. PA verifies these projections by the fixed conditional
bit laws and induction through the same scan, at
$O(m\operatorname{polylog}m)$ units. This way PA
only needs that every *genuine* set of marks passes the tests,
regardless of the minimizing choices. Externally, the actual
tables always choose an eligible worst case in each nonempty
class, so passing these comparisons forces every test (2).
Induction through the groups then identifies the marks
uniquely. This distinction between the two implications is
used again below.

All queried $d_i,d_j$ are sums of selected static lengths
within each group, with the chosen $L_i$ or $L_j$ included.
Compute the masks by local gates. Obtain all $P_G$, the
outgoing boundary at the last mark and the four comparisons
by a constant number of tile calls and $O(m/b+1)$ wide
additions and comparisons. Thus the guard fits (1). We never
expose all the individual wide $B_i$ as Boolean words.

## 2. One fixed endpoint path per potential outer mark

For each join $h$ with $L_h>0$ fix the path $P_h$ in
$X_{a_h}$ to position $L_h-1$. Use empty defaults elsewhere.
Take also a sentinel $\infty$ above every rule with $P_\infty$
the **input** path to $q-1$ in the root. If $h$ is marked or
the sentinel, let $i$ be the greatest mark strictly below $h$,
when one exists.

Then $P_h$ visits $i$ and turns right there. The remaining
part of $P_h$ in $X_{b_i}$ ends at the last retained position
of that right sibling. Indeed just below $h$ the end is exactly
$B_h$ for finite $h$, and $q$ for the sentinel. Between $h$
and $i$ no left turn reduces the end. The paths to $p$ and to
the last position before the end make the same turns there.
At $i$ the former goes left and the latter goes right.

To decide whether the retained prefix of $X_{b_i}$ hits,
first require the full child to hit. Compare its chosen path
with the rest of $P_h$ just below $i$. As long as the two
agree, both visit exactly the same rule indices. At the first
unequal turn the selected path wins precisely when it turns
left. Equality through the end wins too. This comparison is
valid for actual paths through prefix cuts, since every
retained left occurrence precedes every right occurrence.
Sharing after divergence does not affect the first difference.

### Computing all comparisons

For each finite $h$ scan indices below $h$ in decreasing order.
Use four states, waiting, comparing, success, failure.

* While waiting, at the first marked $i$ move to comparing
  if its right child hits and to failure otherwise. The
  comparison starts **below** this index.
* While comparing ignore indices absent from $P_h$ and compare
  the selected branch with the fixed turn on $P_h$ at each
  visited join. On a difference go to success or failure as
  above. Both of these states are absorbing.
* At the end accept success and comparing. Reject waiting
  and failure. Discard the output unless $h$ was marked.

The end state comparing represents equality. Irrelevant
selected branches can use defaults. Use the same scan for the
sentinel without testing an outer mark. Before the first mark
the scan uses only mark bits. A row with $L_h=0$ cannot
supply a genuine outer mark.

For the finite rows use blocks of
$g=\max(1,\lfloor\log_2(m+2)/8\rfloor)$ indices. At each
block, for every possible fixed ternary pattern (absent,
left, right) of the endpoint path and every possible
starting offset, compute the four-state transition map
using the **common** dynamic mark, branch and child hit bits
in that block. The offset matters for a row beginning inside
a block, since a mark at or above $h$ must be ignored even
while waiting. These maps together cost
\[
         O((m/g+1)3^g\operatorname{poly}(g))
\]
gates. For each $h$ the needed pattern and starting offset
in each block are static wire selections. Compose the maps
by a constant number of gates per block, in total
$O(m^2/\log(m+2))$ gates over all rows. The single dynamic
sentinel scan can use $O(m)$ gates directly. The static
paths determine wiring and need no separately verified
arithmetic table by §4.

## 3. Constructing a witness

Test the terminal at $p$ first. Otherwise select the smallest
accepting outer index $h$, counting the sentinel last. The
predecessor $i$ of this $h$ is the first contributing sibling
with a hit, since consecutive outer indices and their existing
predecessors have the same order. A miss in all rows gives a
miss in the interval. Find the selected $i$ by scanning the
marks once below the selected $h$.

For a sibling hit follow the path to $p$ above $i$, turn
right at $i$ and follow selected branches from the right
child. Construct the path by one descending pass, propagating
a visiting flag along each chosen edge and OR-ing incoming
flags. Use the input path itself on an initial hit. Obtain
the raw position by the weighted right-turn sum on this
witness and the tag and label from its terminal. These
operations all fit (1).

## 4. Verification in PA

Use the gate list and universal tautology method of
[the interval certificate](INTERVAL-RANK-ROUTING.md#5-a-short-pa-correctness-test-without-a-promise-assumption).
For the arithmetic application take genuine paths to the
two interval endpoints if nonempty, and the actual marks
and incoming ends from their primitive-recursive definition.
They exist by path induction and the finite scan defining
the exclusive end. They pass the input guards by §1. The
verification circuit is a deterministic gate list on these
bits, with existence and uniqueness of a run in PA. For
the following tests the Boolean antecedent includes every
relevant gate equation and the guards.

* On a reported hit require a structural witness with the
  reported active terminal label, position and tag and the
  position in $[p,q)$. For one **arbitrary** left turn on
  this output path require that the raw position below it
  be less than its left cut. Do not assume a passing guard
  on the output path. In PA generalize over this turn to
  prove every actual cut condition, hence the existence of
  this very occurrence. A single masked position sum and a
  one-hot cut lookup suffice.
* For any guarded path to an active terminal in the interval
  require a hit and a reported position no larger than this
  path's position. This test includes the case of a reported
  miss. Genuine paths satisfy the guards provably, so every
  actual occurrence is covered in PA.
* An empty interval must miss. Output fields on a miss may
  be set to zero.

Each test is an actual propositional implication under the
bit laws, because externally the guards enforce genuine
paths and marks and the wired scans compute the comparisons
in §2. In the arithmetic application no converse of the path
or mark guard is required. The first two tests prove correct
answers for actual arithmetic inputs, without PA verifying a
description of each possible $P_h$. Although the Boolean
circuit uses auxiliary inputs, any inputs passing its guards
give the same hit and the same position on a hit.

The concrete projections and fixed arithmetic gate instances
are charged once per gate for each of constantly many tests.
The wide arithmetic, cut and mask guards use a constant
number of blocked calculations. Positions have $O(m)$ bits,
while rule indices and label indices cost $O(\log(m+2))$ bits.
This gives (1) with a further factor $O(\log(m+2))$ for
**symbols**.

## 5. An arbitrary subtree

For a subtree specified by an input open/close pair, the two
Euler token paths identify their first divergence and hence
their lowest common join $X=YZ$. Compute relative opening
and closing positions by the shared path origins. The rank
of the crossing pair in the matched chain is given by the
number of unmatched opens strictly before the opening in $Y$
minus the unused opening offset $u$. This uses the
[name-independent interval summaries](BLOCKED-BINDER-CERTIFICATES.md#2-querying-an-arbitrary-subword).
For matched endpoints existence and range of this chain index
follow from the Euler decomposition. Equivalently one may
query and check the index by the two coordinate tests. No
static index per expanded subtree is required.

Apply the dynamic query twice to the two intervals in
[the competing-event calculation](COMPETING-FREE-EVENTS.md#2-one-blocker-and-one-successful-event).
Use all earlier-tree free bits for the input name from the
whole-subtree jobs. Compare the first positions relative to
their starts, returning the appropriate tag or the ordinary
bottom bit in the absence of events. At a dynamically chosen
join use a guarded path at the final position of each stream
segment to read the bottom forests and label. The arity and
earlier dependencies supply the required bit inputs. These
paths exist since a crossing pair gives $j>0$. Thus **one
arbitrary subtree and one arbitrary name** can be queried
together within (1), even when neither was designated. This
is the local freeness query in [the substitution argument](SUBTREE-LENGTH-PROPAGATION.md).

## 6. Replay

Run `python -B verify_dynamic_interval_hit.py` for a finite
test of 38,504 interval/assignment queries including empty
intervals, 57,338 candidate mark sets and 3,757 spliced
answers. All four possible final scan states occur. The test
checks actual path positions against literal enumeration on
small grammars and uses small blocks to exercise the finite
maps. It does not generate PA proofs or establish a circuit
size lower bound.
