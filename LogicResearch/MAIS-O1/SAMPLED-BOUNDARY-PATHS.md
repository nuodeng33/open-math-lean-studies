# O1 — sampled boundary paths and arbitrary interval hits

Use prefix-truncated streams, following
[the dynamic interval problem](DYNAMIC-INTERVAL-HIT.md).
Each rule is an empty stream, a labelled one-letter stream,
or a join
\[
             X_i=X_{a_i}[:L_i]\,X_{b_i},\quad a_i,b_i<i,
                   \qquad 0\le L_i\le |X_{a_i}| .
\]
One bit per label controls all its occurrences. Terminals
without an event and a static flip bit per terminal are
allowed. A **whole** rule has its entire $X_i$ as output.
A first hit means its earliest active event.

**Two bounds.** Let $m\ge2$ cover the rule and label counts.

1. The first-hit flags and selected left or right branches
   for **every whole rule** have a deterministic Boolean
   circuit of $O(m^{3/2}\log(m+2))$ bounded-fan-in gates.
   No assumption on the storage cost of the static $L_i$
   is needed for this pure circuit statement.
2. Suppose in addition that $m$ covers a joint addition
   grammar for all $L_i$, with signed pairs allowed.
   For an arbitrary **input** root and input endpoints
   $0\le p\le q\le |X_{\rm root}|$ the first hit in $[p,q)$,
   including its absolute position, label and tag, or a miss,
   has a total Boolean verifier with unique answer of cost
   \[
                      O(m^{79/40}\log^2(m+2))                  \tag{1}
   \]
   in gates and, under the stated PA implementation
   assumptions, PA units. This includes correctness of the
   whole-rule outputs and parity at a requested position.
   Multiply by $O(\log(m+2))$ for written symbols.

These bounds replace the quadratic-size family of rank maps
and the scans of all pairs of indices in the dynamic query.
The arithmetic part uses [subquadratic path counts](SUBQUADRATIC-PATH-COUNTS.md)
and [local sign-preserving comparisons](POLYNOMIAL-PATH-GUARDS.md)
recalled below.
A constant number of dynamic queries is allowed. The theorem
does not multiply that number by $m$ without paying for the
copies. In particular, the final comparison of $m$ different
pairs of intervals in the joint syntactic proof still has a
separate cost.

## 1. Whole-stream circuit

A deterministic nonuniform choice can supply the first
**rank** on $O(\sqrt m\log(m+2))$ selected roots, called
pivots below. At any such root list the distinct event labels
in the order of their first occurrence in its whole stream.
Each appears just once. Its first active rank is the first
set input bit on this list, with a separate miss flag.
This costs $O(m)$ gates per pivot by a binary priority
tree with relative indices: at height $j$ each of
$O(m/2^j)$ vertices costs $O(j+1)$ gates after padding.
No order of occurrence for any other root is supplied.

Write $P_i$ for the static path in $X_{a_i}$ to $L_i-1$
when $L_i>0$. Paths always refer to actual surviving
positions. Given any list of at most $m$ static paths,
choose pivots meeting the first $s=\lceil\sqrt m\rceil$
join visits of each path with at least $s$ visits. Rules
on one path are distinct. Selecting each rule with
probability $\min(1,3\log(m+2)/s)$ misses any long path
with probability at most $(m+2)^{-3}$. A union bound and
the expectation bound on size (allow twice the mean) give
the required choice. Shorter paths can be scanned in full.
Apply this to the $P_i$.

Suppose hit and branch flags of the children are known.
To test whether the first hit of $X_{a_i}$ survives the
cut, a zero $L_i$ or a miss is immediate. Otherwise follow
$P_i$ as long as its turns agree with the selected branches.
A first different turn settles the question: the selected
path wins exactly when it turns left. At a common leaf it
wins. Stop instead at the first chosen pivot if reached.
Compare its first active rank with the number of distinct
event labels through the remaining boundary position in
that pivot. This number is a static constant of $O(\log m)$
bits for this query. The pivot's **whole-stream** first hit
is the selected continuation: at every earlier selected
left turn its first occurrence has survived, and a selected
right turn uses the whole right child. This follows by
induction from the earlier rule flags. Thus the pivot test
is exact on the agreeing part of the path.

If the left hit survives, choose left. Otherwise choose right
on a right hit and report a miss if neither succeeds. Each
test inspects at most $s$ fixed turns by direct wires and one
short rank, so this forward pass and the shared pivot trees
give the first bound. Empty children never supply a selected
hit. The same proof handles **any additional list** of
$O(m)$ static path comparisons to the whole-rule first
hits. Include those paths in the union bound or choose a
second set of pivots.

The rank lists and path fragments only specify wiring. In
particular, within a circuit with independent activation
inputs they need not be proved correct in PA. We will verify
the resulting hit and branch bits by their actual semantics.

## 2. Pricing input paths and marks

Use the [arithmetic interface](SUBQUADRATIC-PATH-COUNTS.md#6-applications-and-limits)
for the sum of any selected $L_i$, including selection of
one $L_i$ by its index. A separate copy at each of $O(m)$
possible summands still uses a linear size static addition
grammar before the mask test. This costs $O(m^{39/20})$
units per sum, including PA totality with auxiliary bits.
All relevant lengths and positions fit an $O(m)$ bit width
with fixed headroom. Use $b=\lceil m^{39/40}\rceil$, so
\[
      m b=O(m^{79/40}),\qquad (1+m/b)m^{39/20}=O(m^{79/40}).
                                                                  \tag{2}
\]
The constant number of numerical calls per group of $b$
consecutive indices in the selector construction below therefore
fits (1).

For the cut bounds themselves, supply the static signed
addition outputs $T_i=L_i+T_{b_i}$ with terminal values
zero or one. Prove $0\le L_i\le T_{a_i}$ at an arbitrary
join by a one-hot numerical query, including the static
child map. Induction now gives $|X_i|=T_i$ for every rule.
This avoids importing a separate table of long digits.

Here are the specific interfaces used. A structural path
has one left bit $l_i$ and right bit $r_i$ per join and
follows exactly one child at each visited join down to
a one-letter leaf. Empty terminals cannot occur on a valid
path. Its raw position is $\sum_i r_i L_i$. The
[clipping conditions](RANK-MAP-DECISIONS.md#3-path-coordinates-and-the-need-for-all-cuts)
are
\[
                  l_i=1\ \Longrightarrow\
                      \sum_{j<i}r_j L_j<L_i .                   \tag{3}
\]
The local selector tests these by choosing the smallest
local slack per group and evaluating the actual inequality
at the chosen index. This works since the earlier whole-group
sum is common to the group. An implication guarded by a
left turn suffices on the PA side. A genuine path satisfies
the test at every eligible index.

When $p<q$, request genuine paths to $p,q-1$ via these
guards. Use the contributing marks of
[the interval decomposition](DYNAMIC-INTERVAL-HIT.md#1-path-and-boundary-data).
At a left turn on the path to $p$, set
\[
             B_i=L_i+\sum_{k>i} r_k L_k .
\]
Start in descending order with $E=q$. Mark $i$ just if
$B_i<E$, then replace $E$ by $B_i$ in that case. Use the
guard on proposed marks with one incoming end per block.
Its comparisons use local differences of two boundaries,
or a local boundary plus a common earlier sum compared to
the incoming end. Thus the signed-selector lemma applies.
Every accepted mark list is correct externally. The genuine
mark list passes provably in PA, and the scan for preceding
marks and tested indices costs $O(m\log^2(m+2))$ or less
apart from the selectors.

### Cost of local comparisons

Here is the sign-preserving replacement used only in the
external construction of the selectors. In a block of $b$
positions any two eligible slacks for the same class are
compared after removing the common terms. Their difference
is an integer linear combination of the local $L_i$ with
coefficients bounded by four. For the contributing marks,
as in [the mark guard](DYNAMIC-INTERVAL-HIT.md#1-path-and-boundary-data),
split the strict and weak tests further by whether the
preceding marked boundary was in the block. For a local
predecessor use differences of local boundaries. For a
predecessor outside, the incoming end is common and can
be omitted together with the common earlier-group sum.
Take the largest difference for a strict upper test, the
smallest for a weak lower test. Check the incoming end
recursion using the actual last marked index as well.

All signs for one block are preserved by replacing the
lengths by nonnegative integers of $O(b\log(b+2))$ bits.
Indeed require each zero form to be zero and, orienting
the others positively, require values at least one. Include
the coordinate forms. The actual lengths satisfy this finite
system. There is a vertex, for example by minimizing the
coordinate sum and choosing a vertex of the resulting
nonempty compact face. Solve the independent tight rows
there and multiply by the absolute determinant. Cramer's
rule and the permutation expansion bounded by $b!4^b$
give the claimed width. This selection need not be efficient
in external time.

A running prefix or suffix of selected short lengths now
needs $O(b\log(b+2))$ gates per position. To use the most
recent marked boundary maintain its short value by a
multiplexer. The four extrema and the clipping minimum
need the same order of gates in a scan. Hence the charge
over all blocks is $O(mb\log(m+2))$. Only the indices,
eligibility and predecessor relations are used in the
actual long arithmetic tests, with their scan projections
as in the mark guard. PA proves passing of the tests on
genuine paths and marks for **any** such selected indices.
All passing assignments externally have the correct bits
since the fixed selectors preserve every required order.
There is no arithmetic assertion in PA that the replacement
numbers equal the true lengths.

In PA certify the whole-rule flags by the
[branch tests](RANK-MAP-DECISIONS.md#6-verification-at-a-queried-node-or-job),
now using (2)–(3). At an arbitrary join compare the
selected left-child path with its cut numerically, conditional
on that child hitting. A genuine first path exists in PA
by induction on children. Hence this implication is not
vacuous on a hit. Externally it holds for every guarded path
by §1. The induction gives the actual first path on a hit
at every rule and proves absence on a miss. Prefix parity
bits at the retained cuts are certified in the same induction
on $P_i$ by a universal numerical query at $L_i-1$, with a
separate empty-cut case. Parity before a position is the XOR
of retained prefix parities at its right turns. Only constantly
many arithmetic queries of an arbitrary index are used.

## 3. All near predecessors at a single boundary

The candidates after the letter at $p$ are the retained
prefixes of the right children of the marked turns $i$,
ordered by increasing index. Their starting coordinates are
$B_i$. For the next larger mark $h$ the prefix ends at
$B_h$ exclusively. For the largest mark use a sentinel
above all indices with boundary $q$. By the
[pair property](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns),
$P_h$ visits $i$ and turns right. Below $i$ it is precisely
the actual path in $X_{b_i}$ to the last surviving letter
of that prefix. For the sentinel use the input path to $q-1$.
The prefix hits exactly when this whole child reports a
hit whose selected path is at most that remaining path in
lexicographic order of turns, left before right.

First do this for finite $h$ with $h-i\le b$.
The following operation is done once per possible outer $h$,
not once for each possible pair. Use at most the $b$
indices immediately below $h$. On $P_h$ start by obtaining
the comparison at the first remaining node **below this
window** from the pivot construction of §1. There is only
one such residual static query per $h$. If the path has
already ended, use its leaf bit instead.

Move back up the fixed path in the window. Keep the bit
"this rule's first hit exists and is no later than this
path". It is zero on a miss. On a hit with agreement of
turns, copy the child comparison. On a hit with different
turns use one precisely when the selected turn is left.
The bit at a terminal is just its own activation. Thus all
the comparisons **below** candidate right turns are known
together at constant cost per index after the single exit
query. Precompute defaults on absent joins or empty cuts.
The first marked index below $h$ in the window can be found
by a priority scan on the mark bits. When $h$ itself is
marked and a predecessor is found there, select this one
comparison below it. It is the correct hit bit by the pair
property. The resulting total cost for all $h$ is
$O(mb+m^{3/2}\log(m+2))$. No array of comparisons with
all possible path suffixes was stored.

## 4. Far predecessors, witness and PA verification

Attach a flag to every marked $h$ whose preceding mark $i$
exists and satisfies $h-i>b$. The gap sum between consecutive
marks is at most $m$, so there are at most $\lfloor m/b\rfloor$
such pairs. Always include one more slot for the sentinel
and its possible predecessor. One scan in increasing order
keeps the preceding mark index and the flags, using
$O(m\log(m+2))$ gates. For instance, maintain a cumulative
count of the flags and extract each numbered pair by a
separate scan of the whole table at cost
$O(m(1+m/b)\log(m+2))$.

At each occupied slot on a whole-child hit, generate the
selected path from $X_{b_i}$ by a descending traversal on
the selected bits. This costs $O(m\log(m+2))$ per slot,
including index selection. Test its position $t$ by
\[
               B_i+t < B_h,\qquad B_{\rm sentinel}=q .
\]
Each side requires just a bounded number of actual selected
sums with index masks. With a miss take the answer zero.
These computations, including at the sentinel, fit (2).
The numerical witnesses are total at **every** bit input,
so even masked-off slots can be run on defaults. Broadcast
the results to the respective marked indices with the same
cost as extraction. A smallest successful $i$ gives the
first successful prefix after the starting terminal. An
active starting terminal takes precedence over all of them.
The interval misses if both tests fail. Empty intervals
miss without any paths.

On a hit use the path to $p$ if that terminal succeeds.
Otherwise keep its turns above $i$, turn right at $i$ and
follow the selected whole-child path thereafter. This is
the actual first hit externally. Its numerical position
uses one further sum. Only one such full witness is needed,
regardless of the number of near pairs.

For precision on the totality claim, use the actual gate
equations for a run of the assembled list, and require all
numerical subcalls to pass. Use the
[dynamic verification implications](DYNAMIC-INTERVAL-HIT.md#4-verification-in-pa).
On a reported hit require a structural output path at the
stated position and active terminal in $[p,q)$, and a
separate test of (3) at an arbitrary queried left turn of
this output. Do **not** place a clipping assumption on the
output in those antecedents. On any guarded input path to
an active letter in the interval require a hit and a position
no larger than this letter's. On a miss impose canonical
zero defaults on the other outputs. These are genuine
propositional consequences by the preceding construction
and external soundness of all guards.

On arithmetic inputs PA supplies the genuine endpoint paths
and mark scan, and can supply witnesses for the numerical
calls in order of dependency. There are finitely many fixed
layers of such calls: input guards, pair comparisons and
output and arbitrary-test positions. Within a layer their
input masks have already been produced. One can use the
fixed finite-sequence induction for a list of calls to the
same verified graph, then specialize its projections, or
pay the individual charge of (2) for each occurrence. Only
a constant number of copies of the full outer gate laws is
needed for the universal implications. For each reported
hit, generalizing over the output turn proves all (3),
hence a genuine path by structural induction. Genuine
comparison paths supply the guards for the earliest-position
test. Thus the answers are correct and unique, regardless
of the numerical witnesses. This proves (1).

This conclusion does not rely on PA validating the random
pivot selection, an unproved guessed branch or any unverified
path order table. The structural, index and local-selector
charges are included in (1). It leaves the simultaneous
static interval merges, among other steps of the original
O1 conversion, open at this cost.

## 5. Replay

Independent AI review checked the arithmetic interface,
pivot argument and far-pair costs. Run
`python -B verify_sampled_paths.py`. It checked 8,448
whole-root answers and 294,944 intervals by direct expansion
of small grammars. The run encountered 4,036 pivot comparisons,
211,328 near pairs, 79,920 far pairs and 132,320 sentinel
pairs. The replay uses literal paths as oracles and numerical
comparisons for the far cases. It does not generate PA files
or test the asymptotic complexity by timing.
