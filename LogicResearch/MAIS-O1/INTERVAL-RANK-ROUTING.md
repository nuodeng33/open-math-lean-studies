# O1 — first-event pairs on arbitrary intervals of truncated streams

The [rank-map certificate](RANK-MAP-DECISIONS.md) assumes the two
processed intervals of each job have already been presented as
stream roots. We remove that assumption. The raw streams may have
rules $X_i=X_{a_i}[:L_i]X_{b_i}$ with arbitrary legal prefix cuts
and earlier children. Empty and singleton terminals are allowed.
Use a single topological numbering and absorb an optional inserted
token by a constant number of such rules. Each side of a job now
specifies $(S,p,q)$, where $0\le p\le q\le |S|$ and we want
$S[p:q]$. The two intervals have equal lengths. They need not
start at the same position or have common derivations.

**Result.** Let $m\ge 2$ bound the total number of rules,
distinct event labels, interval requests, jobs and connections
as in the rank-map note. Use the same semantics for events,
flip bits and bottom bits. There is a bounded-fan-in nonuniform
Boolean circuit for simultaneous answers, of size
\[
           O(m^2\log\log(m+4)/\log(m+2)).                     \tag{1}
\]
Under the same finite-slot PA assumptions its correctness costs
$O(m^2\sqrt{\log(m+2)})$ written symbols, including the interval
endpoints and the tests of their ranges. The circuit size result
is combinatorial, independent of the PA assumptions.

This handles the actual left truncations in
[the Euler decision step](NEAR-QUADRATIC-CONVERSION.md#54-decision-tables-and-the-cost-of-ordering).
Connecting the intervals to a checked parse, identifying the atoms
and other stages in a proof of unbounded provability still have
separate costs. The theorem alone does not improve the overall
worst-case upper estimate for $F$.

## 1. A decomposition indexed by consecutive contributing turns

Precompute dynamically one hit bit, chosen branch and first active
rank per **whole** rule, as in §2 of the rank-map note. Here and
below a rank within a word counts only distinct labels in order
of first appearance. Absences have separate flags. The same
activation bit is always used for a given label.

For a nonempty interval $[p,q)$ of root $S$, take the unique path
to position $p$. At a join $i$ on this path let $o_i$ denote
the absolute origin of this occurrence of $X_i$ in $S$, and
$e_i$ its exclusive surviving end, clipped also to $q$. Start
with origin zero and end $q$. Descent into the right child adds
$L_i$ to the origin and preserves the end. Descent into the left
child preserves the origin and clips the end at $o_i+L_i$.

Call a left turn at $i$ **contributing** if $o_i+L_i<e_i$.
Its right sibling supplies the nonempty prefix
\[
               X_{b_i}[:t_i],\qquad t_i=e_i-o_i-L_i .
\]
The interval consists of the terminal at $p$, then these prefixes
in order of **increasing** rule number. Indeed in descending to
$p$ each left turn puts aside exactly that much of its right
child. All pieces put aside later are earlier in the interval.
The path contains each index at most once. Empty intervals require
no path or components and always miss.

**Pair property.** Suppose $h$ is the next larger contributing
index after $i$. Then $t_i$ depends only on $(i,h)$, even across
different jobs with different paths to $p$. Descend from
$X_{a_h}$ to its position $L_h-1$. This path visits $i$ and turns
right there. The zero-based position in $X_{b_i}$ at that turn
is $t_i-1$.

To prove this, the surviving end just inside $h$'s left child
is exactly $o_h+L_h$. No intervening turn shortens it. Right
turns preserve it, and a noncontributing left turn has its
cut at or beyond that end. Both $p$ and the last position
$o_h+L_h-1$ follow the same intervening turns. At $i$, $p$
goes left and the last position goes right by contribution.
This proves the formula, including equality at a redundant
cut. The largest contributing index has a job-specific end
instead, and will be charged separately. Adjacency among **all**
left turns would not suffice for this argument.

## 2. Finding one winning component per interval

For a contributing pair $(i,h)$ compare the rank of the first
active label in $X_{b_i}$ with the static number of distinct
labels in its prefix of length $t_i$. A prefix hits exactly
when the child hits and this rank is at most the static count.
This costs $O(\log m)$ gates, irrespective of the expanded
position. The terminal at $p$ has a direct test.

There might be quadratically many candidate occurrences. We
detail how to produce their **first successful index** within (1).
Take $H=\lceil\log_2(m+2)\rceil^2$. Compute the predicate once
per possible pair with $h-i\le H$ using the pair property, with
arbitrary constants for impossible pairs. There are at most
$mH$ such predicates. On a given path the sum of the positive
successive gaps is at most $m$. Charge a separate comparison
for each larger gap and for the final job-specific end. These
individual comparisons cost
$O((m/H+1)\log(m+2))$ gates per interval.

Partition the rule array into consecutive blocks of
$d=\lfloor\log_2(m)/4\rfloor$ slots, using direct constructions
at small sizes. For each block and every subset of its slots
prepare an output consisting of a hit bit and the first hitting
local index among all members **except its largest**. Use
the precomputed pair predicates between successive members.
Over the whole array this costs
$O((m/d+1)2^d\operatorname{polylog}m)$ gates, subleading in (1).
For a particular interval select this output by static wires
for the subset of contributing turns in that block. If nonempty,
test its last member using its actual successor outside the
block, or the interval's final comparison. All such predicates
are already computed. Combining the two answers costs
$O(\log(d+2))$ gates per block. The empty-block convention is a
miss.

Use a binary tree to select the first hitting block, carrying
the local index and the relative winning block number. At
height $j$ a vertex uses $O(j+\log(d+2))$ gates, and there are
$O(\lceil m/d\rceil/2^j)$ such vertices after padding to a power
of two. Thus the total per interval is
$O((m/d+1)\log(d+2))$ plus the individual comparisons and
$\operatorname{polylog}m$ for converting the result to a rule
index. A hit at the initial terminal overrides all these
answers. This proves (1) for the component stage. No $m$-bit
path has been dynamically scanned for each interval.

## 3. Retrieving local ranks jointly

For a winning sibling we now need the rank in its right child.
The index $i$ is dynamic. A separate multiplexer over all
full child ranks at every interval could lose the saving.
Instead send one source record per join with key $i$ and payload
the rank of $X_{b_i}$, and one query per interval with key
its winning index. Use a dummy source with key zero for misses
and initial terminals. Include a unique request number.

Sort the $O(m)$ records by key, sources before requests and
request numbers breaking ties. Propagate the latest source
payload to subsequent requests by an ordinary scan. Undo the
sorting permutations on enriched records by routing through
the saved swap bits in reverse order. Thus requests with a
common source all get the right answer. A comparator on these
records uses $O(\log m)$ Boolean gates. The sorting and routing
costs are $O(m\log^3(m+2))$ gates in total.

For completeness, pad to a power of two and sort halves
recursively in opposite orders before a bitonic merge. A
bitonic sequence becomes a cyclic interval of ones after any
binary threshold. For length $2n$ compare opposite entries and
send their minima to the first half, maxima to the second.
If the interval has length at most $n$, the first half is
zero and the second is a cyclic interval modulo $n$. If it
has length at least $n$, use the same argument on the zeros.
Both halves are therefore bitonic after thresholding with
the first no larger than the second. Recursively merge each
half. Thresholding commutes with minima and maxima, so correctness
for every threshold proves sorting for the records. The merge
uses $O(m\log m)$ comparisons per sort level. Only existence
of this circuit in the metatheory is used.

## 4. From one local rank to the rank in a whole interval

Each distinct label in an interval has one earliest occurrence
there. Give that label a key as follows.

* Use $(0,0)$ if the occurrence is the initial terminal.
* Otherwise use $(i,r)$ for the component at $i$ and the
  label's rank $r$ in the **whole** $X_{b_i}$.

The occurrence in the latter case is the first of that label
in the child, since the component is a prefix. Increasing
lexicographic keys are precisely the chronological first
occurrences. There are at most $m$ keys with $O(\log m)$ bits
each. The output of §§2–3 on a hit is **promised** to be one
of those keys. If the same active label had appeared in an
earlier component, or earlier in this component, the chosen
hit could not have been first. The promise is the reason we
can omit irrelevant local ranks without paying to list them.

### A promised search circuit

For any static set of at most $m$ sorted distinct keys of
$w=O(\log m)$ bits there is a circuit of
$O(m\log\log(m+4)/\log(m+2))$ gates returning the sorted
index of a promised member. There is no correctness requirement
on nonmembers. We give the construction since storing all
uncompressed keys at literal cost would be too expensive.

Partition the list into blocks of
$h=\lceil\log_2(m+2)\rceil^2$ keys. Scan the first key of
each block, comparing with the request and selecting the last
eligible block. This costs $O((m/h+1)\log(m+2))$ gates, using
a priority tree as before. For each block use a compressed
binary trie. On a nonsingleton interval split at the first
bit at which the extreme keys differ. All keys in the interval
have the same earlier bits and the two nonempty parts are in
sorted order. Recurse. For a promised key this procedure
reaches its correct leaf without comparing any skipped bits.
A singleton block has just a leaf.

Number the at most $2h-1$ vertices locally. A vertex specifies
a tag and either a local leaf number or a tested bit and two
local child numbers. All fields take $O(\log\log(m+4))$ bits.
Pad each block description to the same width
$W=O(h\log\log(m+4))$. Use the high-selector and shared low-address
[packed lookup of §2](RANK-MAP-DECISIONS.md#circuit-size-of-a-monotone-map)
on these rows. The width here can exceed $\log m$. The same
construction, applied to consecutive batches of at most
$\lceil\log_2(m+2)\rceil$ columns, costs
\[
 O\left((1+m/(h\log(m+2)))W+
                  m^{1/4}\operatorname{polylog}m\right).
\]
Indeed each column needs one masked bit and a share of an OR
tree per group of $\Theta(\log m)$ rows, and the number of
batches is polylogarithmic. Use a direct constant answer when
there are no keys. Traversing the one selected description
with multiplexers on local vertices and bits for at most $h$
steps costs only $\operatorname{polylog}m$ gates. Adding the
block offset gives the index, establishing the claim.

Thus the rank of the selected first label in each *interval*
is available within (1). Now use the two monotone embeddings
of [the rank-map circuit](RANK-MAP-DECISIONS.md#2-the-boolean-circuit)
to compare positions relative to their respective starts.
Return the parity answer at the winning merged rank, or the
whole-interval default on two misses. This proves (1), including
arbitrary overlap among activation labels on the two sides.

## 5. A short PA correctness test without a promise assumption

We detail the bridge. In particular, PA must not be asked to
assume that a guessed query is a member of a sparse list.
Expose the interval hit flag, whether the hit is the initial
terminal, and otherwise its component index $i$, in addition to
the full-stream outputs used in the earlier certificate and
the final job outputs. The circuit of §§1–4 is a concrete
acyclic gate list. No descriptions of the sets of keys, masks
at every interval or sorting invariants have to be certified
again as arithmetic data.

Use the full-stream correctness tests and clipped path guards of
[§§3–6 of the earlier certificate](RANK-MAP-DECISIONS.md#3-path-coordinates-and-the-need-for-all-cuts).
They prove correctness of full-stream hit flags and selected
branches for every assignment, with genuine selected first-hit
paths for the hitting full streams. They also establish the
prefix parities used to calculate parity before a position by
right turns. A genuine path passes the Boolean guard provably
in PA. Conversely in the external Boolean check, every path
passing the guard is genuine by minimization of the local slack.
We will not assume this converse inside PA.

### 5.1. Existence of a path for a reported hit

Use a universally queried interval. Check that an empty interval
reports a miss. For a nonempty one take an arbitrary guarded path
at position $p$ of $S$. If the reported hit is initial, require
an active terminal on this path. On any other reported hit,
require that the returned index $i$ be a left turn of this path
and that the full right child $X_{b_i}$ report a hit. These
implications are true for the constructed circuit on every
assignment by the component description. Inside PA the genuine
start path exists by the interval bounds. Thus in the latter
case the full-stream result supplies a genuine selected path
to an active token of $X_{b_i}$.

Now take **any** such guarded selected child path and splice it
onto the start path, taking the right turn at $i$. Use separate
universally queried tests to require the following consequences.

1. The assembled path is structural and ends at an active label.
   Its raw position lies in $[p,q)$.
2. At an arbitrary queried left turn $j$ on this assembled path,
   the raw position in its left child is less than $L_j$.

Here the antecedent uses the start and child path guards, **no
guard on the assembled path**. Its turn arrays take the start
bits above $i$, a right turn at $i$ and child bits below $i$.
The tests hold propositionally because the reported right
child's first hit lies in the surviving prefix. For the second
test the circuit sums the right turns strictly below $j$ and
compares with the queried $L_j$, using a masked sum and a
one-hot sum. In PA generalize over $j$ to obtain all the actual
clipping inequalities (5) in the earlier certificate. The
structural-path induction there now proves that the assembled
path is genuine. This extra universal turn test avoids reversing
the one-way PA guard implication. Together with the initial case
it gives a genuine witness to every reported hit.

### 5.2. Earliest occurrence, parity and job outputs

For an arbitrary guarded path to an active occurrence inside
the interval require a reported hit, and, on a hit, that
the witness just described have position at most this occurrence's.
Implement the first implication separately so a miss does not
invoke a nonexistent witness. For the second, quantify over
the guarded start and any required selected child path as in
§5.1. These are again genuine propositional consequences and
the established witnesses make them applicable in PA. Hence
the interval flag is exact and the witness has first position.

For a job take the witnesses on the hitting sides and compare
their positions after subtracting their starts. For the winning
relative position $r$ require the result to be one XOR the parity
between $p_U$ and $p_U+r$ in the left stream, where $p_U$ is
the left interval's start. In the absence of a hit require the
bottom bit XOR the parity between $p_U$ and $q_U$. Obtain the
parity strictly before a boundary $t$ from an arbitrary guarded
path to $t-1$ and its terminal flip when $t>0$, using zero
otherwise. Use the XOR of the two boundary parities.
Equal lengths guarantee the necessary boundary ranges. These
tests are true under the actual gate equations, including at
a simultaneous hit. Their guarded paths exist in PA by the
already established results. This proves the job semantics
inside PA without using any promise about search keys there.

### 5.3. Price of the tests

As in the earlier proof, the obligations are implications from
the bit laws for one circuit run and for a bounded number of
auxiliary path, sum and comparison circuits. Their external
correctness for every activation vector, bottom vector and
query input makes them actual propositional axioms. In PA
instantiate the fixed arithmetic gate laws and the tested bit
identifications under the arithmetic run and path hypotheses.
Use a common name for a wire, or prove the corresponding bit
equivalence. Apply the implications, run existence and
generalization. For a bounded list of cases the number of
these tests does not depend on $m$.

Store interval endpoints and the differences for their static
range checks as in [§4.1](RANK-MAP-DECISIONS.md#41-static-data-and-projections).
This uses $O(m^2/\sqrt{\log(m+2)})$ units. Endpoints selected by
a variable interval use the same one-hot weighted sums as
lengths. Add a fixed number of arrays for endpoints to the tile
method, padding them to the same width. Masking a turn at an
index threshold, splicing and a constant number of arbitrary
selections among $O(m)$ ports of $O(\log m)$ bits each use
$O(m\operatorname{polylog}m)$ gates. Raw positions, prefix tests,
clip guards, the additional turn test in §5.1, and endpoint
queries take a **constant** number of the earlier weighted
sum or guard certificates. Each costs
$O(m^2/\sqrt{\log(m+2)})$ units, including projections.
All position sums and comparisons need $O(m)$ bits in the
arithmetic tests. The endpoint widths must allow $|S|$ itself.

The designated exposed output ports may now have $O(\log m)$
bits per interval, still only $O(m\log m)$ ports. Their bindings
to the much larger circuit use static references. The circuit
itself uses (1) gate records, each costing a bounded number of
units. Each unit is charged $O(\log(m+2))$ symbols in the
common polynomial namespace. This gives the claimed total.
The visible-dependency argument of
[§7](RANK-MAP-DECISIONS.md#7-nested-jobs-and-the-remaining-interface)
still works with discarded labels on either end. Guess their
values as independent inputs in the final implication and
enforce the actual job equations. Acyclicity is required only
for labels used in the visible intervals and bottoms.

## 6. Scope for the original problem

For the Boolean join of the Euler argument use
$[u+s,u+b)$ and $[v+s,v+b)$ for the two interval requests,
with the offsets, skipped prefix and stopping index defined
there. The label and flip maps on individual tokens can be
chosen arbitrarily on token types that never occur in such
a processed interval. The all-skipped case is a separate
direct connection. No conversion to an ordinary grammar for
the two aligned streams, or even to a shared grammar with
one root for each processed interval, is required.

The result saves a factor of order $\sqrt{\log m}$ in the
joint decision module including its PA certificate. The
earlier $O(m^2)$-unit charges for general syntax, verification
of stream generation and stopping, substitution and inference
checks do not thereby decrease. This is a local improvement,
not a solution to the joint-growth problem.

## 7. Replay and audit

Run `python -B verify_rank_map_decisions.py` and
`python -B verify_interval_rank_routing.py` with assertions enabled.
The latter includes exhaustive small cuts, redundant cuts where
the unclipped sibling test fails, packed promised-key searches,
sorting and reverse routing, and checks of the actual inequalities
at spliced paths. An independent AI review also checked the pair
property, promised search and the use of the extra universal
turn query. These finite checks do not generate PA proof files
or establish asymptotic costs by execution.
