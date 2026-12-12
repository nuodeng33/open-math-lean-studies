# O1 — a one-sided length threshold for arbitrary flips

Use ordinary right-aligned suffix jobs with $O(m)$ nodes,
labels and jobs, under [the literal assumptions](LITERAL-PAIR-FORMULAS.md).
Write $L=\lceil\log_2(m+2)\rceil$. Remove empty children
and separately return the empty answers. Keep only the
second-side roots $Y$ used in jobs with a **longer second
side**, and their reachable nodes. The first-side words
and all other alignments have no length-ratio restriction.

For an integer $t\ge1$ call a node short if its length is
less than $2^t$. Let $\mathcal F_t$ be the set of short
children with at least one nonshort parent in the retained
second grammar. On this set use just the sets of activation
labels in the whole node, ignoring blanks. An always-active
letter may be given its own common label. Let $d_t$ be the
largest length of a sequence from $\mathcal F_t$ in which
each label set adds a label to the preceding union, starting
at the empty union. In particular $d_t\le|\mathcal F_t|$.
Any upper bound works, for instance the size of a family
of fixed nonempty sets whose unions express the label sets
of the frontier.

**Theorem.** Both outputs for all jobs, with arbitrary
activation masks and flips, cost at most
\[
         O\left(m^{9/5}L^3 + m^{3/2}\sqrt{1+d_t}+mt\right)   \tag{1}
\]
literal proof units. The same choice of $t$ is used across
the jobs in this bound. The theorem counts no absolute
origins of repeated subwords.

In particular put
\[
 H=m+\sum_{i\to j}\log_2(|Y_i|/|Y_j|),
\]
summing only over the retained second grammar, with edge
multiplicity. Then one has
\[
            O\left(m^{9/5}L^3+m^{4/3}H^{1/3}\right)           \tag{2}
\]
units. For $H=O(m^{2-\delta})$, $0<\delta\le1$, the
second term is $O(m^{2-\delta/3})$. Even $H=O(m^{7/5})$
fits the comparison charge alone. The two sides can have
unrelated grammars. No rank restriction is needed, including
when the number of occurrences of a chosen node both before
and after the start is exponential.

## 1. A single short piece followed by complete siblings

By [ordinary winner comparison](ORDINARY-WINNER-COMPARISON.md)
only the first-side parity at a second-side hit in the
retained orientation remains. Write $p=|Y|-|X|$.
On the path to $p$ take the **first short node** $v$,
which exists since leaves are short. If the root is
short take the root itself. The requested suffix is
the suffix of this occurrence of $v$ starting at $p$,
followed by the complete right siblings of left turns
strictly above $v$ in inside-to-outside order.

For all short nodes build the balanced representation
of [the end-reserve proof](END-RESERVES.md#1-a-charged-sequence-representation).
This is a downward closed set. One join per node needs
$O(1+t)$ fresh ordinary rules since the child trees
have height $O(1+t)$. Each job extracts its suffix of
$v$ by one split, with the same bound. All splits
are chosen externally. These $O(mt)$ rules also give
the lengths of their results by addition. On a hit
in this first piece, use it directly as marker on the
first-side parity table at shift zero, as in
[the shifted read](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts).
There is only **one** such read per job and all its
hits precede the remaining pieces. It is important that
the extracted piece starts at $p$, even when its node
has a large absolute origin.

Retain a remaining sibling if it contains some label
not yet seen in this suffix. Every such sibling is
either a member of $\mathcal F_t$, since its parent
is nonshort, or is the concatenation of copies from
$\mathcal F_t$ by stopping all its paths at the first
short node. For each retained sibling choose a frontier
copy containing a new label. In physical order the
chosen copies are a sequence witnessing a lower bound
on $d_t$ by their number. Indeed each new label was
absent from **every** preceding sibling and therefore
from their chosen copies. Thus there are at most
$d_t$ retained siblings per job. Counting only the
number of distinct short nodes *on the starting path*
would not justify this conclusion.

## 2. The parity and the choice of threshold

There are $Q=O(md_t)$ remaining demands. Apply the
[reversed-anchor construction](REVERSED-ANCHOR-PARITY.md#3-isolation-and-selection)
to the retained whole siblings, using the parent
as anchor and the right length as the relative shift.
The first piece already handled any first occurrence
outside this list. Thus on its miss the first hitting
retained sibling gives exactly the required parity.
All these templates and shifts have size $O(m)$
jointly. The extra price is
$O(m\sqrt{Q+1}+Q+mt)$, which gives (1) since $d_t=O(m)$.

For any integer $T\ge1$, sum the number of edges
crossing each threshold for $T\le t<2T$. An edge
crosses at most $1+\log_2(|Y_i|/|Y_j|)$ such thresholds.
Some $t$ in this range therefore has $d_t=O(H/T)$.
Take $T=\lceil(mH)^{1/3}\rceil$ in (1) to obtain (2).
The trivial doubling bound gives $H=O(m^2)$ and
does not by itself give a power saving. Condition
(1) can be more effective when many short children
have redundant label sets.

Under the [aligned PA assumptions](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope)
the written charge, including verification, from (2)
is $O(m^{79/40} L^3 + m^{4/3}H^{1/3}L)$. This is
conditional on the stated implementation and the
ordinary masters. In particular it does not prove
that the general nested prefix streams have this
cost. Run `python -B verify_frontier_parity.py`
for the finite decomposition and parity checks. The
replay tested 3,780 jobs under 60,480 masks, keeping
1,720 siblings and skipping 2,902. It tests the finite
identities on explicit words, without emitting PA files.
