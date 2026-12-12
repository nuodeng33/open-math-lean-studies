# O1 — cheaper dispatch tables by charging only boundary leaves

Keep the exact sampled read
\[
                W[A_v+Jp+z]=U[z+d_v(p)]
\]
and all the conventions of [signed strided lookup](SIGNED-STRIDED-LOOKUP.md).
One may use
\[
                     O(m^{5/3}L^3)                             \tag{1}
\]
additional ordinary grammar and nonnegative addition nodes,
where $L=\lceil\log_2(m+2)\rceil$. The stride is positive,
and equal-length dictionaries can use common strides and
bases across changes to their contents and weights. The
argument permits arbitrary signed descriptions of the
true cuts. The bound on this static construction is
independent of PA proof templates.

## 1. Local arithmetic

In the [coarse dispatch](SIGNED-STRIDED-LOOKUP.md#3-grammar-of-dispatch-runs)
take $B=\lceil m^{1/3}\rceil$,
$a=\lceil\log_2(8B+8)\rceil$, $h=B+a$. Keep the original
group and scale definitions, stopping rule and interpretation
at these new parameters. The previous cost estimate allowed
a fresh spelling of an $O(h+a)$-bit multiple on every node
of the restricted dispatch grammars, and a fresh sum down
a length-$B$ search path at every output. We can share both.

**Slices.** At one active pair of group and scale, there are
$O(B)$ primary rows, each with a bounded number of restrictions
of earlier words. A contiguous restriction in a binary tree
reaches at most two partially retained leaf occurrences.
Each must contain a boundary in its strict interior, and
disjoint leaf occurrences have disjoint interiors. This
remains true when the two boundaries fall in different
copies of the same shared leaf. Only these boundary leaves
require fresh arithmetic for the retained physical length and
the offset removed from the left of that leaf. All these lengths
are multiples of the common cell size $q$. Each coefficient
costs $O(h+a)$ operations by binary spelling, using the powers
shared in the stage. The same allowance per original join
handles its own coarse cut, the ambiguity interval and the
translation on its right edge.

A partially retained **internal** node only needs a fresh sum
of its remaining child lengths and references to the surviving
edge translations. Keep unary nodes. Its local origins are
recomputed by concatenation, so trimming the left of its
subtree does not require a new scalar spelling at this node.
For example, if an entire left child disappears and only a
suffix of the right child is retained, the unary edge keeps
the old right translation. The old right origin has already
been passed before reaching any surviving position. The
shift within the first retained leaf, if any, is handled
at that leaf alone. This is the local-coordinate convention
of the cited proof. New translations at partial leaves add
their trimmed amounts to the old translation by one further
operation apiece.

Thus each restriction keeps the previous $O(B)$ node and
addition charge for the two boundary paths, but only
$O(h+a)$ extra units for all the multiple spellings. The
total numerical and grammar size here is
$O(B^2+B(h+a))$ per active pair. The bounds on the magnitudes
of both parts of every translation are unchanged. In
particular the total left trimming inherited at a leaf does
not exceed the length of its original run.

**Narrow searches.** At each stopped join use
[the single continuation](SIGNED-STRIDED-LOOKUP.md#2-a-narrow-interval-needs-only-a-linear-list).
Maintain running sums of the true right cuts and weights.
At a nontrivial split the departing right part uses these
two sums plus the current two labels. The continuing left
part keeps the old sums. A deterministic step either keeps
the sums or extends them by one edge. Each threshold and
output record therefore takes a bounded number of new graph
nodes in addition to the old sums. Nothing requires spelling
the differences between neighboring thresholds. Rearranging
the list into a balanced tree keeps those same graph pointers.

For one stopped join there are $O(B)$ operations. Use at
most $B$ stops per active pair. A different stage may require
a fresh copy of this whole numerical graph in its own units.
All the searches of one pair together use $O(B^2 L)$ operations
even with a separate copy at every depth. One balanced search
never needs $B$ different depths.

## 2. Total price

The [nonnegative compilation](SIGNED-STRIDED-LOOKUP.md#5-the-nonnegative-addition-accounts)
requires $O((m+s)L)$ nodes at a stage of local size $s$,
including the scaled copies, predecessors, thresholds,
and the offsets of previously produced rows. Earlier
dictionaries are referenced. In particular internal-node
lengths above can be scaled by the same addition recurrences.
No new restriction is performed after lengths are replaced
by large powers of a dictionary.

There are $O((1+m/h+m/B)L)$ stages and $O(m)$ active
pairs. Inactive pairs cost $O(m(1+m/h))$ before the
compilation factor using their linear fixed-route sums.
Consequently a bound including compilation is
\[
 O\!\left(
   \big[m(1+m/h+m/B)L + m(B^2L+B(h+a))\big] L
    \right) .
\]
Here $m^2/B=O(m^{5/3})$, $B=O(m^{1/3})$ and $a=O(L)$.
This proves (1) with room for the shared offset bookkeeping.
The previous backwards verification of the actual addresses
is unchanged. In particular the sharing does not depend on
a favorable distribution of cut sizes or queries.

Run `python -B verify_dispatch_slices.py` to check the
leaf count and address translation through nested restrictions,
and `python -B verify_signed_strided_lookup.py` to test the
full staged compilation. Neither replay measures the cost of
an expanded PA file.
