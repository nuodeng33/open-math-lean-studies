# O1 — exact ordinary words for nested cuts near either end

Use a finite acyclic word grammar, charged by its rule
and reference count $m$. Each right-hand side lists
terminals and slices $X_j[a:b]$ of earlier words.
Empty pieces are allowed. Designated intervals can be
added as further rules. All rank and length data are
static. Write $\ell_j=|X_j|$ and
\[
       \kappa_j(a,b)=\min\{b,\ \ell_j-a,\ \max(a,\ell_j-b)\}.
\]
Thus each slice with $\kappa\le R$ lies within $R$
letters of one end or deletes at most $R$ letters at
**each** end. No condition concerns the length of the
word between these ends. In particular a prefix cut
at $L$ costs $\min(L,\ell_j-L)$ in this parameter.

**Theorem.** If all pieces have $\kappa\le R$ for
$R\ge1$ (round $R$ down to an integer), there is a joint ordinary binary concatenation
grammar spelling every output with
\[
                       O(m\log(mR+2))                         \tag{1}
\]
rules. The estimate does not multiply by the original
height, the depth of the clips or the number of uses
of any one word. All choices of strings and splits
are external. The only numerical constants in the
resulting ordinary grammar are rule references.

An alternative expression of each right-hand side
as earlier pieces works too, at the price of its total
reference count. For example a deep numerical cut that
agrees with the concatenation of three whole earlier
rules and a short suffix has the cost of those four
references. The equality must hold as words.

## 1. A charged sequence representation

We give the persistent binary tree argument because
rebalancing an entire long word would need a separate
cost. Use empty trees and nonempty trees with unit
leaves and child heights differing by at most one.
Nonempty internal nodes denote ordinary concatenation
of two nonempty children. Count every new node as a
new rule, reusing any old subtrees. Heights with $n$
leaves are $O(1+\log n)$ since two levels increase
the minimum leaf count by a factor of at least two.

Two such trees of heights $a,b$ can be joined using
$O(1+|a-b|)$ new nodes, with height between $\max(a,b)$
and $\max(a,b)+1$. Empty arguments are bypassed.
For nonempty arguments with heights differing by at
most one create a parent. Otherwise on the taller
left tree recursively join its right child to the
second argument, then restore balance. The descent
length is $O(1+a-b)$ since the taller height falls by
one or two each time. By induction the changed child
gains at most one level. In the imbalance case write
the old left child as $A$ of height $k$ and new
right child as $(B,C)$ of height $k+2$. If $C$ is at
least as tall as $B$, form $((A,B),C)$, where $C$ has
height $k+1$ and $B$ has height $k$ or $k+1$. Otherwise
$B$ has height $k+1$ and $C$ has height $k$. Write
$B=(D,E)$ and form $((A,D),(E,C))$. Both child
heights are $k+1$ since $D,E$ have heights between
$k-1$ and $k$. The total height in both cases lies
between the original height $k+2$ and $k+3$. The
taller-right case is symmetric. Only new nodes and
references to unchanged subtrees are needed.

Splitting at any position of a tree of height $h$ uses
$O(1+h)$ new nodes. Follow the position down, joining
each skipped sibling on the appropriate side on the
way up. Each returned height is at most the height
of its source subtree, by induction using the join
height bound. Thus a joining sibling has height
at least the current piece's height minus one. The
join cost is at most a constant times one plus the
increase in that piece's height. Heights never decrease
on reassembly, so summation over both pieces gives
$O(1+h)$. A slice uses at most two splits. This
argument prices the output grammar, without a machine
time assumption on arithmetic with long positions.

## 2. Keeping the ends and the middle separate

Number the $n\le m$ rules in construction order and put
\[
                       D_i=(n+1-i)R.
\]
In particular $D_j\ge D_i+R$ for any child $j<i$.
If $\ell_i\le2D_i$, store the whole word as a balanced
tree. Otherwise store its first and last $D_i$ letters
as two balanced trees, and the intervening word as
an arbitrary ordinary grammar root, called its middle.
A reference to the whole word is then available by at
most two further concatenations. Never request a split
of a previously stored middle.

To construct a rule, a reference to a short child can
be sliced as a balanced tree. For a long child, a
piece within the first or last $R$ letters likewise
uses a single stored tree. All other pieces of that
child leave out at most $R$ letters on each end.
Such a piece has length strictly greater than $2D_i$
and includes the entire old middle.

It follows that short parents can be built by the
balanced joins and splits of §1. For a long parent,
divide the right-hand side at the two boundaries of
its new middle. Both new end parts use only balanced
trees. Indeed if one of them intersects a long-child
piece of the last kind, it uses at most $D_i$ letters
from the corresponding end of that piece. These are
within the stored $D_j$ letters because at most $R$
were already omitted. Any such long-child piece contributes
to the new middle in a specific way. It loses at
most $D_i$ more letters at either end. Hence its
remaining part is the last portion of the old left
tree, the **entire** old middle, and the first portion
of the old right tree, allowing either portion to be
empty. Use ordinary joins for this assembly and for
the concatenation of the middle pieces.

Each original reference needs a bounded number of
operations on balanced trees of length $O(mR)$ and a
bounded number of ordinary joins. Each tree operation
adds $O(\log(mR+2))$ nodes. Earlier references retain
their original expansions because all new nodes can
be made using fresh names. This proves (1). The
allowance $D_j-D_i$ is needed even when a reference
is repeated inside a rule. A single fixed-size end
reserve would not justify cutting through successive
trimmed versions.

## 3. A parameter for arbitrary cuts

One can use different budgets at different nodes.
View output intervals as rules too. Start at terminal
consumers with reserve one and in descending order impose
\[
          D_j\ \ge\ D_i+\kappa_j(a,b)
                          \quad\text{for every reference in }i.
\]
Use the smallest such integers, all at least one.
Set $H_i=1+\log_2(1+D_i)$ and let $d_i$ count uses
of rule $i$, including multiplicities. The bound is
\[
                   O\left(m+\sum_i(1+d_i)H_i\right).         \tag{2}
\]
Use the proof of containment with $R$ replaced
by the individual $\kappa$ on each reference. A long
piece still has length greater than $2D_i$. Slices
from balanced parts charge $O(H_j)$ on a use of $j$,
and joins of new balanced parts charge $O(H_i)$ per
reference in the current rule. Since $D_i\le D_j$
the latter charges fit (2). For direct terminals
one can first introduce a leaf rule per letter reference,
so the count includes all uses. For many uses of the
same large-reserve child, (2) can be loose. The uniform
formula (1) follows also from $D_i\le1+mR$.

In particular one can use deep cuts in some parts of
the graph and pay only for affected predecessors and
references. There is no general power saving from (2)
when a large reserve propagates through a long shared
ancestry. The [joint cut lower example](TIGHT-JOINT-CUT-OBSTRUCTION.md)
for literal spellings is consistent with this limitation.

## 4. Applications to the paired jobs

For [independent suffix pairs](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem)
count each aligned suffix as a final slice. If the two
lengths are $r,\ell$ with minimum $j$, then the larger
root's final cut has parameter $\min(j,|r-\ell|)$.
All internal prefix cuts use their shorter distance
to an end. If these parameters are bounded by $R$,
apply (1) and [the literal two-sided formula](LITERAL-PAIR-FORMULAS.md#3-paired-decision-formulas)
to compute all outputs on arbitrary masks. No condition
is needed on first occurrences, flips, orientation,
relative child sizes or the number of proper clips.
Under the [aligned PA assumptions](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope)
this gives the written estimate, with $L=\log_2(m+2)$,
\[
          O\left(m^{79/40}L^3+m\log(mR+2)L\right).            \tag{3}
\]
Use this on the required batches and the original
one-row verification. Formula (2) can replace the
second term's rule count as well. Even
$\log_2 R=O(m^{39/40})$ fits the first term. The
individual aligned strings may still have exponential
length in $m$. The original doubling bound allows
all relevant $R$ to have $O(m)$ bits, so all rule IDs
here have $O(L)$ characters.

Alternatively compile only the **internal** clips.
With ordinary grammar size $g$ from (1) or (2), apply
[the ordinary comparison theorem](ORDINARY-WINNER-COMPARISON.md)
with parameter $O(m+g)$ for unrestricted right alignments.
The post-compilation lengths have a joint addition
graph by construction. This prices all orders and
ties and all no-flip answers regardless of orientation.
For polynomial $R$ the cost is
$O(m^{9/5}\operatorname{polylog}(m+2))$ literal units.

For arbitrary flips in these same jobs, the only
remaining orientation is a longer **second** side.
We can use the first alternative just for those jobs.
Thus it suffices that the internal parameters be
polynomial and the final parameter in the longer-second
case have logarithm $O(m^{39/40})$. To avoid paying
the latter reserve on unrelated jobs one may simply
build the two constructions separately, sharing each
grammar across its full batch. This does not prove
the required bound for unrestricted internal cuts
or unrestricted cross-stream parity.

## 5. Verification

Independent AI review checked the joins, reserve containment,
variable charges and application to paired jobs.
The [finite replay](verify_end_reserves.py) implements
the split, persistent joins, both rebalancing rotations,
the variable reserves of (2) and the middle reuse rule.
Run `python -B verify_end_reserves.py`. It compared
41,078 positions with direct descent in the slice grammar,
including 102-bit word lengths, and checked 3,253 uses
of prior middle roots without any split of those roots.
These finite tests do not prove a size estimate by timing
or construct PA files.
