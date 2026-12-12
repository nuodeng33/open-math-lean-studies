# O1 — a whole conversion estimate with few queried variable names

This combines [interval rank routing](INTERVAL-RANK-ROUTING.md)
with a blocked arithmetic test for scope and substitution.
Use precisely the [charged implementation assumptions](NEAR-QUADRATIC-CONVERSION.md#1-statement-and-implementation)
of the earlier conversion, including the PA proof templates,
Euler spelling and provable equivalence of ordinary unbounded
derivability with the implementation's proof predicate. The
bound below for the **whole conversion** uses the aligned
fixed-width bit coding for formula characters. It is a conditional
proof-length argument. It does not assert the existence of a
verified generator for a particular version of the Enderton checker.

Put $K=k+2$, $\lambda=\log_2(K+2)$ and use a padded grammar size
$m=\Theta(K/\lambda)$ as in that note. Let a reflection proof
of length at most $k$ be given for the sentence $P$. Retain the
ordinary proof records and fix correct instances and annotations.
Take a set $D$ of variable-name classes including

* every name used as the **variable being replaced** in a
  substitution test, including the induction tests,
* every name in the ordinary side tests for absence of a free
  occurrence, and
* every variable leaf name in $P$ for the sentencehood test.

One may always take all variable names. Other names may be
arbitrary, in particular the possible capturing names in the
substituted terms need not be added solely for the capture test.
All names are counted by literal equality of their digit strings,
not by the number of occurrences. Write $d=|D|$.

**Conditional estimate.** Under these hypotheses
\[
 \ell(P)=O\left((d+1)m^2\sqrt{\log(m+2)}\right)
        =O\left(\frac{(d+1)K^2}{\lambda^{3/2}}\right).         \tag{1}
\]
In particular on the restricted spectrum admitting witnesses
with bounded $d$, this improves the earlier aligned
$O(K^2/\lambda)$ estimate by a factor of order $\sqrt\lambda$.
The improvement persists when $d=o(\sqrt\lambda)$.
For large $d$ one can still use the
[previous bound](SUBQUADRATIC-SELECTOR-CERTIFICATES.md).
There is no restriction on the number of substitution instances,
the lengths of individual names or the expanded formula lengths.

## 1. The finite summaries

Count units before the $O(\log(m+2))$ price of each bounded
number of references in a common polynomial namespace. All
proof-template specializations here are of fixed size. A fixed
number of applications of the
[weighted sum construction](RANK-MAP-DECISIONS.md#4-charging-many-selected-fixed-lengths)
costs $O(m^2/b)$ units with $b=\Theta(\sqrt{\log(m+2)})$ as in
that construction. We use signed linear forms in nonnegative
columns by splitting positive and negative sums. A fixed bounded
integer coefficient needs only a bounded number of selection
bits. Provide extra carry and sign width, still $O(m)$ bits.

For an Euler word $X$ let $\ell_X,r_X$ be the numbers of
unmatched closes and opens. Its balance is $r_X-\ell_X$.
For a fixed name $x$ let $d_X$ be the one-based rank of the
first $x$-binder among the unmatched opens in outer-to-inner
order, with a separate absence flag. Here the subscripted $d_X$
is a position, not the number of names. At $X=YZ$ put
$j=\min(r_Y,\ell_Z)$. The ordinary stack law gives
\[
 \ell_X=\ell_Y+\ell_Z-j,\qquad r_X=r_Y+r_Z-j,\qquad
 d_X=
 \begin{cases}
 d_Y & d_Y\text{ present and }d_Y\le r_Y-j,\\
 r_Y-j+d_Z & \text{otherwise if }d_Z\text{ present},\\
 \text{absent}&\text{otherwise}.
 \end{cases}                                                 \tag{2}
\]
Keep also additive counts for lengths, formula nodes, relation
nodes, term nodes and leaves equal to $x$. Other fixed terminal
predicates can have counts as well.

For each whole grammar rule these scalars are static. Form
them in a digit table as in
[the length calculation](RANK-MAP-DECISIONS.md#41-static-data-and-projections).
Each has $O(m)$ bits, and every chosen branch in (2) can be
verified by a bounded number of positive sums, order checks
and flag tests. For example a true order comparison uses the
digits of the difference, and a true strict one uses a further
unit. Store and check each addition by carries on the small
digits. An induction on grammar rules certifies the whole tables
at $O(m^2/b)$ units per name and for the common fields. Fixed
columns may occur in a second array with known static references
to the children or siblings, at the same price.

## 2. Querying an arbitrary subword

We need a constant number of simultaneous boundary paths, without
a separate wide update for each turn. Input an actual structural
path to an occurrence by two bits per rule as in
[the path certificate](RANK-MAP-DECISIONS.md#3-path-coordinates-and-the-need-for-all-cuts).
In the original concatenation grammar, after removing empty
components, no cuts need checking. Raw coordinates are sums
of selected left lengths. Paths to a given valid position exist
in PA by the ordinary descent induction. Universal coordinate
queries may therefore include paths as extra universal inputs
guarded by the position equations.

Every nonempty interval of an ordinary grammar word is a
concatenation in order of a subsequence of $O(m)$ fixed chunks.
Here the **array of candidate chunks** is fixed for the whole
test, and only the selection bits vary. For a single position
use its terminal. Otherwise take paths to the first and last
positions. At their first divergence the former goes left and
the latter right. Take the first terminal, the right siblings
on the first path below divergence at left turns in increasing
rule order, the left siblings on the other below divergence
at right turns in decreasing rule order, and the last terminal.
Allocate terminal slots by static index and select the one
on the path. Empty intervals select no chunks. The first
divergence is the highest rule at which the two paths make
different turns with both present. Identical children at a
join still have distinct turn bits. After divergence the paths
may share rule numbers again, which causes no problem since
the two arrays are separate. Structural tests and selection use
$O(m\operatorname{polylog}m)$ units. These descriptions and the
equality with the queried interval follow by fixed PA induction
on descent. Additive counts are already handled by the tile sums.

### 2.1. Short descriptions of the summary of a block

Divide the candidate array into consecutive groups of $b$,
padding with empty chunks. For one group let $I$ be the ordered
set of selected slots in a local prefix of the group. Write
$B_i$ for the sum of $r_j-\ell_j$ at earlier selected slots.
The summary of the selected concatenation satisfies
\[
  \ell=\max\big(\{0\}\cup\{\ell_i-B_i:i\in I\}\big),\qquad
  r=\ell+\sum_{i\in I}(r_i-\ell_i).                          \tag{3}
\]
The greatest deficit is attained either at the start or inside
one piece at its own greatest deficit. If the first surviving
$x$-binder comes from piece $i$, it must be the first unmatched
one there. Cancellations by later pieces delete suffixes of the
remaining stack and cannot delete an earlier binder in that
piece while keeping a later one. Its position is
\[
                       d_{\rm block}=\ell+B_i-\ell_i+d_i .   \tag{4}
\]
Indeed the opens of piece $i$ still unmatched at its end start
at level $B_i-\ell_i$ relative to the block start. Any that
survive keep their level. The final base level is $-\ell$.
This proves (4) including a negative starting balance.

For every local mask and prefix choose externally the maximizing
index in (3), possibly the zero option, and the source index
in (4), or absence. Thus each resulting scalar is a bounded
signed linear combination of the **fixed columns** at slots
of this group. The coefficient masks are Boolean functions of
just the $b$ selection bits and the local prefix number. Supply
these functions by small truth tables, including the absence
bit and a zero value on absence. Across all groups, even
supplying outputs for each local prefix, the gate count is
\[
          O((m/b+1)2^b\operatorname{poly}(b))=o(m^2/b).
\]
The tables output small coefficients, not a separate $O(m)$-bit
integer per mask. One application of the weighted sum method
per signed column family gives every group's full summary at
$O(m^2/b)$ units. Fold the $O(m/b+1)$ group summaries by (2)
on wide words at the same cost.

### 2.2. Checking the small descriptions inside PA

The truth tables are allowed to encode choices PA has not
verified. To certify them, expose the coefficient fields of
the full prefix of each block and define the analogous fields
for a variable local prefix by the same tables. Give their
arithmetic meanings by the signed sums in the fixed slots.
One can use a gate-run graph on the fixed masks and all local
prefix outputs. Use a universal query of **one block and one
local prefix**. Require zero state and absence at prefix zero.
At any other prefix require the candidate state to be obtained
by (2) from the preceding candidate and the next selected chunk,
or by identity when that chunk is absent. Check nonnegativity,
range and the absence convention too. The variables here are
the entire selection mask, block and local prefix. One can
test arbitrary masks, independently of any path.

The universal query selects the coefficient bits for the two
prefixes by ordinary small selectors within each group, masking
all other groups to zero. Recover both candidate states by a
constant number of weighted sums, also using a one-hot sum for
the queried chunk. The recurrence on this single pair of
states costs $O(m)$ more units. The implications from the actual
bit laws are tautologies by (2)–(4). Specialize the slot and
sum laws under the PA run hypothesis, then apply the tautologies
and generalize the queried indices. The gate outputs for a given
mask are fixed before the query, so the generalized assertion
refers to the same sequence of prefix candidates. PA induction
on the prefix now proves every group's actual summary, including
the full one used above. Identifying the queried full-prefix sum
with its corresponding group total uses the fixed masked-sum
identity, or a separate universal equality test on the group
index. No proof of a maximizing choice, or copy of a wide
verification for every local prefix, is required.

All the group totals used in the outer fold are the bit outputs
of the tile construction and have its arithmetic proofs.
One may collect the successive outer updates in a coded sequence
and apply the fixed concatenation lemma. Thus the circuit and
the PA derivation both evaluate the interval summary in
$O(m^2/b)$ units. If applied at $d$ names the cost is additive.
The coefficient table and the tile gates may be built anew
for each name in that count.

## 3. Parsing and syntax witnesses

Here is the inventory for applying §2 instead of the wide
descending passes of
[the earlier syntax proof](NEAR-QUADRATIC-CONVERSION.md#3-preparing-and-checking-the-syntax).
Use the same finite-state lexer, name-piece concatenation,
Euler tokens and proof-record packing.

1. **Names and equality.** Store the representatives, first
   differing positions and all fixed interval endpoints using
   the digit method of §1. Select an endpoint for an arbitrary
   queried row by a one-hot weighted sum. Check equal lengths
   and arbitrary corresponding letters by guarded paths. For
   neighboring ordered names test all earlier positions for
   equality, then the one strict difference or the proper
   prefix. The tested digit exists by the range checks. This
   suffices to justify the class labels on all tokens.
2. **Matching and arity.** Require whole Euler fields to be
   balanced with nonnegative prefix balances and to have
   one outer pair. Nonnegativity and final balance use (3).
   A specified opening and close match precisely if the
   intervening word has $\ell=r=0$ and their delimiter types
   are correct. Check the first opening and final close this
   way too. For all openings, matching closes exist in a
   balanced field by the first-return argument in PA. Hence
   a universal pair test guarded by matching can check each
   node. For arity zero require an empty interior. For
   positive arity require a first child opening, and on its
   matched close require either the parent's close immediately
   next or a second child opening as appropriate. After the
   matching second close require the parent close. Include
   the specified child sorts, root sorts and punctuation.
   Use the successive implications separately, so missing
   a required child cannot make its own opening check vacuous.
   The maximum number of simultaneous boundary paths is fixed.
3. **Templates.** The record annotations choose the required
   fixed-size list of fields, occurrences and template pieces.
   Use the same matching and literal equality tests. An initial
   universal chain ending at an annotated body is verified
   by requiring all strict ancestors in the field to be
   universal nodes. An ancestor is tested by interval containment
   of matched pairs. Literal equality replacement restricted
   to variable leaves uses the same-rank comparison of tokens.
   Earlier premise tags and inference rows are small-index
   checks. Verify membership of any names required by the
   definition of $D$ using their class identifiers, including
   a universal test on variable leaves in $P$.
4. **Projections.** Formula and atomic-relation ranks are
   additive counts. Equal total projected counts and a
   universal comparison at equal prefix ranks prove equality
   of the corresponding preorder projections. Existence of
   each requested rank follows from the unit increments at
   selected tokens. Thus relation occurrences correspond,
   and their term arguments are indexed by a bounded slot.
   A term interval and any specified occurrence in it are
   checked with the same matched-pair and path tests.

These checks involve a fixed number of universal query templates.
A fixed number of events or boundaries in any one test permits
a fixed number of independent path inputs. The query witnesses
which must be supplied, such as actual template cuts, are still
in the static data. An implication about all paths to an index
is only used after ensuring the existence of those paths in PA.

## 4. Binding and term substitution

For an occurrence of an atomic relation inside the tested
formula $\alpha$, query the prefix **of that formula** strictly
before the relation opening. Its first unmatched $x$-binder
flag from §2 is precisely protection inside $\alpha$. This
handles ordinary absence of free occurrences, the sentencehood
test on $P$, and the distinction between changed and unchanged
terms. Select the summary by the tested name in $D$. The named
calculations may all be made in parallel on the same path
queries. Projecting their flags and counts costs $O((d+1)m)$
additional units. This imposes no restriction on the length of
the prefix skipped to enter $\alpha$.

Use the substitution reduction of
[the earlier §4](NEAR-QUADRATIC-CONVERSION.md#4-substitution-with-the-variable-as-a-query-input).
For an unprotected term argument $u$ and replacement term $t$,
the weight of any prefix of $u$ has the form
\[
       N-X+X T,
\]
where $N$ counts term openings, $X$ counts leaves equal to $x$
and $T$ is the number of term nodes in $t$. Thus only a constant
number of products is needed per universal test, **after** the
name and interval queries. Their widths are $O(m)$ and the
products have $O(m)$ bits. For example use the
[recursive product verification](NEAR-QUADRATIC-CONVERSION.md#72-a-product-verifier-for-the-modular-bridge)
with two blocks, evaluations at $0,1,2$ and fixed base cases.
The recurrence costs $3C(\lceil w/2\rceil+O(1))+O(w)$
units for width $w$, hence $O(m^{\log_2 3})=o(m^2/b)$
by subtracting a sufficiently large constant from recursive
widths before bounding the depth. Here $C$ denotes a cost,
not circuit correctness assumed in PA. The true products have
traces by the fixed identity and every passing Boolean trace
gives the exact product.

Compare total weights, then for every source term opening
and every offset below its weight, compare the corresponding
target preorder node with the source or the indicated node of
$t$. These target ranges exist by the total weight check and
partition the target since every source opening has positive
weight. Protected arguments are compared literally. As in the
original reduction, if not a separate field the witness for
$t$ is an annotated term interval of the target or a fixed
term in the vacuous case.

For capture, quantify over an unprotected $x$ occurrence,
a term-variable occurrence $y$ in $t$ and **any** binder
inside $\alpha$ having name $y$. Forbid its matched subtree
from containing the source atom. A failure of freeness for
substitution has exactly such a witness, since terms have
no internal binding. This test uses protectedness for $x$,
comparison of the $y$ labels and matched boundaries. It does
not compute a second table of unmatched binders for arbitrary
$y$. In particular it does not multiply the cost by another
factor $d$.

## 5. Boolean stream generation and stopping

Use the unmatched opening and reverse-closing streams and
their bounded forests in
[the Euler join table](NEAR-QUADRATIC-CONVERSION.md#51-fragment-invariant-and-both-boundary-updates).
The values $\ell,r,j,u,v$, cut and stream lengths, and the
coordinates of the stopped subtrees are static scalar tables.
All their sums, positive differences and comparisons can be
charged by the digit method. Each row has a fixed number of
small labels and pointers. The following details replace the
remaining long searches.

* For each universally queried join, check the specified
  child origins and cut lengths, the boundary entries used
  in the forest update and the residual forest, by guarded
  paths in the prefix-truncated streams. Use the clipped
  path construction of
  [the rank-map certificate](RANK-MAP-DECISIONS.md#5-a-short-guard-for-all-clipping-conditions).
  Valid indices have genuine paths by verified lengths. To
  test a matched child count or sort, use an arbitrary path
  position and the two suffix offsets. The induction on
  grammar rules is the one of the Euler join table.
* Supply skipping and stopping indices as static data.
  Check the entire skipped interval by one universally
  selected position for the universal-binder predicate.
  When something remains, require its first token not to be
  a universal binder in stripping mode. Require all processed
  positions to be Boolean operations. At the stopping position
  require a non-Boolean formula node, or a Boolean node at
  the deepest position with its prescribed bottom children.
  The all-skipped and empty-match cases have separate guards.
  These checks imply the required first positions without
  computing a first-match index at every grammar rule.
* Test the annotated opening of a stopped atom in the original
  Euler word of the left child by no unmatched close after
  it and the required number of unmatched opens before it.
  For its close in the right child test no unmatched open
  before it and the required number of unmatched closes
  after it, as in
  [the atom-coordinate proof](NEAR-QUADRATIC-CONVERSION.md#53-identifying-the-opaque-atoms).
  All four interval summaries are covered by §2. Compare
  equal atom classes by token equality with their representative.

With these interfaces established, apply the
[arbitrary-interval decision certificate](INTERVAL-RANK-ROUTING.md)
to the two processed intervals of each job. Its assumptions
on event, flip and bottom maps follow from the arities and
the unary Boolean cases in the join argument. In particular
the new certificate does not require a separate stream grammar
for each interval. Its simultaneous cost is $O(m^2/b)$ units
under the same template assumptions.

## 6. Total cost and remaining scope

There are $O(m)$ ordinary retained roots, records and fixed
rows and $O((d+1)m)$ scalar fields of $O(m)$ bits. Digit
projection, static verification, the block certificates
and the fixed number of path, product and decision tests cost
$O((d+1)m^2/b)$ units in total. Apply the fixed finite-sequence
argument of the [derivability assembly](NEAR-QUADRATIC-CONVERSION.md#6-assembling-unbounded-derivability)
to obtain ordinary derivability of the reflection formula.

For the aligned quotation step compare the homomorphic fixed
bit-block expansion, including its marker, to the lexed bit
word of the actual numeral by the equal-length guarded path
test of §3. The numeral reconstruction uses the same test.
The affine one-hole evaluation laws and closed string terms of
[the numeral bridge](NEAR-QUADRATIC-CONVERSION.md#71-obtaining-the-two-expressions)
then cost $O(m)$ further units. The fixed Löb implication for
sentence codes gives provability of the consequent, and the
given reflection proof itself yields $P$. Include the original
$k$ symbols and the $O(\log(m+2))$ cost per reference to obtain
(1). The shared namespace is polynomial since $d=O(m)$.

For nonaligned codes only the syntax-side saving follows here.
The count of distinct tested variable names can be large even
for compressed files. We have no reduction of arbitrary files
to bounded $d$ at controlled cost. No asymptotic lower bound
matching (1) or unrestricted solution of O1 follows.

## 7. Finite checks

Run `python -B verify_blocked_binders.py` with assertions enabled.
The replay checks 58,848 local prefix summaries, 41,970 arbitrary
intervals of ordinary grammars and 1,766 weighted opening
positions in typed examples. It also checks symbolic sizes
$2^{180}$ without expansion. The selected source in (4) depends
on the queried name even for the same mask. Two successive
unmatched binders for different names already demonstrate why
the count in (1) includes $d$. Independent AI review checked
the prefix witnesses, cost inventory and capture reduction, and
reported a separate comparison with recursive free-occurrence
and capture tests on 16,362 cases. Only the tests in the named
script are part of this replay. There is no generated PA proof
file or experimental verification of an asymptotic cost.
