# O1 — polynomial group size for path guards and bracket summaries

Use the [finite slot assumptions](NEAR-QUADRATIC-CONVERSION.md#2-charging-finite-slots-and-universally-indexed-tests)
and the [path-count verifier](SUBQUADRATIC-PATH-COUNTS.md).
Write $m$ for a padded bound on the grammar, records and static
signed addition graphs used below. We replace the logarithmic
groups of [the previous syntax argument](UNIFORM-COMPRESSED-SYNTAX.md#3-audit-of-all-uses-of-the-group-size)
by groups of size
\[
                 h=\Theta(m^{39/40})
\]
rounded to a power of two. For a bounded number of uses, the
following numerical operations have a joint cost of
\[
                       O(m^{79/40}\log(m+2))                  \tag{1}
\]
bounded-fan-in gates and PA units, before charging references.

* Sum selected static fields in each group and form their
  prefixes across groups. Test a specified path through all
  prefix clips, with arbitrary overlapping paths allowed in
  a bounded number of copies.
* Compute the name-independent unmatched counts of an arbitrary
  interval of the original Euler grammar.
* Guard the contributing-turn marks for a dynamically selected
  interval in a prefix-truncated stream.
* Inspect any one row of static signed fields and take a fixed
  number of selected affine sums on their values.

The fields have a joint $O(m)$-node graph of signed additions,
subtractions and true static branches. A set of $m$ unrelated
arbitrary $m$-bit integers is outside this assumption.
Sections 5–6 distinguish the fields and query indices covered.
The guards below do not by themselves compute the simultaneous
first-event choices in all jobs.

## 1. Exact quantities and local choices

Split signed addition outputs into differences of two nonnegative
outputs. Select a true branch of a minimum or maximum externally.
A constant number of additions and a signed comparison certify
it by the [implicit comparison construction](IMPLICIT-INSTANTIATION-WITNESSES.md#3-nonnegative-and-signed-counts)
for each static node. Thus there is a linear-size nonnegative
addition graph with static references to the two parts.
All parts have $O(m)$ bits. For a field used multiple times
give each slot a separate unary copy on that graph. Input
masks on these slots give the exact selected sums by the
path-count verifier with one at each unit terminal. Bounded
integer coefficients use a bounded number of masks. Add
sufficient headroom for signed operations and comparisons.
A one-hot mask gives a dynamic lookup of one wide field.

For each group take a separate copy of the verifier with
all slots outside it zeroed. With $G=O(1+m/h)$ groups,
the cost is
\[
               O(G m^{39/20}+Gm)=O(m^{79/40})
\]
units, including successive wide additions for whole-group
prefixes. The copies are independent and the number of signed
channels is bounded. The auxiliary witnesses for all the calls
exist in PA. This follows by specializing the universal totality
and identification statements at each group and using a coded
sequence for the witnesses. One can extend a bounded universal
one index at a time and apply finite choice by sequence
induction. The gate implications use each verifier's actual
laws and its acceptance guard. For every Boolean assignment
satisfying these premises the outputs are the same exact
sums. No arithmetic truth of an unverified wide digit table
is a Boolean premise.

### Local order preservation

Inside a single group suppose there are $d=O(h)$ static
integer fields $a_1,\ldots,a_d$. Fix a constant $K\ge1$.
There are signed integers $\widehat a_i$, each of
$O_K(h\log(h+2))$ bits, satisfying
\[
     \operatorname{sgn}\sum_i z_i\widehat a_i
                =\operatorname{sgn}\sum_i z_i a_i
        \qquad(z_i\in\{-K,\ldots,K\}).                       \tag{2}
\]
For each strictly positive form on the original vector require
its value to be at least one. Include the negations of the
strictly negative forms and equality to zero for the ties.
Also keep the coordinate signs, which are among these tests.
This finite system is feasible over the reals. It has a
vertex. Indeed after orienting coordinates in their prescribed
orthants, minimize their sum on the feasible set. A finite
sublevel set is compact, and the nonempty minimizing face
has an extreme point, also extreme in the whole set.
At such a point the tight rows span all $d$ coordinates,
since otherwise a small perturbation of either sign along
a common null vector preserves every constraint. Apply
Cramer's rule to $d$ independent tight rows and multiply by
the absolute determinant. Numerators have absolute value
at most $d! K^d$ by expansion. The resulting integer vector
has (2), including equality. The empty-dimensional case
needs no fields.

This is an external circuit construction. We never print
the system of inequalities. All the local applications need
only $O(h)$ comparisons, additions or selections of the
shortened numbers, each on $O(h\log(h+2))$ bits including
the extra bits for prefix sums. The data bits and these
operations cost
\[
                     O(G h^2\log(h+2))
                        =O(m^{79/40}\log(m+2)).
\]
Use (2) only for order **within** a group, on the stated
forms. No comparison of shortened numbers from different
groups is valid on this basis. Every resulting index used
for a numerical answer is evaluated on the actual fields
by exact masked sums. PA certification uses a one-way
guard or a local recurrence as specified below.

## 2. Paths through prefix clips

Use the stream rules $X_i=X_{a_i}[:L_i]X_{b_i}$, with
$L_i=0$ at terminals. Structural paths are as in
[the rank-map certificate](RANK-MAP-DECISIONS.md#3-path-coordinates-and-the-need-for-all-cuts).
Let $l_i,r_i$ be the left- and right-turn indicators,
zero off the path. Its raw position is $\sum_i r_iL_i$.
It is a genuine path exactly when, at each left turn,
\[
                          \sum_{k<i}r_k L_k<L_i .
\]
Take groups in increasing order. With $P_G$ the sum on
earlier groups and $z_i=L_i-\sum_{k\in G,k<i} r_k L_k$,
all left-turn tests in $G$ require $P_G<z_i$. Select the
smallest $z_i$ among left turns by a local prefix scan and
minimum, or select a dummy index if there are none. The
comparisons of two such values have bounded coefficients
on the $L_k$ in this group and obey (2). Only the chosen
index needs a wide comparison. Compute that right-turn
prefix and $L_i$ by local masks and exact group sums.

Guard the comparison by the condition that the selected
index really is a left turn. The internal implication
needed in PA is that a genuine path passes the guard.
That is true for **any** index supplied by the local gates.
For the external tautology all nonempty groups really choose
a minimizing left turn, so passing the guard forces every
clipping inequality. The
[additional universal left-turn test](INTERVAL-RANK-ROUTING.md#51-existence-of-a-path-for-a-reported-hit)
on a spliced output path still checks the particular cut
directly by an exact masked sum and one-hot lookup.

## 3. Bracket summaries for arbitrary intervals

Use the [two boundary paths](BLOCKED-BINDER-CERTIFICATES.md#2-querying-an-arbitrary-subword)
to express the interval as a selected subsequence of a fixed
ordered array of $O(m)$ chunks. The two paths can meet the
same grammar index again after divergence, so the two arrays
of possible siblings are separate. Include the chosen terminal
slots with the usual single-position and empty cases. No
variable-specific binder positions are needed here.

Write $\ell_i,r_i$ in this section for unmatched closes and
opens in the $i$-th chunk. For selected slots $I$ in a local
prefix of a group put
\[
      B_i=\sum_{j\in I,\ j<i}(r_j-\ell_j),\qquad
      \ell=\max\big(\{0\}\cup\{\ell_i-B_i:i\in I\}\big),
      \qquad r=\ell+\sum_{i\in I}(r_i-\ell_i).
\]
Compute the maximizing index, allowing a zero option, for
**every local prefix** by one running balance and maximum
on the shortened fields. The forms compared have bounded
coefficients. Thus (2) suffices even when several options
tie. Save the index after each slot. Given one index,
recover $\ell,r$ on the original lengths by masks for the
indicated slot, its strict prefix and the chosen local prefix.
For the full group use the final index. The $G$ full results
are obtained by the exact group sums and folded in order
with the stack concatenation law
\[
     j=\min(r_X,\ell_Y),\qquad
     \ell_{XY}=\ell_X+\ell_Y-j,\qquad
     r_{XY}=r_X+r_Y-j .
\]

The arithmetic check is the [local prefix argument](BLOCKED-BINDER-CERTIFICATES.md#22-checking-the-small-descriptions-inside-pa).
In one run on the whole selection mask fix the short scan's
index outputs before querying an arbitrary group and prefix.
For the requested prefix and its predecessor select their
indices and form their exact masked values, masking other
groups to zero. The index selections and comparisons on
$O(\log m)$-bit indices use $O(m\operatorname{polylog}m)$
gates. Require empty initial values, nonnegative counts,
and the ordinary concatenation update or identity on an
unselected slot. Require the final prefix to agree with
the corresponding group output. The latter can be selected
from the $G$ wide answers in $O(Gm)$ gates. For the next
chunk use a one-hot lookup. All assertions are propositional
consequences of the actual circuit laws and accepted numerical
witnesses by (2) and the greatest-deficit formula above.
In PA these numerical answers exist for every local query
and are unique, irrespective of the witness bits used on
different queries. Thus induction on the prefix checks
the same index outputs throughout and proves all the full
answers. The outer fold now uses $O(Gm)$ additional units.
No arithmetic proof of the order-preservation construction
or wide calculation for each local prefix is required.

## 4. Guarding the dynamic contributing turns

Use the notation of
[the dynamic interval test](DYNAMIC-INTERVAL-HIT.md#1-path-and-boundary-data),
again with $l_i,r_i$ denoting turns, and take the groups
in **decreasing** rule order. The path starts at position
$p$ of a nonempty query $[p,q)$. The exclusive end begins
at $q$. At a left turn $i$ mark it and replace the end
by the boundary just when the boundary is strictly smaller
than the previous end. Define
\[
     P_G=\sum_{k\ {\rm in\ preceding\ groups}} r_k L_k,\qquad
     d_i=L_i+\sum_{k\in G,\ k>i}r_k L_k.
\]
Thus the boundary is $P_G+d_i$. Use guessed marks and one
guessed incoming end per group. Forbid marks off left turns,
check the first end and require the next group's end to be
the incoming one if there is no mark, or the boundary of
the last local mark otherwise. The total cost of the wide
ends and connections is $O(Gm)$.

For the tests inside a group split the left turns into four
classes. The first distinction is marked versus unmarked.
The second distinction is whether there is an earlier local
mark in scan order. If there is none the previous end is
the incoming $E_G$, so compare $P_G+d_i$ with $E_G$.
Otherwise let $j$ be the most recent local mark and compare
$d_i-d_j$ with zero. In each case use strict less-than for
a mark and weak greater-than-or-equal for no mark.

Track the running right-turn sum and the most recent marked
boundary on shortened lengths. In each nonempty class select
one worst index, maximizing $d_i$ or $d_i-d_j$ for strict
tests and minimizing it for weak tests. All compared quantities
use only this group's lengths and all differences have
bounded integer coefficients. The previous mark is taken
from the proposed bits regardless of the validity of those
bits. A single scan on shortened numbers therefore computes
the four selectors by (2). Independently keep the previous
mark flag and index before each slot, and their final value,
by ordinary conditional gates on the actual mark mask.
Use these latter indices to obtain the partner of each
selected slot and the outgoing end. All exact tests fit
a bounded number of masked sums per group.

In PA each true scan of the boundaries supplies marks and
ends passing the guard, because a comparison is imposed only
when its selected slot is eligible for the indicated class.
This uses the actual previous-mark indices certified by the
simple flag scan. Its fixed PA conditional identities and
prefix induction cost $O(m\operatorname{polylog}m)$ units.
Externally all four selected comparisons together force the
full list, since (2) gives the worst index of each nonempty
class and all exact sums have their real values. This is
the same one-way use of PA correctness as in §2. It handles
repeated equal boundaries by the weak test. The dynamic
first-hit **search after the marks** is a separate module.

## 5. Inventory of signed static fields

The following are covered without tables of $m$-bit words.

* Original character and token lengths, lengths of name
  pieces and complete name words, counts of the different
  opening sorts and their fixed projections are additive
  over the joined words. The finite lexer uses only a
  bounded number of states and boundary pieces per join.
  A homomorphic image, reversal or fixed-state scan has
  the same accounting.
* For each Euler rule use the unmatched counts above,
  taking $j=\min(r_Y,\ell_Z)$ at $X=YZ$. The offsets
  $u=r_Y-j$, $v=\ell_Z-j$, updates $\ell_X,r_X$ and
  all cases in the
  [forest table](NEAR-QUADRATIC-CONVERSION.md#51-fragment-invariant-and-both-boundary-updates)
  need a bounded number of signed operations. When $u>0$
  the retained left prefix has length $u-1$, and when
  $v>0$ the other stream uses $v-1$. A new singleton
  and an earlier stream are appended as in that table.
  Other branches copy streams, or take empty streams.
  Thus the raw $L_i$, the new stream lengths, last-node
  ranks $u+j-1,v+j-1$ when $j>0$, and intermediate cut
  lengths after splitting off singletons are covered.
  This inventory includes the extra copies needed for
  one-hot and sibling selections. The forest entries
  themselves are bounded lists of small indices.
* Numerical range or order tests on these static outputs
  can be paid once per true comparison by the signed
  comparison lemma, or obtained on a universally chosen
  row using the one-hot sums. The actual position along
  a dynamic path and its origin above a selected rule
  are exact right-turn sums with the appropriate index
  mask. The latter needs only a comparison of indices at
  each turn, costing $O(m\log(m+2))$ units in all.
* For a variable-dependent count on an ordinary interval
  use the two input masks of the path-count verifier
  directly, on the chosen name and subset of ordinary
  siblings. The copies of a repeated child are separate.
  Lengths and counts use $O(m)$ bits before the bounded
  number of substitution products. With a two-part
  recursive multiplication at width $O(m)$ these products
  cost $O(m^{\log_2 3})$ gates and the arithmetic product
  tests in [the earlier argument](NEAR-QUADRATIC-CONVERSION.md#72-a-product-verifier-for-the-modular-bridge)
  fit (1).

## 6. Using query boundaries in place of static annotations

The following reductions distinguish legal quantified
positions from independent static data. Assume the earlier
primitive-recursive syntax graphs, the relevant stream
semantic certificates, and the corresponding hit or free
queries have been supplied. Their separate circuit sizes
must still be charged. We explain which extra numerical
witnesses need not be printed.

**Template pieces.** In a verified parse, matched endpoints
of any fixed list of immediate children or bounded-depth
descendants are determined by the root and child slots.
Use universally queried endpoints and check the guard by
the bracket counts and local child tests of
[the syntax certificate](BLOCKED-BINDER-CERTIFICATES.md#3-parsing-and-syntax-witnesses).
Check each required parent label and arity before invoking
a child guard. Thus existence in PA follows from the
earlier parse, and a bounded number of positions suffices
for any fixed template. Earlier premise and root numbers
and all discrete case choices are small indices.

For an initial universal chain use the first token that
is not a universal opening. It exists in a complete
formula. In the complete Euler grammar it is obtained by
a fixed first-hit calculation. At a join take the first
child's result if present, otherwise the second child's
result shifted by the first length. The numerical part is
another signed addition graph with a static branch flag
per rule, since the predicate is fixed. The prefix consists
exactly of consecutive unary universal ancestors before the
body. Remove the corresponding number of final closes or
use the matched body endpoints. A fixed template beginning
with a bounded number of additional universal wrappers
can reserve those last wrappers by subtracting that bounded
number, after a length test. The stripped Boolean case uses
the entire maximal chain. A universal wrapper on a formula
has arbitrary Boolean value as an opaque atom, so a genuine
propositional tautology cannot itself start with one.

**Stopping in a matched chain.** The starting chain position
and the stopping position in the
[Boolean join rule](NEAR-QUADRATIC-CONVERSION.md#53-identifying-the-opaque-atoms)
can be *defined* for a queried join by first looking for a
non-universal and then for a non-Boolean node in the
appropriate interval of the opening stream, with the
ordinary-mode and all-skipped cases separated. Use the
actual first-hit positions and subtract the opening
offset. On no non-Boolean hit use the last matched node
with its forests. This costs a bounded number of single
dynamic hit queries with fixed label tests per queried
join. The resulting $s,b$ give the two interval endpoints
$u+s,u+b$ and $v+s,v+b$ exactly. They can thus be inputs
to a universal check of a job at a chosen index. This
does not give all jobs' answers simultaneously by repeating
that query. A simultaneous Boolean evaluator must still
supply its outputs and the required universal checks.

To access a stopped atom use the queried chain rank $b$.
A path to its opening in $Y$ must have no unmatched close
after it there and $u+b$ unmatched opens before it. A
path to its closing in $Z$ has no unmatched open before
it and $v+b$ unmatched closes after it. Use true typed
endpoints and the currently queried rank in these tests.
Existence follows from the two streams listing the matched
entries in the established Euler decomposition. This
suffices for the one position comparison against another
queried representative occurrence. No static list of all
such wide Euler coordinates is required. Here positive
equality of opaque atoms with their representatives
suffices, as in the Boolean join argument.

**Implicit replacement terms.** If no separate term is
required, first compare the source and target projections.
If the whole formulas are literally equal one may use the
identity replacement $x$. For this branch check literal
equality by all corresponding positions. For a different
pair, at least one maximal argument differs, by the common
projection. An apparent issue is how to justify choosing
this second branch in PA without a supplied position of
inequality. The following implication avoids any such
choice as a static datum.

Prove a universal test on **any** corresponding argument
pair $U,V$ with a mismatch witness, either unequal lengths
or two different letters at equal ranks. First require
that $U$ contain $x$ and that $V$ have at least as many
term openings as $U$. These conclusions hold on every
genuine substitution at a changed argument. Next take
the leftmost $x$-leaf of $U$, verified by its zero
preceding count of $x$. Its ordinary zero-based preorder
rank is less than the length of $V$. Take the term
subtree rooted at that rank of $V$. Apply the
[whole substitution criterion](SUBTREE-LENGTH-PROPAGATION.md)
to the original formulas with this subtree as the
replacement term. In a genuine instance the changed
argument is unprotected and no earlier node of this
argument has changed size, so this is the exact replacement.
All these guards are on a fixed number of occurrences.

Inside PA use the literal equality case distinction on
the two finite words. If equal, identity suffices
unconditionally. If unequal, finite extensionality and
the common projection give a changed argument and its
mismatch witness. The first implication then ensures the
leftmost leaf and the target rank exist. Their matched
subtree exists by the parse. The final universal implication
gives the required instance. Thus neither the mismatch nor
the term needs a separately supplied static wide coordinate.
Use the prescribed term instead when it is a mandatory
field or a fixed part of an induction instance.

**Scope of the inventory.** The numerical results in §§1–5
concern static values with the stated signed graph and
actual dynamic path queries. In particular they do not
give a small circuit for a table of unrelated arbitrary
$m$-bit values. The positive equalities of identical
name spellings can use the literal word-code proof.
Certification of *distinct* name classes, if needed,
requires a separate argument. A free choice of a first
differing position for each of many name comparisons
would not follow from this inventory. This note alone
does not prove a new upper bound on the whole conversion.

## 7. Finite replay

Run `python -B verify_polynomial_path_guards.py`. The script
constructs small exact vertices by moving in rational directions
annihilating the current tight rows. It tested 5,312 linear
signs, 405 clipping minima, 15,360 dynamic mark guards, 96
bracket prefixes and 369 implicit term anchors. The arithmetic
checks include exact ties and integers exceeding 300 bits.
These tests concern the finite choices and guards. They
do not generate PA records or verify an asymptotic bound
by timing.
