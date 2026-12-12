# O1 — simultaneous freeness tests by competing events

Use the Euler grammar and PA template hypotheses of
[the blocked binder proof](BLOCKED-BINDER-CERTIFICATES.md).
Let $m$ bound the joint size of the packed grammar, records
and static subtree requests, with constant-factor padding.
A request specifies a whole formula or term subtree, possibly
internal to a long path of matched openings and closings.
Put $b=\Theta(\sqrt{\log(m+2)})$ and use the same proof units.

**Result.** Given the name-independent parsing and matching
certificates, there is an additional $O(m^2/b)$-unit certificate
for all the following queries. For a **single arbitrary input
name** $x$, output for every requested subtree whether it
contains a free occurrence of $x$. Prove correctness for all
input names. This certifies the closure of a sentence and
absence of free occurrences for arbitrary names specified
separately on different records. The number of distinct names
is unrestricted. Both word lengths and occurrence counts can
be exponential.

## 1. A subtree beginning inside a join

Use the [Euler join decomposition](NEAR-QUADRATIC-CONVERSION.md#51-fragment-invariant-and-both-boundary-updates).
For a join $X=YZ$ write $j$ for the number of matching pairs
crossing the join, $u,v$ for the offsets on the opening and
reverse-closing sides, and $W_X$ for the outermost new tree
when $j>0$. Nodes from outside in have indices $0,\ldots,j-1$.
At a nonfinal node the chain continues through one child.
There is at most one other child, labeled at an earlier join.
At the last node the two boundary forests supply all children.

Include a request for each $W_X$. Every other complete subtree
can be specified by a pair $(X,s)$, $0\le s<j$, for the chain
starting at index $s$ of a join. Indeed its first and last tokens
have a lowest common concatenation and match across it.
To verify such a witness supply the absolute origin $o$ of
the desired occurrence of $X$ in the field along with the join
index and $s$. Check that the path to the first token visits
$X$ at that origin and the last token lies inside $X$ on the
right. The origin is the sum of selected left lengths at right
turns strictly above $X$. Check the relative token coordinates
by the unmatched-count tests of the
[atom-coordinate proof](NEAR-QUADRATIC-CONVERSION.md#53-identifying-the-opaque-atoms)
using $s$ in place of the stopping index. There are $O(m)$
rows with constantly many wide scalar fields. One universal
query uses a constant number of paths and name-independent
summaries covered by the digit and block methods. Match and
existence of coordinate paths follow in PA from the parse.

## 2. One blocker and one successful event

The free bit of a variable leaf is equality of its name with
$x$. At other nonbinding nodes it is the disjunction of the
children's bits, with empty disjunction false. At a binder of
$x$ it is zero. A different binder passes the child's bit.

Use the intervals
\[
            [u+s,u+j-1),\qquad [v+s,v+j-1)
\]
of the two streams for $(X,s)$, omitting the last matched node.
Each position acts on the inner bit as follows.

* A binder of $x$ gives a **stop** event with output zero.
* A side child with free bit one gives a **success** event
  with output one.
* Otherwise the inner bit passes unchanged.

A binder is unary and cannot have a side child on the processed
interval. The opening stream sees the binding name and the left
forest. The closing stream sees the right forest. Each token
therefore supplies at most one event label, either a binding
name tagged as a stop or an earlier tree index tagged as a
success. Give binder openings priority over any left-forest
entry and use only singleton forests for successes. This
also defines the map off the processed intervals. Use the
same input $x$ to form all stop activations and the proposed
earlier tree bits for success activations. The bottom is the
free bit at the last node under the ordinary rule with its
at most two supplied children. A variable at this last node
must be tested, and a last binder must still suppress a
matching child. This handles singleton and term-rooted jobs.

Return the bit of the earliest event, or the bottom on two
misses. Composition from outside in proves the rule including
when the same label occurs many times.

## 3. Price and PA correctness

Apply [the interval circuit](INTERVAL-RANK-ROUTING.md).
Replace the bit of the preceding parity at each merged rank
by the success/stop bit of that ranked label, one static bit.
On two misses select the bottom directly. The same packed table
bound and witness checks apply. In the universal job test read
the tag of the winning terminal on the certified witness path.
The separate miss implication and the test of every left cut
on the spliced path stay unchanged. Two independent existence
flags would be insufficient. Small selectors on class and tree
indices handle the bottom and label checks.

Feed independent guesses for the tree bits into the acyclic
circuit and impose the equalities for $W_X$ jobs. The circuit
may inspect discarded tokens, but its answers depend only on
visible occurrences by the interval theorem. Induction on
the visible dependencies proves in PA that all consistent
guesses are the true free bits. The actual free bits satisfy
the equations by the job semantics, supplying witnesses for
the final implication. Requests at interior nodes use the
same earlier-tree bits. The universal query can include a
record index and be guarded by equality of the input name
with the one demanded there. Closure is checked by absence
for every class. Unrepresented names cannot occur by the
lexer verification. This proves the result with one set of
bit laws, even with different names on different records.

## 4. Substitution without a protection query at each atom

Let $\beta$ be the alleged result of $\alpha[t/x]$, where
$x$ does not occur in $t$. Check the following conditions.

1. Verify the same formula skeleton and binders by the usual
   projection and pair corresponding terms at an atomic
   relation. Require each pair to be either literally unchanged
   or the result of uniform **term-only** substitution of $t$
   for $x$. Terms have no binders.
2. For an enclosing binder of $x$ inside $\alpha$, require the
   terms in that atom to be unchanged. For any enclosing
   binder of a name in $t$, also require them unchanged.
3. Require that $\beta$ have no free occurrence of $x$ by the
   whole-subtree test above.

For item 1 a mismatching pair is witnessed by unequal lengths
or a pair of different letters at the same preorder rank.
Universally query such a witness as an additional input. Under
mismatch require all the term substitution tests, including
total weight and every weighted position. In PA if the words
are different some such witness exists by finite extensionality.
No witness is required of an equal pair. The same implication
can forbid a binder covering a changed term, by a matched pair
in the source and, for capture, a queried variable occurrence
in $t$.

Necessity follows from free substitution, absence of $x$ in
$t$ and the free-for condition. Conversely, at a protected atom
every term is unchanged by item 2. At an unprotected atom any
term that contains $x$ must change, since otherwise that
occurrence is free in $\beta$ by the common skeleton, violating
item 3. The changed terms are therefore exactly substituted by
item 1, and item 2 ensures no capture. A term containing no
$x$ can only be unchanged by item 1.

In these tests the only remaining variable-dependent numerical
query is the **additive** count of $x$ in a term prefix for
term-only substitution. In particular if $t$ is one node, the
rank does not change, and even this count is unnecessary. The
identity $t=x$ can be handled separately by literal equality.
A term witness used by the implementation must itself be
certified as in the earlier proof. If the checker supplies no
explicit term and no replacement is needed, choose a fixed
closed term.

The condition that $x$ be absent from $t$ matters in item 3.
For example $\alpha$ given by $x=0$ and $t=Sx$ has the
correct instance $Sx=0$ with $x$ still free. A separate
argument is needed for nontrivial self-containing terms
such as the induction step. The whole-subtree free bit does
not by itself give protection of an arbitrary single occurrence.

## 5. Finite checks

Run `python -B verify_free_events.py`. The script compares the
events at 1,948 interior subtree/name requests with recursive
free occurrence, using both left and right forests. It also
tests 12,400 proposed substitutions with $x$ absent from the
term, including 5,850 candidates from instances with capture.
The final example verifies the limitation for $Sx$. This is
a replay of the finite rules, not a generated PA proof.
