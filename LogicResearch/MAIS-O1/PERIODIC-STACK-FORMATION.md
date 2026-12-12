# O1 — typed parsing with periodic stack segments

This applies the [implicit comparison argument](IMPLICIT-INSTANTIATION-WITNESSES.md)
to the syntactic test in [the aligned criterion](AXIOM-NOTICING-CRITERION.md).
The resulting charge handles arbitrarily long unfinished stacks,
provided their **total description by short periods** is controlled.
There is no assertion that this holds for all compressed words.

## 1. Model and claim

Use the same literal prefix syntax with bounded arity, ordinary
Enderton axioms, implicit instantiation witnesses and charged
abbreviations as in the two cited notes. We use the usual fixed
PA theorems for finite words, list recursion and parsing. Fix
a positive integer $d$. Given a binary character grammar, retain
the actual formula fields of interest. The following cost also
permits a joint token grammar, counting its rules, and a grammar
for any multicharacter identifiers used as tokens. The latter
must be lexically delimited, with well-formed names checked by
the fixed finite-state automaton. Write $m$ for the total grammar
size, counting designated roots. It suffices to supply valid
token spellings and their expansions, with no proof in PA that
this is the best tokenization. Positive literal word comparison
checks agreement with the original fields.

Use a fixed finite alphabet of expected stack symbols. For uncolored
formation these are the sorts of formulas and terms and the closing
mark. An opening token for a constructor consumes its result sort
and pushes its expected child sorts followed by the closing mark.
A binder name is part of its opening token. A leaf with no closing
punctuation just consumes its sort. A close consumes the closing
mark. The stack top is on the left. For a token fragment its partial
stack action is
\[
                      PZ\longmapsto QZ
\]
for all suffixes $Z$, undefined on other stacks, or has empty
domain. Restrict to reachable fragments of valid fields, so the
empty-domain case does not occur. For the empty word use the empty
pair. Every leaf rule has a fixed-size pair.

For both strings of the pair at each grammar node supply a partition
into nonempty consecutive segments, each a prefix of the infinite
repetition of some word of length at most $d$. Denote by $D$ the
sum of segment counts over the nodes, counting empty strings as
zero. Neither the segment lengths nor the expanded stack strings
need to be given as numerals. Use a **minimum-count** partition,
or one produced by the construction below.

**Claim.** For the construction in §2, writing $n=m+D+1$, all
the designated ordinary formation assertions have a joint proof
with $O_d(n\log(n+1))$ charged symbols, using closed Horner terms
for word codes. In particular $D=O(m)$ is a linear charge in the
paid grammar measure. With aligned codes, the same estimate
applies to proving $\Box(P\to P)$ for any one of the certified
closed roots in §3. Constants include the fixed grammar conventions.

## 2. Proving all stack actions

Represent a nonnegative integer length by a difference of two
nonnegative addition-grammar values. The terms for these values are
successor contexts applied to zero. Each sum or signed difference
needs a bounded number of new context definitions and arithmetic
identities. The [implicit unary comparison](IMPLICIT-INSTANTIATION-WITNESSES.md)
proves each true comparison with boundedly many records, including
sign checks by cross-addition. Thus one can use actual nonnegative
lengths in fixed PA graphs taking positive and negative parts
as arguments. For any of the finitely many periods one can
additionally certify all residues modulo its length by induction
on the addition rules, using the constant table for modular
addition. The same applies to signed differences by one fixed
graph lemma. This uses no bit table for the expanded lengths.

A segment descriptor is a period and a signed length of positive
value. A finite list of descriptors has a closed term code by fixed
pairing and cons. Word interpretations, rotations and concatenation
of segment lists are primitive recursive, with the following fixed
PA facts.

* Cutting off $l$ letters of a segment retains its period, rotated
  by $l$ modulo the period length, with length shortened by $l$.
  This follows by division with remainder on the position index.
* Two given periodic prefixes of the same length agree if their
  period streams agree for that length. Either the streams agree
  identically, or the first mismatch is before the product of
  their periods. For each of the finitely many choices, PA proves
  this by periodicity modulo the product. Hence true agreement
  requires at most a comparison with a fixed constant. Empty pieces
  may always be omitted.
* A scan over lists can be proved by a fixed rule for two heads,
  with tail codes as closed term arguments. In particular, for a
  fixed desired concatenation identity between segment lists,
  overlay their partitions. Compare remaining head lengths, remove
  the shorter common prefix and retain the residual of the longer
  head using the preceding rotation rule. Verify equality on
  the common prefix. Each step exhausts at least one head. Prove
  the whole identity by composing from the last tails backwards.
  There are $O_d(1)$ definitions and records per step. The same
  proof covers prefix comparisons when an actual residual segment
  list is provided by this scan.

As a preliminary construction, at a grammar join with actions $(P_1,Q_1),(P_2,Q_2)$, compare
$Q_1,P_2$ using the scan. Correctness of the field ensures the
shorter is a prefix of the longer. If $Q_1=P_2 Z$ the action is
$(P_1,Q_2 Z)$, while if $P_2=Q_1 Z$ it is $(P_1 Z,Q_2)$.
The residual $Z$ is a suffix of one supplied list. Concatenate
the indicated lists. The repeated-use cost is addressed below.
The two formulas for the action follow for all input stacks by a
fixed cancellation proof in PA. At each designated root verify
that the action sends the requested singleton stack to empty.

Here are two details needed for the stated charge.

**Minimizing the partition.** Greedily take the longest periodic
prefix of period at most $d$ at each start. This minimizes count,
since a suffix of any eligible piece is still eligible, and deleting
a longer prefix cannot increase the minimum number for the suffix.
Perform this choice externally on the temporary concatenated lists.
The new lengths have short signed descriptions. Indeed a chosen
piece of a specified period can extend through a whole number
of remaining old pieces and then end before the first mismatch
with the next one. That final partial length is less than $d^2$
by the fixed periodicity test. This remains true if the scan
starts inside an old piece, by first rotating its period. If the
word ends, there is no partial remainder. The number of overlaps
is bounded by the sum of the old and new counts. Thus signed
addition, subtraction, and fixed constants suffice with a linear
number of operations in these counts. Verify the resulting
concatenation identity by the same overlay scan. The proof never
needs to establish minimality in PA.

**Sharing children.** Scanning the whole cancelled portion at
each join could cost much more than $m+D$ if a long list has
many parents. The following arrangement avoids that charge.

1. Prepare lengths of all $P_X,Q_X$ first. At a join, for lengths
   $p_i,q_i$ the two new lengths are
   $p_1+\max(0,p_2-q_1)$ and $q_2+\max(0,q_1-p_2)$.
   These are signed circuits of size $O(m)$ by the comparison
   lemma. Select the branches externally.
2. Prepare all greedy lists from the leaves upwards. At a join
   **take a suffix by length**, without checking its deleted
   prefix yet. Store cumulative prefix lengths for every old
   list, so the designated cut can be verified by two signed
   comparisons at an externally supplied index. The first retained
   piece uses a rotation and a difference of lengths. Crucially,
   only the retained pieces need to be read again. The greedy
   partition of any subinterval uses at most the minimum count
   for the entire parent word, by restriction. A suffix of an
   existing greedy partition, cut possibly inside its first
   retained piece, has at most **one more** piece than the minimum
   for that suffix: after this first piece the old partition is
   greedy on the remaining suffix. The residual is itself a suffix
   of the **new output**. Its list therefore costs at most one
   plus the new output count. The other pieces concatenated at
   this join form a whole child list that is a prefix of the
   new output, also costing at most its count. Prepare the output
   by the minimizing construction above. All claimed word lengths
   and identities for these list operations can be proved without
   yet validating any stack actions.
3. To reference a cut late in a shared list in constant records,
   for every boundary store the prefix code and suffix code of
   the descriptor list, plus the assertion that their word
   interpretations concatenate to the whole. Use forward and
   backward cons or append operations with fixed pairing terms.
   Equivalently use a reversed list for a growing prefix with
   a fixed reversed-interpretation graph. The successive split
   identities follow by moving one descriptor across the
   boundary. This costs $O(D+m)$ reference groups over all
   lists. Thus the length cut in step 2 has both its length and
   its word meaning at the asserted cost, even with repeated use.
4. It remains to check the cancelled **word** in every join.
   Over the fixed stack alphabet with an extra largest character
   $\#$, sort all interpreted lists and their versions with
   $\#$ appended in lexicographic order, prefix first.
   Prove adjacent weak comparisons via overlay scans, stopping
   at the first mismatch or exhaustion. A mismatch between short
   periods is certified at bounded offset, using the same finite
   tables as in the equality checks. The sum of costs is
   $O_d(D+m)$ because each list participates only twice in
   adjacent comparisons, with the end-marker copies charged too.
5. For a list code $L$ let $B_L(z)$ assert that its interpreted
   word is lexicographically at most the word coded by $z$,
   with a validity guard for $z$. All these statements use one
   common variable. For consecutive sorted entries $U,V$ prove
   $B_V(z)\to B_U(z)$ by transitivity. Conjoin all such formulas
   in one shared prefix chain. For any ordered pair in the
   entire sorted list, the implication from that conjunction
   to the corresponding comparison implication is an actual
   propositional tautology. Each request therefore takes a bounded
   number of references. Generalize that one implication and apply
   the fixed PA lemma that inclusion of the upper sets implies
   the word comparison, using the right word itself as a witness
   inside that lemma. Ties can be deduplicated by the adjacent
   equality tests or linked both ways. No substitution into the
   expanded chain of comparison hypotheses is needed.
6. The shorter $U$ of the two cancelled lists is a prefix of
   the longer $V$ exactly when $U\le V\le U\#$ for these
   marker-free words. This is a fixed PA word fact by inspecting
   the first unequal character. Use step 5 twice per join.
   The prefix of the designated length in step 2 is now identified
   with $U$ by uniqueness. This verifies both word equations
   needed by the action law at that join. Apply the action laws
   in grammar order and finish at the roots.

These steps use $O_d(m+D+1)$ reference groups. The descriptor
lengths are represented by signed sums throughout. Their values
are never charged as binary strings. Lists and their interpreted
words are related by fixed arithmetic graphs. This is why the proof
can construct all summaries before proving that they are the
correct stack effects. All formulas used here have a bounded
number of named arguments or are printed by shared conjunctions.
In particular the transitivity device uses the same kind of
propositional implication as the [name-order test](AXIOM-SUPPORT-CONVERSION.md#3-one-propositional-constraint-for-all-name-coincidences).

## 3. General stack grammars and closed sentences

There is a different sufficient measure allowing completely
nonperiodic stacks. Suppose a joint binary word grammar of size
$M$ supplies all the actual $P_X,Q_X$ as roots, with no restriction
on the expanded lengths. Then the charge is
$O((m+M+1)\log(m+M+2))$. In the first cancellation case use
the two equations
\[
       Q_1=P_2 Z,\qquad Q_X=Q_2 Z
\]
with the same **implicit** right remainder $Z$, and check
$P_X=P_1$. In the second case use $P_2=Q_1 Z$ and $P_X=P_1 Z$
with the same remainder, and $Q_X=Q_2$. The word-code and
common-remainder lemmas give a bounded additional group per
join. The witness word is not needed separately. All root
actions are now certified as before. There is no assumption
that a linear-size joint stack grammar always exists.

Here are explicit ways to conclude sentencehood when needed.

* With no variable tokens the ordinary formation proof suffices,
  together with a finite-state check on the token alphabet.
* One can take an additional outer quantifier list covering all
  variable names in the fields. In this variant include the list
  and the designated root under the list in the description.
  For a fixed such list, verify that each distinct variable payload
  occurring in the field is in the list, using one supplied
  occurrence there and the shared syntax and literal equality
  lemmas. For example take the list with one entry per distinct
  name and a sequential representation, so its successive
  membership witnesses are available at one fixed reference
  group per entry by prefix/suffix splits. For a shared list
  grammar an alternative is to start with containment of the root
  name set in itself. Work downwards, choosing one parent per
  reachable node. Containment of a concatenation implies containment
  for each child, so every list leaf gets its membership assertion
  with boundedly many references. Match actual name payloads to
  these leaves by positive spelling equality. Prove by the fixed
  concatenation law that every variable token of each grammar
  node is listed. The full universal closure of the root is then
  closed by a fixed PA lemma, without identifying the scopes of
  free occurrences individually.
* For an arbitrary arrangement of quantifiers on a **fixed finite**
  lexicon one may instead supply a grammar of tokens annotated by
  subsets of that lexicon. A pending term or formula carries the
  set of names bound by its ancestors. A constructor opening is
  tagged with the required incoming set, so consumes a single fixed
  symbol. It propagates the set to children, adding the bound name
  at a quantifier. A variable token consumes a sort with an incoming
  set containing its name. Closing punctuation consumes the plain
  close symbol. With empty incoming set at the root, acceptance
  gives sentencehood by syntax induction. This is a fixed finite
  stack alphabet, and erasure is a homomorphism on the annotated
  tokens. Count the actual annotated grammar in $m$ and its stack
  cost in $D$ or $M$. No small annotation for arbitrary inputs
  is asserted.

For a certified closed root $P$ construct the literal implication
$P\to P$ and identify its code. The fixed PA formation and
tautology constructors give ordinary derivability and sentencehood,
hence provability under the equivalence hypotheses of the
[aligned criterion](AXIOM-NOTICING-CRITERION.md).
The aligned literal numeral construction for this implication
then gives exactly $\Box(P\to P)$ at the stated price. This
addresses the empty-prefix test of that criterion under these
size conditions. It does not certify arbitrary nonpropositional
axioms or their unrestricted joint closure.

## 4. An exponential-depth family

In literal prefix notation let $A$ be a fixed closed atom.
Form $P_j$ by iterating the context
$\mathtt{(>}\,[\,]\ A\mathtt{)}$ exactly $2^j$ times around
$A$. The opening stream and closing stream are generated by
separate doublings in $O(j+1)$ nodes. Treat the fixed spelling
of $A$ by a constant number of rules. With $F$ the formula sort
and $C$ the close mark, $l$ openings require $F$ and leave
$F(FC)^l$. The stream of $l$ copies of $A$ followed each time
by a close consumes $(FC)^l$. Concatenating the middle $A$ first
with the opening stream and then with the closing stream keeps
$D=O(j+1)$ at period bound two. Thus the procedure proves
$\Box(P_j\to P_j)$ in $O((j+1)\log(j+2))$ written symbols.
The same stacks occur if the individual right operands are
any binary-grammar sequence of a fixed finite alphabet of
closed atoms. Arbitrary nesting depth by itself is not an
obstruction to the stated linear cost.

Conversely, for any **fixed** period bound $d$, compose $d+1$
such left-hole implication contexts with a negation, then repeat
that context $2^j$ times. Order the openings so the negation is
outermost in each group. The opening stream's output stack is
$F((FC)^{d+1}C)^{2^j}$. Write $p=2d+3$ for the displayed period
length. In a cyclic period there is just one adjacent pair $CC$,
so the infinite repetition has no period between 1 and $d$.
Every factor of length $p+d$ in it contains a full period of
comparisons with any shift $1,\ldots,d$, so cannot have such a
period either. The leading $F$ can be removed at cost at most one
letter. Thus the periodic segment count of this particular root
is $\Omega_d(2^j)$. Yet the joint stack grammar for the repeated
opening and closing streams has size $O_d(j+1)$ by the same
doublings. This illustrates the advantage of the common-remainder
variant. It is not an obstruction to choosing a different grammar.

## 5. Reproduction

Run `python -B verify_periodic_stack.py` with assertions enabled.
Independent AI review checked the greedy and repeated-use charges,
the lexicographic test and the stack actions. The replay compares
6,141 greedy partitions with exact minima,
61,443 suffix cuts, 28,561 action pairs on 121 test stacks each,
14,641 lexicographic comparisons, and 1,200 shared suffix joins.
It also checks the explicit opening and closing action identities
through depth 4,096. These are tests on words and actions, without
a PA implementation or a claim that the two size parameters are
always linear.
