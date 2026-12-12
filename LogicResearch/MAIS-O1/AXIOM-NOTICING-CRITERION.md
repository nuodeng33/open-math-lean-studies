# O1 — a linear criterion using provability of axiom conjunctions

This is a classical reduction for the **aligned** implementation of
[MAIS-O1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O1.md).
It replaces arbitrary compressed proofs by a test on collections of
ordinary axiom instances, allowing arbitrary cuts through their
syntax. The test asks for short proofs of their **unbounded**
provability. We do not establish that bound.

## 1. Precise statement

Use the [charged file conventions](NEAR-QUADRATIC-CONVERSION.md#1-statement-and-implementation).
Write \(\ell(A)\) for shortest written proof length,
\(D(A)=(\Box A\to A)\), \(\rho(A)=\ell(D(A))\), and \(H(A)\)
for the minimum price of a dictionary admitting no bad family in
[the valuation-family comparison](VALUATION-FAMILIES.md). Put
\[
 U\land V:=\neg(U\to\neg V),\qquad W(Y):=\Box Y\land Y.
\]
A test input is a binary grammar of \(m\) character or concatenation
nodes with a nonempty list of distinct designated roots, each
expanding to a literal ordinary axiom instance \(A_i\). Allowed
generalization prefixes count as part of the axiom. The instances
need not be sentences. Put
\[
 K=(m+1)\lceil\log_2(m+2)\rceil,\qquad
 C_1=A_1,\quad C_i=C_{i-1}\land A_i\quad(2\le i\le s).
\]
The root list costs \(O(K)\) since \(s\le m\). An input sentence
\(Y\) is \(C_s\) prefixed by universal quantifiers on a list of
distinct names occurring in it, covering all its free variables.
The order can be arbitrary. Two special choices will suffice.

* In the first test, close over **all** names appearing in the
  axiom fields, including bound names.
* In the second test, take one closed propositional axiom
  \(A_1=(P\to P)\) and the **empty** prefix, even if \(P\)
  contains many bound names.

Membership and the auxiliary grammar choices are external finite
tests. In the second choice \(P\) can be any sentence. This extra
case will supply a sentencehood assertion which could be lost by
adding a universal prefix.

**Criterion.** Under the assumptions below these assertions are
equivalent, with constants independent of the input.

1. Every closed \(P\) with \(\rho(P)<\infty\) satisfies
   \(\ell(P)=O(\rho(P)+1)\).
2. Every provable sentence \(A\) satisfies
   \(\ell(\Box A)=O(\ell(A)+1)\).
3. For all test inputs, \(\ell(\Box Y)=O(K)\).
4. For all test inputs, \(H(W(Y))=O(K)\).

In 3 or 4 it suffices to use just the two special choices above.
In fact for every test input
\[
 \ell(Y)+\rho(W(Y))=O(K),\qquad
 K+\ell(\Box Y)=\Theta\big(K+H(W(Y))\big).                 \tag{1}
\]
Neither the total **expanded** axiom length nor an external time
bound for recognizing the axiom instances appears in the criterion.

### Assumptions

* Abbreviations are acyclic literal strings in fields. They may split
  a variable name, constructor or closing punctuation. They cannot
  generate proof records. Record tags and premise references have
  the prices of the preceding notes. A formula is followed by any
  field or record delimiter **outside** its literal formula word.
  In particular, the last close belonging to a formula is inside the
  word. Axiomhood uses the Enderton groups, including all propositional
  tautologies. Proofs may have open intermediate formulas, without
  open assumptions, and Gen generalizes one proved formula.
* For precision use fully parenthesized prefix constructors. With
  fixed tags, write their literal words as
  \(\mathtt{(!}U\mathtt{)}\),
  \(\mathtt{(>}UV\mathtt{)}\), and
  \(\mathtt{(@}vU\mathtt{)}\), where \(v\) includes its identifier
  delimiters. Each complete formula, including an atomic formula,
  has one outer pair of parentheses with strictly positive depth on
  every nonempty proper prefix. Names have finite-state delimiters
  and no structural parentheses. The same argument permits fixed,
  unambiguous separators at the constructors, removed at their
  prescribed positions. The balance lemma below uses this syntax
  explicitly.
* Formula codes use fixed-width bit blocks for literal characters,
  with a leading one, and canonical binary numerals built by two
  fixed one-hole contexts. Write \(\operatorname{Prov}(x)\) for
  the fixed predicate in the actual box, \(\operatorname{Deriv}(x)\)
  for ordinary expanded derivability, including open formulas, and
  \(\operatorname{Form},\operatorname{Sent}\) for formula and
  sentence formation. Assume PA proves
  \[
  \begin{split}
   &\operatorname{Prov}(x)\to\operatorname{Sent}(x),\\
   &\operatorname{Deriv}(x)\to\operatorname{Form}(x),\\
   &\operatorname{Sent}(x)\to
      (\operatorname{Prov}(x)\leftrightarrow\operatorname{Deriv}(x)).
  \end{split}                                                \tag{2}
  \]
  The first implication is an explicit requirement on the actual
  checker. It does not follow merely from agreement on sentence
  codes. A raw checker requiring a closed designated conclusion and
  checking the expanded records has these properties by syntax
  induction and literal inclusion of ordinary proofs.
* Use the fixed PA proofs of the syntactic constructors, the uniform
  formalized Löb implication on sentence codes and the
  [word-code and aligned numeral lemmas](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md).
  Graph notation below abbreviates fixed arithmetic formulas. In
  particular, the graph of a **raw** constructor just concatenates
  words and punctuation, with no tacit premise that its parameters
  are formulas. The formation conclusions needed from such graphs
  are proved below. No statement about the truth of all theorems is
  used.

## 2. Packing, names and the cost of combining proofs

A collection of \(O(m+1)\) additional binary rules, fixed-template
instances or records, each with boundedly many references, costs
\(O(K)\) when printed together. For the rest of the argument let
\(L_u\) denote a closed term for the marked positional code of a
literal word \(u\). It can be the canonical Horner term starting
at one. For a binary grammar the identities for concatenation,
positive comparisons of equal spellings and word lengths have a
joint proof of this price by
[the word-code lemmas, §§1–2](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md#2-linear-proof-of-arithmetic-identities-for-a-whole-compressed-string-grammar).
The proof uses a prefix and suffix for each one-hole arithmetic
context. All of its references are charged.

**Names.** A grammar of \(m\) nodes for the axiom fields suffices
to describe all distinct names jointly with \(O(m+1)\) further
nodes. Mark the name payloads by a finite-state scan. A scan on
an acyclic grammar uses one output root and exit state per node
and incoming state. At a join use the right child with the exit
state from the left child. Fixed name delimiters separate consecutive
payload runs. Keep the initial and final payload runs and an
all-payload flag at every tagged node. A complete run of length
greater than one has a lowest join meeting both ends of that
occurrence. It is exactly the left suffix followed by the right
prefix there, since the run is maximal in the field. Single-character
runs are terminal cases. The fixed name markers and closing
delimiters can now be reattached. This gives \(O(m+1)\) candidates,
possibly with repetitions or partial runs. Select the actual distinct
names externally. Formation of each selected name can be certified
at the same joint price by computing the transitions of the fixed
name automaton on these rules. For each rule and state its transition
graph follows by the fixed PA concatenation theorem from the two
child graphs. The arithmetic proof does not need to certify that
the list exhausts all free variables.

To prove \(Y\) itself, print the axiom lines by their root names.
Use one conjunction template and MP steps per join. For each outer
quantifier apply Gen once, naming the entire new formula by the
opening, full variable spelling, previous formula and closing
punctuation. This proves \(\ell(Y)=O(K)\) and supplies joint word
roots for every partial conjunction and every quantifier layer.

**Combining files.** For a fixed number of proofs with total written
length \(k\), one can retain their conclusions as proved lines in
one file at cost \(O(k+1)\). Within each proof truncate at the
first occurrence of its required conclusion and redirect repeated
formulas to the first occurrence. The number of retained lines is
\(O((k+1)/\log(k+2))\) by distinct raw field spelling and the fixed
alphabet. The [packing lemma](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md#1-packing-the-charged-string-grammar)
puts all their formula words at roots of that many binary rules,
up to a constant factor, with disjoint new names. Emit the retained
tagged records in proof order using these roots. The number of MP
indices is at most twice the retained line count. If required,
implicit Gen names come jointly from the leading binder scan of
[the dictionary proof](VALUATION-FAMILIES.md#4-from-a-dictionary-to-a-proof).
This argument avoids adding a logarithmic charge to every occurrence
of a formerly short name or index in an unrepacked second proof.

The same accounting permits \(O(m+1)\) new records after an existing
proof of length \(k\), at total cost \(O(k+K+1)\), since
\((m+1)\log(k+m+2)=O(k+K+1)\). All arithmetic uses of a fixed
theorem substitute a bounded number of closed terms represented
by these macros, with fixed variable choices for graph witnesses.

## 3. Recovering the intended parse at a raw cut

Write \(\operatorname{Bal}(x)\) for equality of the counts of
opening and closing parentheses in the word of code \(x\).
It imposes no condition on the intermediate depths. In a binary
grammar, the assertions of balance at **all** selected formula
roots cost \(O(K)\) jointly.

Indeed apply two homomorphisms to the original words. One retains
only the openings, the other only the closes, both written as
the same unary letter. Each gives one image per rule, omitting
empty fragments. The graph of each homomorphism follows by fixed
PA concatenation laws. At every selected balanced root the image
words are identical. Positive equality of their code terms takes
a bounded number of further records per root. Explicitly, the
two compositions of the unary Horner context applied to one are
literally identical after macro expansion, so reflexivity proves
their equality. PA identifies the image lengths with the two
counts. Nonemptiness of any selected nonempty root likewise uses
one fixed length test at the leaves and propagation through joins.
No height-by-length table of prefix depths is charged.

The following elementary syntactic facts have fixed PA proofs.
Every well-formed formula has positive interior depth by induction
on its tree. Thus in a concatenation of two formulas the **only**
nonempty proper prefix at depth zero is the first formula. In
particular, if the raw spelling
\[
                  \mathtt{(!(>}u\mathtt{(!}v\mathtt{)))}
\]
is a formula and \(u\) is nonempty and balanced, then its two
conjuncts have exactly the spellings \(u,v\). Strip the outer
negation and implication, including their final **two** closes.
The remaining word \(u\mathtt{(!}v\mathtt{)}\) consists of two
actual formula operands. The proposed cut after \(u\) is the
unique interior zero of the depth. The second operand starts
with negation, whose final close is still present. Stripping
that wrapper gives exactly \(v\). If the whole is a sentence,
both conjuncts are sentences, since neither wrapper binds a
variable. The corresponding implication cut in
\(\mathtt{(>}uv\mathtt{)}\) works given balance and nonemptiness
of \(u\) and nonemptiness of \(v\). If \(u\) is already known
to be a formula, prefix freeness suffices instead.

For a raw universal wrapper \(\mathtt{(@}vu\mathtt{)}\), check the
full name \(v\) by its lexical graph. The unambiguous delimiter
determines the end of the name. Stripping the opening, name and
**one** final close therefore gives the actual body whenever the
wrapper is a formula. The body need not be a sentence.

These facts and elementary proof constructors give fixed PA
implications for the following operations.

* From ordinary derivability of a quantified wrapper and the
  name and raw constructor graphs, infer ordinary derivability of
  its body. Append the instantiation at the very same variable,
  free for itself, and MP in the ordinary proof. No substitution
  test on an expanded body is required in the charged outer proof.
* From ordinary derivability of a conjunction, its raw constructor
  graph and the balanced nonempty left cut, infer ordinary
  derivability of both specified words by the propositional
  projections and MP.
* From ordinary derivability of \(U\) and of the raw implication
  with antecedent word \(U\), infer ordinary derivability of its
  consequent word. The proved antecedent fixes the cut. Given the
  name and raw universal constructor graphs, ordinary Gen works
  in the forward direction too.

To formalize them one first obtains whole-formula formation by (2),
then uses the parse facts, then combines coded ordinary proofs.
Each implication concerns an arbitrary finite string and proof.
Its proof inside PA is independent of the later input lengths.

## 4. The boxed conjunction in the target

For a word with root \(Y\) we can supply the literal numeral for
its marked code, the code of the numeral word, and PA proofs of
the corresponding arithmetic equality and numeral graph at cost
\(O(K)\). For clarity, each character maps to a fixed-width bit
block. Form the numeral by applying the doubling and doubling-plus-one
contexts to the leading one in bit order. At a word join the outer
context prefixes concatenate in reverse child order, and the
suffixes in forward order. The numerical affine identity and the
spelling graph compose with fixed arithmetic proofs per rule, as in
[the aligned construction](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md#4-the-linear-conversion-target-now-with-an-explicit-missing-certificate).
This works on arbitrary words. It does not require PA to verify
their formula syntax. The same operation can be repeated a fixed
number of times on the enlarged grammar.

Use this construction first for \(Y\), then for \(W(Y)\). Let
\(\operatorname{RawWrap}(x,z)\) concatenate the word for
\(\operatorname{Prov}(\bar x)\) as the left conjunct and the
literal word of code \(x\) as the right conjunct, with output
code \(z\). PA proves the fixed implication
\[
 \operatorname{RawWrap}(x,z)\land\operatorname{Prov}(z)
                  \ \longrightarrow\ \operatorname{Prov}(x).    \tag{3}
\]
In fact the left operand is a well-formed sentence by the fixed
provability template and the numeral graph. The proof of the
whole forces its formation and closedness by (2). The cut in §3
therefore gives sentencehood of the right conjunct, and ordinary
proof projection followed by (2) gives its provability. No proof
of \(\operatorname{Sent}(x)\) was an input to (3).

Specialize (3) at \(L_Y,L_{W(Y)}\) and use the numeral equalities.
This costs \(O(K)\) and proves the literal implication
\(\Box W(Y)\to\Box Y\). With the short proof of \(Y\) in §2,
propositional logic gives \(D(W(Y))\). Consequently
\(\rho(W(Y))=O(K)\). The valuation-family inequality
\(\ell(W)\le O(\rho(W)+H(W)+1)\) followed by projection gives
\(\ell(\Box Y)=O(K+H(W(Y)))\). In the opposite direction combine
proofs of \(Y,\Box Y\) as in §2 to derive \(W(Y)\). Packing that
proof gives \(H(W(Y))=O(K+\ell(\Box Y))\). This proves (1).

The same argument works for an arbitrary provable sentence \(A\)
given a proof of length \(k\): pack its conclusion and use the
given proof instead of the short proof of \(Y\). It gives
\(\rho(W(A))=O(k+1)\). Thus assertion 1 implies 2 by applying
linear conversion to \(W(A)\) and projecting \(\Box A\).
Assertion 2 implies 3 by §2, and assertions 3 and 4 are equivalent
by (1).

## 5. Recovering an arbitrary proof from two tests

Here is the converse quantitatively. From any \(k\)-symbol proof
of \(D(P)\) we obtain two test inputs \(Y_0,Y_1\), each with
\(K_i=O(k+1)\), for which
\[
 \ell(P)\le O\big(k+1+\ell(\Box Y_0)+\ell(\Box Y_1)\big).      \tag{4}
\]

Pack all the distinct proof fields and retain their dependencies
as in §2. Include the \(O(1)\) additional word roots needed per MP
or Gen record for raw constructors and positive spelling comparisons.
There are \(O((k+1)/\log(k+2))\) rules and retained records. For
\(Y_0\) select the retained axiom roots and take the all-name
closure of their conjunction. For \(Y_1\) extract \(P\) from
the **last formula field**. In \(\mathtt{(>}\Box P\,P\mathtt{)}\)
its end is just before the final close of the implication. Its own
last close belongs to \(P\). Use the actual parse externally. A
single substring cut adds only \(O(m+1)\) binary rules by following
the two boundary paths and retaining complete siblings, as in
[the substring lemma](SHORT-SENTENCE-LOWER-BOUNDS.md#1-linear-substring-extraction-with-paid-identifiers).
Form the closed tautology \(P\to P\), using that same root twice.
For this test use **no** outer generalization.

Combine the original proof and proofs of \(\Box Y_0,\Box Y_1\)
at linear total cost by §2. The following deductions occur inside
one new proof, with all the word roots, balance assertions, raw
constructor identities and aligned numeral graphs available as
above.

1. Convert \(\Box Y_0\) to \(\operatorname{Prov}(L_{Y_0})\) by
   its numeral equality. Obtain ordinary derivability by (2).
   Peel the known universal layers in reverse construction order
   by §3, one fixed specialization per layer. We use only
   \(\operatorname{Deriv}\) as we pass to possibly open bodies.
   Split the resulting conjunction backwards using the certified
   balance of \(C_{i-1}\) at each cut. This yields
   \(\operatorname{Deriv}(L_{A_i})\) for every axiom simultaneously.
   For a singleton list no split is needed.
2. Follow the retained proof records in order. For MP build the
   literal implication word from the antecedent and output roots,
   then compare with the already proved major premise by positive
   spelling equality. For Gen take the actual binder name, the
   input field and the final close in the raw constructor graph.
   Each step now follows by the fixed proof constructors of §3.
   This yields \(\operatorname{Deriv}(L_{D(P)})\).
3. The latter assertion by itself gives only formula formation.
   From \(\Box Y_1\) obtain \(\operatorname{Sent}(L_{Y_1})\) by
   (2) and the numeral equality. The raw implication cut after
   the first copy of \(P\) is balanced and proper, giving
   \(\operatorname{Sent}(L_P)\). The use of the empty prefix
   here is substantive. Sentencehood of \(\forall x\,A\) would
   allow \(x\) free in \(A\).
4. The numeral graph for \(P\) and the fixed provability template
   identify the actual \(D(P)\) with its raw reflection constructor.
   This is one positive spelling comparison with the packed final
   field. Sentencehood of \(P\) gives sentencehood of \(D(P)\),
   so (2) gives \(\operatorname{Prov}(L_{D(P)})\). Apply uniform
   formalized Löb on these sentence codes to conclude
   \(\operatorname{Prov}(L_P)\). The proven equality of \(L_P\)
   to the literal numeral in the original field gives exactly
   \(\Box P\). MP with the retained reflection line gives \(P\).

The number of additional template instances and references is
\(O((k+1)/\log(k+2))\). Even when the two auxiliary proofs are
much longer than \(k\), the combined-file estimate in §2
charges them as in (4). This proves assertion 1 from 3, using
only the two special choices.

## 6. Consequences and verification limits

For any putative sequence with \(\ell(P)/\rho(P)\to\infty\),
use shortest reflection proofs in (4). Choose at each index the
larger of the two auxiliary noticing costs. The corresponding
test inputs then have both \(\ell(\Box Y)/K\to\infty\) and
\(H(W(Y))/K\to\infty\) by (1). Thus even a superlinear obstruction
must appear on these special tests, after a linear rescaling of
the proof budget. There is no guarantee of the original sentence
length cap on the auxiliary input.

This reduction uses no estimate for the general cost of certifying
axiomhood of an arbitrary compressed formula. That remains the
difficulty in proving the criterion's hypotheses. The aligned bit
construction is used both for \(Y,W(Y)\) and for the actual
reflection line. A general change of numeral radix would require
a further cost argument. No bound for bounded inner necessitation,
no full joint asymptotic and no completed PA proof compiler or
Lean formalization are claimed.

Run `python -B verify_axiom_noticing.py` with assertions enabled.
The finite replay uses a small fully parenthesized prefix language
with braced names and a mock one-argument box template. It checked
743 conjunction joins, all 160,276 interior cuts of their operand
strings, 2,965 misleading cuts at negation openings, 1,128 binder
removals and 510 aligned numeral and final-field examples. A shared
grammar with a \(2^{96}\)-digit name and a field whose length has
169 bits was tested without expansion. These checks concern
string identities and parse boundaries. They do not verify the PA
templates, ordinary axiomhood, asymptotic costs or the truth of a
provability claim.
