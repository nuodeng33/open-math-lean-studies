# O1 — a direct conversion by changing the quotation in a proof

This argument uses the **actual raw proof** of $D(P)=(\Box P\to P)$.
It requires no PA proof of its checker, no arithmetical evaluation
of compressed propositional expressions, and no comparison between
the numeral and formula radices. The price is a condition on how
term substitutions in the given proof interact with the specific
closed term $t=\ulcorner P\urcorner$.

Assume the [charged Enderton proof file](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md#1-packing-the-charged-string-grammar)
with literal acyclic definitions in fields, fully parenthesized
prefix notation, ordinary binary arithmetic terms with successor,
zero and variables, all propositional tautologies, and the
Enderton groups as in [the syntax note](NEAR-QUADRATIC-CONVERSION.md#1-statement-and-implementation).
Use the fixed finite basic PA axioms and the induction schema.
Use the customary binary digit contexts
\[
        C_0(z)=2\cdot z,\qquad C_1(z)=S(2\cdot z)
\]
with literal $2=SS0$, fixed innermost $0$ or $S0$. The version
$C_1(z)=(2\cdot z)+S0$ works as well. Parentheses include the
final close of every constructor. For this note it matters how
the digits are **spelled**. The proof below does not cover every
equivalent term representation of $2z+b$. The proof predicate
used in $\Box$ is a fixed template with a term parameter. For a
fixed theorem $Q$ we need the fixed PA proof of $\Box Q$, as
given by numeralwise verification of one actual proof. Assume
consistency and the original Löb theorem for this predicate.

**Result.** There is a system constant $h_0$ such that, given a
proof of $D(P)$ of length $k$ and any fixed integer $h\ge h_0$,
the finite graph test of §2, if successful, gives
\[
                               \ell(P)=O_h(k+1).                \tag{1}
\]
The test uses the numbers $0,\ldots,h$ and one extra vertex
$*$, regardless of the number of occurrences. It asks whether
an occurrence in the final box is connected to $*$.
A successful test means **no** such connection. One may use
any available instances of the axiom schemata witnessing
the proof lines. One may also vary $h\ge h_0$ with a charge
$O((k+1)(h+1)(1+\log(h+2)))$ by the same construction.

This gives a necessary condition for a superlinear separation
in this system. For every fixed $h$ a failure must arise
from a substitution that constructs the quotation across
a replacement site, or from links to occurrences of index
above $h$. Generalization, propositional reasoning and
variable-to-variable equality replacement alone cannot
produce the obstruction. A failed test gives no lower
bound on the target proof length.

## 1. A local index and a closed edit

Inside each atomic relation read the preorder sequence of its
term constructors, retaining a binary constructor as $B$ and
each variable or zero as $F$. Omit successor, all closing
punctuation and all variable-name digits. Use a fresh empty
sequence at the start of each relation. At a term position let
its index be the number of retained tokens **strictly before**
the position since the most recent consecutive $FF$, counting
neither member of that pair. If there is no such pair count
from the relation start. Consecutive pairs may overlap. Cap
every index greater than $h$ by the single symbol $*$.

In the successor version of the numeral, each additional
outer digit prepends $BF$ to this sequence. The final
base contributes $F$. With the addition spelling of
digit one the outer part for that digit is $BBF$, and
there is a further $F$ after its argument. Two facts hold
in either spelling:

* In the opening part, through the factors $2$, there is
  no $FF$. It has boundedly many consecutive literal tokens
  without an advance of the retained-token count.
* The end of any nontrivial numeral has a final $FF$ in
  the retained sequence. The closing part has no further
  multiplication signs. Every term with at least one
  binary node after deleting successors ends with two
  leaves in its preorder sequence.

Thus each designated occurrence of $t$ in the final
$\Box P$ has index at most a fixed $h_0$. At the first
one in a relation count the tokens of the fixed template
before it. At a later one the preceding $t$ resets the
count. No bound on the numerical size of $t$ is used.

Choose once a closed theorem $Q$ with code $c\ge 3$.
We can assume $t$ has at least two digits, is absent from
the basic axioms, and does not occur inside $P$ or the
fixed part of the template. It suffices that its literal
length exceed the lengths of $P$ and all the fixed strings.
For ordinary leading-marker positional coding this holds
for all sufficiently long $P$, since each digit costs
multiple arithmetic characters. The finitely many exceptions
are absorbed in (1) by Löb's theorem. We also assume the
indicated occurrences in $\Box P$ are the only ones there,
which follows from these length conditions and disjointness
of equal term occurrences.

Write $t=C_b(C_d(w))$ with $b,d\in\{0,1\}$.
Let $A_0(z)=z$ and let $A_1(z)$ be the actual operation
$S(z)$ or $z+S0$ used outside the multiplication. Replace
the term by
\[
           t'=A_b\big(\overline{c-b-d}+A_d(0\cdot w)\big).     \tag{2}
\]
Only a bounded initial string of $t$ changes, up through
the second multiplier's constant. All trailing punctuation,
right operands of the additions in $A_1$, and the entire
inner $w$ remain unchanged. In PA the equality $t'=\bar c$
has a fixed proof template with one closed term argument
$w$, by $0\cdot w=0$ and the four constant calculations.
There is no evaluation of $w$.

Assign one bit to every index, with bit zero at $*$. In
each formula perform (2) just at whole occurrences of
$t$ whose index bit is one. The edit changes no free
variables. Equal closed terms at different occurrences
of $t$ cannot overlap by unique parsing. We apply this
map to atomic relations and leave all Boolean constructors
and binders intact. Identical formulas get identical
images, independently of surrounding formula syntax.

## 2. The graph on local indices

Put an undirected edge for each required equality of the edit
bits below, using the original, unedited words. Use one vertex
per index including $*$. Force every index at a designated
$t$ in the final box to one. The only fixed zero is $*$.

Consider a specified free substitution $G=F[r/x]$ in an
instantiation axiom. Think of the copies of $r$ inserted
for the free $x$ leaves as distinguished subtrees of $G$.

1. Each occurrence of $t$ in $F$ survives as an unchanged
   closed subtree in $G$. Join its original and new indices.
2. For each occurrence of $t$ **inside** $r$, including
   equality with $r$, join the indices of the copies of
   that occurrence across all insertions in this request.
   There is no constraint for an empty list. No link to
   another instantiation with a syntactically equal witness
   is necessary unless the format actually shares a
   required witness there.
3. Any remaining $t$ in $G$ strictly contains at least
   one insertion. Join its index to $*$. Call this a
   newly formed quotation. This includes formation at
   multiple simultaneous substitution sites inside a
   single copy.

The three cases are exhaustive by the subtree property.
For the induction schema do the same for the base and
step substitutions with their prescribed terms $0,Sx$,
or the corresponding variable variant. Neither prescribed
term contains $t$. These tests are made with the actual
free-site convention of the schema. All repeated copies
of the induction formula itself get the same image.

Under Enderton equality replacement of selected occurrences
of one variable by another in an atomic formula, the
filtered sequence is unchanged. No closed $t$ meets a
changed variable on either side. Hence the same selected
replacement is valid after editing. The same holds for
a variable-to-variable free substitution. If reflexivity
allows arbitrary terms rather than just variables, link
the indices of corresponding $t$ occurrences across its
two copies of that term. For basic PA axioms use the
fixed literal versions or their variable variants, with
arbitrary universal closures. If a presentation also
allows direct term instances of these fixed templates,
apply the same rules to the simultaneous term insertions
into the templates, linking each repeated term slot and
freezing all newly formed quotations.

The graph test succeeds precisely when no forced-one
vertex lies in the component of $*$. Set all bits in the
forced-one components to one and all others to zero.
For every substitution request the edited inserted copies
are now **literally the same term** $r'$, by rule 2.
The images agree outside the insertions by rules 1 and 3.
Consequently the edited $G$ is the edited $F$ with free
substitution $r'/x$. Neither free variables nor capture
conditions have changed. In particular this proof uses
no PA assertion that the original $t$ and (2) are equal.

All other steps are preserved directly. Universal
distribution, vacuous generalization and allowed axiom
prefixes keep their literal forms, since edits commute
with the formula operations and preserve free variables.
A propositional tautology stays one by consistent
substitution on its Boolean atoms, even if some images
coincide. MP and Gen still use the same earlier lines.
Thus the edited formulas constitute a proof. In the final
formula the target $P$ is unchanged, and the antecedent
is exactly the fixed provability template with $t'$
plugged in.

### A simple sufficient condition

For any fixed $h\ge h_0$ it suffices to have no newly
formed quotations of index at most $h$, and no links
in rules 1 and 2 or repeated term slots crossing from
index at most $h$ to index above it. One may just set
all the finite-index bits to one. In particular if **all**
$t$ occurrences in the file have bounded index, only the
formation obstruction need be checked after increasing $h$.
There is no bound on the number or total length of
occurrences in this assertion.

For a single-variable substitution the uncapped index
of a surviving quotation cannot increase. A replaced $F$
token stays a single $F$ if the inserted term has no
binary node. Otherwise its replacement ends in $FF$.
The count there resets to zero and the last token is
still $F$, so processing the common suffix cannot increase
the new count above the old one. This explains why
even with no new quotations, a hidden occurrence may
become eligible. For induction, $x,0,Sx$ all give one
$F$, so there is no index change on existing quotations.
The step insertion with a variable cannot create a closed
$t$. The base insertion of zero can.

All these tests are external finite computations on
the original file. There is no claim about the time
needed to expand or select its instances.

## 3. Why the edit preserves compression

A scan of a grammar with an arbitrary long requested
substring need not be cheap. Here only a **fixed**
number $a$ of initial tokens of each selected match
are changed. Use the bounded opening replacement as
one new token string at the first token and erase the
other tokens in this initial segment. The rest is copied.

Pack the proof and expose its distinct required fields
by [the charged packing lemma](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md#1-packing-the-charged-string-grammar).
There are $m=O((k+1)/\log(k+2))$ binary rules and
required records, including the constant factors for
lexing. One can work on a token stream with a combined
opening-and-tag token, literal variable-name digits and
one start token per variable. The fixed lexical scan
through a node for each possible incoming state takes a
constant number of output nodes, with the second child
entered in the exit state of the first. All term opening
tokens in question are distinguished from digit data.
Variable occurrences give their $F$ just once. Resetting
the count at a relation makes any intervening updates
outside relations immaterial. A term-only witness field,
if required, can instead be entered with the state at
one chosen insertion. On no insertion it may stay unchanged.

For every node word $V$ consider its occurrences in the
required fields. Count possible **edited outputs of its
own token positions**, including the possibility of a
match extending outside the node. There are only
$O(h+1)$ different outputs. Here is a proof.

* The index scan has $O(h+1)$ states, keeping the capped
  count and the previous leaf flag. With incoming state
  fixed, all matches contained in $V$ and their edit
  bits are fixed. The computation of indices always uses
  the original strings. In fact there are only **two**
  patterns of edits at wholly contained matches, across
  all incoming states. After the first whole $t$, even
  when it was left unchanged, its final $FF$ gives the
  same state in every occurrence. Only the edit bit at
  that first match may depend on the incoming state.
* A match starting before $V$ can affect only its first
  $a$ tokens, with a bounded number of possibilities.
* For a selected match starting inside $V$ but ending
  beyond it, the start must be that of a suffix of $V$
  equal to a proper prefix of $t$. At most one such
  selected match occurs in any particular surrounding
  field. Across **all** occurrences of $V$ there are
  only $O(h+1)$ possible starts. To see this, take the
  earliest possible one, $s$. From $s$ to the end of
  $V$ the word agrees with the start of $t$. Every later
  possible start is in this same string. In the opening
  part of $t$ there is no $FF$ and no relation reset.
  After more than $h+1$ retained tokens there, the
  index is necessarily $*$ for every preceding state.
  At most the very first retained token could have
  completed an incoming $FF$. The first $h+1$ retained
  tokens and their intervening spelling have length
  $O(h+1)$. In the fixed base and the closing portion
  there is no multiplication tag, while a match must
  have a multiplication tag within its first bounded
  number of tokens. This leaves only a bounded number
  of possible starts near the end of $V$ there. This
  argument also covers a node lying entirely in a
  short prefix of $t$.

Make a node for each output actually used. For a join
choose a representative occurrence producing this
output and concatenate its two child outputs. This
is valid because the replacement is assigned to token
positions, so no extra gluing rule is needed at a cut.
The count can also be performed on whole edit annotations
before taking the output strings. Leaves and bypasses of
empty strings cost a bounded number of rules. The original
DAG order is preserved. No claim that a finite automaton
alone recognizes the long word $t$ is needed.

Use fresh definitions and the packed inference order.
Identifiers and premise references have width
$O(\log(k+2)+\log(h+2))$. If a concrete instance
explicitly includes its term field, the matching edited
term is produced by the same construction on that field.
For implicit witnesses no term is printed. All these
charges fit the bound in the opening statement.

Finally append the fixed proof of $\Box Q$. Extract the
inner $w$ once by [one literal substring cut](SHORT-SENTENCE-LOWER-BOUNDS.md#1-linear-substring-extraction-with-paid-identifiers)
in the original spelling, retaining the necessary string
definitions. Use (2) and equality in the **fixed**
provability template to derive the edited antecedent from
$\Box Q$. A fixed equality-substitution derivation with
a term parameter suffices because the template is fixed.
MP with the edited last formula proves $P$. This proves
(1).

## 4. Consequences and limits

For any proposed sequence with $\ell(P)/\rho(P)\to\infty$,
$\rho(P)=\ell(D(P))$, for every fixed $h\ge h_0$ and $d$
eventually **every** reflection proof of length at most
$d\rho(P)$ fails this test. This follows from (1) with
fixed constants. The test can be run on a pruned proof,
so gratuitously appending unused axioms with newly
formed quotations does not force an obstruction.
The test permits arbitrary nesting and expansion in
propositional axioms.

Here is a real obstruction to a naive proof that every
substitution commutes. Take an atom $F(x)$ formed from
$t=0$ by replacing its numeral's innermost zero leaf
by a variable $x$. In the instantiation with $r=0$ the
output has a newly formed $t$ at index zero. The
unedited antecedent still contains that variable.
The edit need not be an instance with the same
substitution. In fact the outer multiplication in
the unary or addition wrapper has become addition,
and substitution at the variable cannot make that
change. This example is an instance test, not a
lower bound for the shortest reflection proof of
any target.

For a matching restricted comparison fix $d\ge1$ and
let $R_{h,d}(k,n)$ be the maximum of the **unrestricted**
$\rho(P)$ over $|P|\le n,\rho(P)\le k$ admitting a
successful proof of length at most $d\rho(P)$. Write
$F_{h,d}$ for the maximum of $\ell(P)$ on the same class,
using zero for empty maxima. For sufficiently large fixed
$d$ and fixed $h\ge h_0$,
\[
                        F_{h,d}(k,n)=\Theta_{h,d}(R_{h,d}(k,n))
\]
jointly for large $k,n$. Indeed the upper comparison is
(1). For the lower one, the
[counting and weakening argument](README.md#what-the-last-available-reflection-length-tells-us)
applies after checking its counting family survives.
Take $2^b$ distinct tautologies $A\to A$ with $A$ a
closed equality on binary data of $b$ bits. They have
$O(b+1)$ literal characters and their reflection instances
are plain propositional tautologies of length $O(b+1)$.
Their one-line proofs pass our test. Among these targets
one can force **both** $\ell(P)$ and $\rho(P)$ to be
at least $c_0 b$ for a fixed small $c_0>0$ by excluding
two sets of at most $\sum_{j<c_0 b}|\Sigma|^j$ distinct
conclusions. Choose $d$ large enough to cover that
one-line cost relative to $c_0 b$. Taking $b$ a small
constant times $\min(k,n)$ gives the required counting
bound. If $n$ is small relative to $R_{h,d}$, apply
ordinary weakening at a maximizing target exactly as
in the cited argument. That inequality compares the
**unrestricted** minima and requires no success of
the weakening file. This proves the lower comparison.
No bound for the failing files or joint asymptotic
for unrestricted $F$ follows here.

## 5. Verification

A separate AI context checked the two-digit edit and
the pending-match argument with a bounded left guard.
The filtered-index version and the links for
substitutions are given explicitly above.
Run `python -B verify_quotation_edit.py` to check the
finite term, local-index and substitution identities.
The tests use a token-level arithmetic grammar. They checked
1,016 closed edits, 3,455 partial matches and 21,822 legal
colourings, including 10,661 changed substitution images.
They
do not generate full PA proof files or certify the
unbounded proof-length comparison by computation.
