# O1 — one editable digit and an unbounded family of proof codes

Use the [operation links](OPERATION-LINKS.md), their
fully parenthesized arithmetic syntax, and the original
charged calculus with Gen on proved lines. In particular
**open** theorem lines are allowed. The digit multipliers
have literal coefficient $SS0$. Write
$D(P)=(\Box P\to P)$ and $t=\ulcorner P\urcorner$ for
the actual numeral in its fixed provability template.
Take direct marked positional **formula** codes
$C(w)=a^{|w|}+\operatorname{val}_a(w)$, $a\ge2$.
The formula radix need not be a power of two.

Assume the [natural checker conventions](AXIOM-NOTICING-CRITERION.md#1-precise-statement),
in particular PA-provable equivalence of unbounded
provability on sentence codes to ordinary derivability
and the fixed primitive recursive syntactic constructors.
We use ordinary equality laws and numeralwise verification
of fixed proofs. The only additional use of syntax in PA
is made explicit in §1. There is no bound on the expanded
lengths of the propositional axioms or the induction
formulas in the supplied proof.

**Theorem.** Fix a positive integer $b$ and fixed
compression parameters as in §3. Suppose a $k$-character
file proves $D(P)$. Either of the following successful
assignments in the link test of §2 suffices for
$\ell(P)=O(k+1)$.

1. At **one** position $i<b$ in every designated
   $t$, counting binary digits from the outside starting
   at zero, change $2z$ to $x+z$ with a common fresh
   variable $x$. Leave the rest of the final formula
   unchanged, including the remaining digits.
2. Mark any common nonempty subset of the first $b$
   positions which are digits one. At each of them
   replace the digit's successor $S(z)$ by $(Sx)+z$.
   For the spelling $(2z)+S0$ make the replacement on
   the $S$ of $S0$. Again leave everything else in the
   final formula unchanged. **Repeated linked positions
   in this subset are allowed.**

Other proof lines use the associated linked edits. The
first case needs no second operation to erase a long
inner argument. In the second case multiple changed
successors contribute jointly. Both use an unbounded
arithmetic progression of possible values in place of
the fixed numerical assignment of the earlier proof.

## 1. Arithmetic progressions containing proof codes

Here is the fact needed about each **fixed** modulus
$M\ge1$ and residue $r$, $0\le r<M$. In the following
alternative, $\operatorname{Prov}$ uses the original
unbounded proof predicate.

* PA has a fixed proof of
  \[
    \forall y\,\exists c\ \big(c\ge y\ \land\
           c\equiv r\pmod M\ \land\ \operatorname{Prov}(c)\big).       \tag{1}
  \]
* Or the provable sentences whose codes are in this
  class have uniformly bounded syntax tree size,
  counting a variable name as a single label.

This is an external alternative. We do not ask PA
to decide which branch applies. We only need it for
a fixed finite set of moduli.

Write $M=de$, where every prime of $d$ divides $a$
and $\gcd(a,e)=1$. Fix $h\ge0$ with $d\mid a^h$.
Suppose there is a theorem $Q$ in this class with a
term leaf ending at least $h$ characters before the
end of its formula. Fix $Q$, that leaf, and an actual
proof once for this class. Around the leaf term $z$
iterate the one-hole term context $z\mapsto z+0$.
Its literal left and right strings are $L,R$.
For the fixed cut $Q=U z V$ the new formula is
\[
                         Q_n=U L^n z R^n V.
\]
The last $h$ characters do not change, which preserves
the residue modulo $d$. Appending a word $W$ acts on
a running value modulo $e$ by
$u\mapsto a^{|W|}u+\operatorname{val}_a(W)$. This is
a permutation, including the trivial modulus.
Take a common positive multiple $p$ of the orders
of the two permutations for $L,R$. At $n=pj$ each
inserted block acts by the identity modulo $e$.
Starting the running code at one proves preservation
of the entire residue. The lengths grow at least
linearly in $j$ and thus so do the marked codes.

For clarity, PA proves the required instance of this
argument with $j$ a variable. Use the fixed word
concatenation and power recurrences and induction on
$j$, with the finite period identities supplied by
constant computations. Induct on the number of
insertions to construct an ordinary proof of the
equality of the filled term and the original leaf,
using $s+0=s$ with $s$ the preceding filled term.
The enclosing term and formula path is fixed. Use
term congruence and first the open atomic equivalence
at this path, then lift through each connective and
binder by propositional rules and Gen with distribution.
This works on open intermediate formulas even when
the leaf variable is bound higher up. There is no
free substitution of a term across its binder in this
argument. Applying the resulting implication to the
fixed proof of $Q$ gives ordinary derivability of $Q_n$.
All the constructions are primitive recursive on the
coded strings and proofs. Their verification uses the
fixed syntactic laws and induction just described,
not an assertion of uniform soundness. The formulas
remain sentences. Applying the unbounded predicate
equivalence gives (1), for example by choosing $j=y+1$.

If no such theorem exists, even the first term leaf
of every theorem in the class ends within the last
$h$ characters. All tree nodes opened before the
first term leaf are ancestors of it. Each contributes
a separate closing token after this leaf. All later
nodes also use characters there. Thus the number
of nodes is bounded in terms of $h$, although the
length of an individual variable name need not be
bounded. This proves the alternative.

In this second branch any such provable $P$ extracted
from the original last line has $\ell(P)=O_M(k+1)$
directly. There are finitely many formula tree shapes
including equality patterns of variable names and
ignoring their specific names. For every provable shape
fix one actual proof of one representative. Rename its
finitely many variables injectively to match $P$,
using spare names for the other variables of the
proof. The finite renaming extends to a permutation
of all names. It preserves every axiom and rule
including free-for tests, and can use the ordinary
expanded representative proof. The required concrete
names in $P$ are obtained by a bounded number of
[substring cuts](SHORT-SENTENCE-LOWER-BOUNDS.md#1-linear-substring-extraction-with-paid-identifiers).
The initial extraction and all references cost $O_M(k+1)$.
The theoremhood needed here follows by qualitative Löb
from the original hypothesis. If a transformation algorithm
is desired, one can dovetail a proof search for (1) and a
search for a proved representative of the given shape.
For a uniform cost bound when the first branch holds,
run the searches in a fixed enumeration order, testing
shapes up to name permutation. The first search then
terminates in constant enumeration length for this class.
In the other branch only finitely many shape queries
are relevant. No search time enters proof length.

## 2. A parameter in a reflected antecedent

Use a variable $x$ absent from the entire expanded
proof, the term fields and the fixed auxiliary templates.
It can have $O(\log(k+2))$ characters with the usual
delimited binary names. Indeed, the packed grammar has
$O(k+1)$ nodes. In any one node expansion every factor
of length $d\ge2$ crosses some lowest join and is
specified by that join and its cut inside the factor.
Over the whole grammar there are $O((k+1)d)$ such
factors. There are more candidate names at an appropriate
logarithmic length by binary naming. The same argument
works by counting distinct delimited name tokens.
In the appended fixed proofs any bound variables can
be chosen apart from $x$.

For case 1 use [the operation graph](OPERATION-LINKS.md#2-testing-links-between-operations)
with just the unchanged action and the replacement of
$2\cdot z$ by $x+z$. For case 2 take successor occurrences
as vertices with the same copy, substitution, equality
and template rules. Freeze fixed successor nodes of PA
axioms, in particular the **prescribed** $S$ of the
induction step insertion $S y$ at every inserted copy.
A head in a substituted term otherwise needs just one
common action across its copies. The new successor
action is $S(z)\mapsto (Sx)+z$. Fix the final prescriptions
of the theorem. Test consistency on connected components
including any added compression links. Use either action
where unconstrained, for example unchanged.

All variable occurrences of the old terms are retained
and edits introduce only $x$. No old binder binds $x$.
Hence the old free-substitution sites survive, and $x$
cannot cause capture, including inside inserted terms.
The original free-for conditions and vacuity tests on
old names are preserved. A variable equality replacement
uses the old occurrences. In the new terms the extra
$x$ is different from either variable of that replacement.
Identity of all copies required by each schema is enforced
as before. In particular induction now has an extra
parameter, permitted by full PA induction. When a version
writes prescribed universal closures, use the open
schema with the original generalization prefix as
permitted here. MP and Gen give the actual transformed
theorem, with conclusion
\[
                      \operatorname{Prov}(f(x))\to P .          \tag{2}
\]
The same $f$ occurs in each designated slot.

In case 1 put $M=2^i$ and
$\nu=\#P\bmod 2^{i+1}$. With $z$ the unchanged inner
argument the actual new term has value
\[
                       f(x)=M(x+z)+\nu .
\]
The bit wrapper at position $i$ is included in $\nu$.
This identity uses only a bounded number of outer
constructors and holds uniformly in the inner argument.
Take $r=\nu\bmod M$. From (1) at $y=Mz+\nu$, PA
obtains $\exists x\,\operatorname{Prov}(f(x))$ by
division of the nonnegative difference by $M$.
In case 2 let $J$ be the chosen subset. Then
\[
             M=\sum_{i\in J}2^i>0,\qquad f(x)=t+Mx .
\]
Each edited digit operation adds $x$ at its own place,
and every multiplication by two survives. Again a
fixed identity with a term argument for the untouched
tail suffices. Use (1) at $y=t$ in the class
$r=\#P\bmod M$, after proving $t\equiv r\bmod M$
as in §3. In either case generalize (2) on $x$, use
the existential, and derive $P$. There is no need to
print a value witnessing the existential, even in a
checker that prices terms of universal instantiations.

## 3. The charges

Use the same occurrence price as
[the two-head proof](OPERATION-LINKS.md#3-pricing-a-successful-test):
after token packing, $V$ is the number of input nodes
plus the sum of numbers of different edited outputs
at those nodes. The new variable is defined once as
a shared literal string. The field transformation costs
$O(V\log(V+2))$. Use the earlier bounded local indices
and a fixed number of opening tests for linear cost.
In the successor case require an edited site to pass
at least one test. For the successor outside a digit
multiplier, the tested opening begins with that $S$
**immediately followed by a multiplication** and its
literal left operand $2$, then continues through digit
openings as desired. Thus the pending-start argument
still counts only $O(h+1)$ possible starts per test
at index bound $h$, since after the first successor
every further possible start in the matching initial
segment is followed by a distinct retained binary
token, apart from the last position. For the addition
spelling a digit's right operand $S0$ may instead be
tested by that fixed short pattern. Where a classification
is too coarse one must keep the occurrence charge or
recognize failure of the test. All cost constants in
the linear result may depend on $b,h$ and the fixed
number of tests. Every allowance for additional
links is subject to the consistency check in §2.

To prove the residue used in case 2, extract $t$ by
one literal cut in the original last field. Read off
the binary digits by the finite scan of the numeral's
opening, reversing the resulting sequence to get
evaluation order. At each binary grammar node for
these digits, keep the two literal halves of its
Horner context and the two residues $A,B$ of its
affine map $z\mapsto Az+B$ modulo the fixed $M$.
A fixed PA statement per node gives the congruence
of that context on arbitrary inputs. At a join use
the context substitutions, the two child congruences,
multiplication and addition modulo $M$, and the
constant arithmetic for the new residues. At a leaf
use the digit formula. At the root fill the literal
base. This is the [affine context calculation](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md#2-linear-proof-of-arithmetic-identities-for-a-whole-compressed-string-grammar)
in a fixed finite ring. The actual filled spelling
is $t$ by construction, so no PA proof of the
external scan or of a radix conversion is needed.
For $M=1$ the congruence is immediate. A bounded
number of other cuts gives the required tails and
the literal $P$. A constant number of fixed proof
templates using these named terms and formulas
suffices beyond this $O(k+1)$ residue proof. This
establishes the theorem.

## 4. What failure would entail

For any fixed bounds in the theorem and any constant
factor on the shortest reflection length, a sequence
with unbounded ratio tending to infinity must
eventually have **no** compatible single-site edit
of case 1 on any such file. Nor can a nonempty
collection of digit-one successors be linked only
to freely editable sites and to the same collection
across all final copies. To test the latter version
one can additionally link each candidate position
to all its corresponding designated copies, freeze
the other final sites, and ask whether any candidate
component is free of a frozen vertex. Edit just that
component. The argument permits a single component
covering many digits, without requiring two distinct
free components in a common prefix.

An operation copied from a fixed axiom or linked
to a frozen occurrence can still prevent this method.
No general upper bound for such proofs is shown.
Run `python -B verify_progression_edit.py` for
finite checks of the arithmetic and syntactic identities.
It tested 1,239 period and suffix calculations, 1,600
single-operation edits and 2,295 successor sets, including
1,455 with several edited positions.
The period and finite-shape arguments received a
separate AI review. The replay does not construct full
PA proofs or verify the implementation of the checker.
