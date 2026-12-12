# O1 — literal formula outputs for the paired jobs

Use the [finite-slot hypotheses](NEAR-QUADRATIC-CONVERSION.md#1-statement-and-implementation)
and the [reduction to independent suffix pairs](INDEPENDENT-SUFFIX-PAIRS.md).
In particular the file model permits acyclic string
abbreviations for **fragments** of formulas, uses fully
parenthesized prefix spelling and charges the actual file
length of an Enderton propositional tautology. The argument
uses this last feature twice, for totality of a small number
of output slots and for the one-row test. All large Boolean
expressions below are literal formulas **in the proof**.
They need no sequence of arithmetic gate values at their
internal nodes.

**Result.** Take the actual paired jobs of the independent
reduction, including the free, ordinary and stripped
batches. Suppose the two already aligned words of each
job, with their event labels, payloads and first-side flips,
are available as roots of ordinary binary concatenation
grammars with $g$ rules in total. The two grammars can
be unrelated. Then, with $L=\log_2(m+2)$, the aligned
proof charge for this witness is
\[
                   O(m^{79/40} L^3+(g+m)L).                  \tag{1}
\]
Use the best of this and the earlier bounds. We can assume
$g\le m^2$ when using (1), so all identifiers have length
$O(L)$. This gives a power saving whenever $g$ has a fixed
power saving over quadratic. There is no bound on the
number of flips, number of labels per job, alignment
lengths, or size of an ordinary grammar spelling the
**paired** word.

The condition can be relaxed to covers in §4. The result
does not establish a small bounded-fan-in circuit for these
outputs. It bypasses a circuit requirement by using
available syntax in the proof language.

## 1. A finite list of literal formulas

Consider the [simultaneous recurrence test](INDEPENDENT-SUFFIX-PAIRS.md#2-checking-simultaneous-recurrences)
on two arbitrary vectors $x,z$. Let $\Phi_i(x,z)$, for
$0\le i<q=O(m)$, be actual propositional formulas
over the **same literal** arithmetic input-bit tests,
with $z$ the candidate vector of answers. Constants are
a tautology and its negation. Suppose the strings of these
formulas are supplied by a joint grammar of $G$ charged
units, counting references to the appropriate bit tests.
Each can be a formula of exponential expanded length.
The only growing arithmetic indices in the bit tests
are supplied by the usual closed index macros. Any
auxiliary input ports will be dealt with below.

Use a fresh vector $w$ and the actual formula
\[
       \mathcal G(x,z,w)=
         \bigwedge_{i<q}(\mathrm{bit}(w,i)\leftrightarrow
                                                \Phi_i(x,z)).
\]
The displayed conjunction denotes a particular expanded
Boolean expression with an incremental prefix definition.
Use a fixed Boolean spelling in negation and implication,
referring to completed formula macros when an operand
occurs twice. This costs $O(G+q)$ units.

Here are details of the PA interface. Choose a bit-vector
code with the usual prefix, append and projection laws in
the finite-slot hypotheses. Write $\mathcal G_j$ for the
first $j$ conjuncts. Derive in order the existence of
a $j$-bit vector satisfying $\mathcal G_j$, starting with
the empty vector. In the successor step append one if
$\Phi_j(x,z)$ and zero otherwise, by the two instances
of the append theorem and excluded middle for this actual
formula. To preserve the earlier conjuncts one needs
a short transfer proof, since the vector code has changed.
For two fixed distinct vector variables $w,w'$ build
simultaneously the conjunction of bit equivalences below
$j$. A single additional projection follows from the
arithmetic agreement below $j+1$ and the fixed bound
on its index. Use the preceding agreement implication
for the remaining prefix. Thus the implication from
arithmetic agreement below $j$ to the entire propositional
conjunction costs a bounded number of records per new
index in the sequence. Transfer $\mathcal G_j$ by one
literal tautology on that conjunction. The append laws
supply agreement below $j$ independently of the appended
bit. A fixed pool of variable names suffices for these
instances, with a constant number of copies of the
prefix macros. Equivalently use prefix codes with a
canonical zero extension and the same agreement argument.

In the other direction, the conjunction of matching bit
equivalences follows from two instances of the graph by
a literal tautology. Collect the arithmetic agreement
below $j+1$ from agreement below $j$ and the new bit
equivalence, again using one fixed proof step per index.
Bit extensionality gives uniqueness for canonical vectors. Neither step invokes a uniform
truth predicate for arbitrary PA formulas or an arithmetic
evaluator for the compressed strings. All substitutions
respect capture by choosing the vector variables outside
the bit-test templates' bound-variable pools. Use separate
fixed copies for the finitely many variable choices needed
by the final arithmetic implications.

## 2. Using the list in the arithmetic proof

In the one-row implication use the literal $\mathcal G$
and the same arbitrary arithmetic input and candidate
vectors as in the independent reduction. The selected
output of $w$ is compared with the verified local
right side on $x,z$. In the propositional test every
satisfying assignment to the hypotheses evaluates
$\Phi_i$ in the ordinary propositional sense. Hence
correct external construction of these formulas
suffices to make this an Enderton tautology. The
guarded numerical and structural subcalls still have
to be total on the indicated arithmetic inputs. They
are exactly the calls for a single original row, with
their previous cost $O(m^{79/40}L^2)$ units. Thus PA
proves the output of $\mathcal G$ obeys the local rule
at every index. As before use one run fixed before
generalizing over the index.

For clarity on the use of induction, the PA assertion
that the original finite triangular arithmetic rules
have a solution involves only the **original** local
rules. Use finite-prefix recursion on those rules, or
their actual syntactic evaluation. For any such solution
$z$ apply §1 to obtain $w$. The verified local identities
give bitwise equality of $w$ with $z$. One can therefore
use both $\mathcal G$ and this bitwise equality as
hypotheses in the final all-input tautology test.
They hold jointly in PA for each allowed input. Conversely
an external assignment satisfying all the guarded laws
and the solution equations has the actual answers by
induction on the indices. All finite vector output
equivalences can be collected by the agreement argument
of §1. This use of $\mathcal G$ does not require a fixed
arithmetic algorithm taking descriptions of the compressed
formulas as input and evaluating them. The general
arithmetic recurrences keep their original coded syntax.

A bounded number of literal output layers and ordinary
bit-circuit layers can be interleaved in dependency order.
Use the preceding vector's projection tests as atoms in
the next layer, keeping all run laws for the final
implication. This also accommodates bottom rules, ports
wired to input literals and selections between modes.
Each layer must have the indicated totality, and there
is no unrestricted recursion through a candidate answer.

## 3. Paired decision formulas

Here is an explicit string implementation. Use the
prefix tokens `(I` for implication and `(N` for negation,
with a common closing token `)`. Display letters stand
for formulas, including $T$ a fixed tautology and
$F=\neg T$. For a pair of letters let $P,Q$ be the
first activation conjoined with the tests for payload
one and zero respectively, and $R_1,R_0$ the same on
the second side. The payload tests are static. Put
$X=\neg v$ if the first flip is one, otherwise $X=T\to v$.
The desired map of the inner bit $v$ is
\[
 Y=(X\to R_0)\to R_1,\qquad
               (\neg P)\to\neg((\neg Q)\to\neg Y).           \tag{2}
\]
This equals $P\lor(\neg Q\land Y)$, with
$Y=R_1\lor(X\land\neg R_0)$. A first hit wins even
on a tie. A second hit also bypasses the current flip.
Only a miss at this position uses the flipped or
unchanged continuation.

The opening part of (2) includes $P,Q$, all operation
tokens along the path and the complete antecedent $T$
when the flip is zero. In order the path operations are
implication, negation, implication, negation, implication,
implication, and **one** more operation for $X$.
The closing string is the same pattern for either flip:
close $X$, append $R_0$ and close the inner implication,
append $R_1$ and close the outer implication, then give
four closes. All first-side information is in the opening
string and all second-side information is in the closing
string. Any fixed arity punctuation is included at the
same boundaries under the prefix convention.

Map the first word by its opening homomorphism. Reverse
the second word by reversing the order of children at
each grammar join and map its letters to the closing
strings, without reversing the letters' own code.
Concatenate the first image, $F$, and the second image.
Induction from the inside out proves that this is
a formula, giving the required value on each assignment,
including the full flip parity on a miss. For the hit
flag use the same construction with all flips zero
and all payloads one. The empty pair returns two false
bits. All terminal images take boundedly many references
to the same input-bit macros. The nonterminal images
use a constant number of rules per original rule. Thus
this list costs $O(g+m)$ units in total. In particular
no printed formula asserts that two input lengths match.
Equal lengths are used externally in constructing an
actual well-formed proof file.

Combine §§1–2 with the original one-row tests and aligned
quotation charge. Multiplication by $O(L)$ for the
identifier namespace yields (1).

## 4. Several pieces and a cost criterion

A sufficient condition for (1) is more flexible than
supplying the aligned streams exactly. For each job
keep a static ordered list of $p_i$ disjoint windows
covering the first occurrence of every possible label
in the merge. An always-active label is included as
needed. Both sides of each window must have ordinary
grammars as above. Use $g$ for the joint size of their
grammars plus the sum of all $p_i$. No physical-coordinate
cost for placing the windows is needed in this test.

Use (2) and its hit version on each window. Correct the
value with the original first-side parity before the
window, a static bit. An ordinary Boolean selection of
the first hitting window and the static whole parity
on a miss now suffices. This costs $O(g+m)$ units
even when there are more than $O(m)$ windows. One may
incorporate the selection in the literal formulas, with
one reference to the next selection in a nested choice
and separate macros for the two outputs of each window.
There are still only $O(m)$ final slots. Unused repeats
cannot decide the result. A first occurrence covered
because of a simultaneous pair keeps both original
letters in its window.

One can also supply **different** paired words with
the very same job functions on every activation vector.
For example retain only first events, use the corrected
payloads and turn off all flips, with a separate miss
constant and a blank second side. Thus small joint
ordinary grammars of these corrected lists also suffice.
The external tautology uses functional equality on the
independent inputs and the verified arithmetic tests
still concern the **original** streams. No claims about
the spelling of the new words have to be inserted as
unproved arithmetic hypotheses.

This last option is important when a literal cutting
construction is expensive. The [simultaneous cut bound](TIGHT-JOINT-CUT-OBSTRUCTION.md)
rules out a general power saving by just supplying the
literal pieces of arbitrary cuts. We have not proved
that every family has small equivalent words, or that
the other conditions above hold without restriction.
The conditional estimate does not determine the joint
growth of the original overhead.

## 5. Verification

Independent AI review checked the graph transfer and
totality on independent inputs, the order of operations
in (2) and separate reversal of the closing grammar.
The [finite replay](verify_literal_pair_formulas.py) builds
and parses the actual prefix strings with single-token
bit placeholders. Run `python -B verify_literal_pair_formulas.py`.
It checked 1,024 local maps, 6,720 merged decisions
including 349 misses, and omitted 1,335 windows containing
no first label. It does not implement the arithmetic proof
templates or check complete PA files.
