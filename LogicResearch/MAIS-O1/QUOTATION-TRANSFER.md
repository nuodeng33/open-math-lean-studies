# O1 — transferring the reflection budget across quotation schemes

Keep the **same** written Enderton system, formula alphabet, numeral
constructors and rules for literal abbreviations. For $i=0,1$ fix a
formula numbering $c_i$ and an unbounded provability formula $B_i(x)$.
Write
\[
 R_i(P)=(B_i(\overline{c_i(P)})\to P),\qquad
 r_i(P)=\ell(R_i(P)),\qquad
 F_i(k,n)=\max\{\ell(P): |P|\le n,\ r_i(P)\le k\}.
\]
The bars here are literal canonical binary numerals. In particular
$\ell(P)$ has exactly the same meaning on the two sides.

**Theorem.** Suppose the following two conditions hold.

1. There is a fixed PA formula $T(y,z)$ and a fixed PA proof of
   \[
         T(y,z)\ \land\ B_0(y)\ \longrightarrow\ B_1(z).       \tag{1}
   \]
   A guard $S(y)$ in (1) is allowed if PA proves
   $B_0(y)\to S(y)$. For example the auxiliary predicate can
   include sentencehood in its definition.
2. Given a straight-line string grammar of $m$ rules for the
   literal sentence $P$, there are literal abbreviation definitions
   for both canonical numerals and a proof of
   $T(\overline{c_0(P)},\overline{c_1(P)})$, of total written
   length $O((m+1)\log(m+2))$ including the definitions. Use
   $O(m+1)$ references and names at ambient logarithmic cost,
   with all new names fresh.
   Section 2 gives a sufficient finite-state condition.

Then for a fixed constant $C$,
\[
   r_0(P)\le C(r_1(P)+1),\qquad
   F_1(k,n)\le F_0(C(k+1),n).                                  \tag{2}
\]
The comparison of reflection lengths applies whenever the right
side is finite. For the maximum, assume as usual that the eligible
sentences are provable, which follows already from the conversion
if Löb's rule holds for $B_0$. If (1) holds in both directions
under $T$ then (2) holds in both directions after an adjustment
of $C$. There is **no** rescaling of $n$.

In particular the [signed-suffix bound](SIGNED-SUFFIX-BOUND.md)
under its implementation assumptions for just the **auxiliary**
aligned system gives
\[
      F_1(k,n)=O\big((k+2)^{79/40}\log^{41/40}(k+4)\big)
\]
uniformly in $n$. One needs no formalized Löb theorem or converse
translation for $B_1$ in this upper-bound argument. The transfer
itself does not require the finite-slot verification hypotheses
of that bound.

## 1. The direction of the translation

Start with an actual $k$-character proof of $R_1(P)$. Keep the
file, and [extract the consequent](SHORT-SENTENCE-LOWER-BOUNDS.md)
at linear additional cost. Pack the resulting spelling by
[the raw dictionary lemma](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md)
to obtain $m=O((k+2)/\log(k+2))$ rules. Use condition 2 and a
fixed specialization of (1) to derive
\[
             B_0(\overline{c_0(P)})\to B_1(\overline{c_1(P)}).
\]
Implication composition with the original line yields $R_0(P)$.
The reconstructed right-hand numeral expands to exactly the one
already in the file. This is literal identity in the checker. We
need no arithmetic theorem identifying the text of that old field
and no internalization of the proof of $T$.

All new formula fields use a constant number of references at
each template application. There are $O(k+1)$ existing names
and line numbers. Choose the new names in an unused portion of
a polynomial-size pool, with references of $O(\log(k+2))$
characters. In condition 2 we use $m$ padded to the displayed
bound, or charge its $O(m+1)$ short references at the ambient
logarithmic cost. With literal macros for the extracted $P$,
the total cost including the old proof is $O(k+1)$. Taking
minima and then maxima proves (2).

This extends the
[same-code predicate comparison](SHORT-SENTENCE-LOWER-BOUNDS.md#2-robustness-under-a-change-of-provably-equivalent-proof-predicates).
In particular the logical direction in (1) goes from the
auxiliary predicate to the target. It induces the **opposite**
direction on proofs of reflection. No representability class,
totality theorem or uniqueness theorem for $T$ is needed.

## 2. Finite-state production of the numeral bits

A sufficient instance is the following. Take an auxiliary aligned
code $y$ of a literal word $w$. Use its fixed-width blocks and
leading marker. A fixed real-time transducer consumes one character
per transition and emits a bounded binary string, possibly empty.
Allow nondeterminism, initial and accepting states, and fixed
endpoint words. Suppose on every well-formed sentence there is
an accepting run, and all accepting runs give the same word of
canonical binary digits for $z=c_1(w)$. Use as $T$ the relation
that an accepting run on the word coded by $y$ gives canonical
digits of $z$. Use the direct PA definitions by finite runs
and positional value. Condition (1) remains a separate check on
the actual predicates. Neither functionality off the language
of sentences nor prefix-freeness of individual emissions is used.

For every input rule $X$ and state pair $(s,t)$ admitting a run,
retain one output root $O(X,s,t)$ and a witness of the choice.
At a terminal choose a realizing transition, and at an empty
rule use matching states and empty output. At a concatenation
$X=UV$ choose a middle state $p$ and concatenate
\[
               O(U,s,p)\ O(V,p,t).
\]
An actual run supplies a possible middle state. Replacing either
child by the retained run still realizes the prescribed endpoints.
Induction gives the existence of the requested roots. No uniqueness
of a subrun is required. Functionality for the actual complete
input suffices to identify the selected accepting output externally.
There are $O(m)$ rules and choices with a constant depending on
the machine. This handles nonuniform bit lengths and both left
and right boundary requirements expressed by finite control.

Here is the arithmetic charge. Give each literal input and output
root its marked positional code term, length, radix power and
unmarked value as in
[the affine certificate](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md).
In PA use the graph of a run from $s$ to $t$ on an input word
with a given output word. Its composition implication on two
concatenations is a fixed theorem, proved by appending finite
runs with the second run's two offsets shifted by the lengths of
the first input and output. End states coincide by the premise.
There are finitely many terminal facts. Thus one instantiation
per retained pair, with its two children and the code-concatenation
identities, verifies existence of a run at the stated output code.
This argument does not print an expanded run as a numeral.

For the binary words check canonical leading digits by a finite
flag (empty, single zero, longer initial zero, initial one).
Allow the actual zero convention of the calculus. For each rule
the single-hole arithmetic context for bit word $b$ represents
$x\mapsto 2^{|b|}x+\operatorname{val}_2(b)$. Its prefix and
suffix use two literal macros. On concatenation the second
context surrounds the first. The fixed composition and arithmetic
proof at each rule gives the identity with the value of the word.
Handle the initial bit separately if the numeral constructor
starts at one. Thus the closed term at the root **is** the
canonical spelling after expansion and its equality to the
value term has a short proof. Do this also for the aligned
marker plus input blocks. The power-of-two block recurrence
identifies the aligned literal word code with this numeral.
Substitute these equalities in the run relation to obtain the
required instance of $T$. There are $O(m+1)$ such constant-size
templates, charged $O(\log(m+2))$ per reference.

The same argument permits a fixed number of successive machines
functional on their actual inputs. A reversal between stages
uses the reversed child order with the fixed arithmetic reversal
identity for concatenation. A relation existentially quantifying
the intermediate word codes can use the existing closed code terms
as witnesses. Alternatively, two different output numberings can
be certified from one common literal grammar, with a common input
word existentially quantified in the bridge. In either extension
one must still establish (1) for the chosen relation.

For a concrete example, take distinct fixed-width blocks of
length $d$ for the characters. After a leading one, emit each
block followed by a padding zero precisely when the **next**
character belongs to a specified set. To make the padding
decodable, include one flag before the padding telling whether
it is present. The transducer guesses the flag, checks the
previous guess on the next input and accepts only a zero
last flag. The block and flag lengths determine the decoding
uniquely even on arbitrary strings in the image. Both inverse
identities on accepted runs follow in PA by induction on
the characters. An ordinary literal checker with these codes
can therefore use the same expanded proof witnesses as the
aligned checker, with no change to their record grammar.

## 3. Where a radix still matters

The [A1 conventions](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A1/MAIS-A1.tex#L104-L119)
describe the base of **proof-file** codes and separately fix a
standard numbering of formulas. To verify (1) for the natural
checker, let $B_0$ assert the existence of an ordinary expanded
proof of a sentence with aligned code $y$. Given a run linking
this sentence to $z$, write the ordinary records as literal
records with no definitions. Encode that file in the prescribed
file radix. The primitive-recursive construction and its
verification by induction on the sequence of records constitute
a fixed PA theorem for the direct checker. This step is
existential. A growing ground proof of the binary spelling
of that file number is unnecessary. With an arbitrary extensionally
correct formula for the checker the PA implication must still
be justified separately.

For contrast, suppose the **formula** code itself is the marked
base-$a$ number $a^{|w|}+\operatorname{val}_a(w)$ with integer
$a\ge2$ not a power of two. No machine of the single-stage
kind above produces the canonical binary digits on all sentences.
Take a fixed closed sentence and surround it by $n$ negations.
The literal string has the form $U^n V W^n$ with $d=|U|+|W|>0$.
Take one accepting run for $n$ greater than the number of states.
In each nonempty repeated block there is a loop between two
copy boundaries. Repeat these loops in suitable multiples to
add $b>0$ copies on each nonempty side, taking a common multiple
of the periods. This can be iterated arbitrarily. Along this
progression the accepted output length increases by a fixed
integer per increment of $b$ negations. Functionality forces it
to equal $(nd+|V|)\log_2 a+O(1)$ at every term. Dividing by
the progression index forces $bd\log_2 a$ to be an integer,
impossible by unique factorization. This excludes this specific
finite-state route only. It gives no lower bound on the length
of a PA proof of cross-base numerical equality.

## 4. Checks

Run `python -B verify_quotation_transfer.py`. The replay
compares 6,211 state-pair roots for the guessed flag example to
literal encoding and decoding. It also checks 488 exact digit
positions at nesting depth $2^{256}$ using 519 input rules and
2,076 output rules.
It does not compile the arithmetic proof, check an arbitrary
Bew implementation, or close the exponent gap in O1.
