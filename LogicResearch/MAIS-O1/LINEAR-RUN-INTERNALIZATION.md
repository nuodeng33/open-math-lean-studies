# O1 — linear written cost for an accepting computation

This note concerns a fixed machine evaluated on a literal
input. In particular, it does not assume any fast algorithm
for checking an arbitrary compressed Enderton proof.
Use the original [A1 conventions](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A1/MAIS-A1.tex)
for binary numerals, nested string abbreviations, and
written Hilbert proofs.

**Run lemma.** For every fixed deterministic multitape
Turing machine $M$ choose a fixed arithmetic acceptance
formula $\mathrm{Acc}_M$. If the input has $l$ bits and
an accepting run takes $T$ steps, its numeral instance
has a PA proof of written length
\[
                             O_M(1+l+T).                     \tag{1}
\]
Rejection similarly gives a proof of negated acceptance.
The statement also holds for the existence of an accepting
branch of a fixed nondeterministic machine, without the
rejection assertion. A fixed PA-provable equivalence of
the acceptance predicate with another formula in the
same inputs transfers the bound. The constant can depend
on that equivalence. In particular the result needs no
bounded internal necessitation principle.

## 1. Stacks, open tails and fixed proof templates

Simulate each tape by two stacks and a scanned symbol
in the finite control, using a constant number of stack
operations per transition. Absence of a symbol on a side
gives a blank. Pushing even a blank is allowed. Use
fixed length binary blocks for tape symbols, and a
constant number of single-bit stack operations per
symbol. Put a sentinel one at the bottom. The code
for an empty bit stack is $1$, and pushing a bit $b$
applies the literal binary constructor $D_b(x)=2x+b$
in the agenda's numeral grammar. Write $D_w(x)$ for
the result of pushing word $w$ from left to right.
Thus the last bit is at the top. On a positive code
the sentinel is distinguished from a nonempty stack
by testing for $1$ before popping.

We can also start with one stack per numerical input
containing its bits in order of increasing access from
the top, using the positive numeral $1w$ in binary
for a literal word $w$. Input reversal, delimiter and
decoding conventions can be handled by the fixed machine
in linear time. In particular the diagonal application
can use these very stack codes as its free input
parameters. Equivalently a positive integer numeral
can serve directly as a stack with its leading one as
sentinel, with the leading bit restored by the decoding
machine. Zero inputs can be distinguished by a separate
finite case.

Take a fixed formula $P_q(s_1,\ldots,s_d)$ for existence
of an accepting continuation from stack codes $s_i$
and control state $q$, using the ordinary coded finite
run predicate. There are PA proofs, fixed once for the
machine, of the backward implication for every permitted
one-step transition, with universal parameters for the
unchanged stacks and unknown tails. The proofs prepend
one step to a run. Include the invariant that the
parameters are positive as antecedent. A pop on
$D_b(z)$ with $z\ge1$ is valid and has remainder $z$.
An empty test on literal $1$ needs no unknown tail.
If a move inspects a bit without popping, use the same
constructor on both sides. At an accepting state there
is a fixed proof of acceptance for positive stack codes.
For a deterministic machine the fixed proof of uniqueness
of the halting result follows by induction on common run
prefixes. Thus we may prove rejection by running the
same argument on the other terminal condition and then
applying disjointness.

Only a fixed number of variables is needed for the open
tails. All fixed templates can be universally closed
and their bound variables chosen away from these variables.
Instantiation, propositional combination and generalization
below use the actual Hilbert rules, with a bounded number
of records per application of a fixed template. One may
carry the conjunction of all positive-tail assumptions
as the antecedent of every line, combining implications
by fixed propositional tautologies and modus ponens.
There are no local hypotheses when generalizing.
For terms $D_w(z)$, positivity from $z\ge1$ takes at most
$O(1+|w|)$ such applications by the two constructor laws.

## 2. Charge a dictionary of blocks once

Set $N=2+l+T$ (enlarging $T$ to count bit operations
changes the estimate only by a fixed factor plus $O(l+1)$).
Take $b=\max(1,\lfloor c\log_2 N\rfloor)$ for a sufficiently
small fixed $c>0$. Split a run into consecutive blocks of
at most $b$ elementary steps. Arrange each concrete stack
as full chunks of $b$ bits from the bottom, followed by
one possibly shorter chunk. At a block boundary expose
only the top short chunk if present and the full chunk
immediately below it if present, or just the top full
chunk if there is no partial chunk. Expose the entire
stack when it has fewer than $b$ bits.

A block can consult at most $b$ consecutive old bits per
stack, counting an inspection as a step. Thus the exposed
bits suffice. If the block tests for the empty stack, either
the old stack had fewer than $b$ bits, or the test cannot
occur in the available steps. Here a transition on a
nonempty stack does not also inspect its newly exposed
remainder. Use a separate elementary step for such a
test. For a fully exposed stack one may always choose
literal sentinel $1$ as the tail. Otherwise the deeper
tail is arbitrary positive and is never inspected.
Each outgoing stack consists of the same deeper tail
and at most $3b$ new or surviving exposed bits. Rechunking
from the bottom leaves the deeper chunks exactly intact.

Record the control states, exposed words, literal
empty-tail flags and the elementary transition sequence
of a block. For each distinct record used, prove once
the following implication universally in its unknown
tails, assuming their positivity:
\[
  P_{\rm end}(D_{v_1}(z_1),\ldots,D_{v_d}(z_d))
      \ \longrightarrow\
  P_{\rm start}(D_{w_1}(z_1),\ldots,D_{w_d}(z_d)).           \tag{2}
\]
Here the $w_i,v_i$ are its incoming and outgoing exposed
words and a literal empty tail has $z_i=1$. At each step
the corresponding open terms are available by the bit
description. Use §1 with the appropriate remainders and
compose the backward implications. This costs a polynomial
in $b+1$ records and symbols before reference charges,
using even the fully written open terms. No computation
of the entire stack as a numeral is being charged at
each step.

For a fixed machine the number of possible records is
at most $2^{C_M(b+1)}$. Choosing $c$ small enough makes
the **total** dictionary cost $o(N)$ even with any
fixed power of $b+1$ and an additional $O(\log N)$
per reference. Finite small $N$ are absorbed by the
constant in (1).

## 3. Instantiating a block in constant many records

For each bit word $w$ of length at most $b$ preprove
\[
                     z\ge1\ \to\ D_w(z)\ge1
\]
universally, at the same dictionary cost. Build a concrete
stack by naming successive full chunks from the bottom and
then its last partial chunk. Each new name has right side
$D_w(v)$ with a previously available tail name $v$ or
the literal sentinel. The positive-code proof for that
name uses one of the dictionary lemmas with one instantiation
and a bounded number of further records. Every printed
formula in these records has $O(b+\log N)$ characters,
including the intermediate specialization and references.
In particular no whole binary stack numeral needs to be
written in those records.

Start by preparing the input chunk names and their
positivity proofs. Walk the run by blocks, retaining deeper
names and introducing at most a constant number of new
chunk names per stack per block. The exposed word syntax
agrees literally after expansion, even if a previous
partial chunk is cut at a different place. Specialize (2)
to the deeper tails at that occurrence. This needs only
the fixed number of universal instantiations and antecedent
eliminations. Each new record mentions a fixed number
of stack terms, each a tail name with at most $3b$ bit
constructors. The earlier dictionary proof of (2)
itself is referenced by its line index. The cost for
this block including identifiers is $O_M(b+\log N)$.

At the end use the terminal lemma, then apply the block
implications in reverse order. Constant many references
per block still suffice, and expanded terms match exactly.
The input configuration is the prescribed initial one.
Its literal numeral instance can be written in full on
the final step (or obtained by the identity implication),
adding $O_M(l+\log N)$ symbols. The number of records is
polynomial in $N$, so the charged reference bounds used
above are valid. The total outside the dictionary is
\[
 O_M\left((1+(l+T)/b)(b+\log N)+l\right)=O_M(N).
\]
This proves (1) with no uncharged names or unit-cost
arbitrary stack access.

The [finite replay](verify_linear_run_chunks.py) checks
the open-tail reconstruction at concrete occurrences,
including empty tests, full-chunk boundaries and reuse
on distinct tails. It does not check PA proof files or
establish the asymptotic bound.

## 4. Direct consequences and limits

Any fixed verification routine with a witness tape has
the same linear bound for its accepting runs. If PA proves,
in a fixed statement, that such a computation implies the
desired formula in the input, the conclusion charges the
witness length and time linearly too. One can instead
guess witness bits as needed on a nondeterministic run
if the required implication holds for existence of an
accepting branch. This provides a sufficient conversion
criterion, not an algorithm to verify every compressed
reflection proof in linear time.

For the [row-advice obstruction](DYADIC-ADVICE-LOWER.md)
the accepting sentence can be chosen to be precisely
$P_{\rm start}$ of a fixed machine, so no verifier-to-box
implication is needed. See [the budget-time bound](BUDGET-TIME-LOWER.md).
