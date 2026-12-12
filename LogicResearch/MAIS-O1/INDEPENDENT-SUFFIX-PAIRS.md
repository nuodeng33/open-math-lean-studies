# O1 — one nonrecursive suffix problem for the whole syntax bound

Use the [aligned proof model](CIRCUIT-INTERFACE-CONVERSION.md)
and its finite-slot hypotheses, the [dynamic interval verifier](SAMPLED-BOUNDARY-PATHS.md)
and [unrestricted name test](FIRST-DIFFERENCE-BANDS.md).
The remaining two charges in that conversion can be replaced
by one circuit problem without any recursive evaluation,
long job addresses or rank outputs.

## 1. The circuit problem

There are two collections of streams. Each stream is empty,
a one-letter terminal, or
\[
                         S_i=S_a[:L_i]\,S_b,\qquad a,b<i .
\]
The static legal cuts have one joint signed addition graph
with constants zero and one, as in the
[signed field inventory](POLYNOMIAL-PATH-GUARDS.md#5-inventory-of-signed-static-fields).
A letter has a fixed activation label, one fixed payload bit
and, on the first side, one fixed flip bit. Allow never-active
and always-active terminals. The variable labels have one
independent **input bit** each. No label is a reference to
a computed job. Each job is just a pair of stream roots.
The parameter $m$ counts roots, rules, labels, jobs and
addition nodes up to padding.

For each pair align the streams at their **right** ends and
use the shorter length on both sides. On these equal suffixes
scan from the left, breaking simultaneous hits in favor of the
first stream. Return a hit flag and a value. On a hit the
value is the payload of the earliest active letter XOR the
parity of the first stream strictly before that position
in the suffix. On a miss return the whole aligned parity.
The empty case is two zero bits.

Write $S(m)$ for the largest minimum size of a bounded-fan-in
Boolean circuit returning all these bits on arbitrary inputs.
Circuits are nonuniform and may use static data to choose
their wiring. They receive **no answer bits of earlier jobs**.
The elements of the grammar need not be legal formula
fragments. The number of distinct variable labels is $O(m)$.
Keeping only the first occurrence of each activation label
in a pair, with its corrected payload, gives $S(m)=O(m^2)$.

**Reduction.** Put $K=k+2$, $m=\Theta(K/\log_2(K+2))$ and
$L=\log_2(m+2)$, with the packing constants of the aligned
model. For an absolute constant $c$ of that implementation
the conditional estimate is
\[
              F(k,n)=O\big((m^{79/40}L^2+S(cm))L\big) .         \tag{1}
\]
One can also use the sizes of the specific suffix circuits
constructed for the given proof. There is no factor for
the depth of the formula dependencies. A bound
$S(m)=O(m^{2-\delta})$ for any fixed $\delta>0$ would give
a fixed power saving on the unrestricted aligned spectrum.
We do not assert such a bound here.

## 2. Checking simultaneous recurrences

Consider a vector of bits defined by
\[
          y_i=R_i(x,y_{<i})
\]
on all permitted external inputs $x$. Allow a bounded number
of bits per index. Assume that a total circuit $B$ on **two
independent input arrays** $x,z$ returns all the local
right sides $R_i(x,z_{<i})$. It can use the entire array
$z$ in its internal wiring. Suppose also that for one
arbitrary index the right side can be verified in the
finite-slot model in $H$ units including the arithmetic
totality, guards and port selection. Include $m$ in $H$.

Then the cost to give a total, unique graph for $y$ is
$O(H+|B|)$ units. To see this, write the arithmetic graph
of the acyclic **single** gate list for $B$. Check at one
arbitrary index and one arbitrary $x,z$ that the selected
output equals the verified answer of the local calculation.
The gate laws imply this propositionally at all assignments
with the stated guards. Any arithmetic witnesses needed
for this check exist on the permitted inputs by the local
proofs. Generalizing with the input vector and run held
fixed gives the equality on all indices. This argument uses
the [same gate charges](NEAR-QUADRATIC-CONVERSION.md#23-from-bit-gates-to-pa-proofs)
as for an ordinary joint evaluator.

Now take as the graph of $y$ the condition
\[
                       B(x,z)=z .                              \tag{2}
\]
PA proves existence by finite sequence induction, extending
a correct prefix by evaluating $B$ on its zero completion
and appending only the next row. Any other completion gives
the same next row, by the verified dependence on earlier
rows. The same fact proves uniqueness by the first differing
row. A fixed arithmetic proof about a coded gate list and
a finite prefix is used here, with the list as parameter.
No separate unrolling of that list on every prefix is
printed. Alternatively the ordinary syntactic evaluation
itself provides a solution by the verified recurrences.

To apply an all-input tautology to the computed answers,
use the actual bit laws of $B$ **and** (2) as hypotheses.
Any assignment satisfying those laws gives the actual
answers by ordinary external induction. The PA existence
argument permits using the resulting implication. Thus
this device does not insert a cyclic circuit, require PA
to find a fixed point of an arbitrary Boolean map, or
take correctness of a guessed assignment as an axiom.
It differs from supplying a circuit for $x\mapsto y(x)$
as in [the earlier reduction](CIRCUIT-INTERFACE-CONVERSION.md#2-verifying-a-circuit-by-a-single-choice-of-row).

## 3. Removing all local endpoints

Use the [matched chain](NEAR-QUADRATIC-CONVERSION.md#51-fragment-invariant-and-both-boundary-updates)
at $X=YZ$. The opening stream of $Y$ and reverse-closing
stream of $Z$ have lengths $r,l$. The matched positions
are precisely the aligned suffixes of length $j=\min(r,l)$.
Only $j>0$ produces a new maximal tree label. Side forests
and bottom children in this tree use earlier labels.
Replace all requests for their truth or free bits by inputs
from $z$. Distinct label types such as a bit and its negation
can have separate activation ports connected to those
literals. Any circuit on independent ports still works
under these identifications.

**Free occurrence.** Remove the last position of both
whole streams by taking prefixes of lengths $r-1,l-1$.
The aligned suffixes are now precisely the first $j-1$
matched positions. A binder of the queried name has
payload zero and uses its one-hot input bit. A successful
left or right child has payload one and uses its candidate
free bit. There are no flips. Take the direct bottom
answer on a miss, including the binding or variable test
at the final node. The earlier
[competing-events identity](COMPETING-FREE-EVENTS.md#2-one-blocker-and-one-successful-event)
works on arbitrary child bits since it simply composes
the unary maps. Thus one such batch of pairs and bounded
gates per join supply all of $B$ for this task.

**Boolean values.** Only formula-rooted labels are needed.
Use both ordinary and maximally stripped modes. At a
nonfinal position before an opaque stop, an implication
with a left child uses the negated candidate ordinary bit
of that child for activation. One with a right child
uses its unnegated candidate ordinary bit on the second
stream. A hit gives one. A negation or an implication
with empty left forest has flip one. Other flips are zero.
The right-forest test is made just on singleton entries,
with fixed defaults outside the relevant positions.
Use the [stopped-atom and bottom rules](CIRCUIT-INTERFACE-CONVERSION.md#4-boolean-jobs-without-an-inverse-order-table).

Here are details ensuring that neither an arbitrary start
nor a measured stop has to be supplied to the batch.

1. In ordinary mode a universal opening is an immediate
   opaque stop. In stripped mode the initial consecutive
   universal openings pass the bit with no flip or event.
   After this initial run, the **first** universal opening
   that can stop the calculation has a non-universal
   predecessor. Thus on positions having a predecessor
   mark a universal as an opaque stop just when the
   predecessor is non-universal in stripped mode, and
   always in ordinary mode. An atomic relation opening
   is always a stop. On reaching one of these stops use
   an always-active first-side terminal. Its priority
   bypasses any simultaneous right-forest event.
   The assigned bits at positions after a stop are
   immaterial. No term is reached before a stop.
2. At position zero handle the first opening separately
   with its true mode and both forests. For $j=1$ this
   is just the bottom. For $j\ge2$ this is a single unary
   operation, possibly constant. If all $j$ openings
   are universal in stripped mode the answer instead
   uses the stripped bit of the earlier bottom child.
   Whether this happens is static.
3. The interior jobs on $1,\ldots,j-2$ for $j\ge2$ use
   streams of consecutive pairs. For a stream $W$ take
   the word of pairs $(W[i-1],W[i])$ in order $1\le i<|W|$.
   A prefix join $A[:L]B$ gives the pair stream for $A$
   truncated to $\max(0,L-1)$, one boundary letter
   $(A[L-1],B[0])$ if both pieces are nonempty, then the
   pair stream for $B$. There is at most one new letter
   per join, chosen externally. Use the **current**
   element of each pair, with the preceding opening
   for the stripped test. Drop the final pair of each
   whole pair stream before alignment. The resulting
   lengths $r-2,l-2$ have common suffix length $j-2$
   and retain the original offsets. The first included
   opening therefore has exactly its genuine predecessor.
4. For an opaque stop inside this interval, the value
   of its atom is a job-specific input. Run two versions
   of the entire batch, setting the payload for such a
   stop to zero and one respectively. Select by the
   job's actual opaque input bit, with a fixed default
   if it has none. Only one stop can be first. On an
   interior miss XOR the returned parity with the
   actual bottom result. That result is obtained directly
   on the deepest node with ordinary child bits if it is
   Boolean, or the atom if it is an opaque stop. The
   all-universal case was separated already. Apply the
   first position's operation last. In particular
   $j=2$ needs no interior event.

Every first or last entry needed individually in this
construction is fixed externally. The construction yields
a circuit on all input bit assignments. Its correctness
proof in PA still uses the earlier local calculation
on the **original** verified streams and the actual stop
positions there. There is no claim that the positions
or the adjacency transformation have already been
arithmetically certified at no cost.

## 4. Assembly and scope

The original two stream grammars and their signed cut
graphs have $O(m)$ nodes. The additional cuts above
use a bounded number of differences with one or two,
choosing the zero cases externally. In the pair-stream
construction a boundary letter depends on only two
fixed terminals. There are $O(m)$ such choices, and the
newly tagged streams use only $O(m)$ labels. There are
a bounded number of copies, with $O(m)$ primitive gates
for the literal ports and bottom and mode operations.
One disjoint union, using disjoint label names as needed,
fits the suffix problem at size $cm$.

For a chosen row and arbitrary proposed child vector
the local checks cost $O(m^{79/40}L^2)$ units. The
[interval verifier](SAMPLED-BOUNDARY-PATHS.md#4-far-predecessors-witness-and-pa-verification)
permits arbitrary activation masks, including masks
formed from these proposed bits. The stopping and atom
checks use only the parsed syntax and positive literal
equalities, independent of their truth values. The
identities for a single row use the formal composition
of unary maps with the child bits regarded as parameters.
Therefore the hypotheses of §2 concern genuinely local
rules, even on a proposed vector whose entries have
no consistent semantics.

Apply §2 first to the free bits on the queried name.
Use the unique solution for the dynamic interior queries,
substitution and side conditions in the earlier conversion.
For the Boolean jobs on a fixed common atom valuation,
the resulting simultaneous equations admit just the true
ordinary and stripped values. The implication to the
designated tautology outputs is a propositional consequence
on solutions, by external choice of the actual atom
partition. PA has a solution for each valuation, which
proves the required recognition test. Thus only a fixed
number of copies of the two gate lists and their
single-row implications are needed. Apply the earlier
derivability assembly and aligned quotation step.
The $O(L)$ namespace cost per unit proves (1).

For clarity, the problem of §1 is a sufficient circuit
target. A lower bound for it alone would not imply a
lower bound for written proofs. The result does not
assume that $S(m)$ itself has a known fixed power
saving. It isolates a nonrecursive problem with just
two output bits per job for which such a saving would
suffice.

## 5. Verification

Independent AI review checked the use of arbitrary proposed
rows, PA existence, adjacent openings and boundary cases.
Run `python -B verify_independent_suffix_pairs.py`.
The replay checks 1,500 adjacent-pair joins, 28,800 Boolean
and 10,800 free-occurrence comparisons, and all 7,154
candidate vectors in the sampled finite systems. It uses
explicit small words and does not generate PA files or
test a general asymptotic bound by timing.
