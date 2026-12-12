# O1 — a conversion bound from three Boolean circuits

This note puts the [new interval bound](SAMPLED-BOUNDARY-PATHS.md)
into the whole reflection conversion, with an explicit charge
for three remaining functions. In particular there is a fixed
power saving on a class of proof witnesses described in §5.
We make no assumption of short proof search.

## 1. Parameters and statement

Use the [implementation and finite-slot hypotheses](NEAR-QUADRATIC-CONVERSION.md#1-statement-and-implementation).
These include the literal acyclic abbreviation rule, the
specified lexer, Euler spelling, Enderton tautology axioms,
the stated PA templates for bit projections and finite
sequences, uniform syntactic derivability and the aligned
fixed-width character code. Let $P$ be a sentence and let
a particular proof of $\Box P\to P$ have written length at
most $k$. Put $K=k+2$, $\lambda=\log_2(K+2)$ and let
$m=\Theta(K/\lambda)$ be the padded size after packing,
including a constant factor for the joint grammars. Put
$L=\log_2(m+2)$ and $H=m^{79/40}L^2$.

Retain the first occurrences of expanded lines through the
conclusion and choose correct axiom witnesses as in
[the packing and syntax argument](NEAR-QUADRATIC-CONVERSION.md#3-preparing-and-checking-the-syntax).
Use the true name partition. Form the [Euler joins](NEAR-QUADRATIC-CONVERSION.md#51-fragment-invariant-and-both-boundary-updates)
and let $W_i$ denote the outermost new complete tree at
each join with a nonempty matched chain. A tree occurring
in its side or bottom forests has an earlier index. These
objects and the following circuits can all be chosen
externally. Count bounded-fan-in Boolean gates, including
inputs and named outputs, with unrestricted fan-out.

* $C_D$ supplies, on a one-hot index of an adjacent pair
  of **equal-length distinct** name representatives in
  length-then-lexicographic order, their first differing
  digit position. Use a common $O(m)$-bit zero-based address.
* $C_F$ supplies, on a one-hot name, all bits saying that
  this name occurs free in $W_i$, including term trees.
* $C_B$ supplies, on a common assignment to the actual
  classes of stopped atoms, all ordinary and universally
  stripped Boolean values of formula-rooted $W_i$.
  A stopped atom is an atomic relation or a whole quantified
  formula read as an opaque propositional variable, as
  specified in §4.

Use size minima, allowing arbitrary answers on out-of-domain
inputs. Vacuous tasks can use constant defaults. Table and
decision circuits in §5 give polynomial size in all cases.

**Conditional upper bound for this witness.** The following
bound is uniform in the expanded length of $P$:
\[
       \ell(P) = O\big((H+C_D+C_F+C_B)L\big).                 \tag{1}
\]
Without the alignment assumption the same charge produces
the syntax and ordinary derivability certificate. The
possible extra cost of radix conversion must then be added.

## 2. Verifying a circuit by a single choice of row

The key distinction is between the **joint** circuit in (1)
and the calculation needed to check **one** of its answers.
We do not need a proof about the algorithm used to construct
the joint circuit. Here is the verification argument.

Let the actual vector of answers $y(x)$ for the permitted
inputs satisfy a recurrence
\[
          y_i(x)=R(i,x,y_{<i}(x)).
\]
A bounded tuple per row is allowed. Suppose a circuit $A$
gives the actual vector. Write its concrete gate laws once
in each of a constant number of test families. Choose one
arbitrary index $i$ as additional input. Run the calculation
of $R$ with earlier answers taken from **the same circuit
outputs**. At appearances of earlier indices the corresponding
wires can be used directly, or masked by the index comparison.
Require the selected row of $A$ to equal the result of $R$.
Every choice of input satisfying the range and gate laws gives
the actual outputs externally. Hence this is a propositional
consequence of the laws. No assumption of correctness of
earlier answers is a premise of the propositional test.

Allow $R$ to use total verified numerical calls and dynamic
hits with auxiliary witnesses. In that case impose the
output equality under their acceptance guards, at every
assignment of the auxiliary bits. This works because all
passing answers are correct externally. In PA we need
existence of passing witnesses for the actual guarded
inputs, and identification of the results there. These
are exactly the [path-count](SUBQUADRATIC-PATH-COUNTS.md#6-applications-and-limits),
[arithmetic guard](POLYNOMIAL-PATH-GUARDS.md) and
[interval verification](SAMPLED-BOUNDARY-PATHS.md#4-far-predecessors-witness-and-pa-verification)
interfaces. A constant number of dependent calls can be
made in order. For occurrence guards one also uses the
existence of the indicated paths in the already parsed
trees. A nonexistent path cannot be used to certify an
answer by vacuity.

PA proves existence and uniqueness of a run of $A$ by
the concrete acyclic wiring. Fix that run before generalizing
over $i$. The proved gate laws and the all-input tautology
then give the displayed recurrence for this run on every
row. Induction on $i$ proves the semantic identification.
In particular an unverified proposed vector does not serve
as a source of earlier bits, and separate choices of the
vector on different rows are never allowed. Even a circuit
which shares computations between later and earlier answers
is legitimate if its own wiring is acyclic. The semantic
induction is on the tree labels.

The [finite-slot accounting](NEAR-QUADRATIC-CONVERSION.md#23-from-bit-gates-to-pa-proofs)
charges a bounded number of units per circuit gate, output
and reference to a fixed wire. Use closed index macros
and projection laws for specified operands. Select a
queried output by a linear scan, or $O(mL)$ gates with
index comparisons. Never evaluate a fresh generic lookup
for every wire. This gives the size of $A$ plus the cost
of one arbitrary-row test up to constant factors.

## 3. Names, parsing and binding

List a representative for each class, require membership
and compare every name to its representative by length and
a universally chosen digit. A name piece has a root in the
ordinary digit grammar. Its length is additive. Equality of
letters at equal positions uses two structural paths and
their exact addresses. For consecutive representatives
of different lengths require strict length increase. For
equal lengths use $C_D$ on the chosen neighboring pair.
Require an in-range answer, equality of the digits at
every earlier rank, and strict increase at the answer.
Test the range before using it to request paths. Use the
same answer for all such queries by uniqueness of the gate
run. These tautologies are true for the chosen order and
circuit. PA obtains the required paths by descent. Strict
order and transitivity prove the promised distinctness.
There is no charge for storing a long address per pair
outside $C_D$.

Use [the parsing tests](BLOCKED-BINDER-CERTIFICATES.md#3-parsing-and-syntax-witnesses)
and [the inventory of signed fields](POLYNOMIAL-PATH-GUARDS.md#5-inventory-of-signed-static-fields).
In particular verify the match counts and both updated
forests, including the last retained entries of clipped
streams, at an arbitrary join. The matching and bracket
guards use only the number of unmatched opens and closes.
The streams of openings and reverse closings have the
prefix-truncated form after splitting off a singleton.
Their cut lengths, match counts, offsets and ordinary
lengths have joint signed addition graphs of size $O(m)$.
Forest entries and premise indices are short. These tests
precede both semantic inductions.

For $C_F$ take the arbitrary name as a common input. At
a matched chain of length $j>0$ the two intervals excluding
its last node start at $u,v$ and have length $j-1$, where
$u,v$ are the opening and reverse-closing offsets. Use
[the competing-event rule](COMPETING-FREE-EVENTS.md#2-one-blocker-and-one-successful-event).
On the opening side look for a binder of the name or a
successful left child. On the reverse-closing side look
for a successful right child. A child succeeds exactly on
its corresponding $C_F$ bit. For each static terminal
the indicated wire or binding-name bit is known, with
defaults off the legal contextual range. Compare first
hits **after** subtracting their respective offsets. The
earlier event determines the answer, zero for a binder
and one for a success. There is no tie on two hits since
a binder is unary and there is at most one side child.
On two misses evaluate the last node by its actual label
and earlier children, including suppression by the last
binder and the variable-leaf test. This is the recurrence
of §2 for a single arbitrary $W_i$.

With these bits identified, an arbitrary subtree inside
the chain starts at its queried rank $s$ and uses offsets
$u+s,v+s$ and length $j-1-s$. Its location is verified
by the lowest separating join and path guards of
[the subtree calculation](COMPETING-FREE-EVENTS.md#1-a-subtree-beginning-inside-a-join).
The join occurrence, path origin and rank are query
parameters justified by the parse. They need no table of
wide coordinates. This covers sentencehood by quantifying
over all name classes, the ordinary side conditions, and
the local source-child tests in
[strict growth propagation](SUBTREE-LENGTH-PROPAGATION.md#1-the-criterion).
Use the whole criterion including every argument edge,
the no-capture test at a changed argument and the direct
identity case. Name-dependent leaf counts are two-mask
path counts. Use [the dynamic template and implicit term
argument](POLYNOMIAL-PATH-GUARDS.md#6-using-query-boundaries-in-place-of-static-annotations)
for the choice of substitution witnesses. Thus even a
term containing the substituted variable needs only the
specified constant number of queries and products.

## 4. Boolean jobs without an inverse order table

For a formula-rooted $W_i$ use the [ordinary and stripped
stopping rules](NEAR-QUADRATIC-CONVERSION.md#53-identifying-the-opaque-atoms).
In stripped mode locate the first non-universal in the
matched chain. If there is none, take the stripped bit
of the unique earlier bottom child. Otherwise start there.
In ordinary mode start at zero. From the start $s$ locate
the first non-Boolean opening. A hit stops at its subtree,
an opaque atom. On a miss stop at the deepest matched node
and evaluate its Boolean operation on its earlier ordinary
children. Write $b$ for the stopping rank in either case.
No stripped bits are used for side children.

There are at most two stopped-atom requests per join.
Store only their class indices and representative jobs.
Check which jobs request an atom by these same first hits.
Verify literal equality with the representative by the
[queried opening and closing ranks](POLYNOMIAL-PATH-GUARDS.md#6-using-query-boundaries-in-place-of-static-annotations)
and an arbitrary corresponding token. This uses positive
equalities only. PA can assign every class its representative's
value under any syntactic valuation. Externally choose the
actual equality partition, so any assignment to the classes
extends to a syntactic valuation, independently of the
truth of the underlying arithmetic formulas.

For the contexts $[s,b)$ look for the first false left
child in the opening stream and first true right child
in the reverse-closing stream. These are activations of
fixed earlier ordinary output wires or their negations.
Only implications have side children here. On two hits
compare after subtracting $u,v$. At a hit the absorbing
output is one. Otherwise take the bottom value. XOR this
bit with the parity of preceding flips, up to but excluding
the winning rank or up to $b$ on two misses. The weights
are static in the opening stream, one for a negation or
an implication with empty left forest and zero otherwise.
Indeed a true left antecedent passes the continuing child,
while a false right consequent negates it. This proves
the recurrence from the four unary maps, including an
empty processed interval. The start, stop, side hits and
parity are a bounded number of dynamic queries on the
one selected job.

Apply §2 to $C_B$ on arbitrary common atom assignments.
Also require the designated stripped outputs for the
generalized tautology records to be true. This follows
propositionally from the actual gate laws by the choice
of the partition and the original tautology instances.
The induction and the assignment induced by a genuine
valuation prove the required syntactic tautology checks
in PA. No separate verification of a priority list is
needed. In particular we do not use one copy of the
dynamic job check for every formula.

## 5. Total and concrete sufficient conditions

Each family above uses a constant number of gate runs,
fixed scans, path queries and dynamic hits. A whole
activation array is wired by the static terminal tags,
including a fixed default for a terminal without an event.
Thus all costs outside the three circuits are $O(H)$
units by the interval bound and signed inventory. Apply
[ordinary derivability assembly](NEAR-QUADRATIC-CONVERSION.md#6-assembling-unbounded-derivability)
and the [aligned numeral bridge](BLOCKED-BINDER-CERTIFICATES.md#6-total-cost-and-remaining-scope).
The latter uses constant cuts on the last field and a
fixed-width homomorphism followed by the guarded equality
test, with the affine one-hole proof for the actual numeral.
With the fixed uniform Löb implication, append the application
of the given reflection proof. The original $k$ symbols
and the $O(L)$ price per unit give (1).

Here are explicit parameters that can replace circuit minima.

* Let $w$ be the sum of $\lceil\log_2(a+1)\rceil$ over
  consecutive equal-length pairs of length $a$. Then
  $C_D=O(m+w)$. At each address bit OR the input flags
  having a one there. Bits above that pair's width use
  no such wire.
* For $d$ name classes let $f_i$ count classes free in
  $W_i$. Then $C_F=O(m+\sum_i\min(f_i,d-f_i))$. OR either
  the true or the false members of the row and complement
  in the latter case. One-hot inputs justify this even
  for a constant row. If there are no names, omit the test.
* For each Boolean job $t$ let $r_t$ count distinct pairs
  (side, earlier tree label) in its processed contexts.
  Then $C_B=O(m+\sum_t r_t)$. Externally keep only the first
  occurrence of each pair in order, with its preceding
  parity. The activation is identical at later occurrences
  of that pair. A backward chain of multiplexers selects
  the first active pair's corrected one or the corrected
  bottom. This uses only earlier output wires at any join.
  The stored order is wiring of this circuit and has no
  additional inverse or position table.

In particular if
\[
    w+\sum_i\min(f_i,d-f_i)+\sum_t r_t=O(H),
\]
then the maximum restricted to such reflection witnesses
(with a common implied constant) is
\[
           O(m^{79/40} L^3)
        =  O\!\left(K^{79/40}\lambda^{41/40}\right).
\]
This holds for example with $d=O(m^{39/40})$ and
$\sum_t r_t=O(m^{79/40})$. It also allows linearly many
names when their digit widths and minority counts are
small in aggregate. No restriction on expanded formula
depth is imposed. The conditions suffice and need not
be necessary. Circuit sharing can make (1) cheaper.

For unrestricted inputs the three explicit majorants
can be quadratic. The reductions have not given a uniform
power saving for the full $F(k,n)$ or a matching lower
bound. The earlier unrestricted
[logarithmic savings](SMALL-RESIDUES-AND-SAMPLED-RANKS.md)
remain available under their hypotheses.

## 6. Verification scope

Independent AI review checked the fixed-run argument, the
order of the semantic inductions and the aggregate costs.
Run `python -B verify_o1_interface.py`. It checked 201
equal-length neighboring pairs, 33,356 recurrence rows
including 2,518 valuation trials, and 3,878 corrupted
vectors. For each corruption the earliest changed row
failed. The test uses explicit small trees and checks the
semantics of the circuit interfaces. It does not construct
PA or Lean proofs or benchmark the asymptotic exponent.
