# O1 — deciding many first-event pairs by monotone rank maps

This is a conditional improvement to the Boolean part of
[the compressed conversion, §§5.2–5.4](NEAR-QUADRATIC-CONVERSION.md#52-queries-on-the-truncated-streams).
For **supplied stream roots**, the decision certificate below uses
\(O(m^2/\sqrt{\log(m+2)})\) records and references, hence
\(O(m^2\sqrt{\log(m+2)})\) charged symbols. The earlier
[decision-table accounting](SUBQUADRATIC-SELECTOR-CERTIFICATES.md#3-why-the-other-syntax-terms-fit-1)
uses \(O(m^2)\) units before charging the references.

The difference comes from two operations. A first hit can move
between ordered lists by a monotone map. To check an answer, it
suffices to check an arbitrary queried path. Its position is a
sum of selected fixed lengths. A shared calculation of small
groups of digits saves space in that second operation.

## 1. Model and scope

Use the charged Enderton implementation and the
[finite-slot proof conventions](NEAR-QUADRATIC-CONVERSION.md#2-charging-finite-slots-and-universally-indexed-tests)
of the earlier note. In particular literal string abbreviations
are allowed, all propositional tautologies are an axiom group,
and ordinary PA proves the fixed finite-string, sequence, bit and
syntactic-evaluation lemmas used below. This is a classical
proof-template argument. No PA proof generator is assumed to
run in the claimed space or time.

A stream is an ordered sequence of tokens. A token has an
optional event label and a flip bit. An assignment gives one
activation bit to each label. A label can encode a side together
with a prior expression index, so the two tests on the same
expression can have different labels. Repetitions of a label
use the same bit. The grammar has empty and one-token terminals
and binary rules of the form
\[
             X_i=X_{a_i}[:L_i]\, X_{b_i},
 \qquad a_i,b_i<i,\qquad 0\le L_i\le |X_{a_i}| .             \tag{1}
\]
The prefix has length \(L_i\), possibly zero. A singleton between
two pieces costs a bounded number of rules. Ordinary concatenation
is included. No rule removes an arbitrary **left** prefix while
retaining the suffix.

Each job has two equal-length roots \(U,V\), a bottom bit and
the following semantics. Find the earliest active event in
either stream. If present, return one XOR the parity of the
flip bits of \(U\) **strictly before** that position. If absent,
return the bottom bit XOR the whole parity of \(U\). Equal-position
ties can use the left event. In the intended Boolean application
the sides are disjoint at each position. A negation flips, an
implication with a left operand already present absorbs at its
false bit and otherwise passes the continuation, and one with a
right operand already present absorbs at its true bit and otherwise
flips. Every absorption gives one. The first-event rule follows by
composing these unary maps. Fixed bottom operations and the two
evaluation modes cost only a bounded number of jobs per join.

Let \(m\ge2\) be a padded bound on the total number of rules,
labels, jobs and fixed-size bottom and side connections, including
auxiliary stream roots. All indices for these objects have
\(O(\log(m+2))\) bits. Lengths are part of the concrete data.
There may be \(O(m)\) lengths of \(O(m)\) bits. Their encoding
is charged in §4.

**Conditional claim.** Given this model, the simultaneous decision
outputs have a Boolean circuit of size
\[
          O\!\left(m^2\frac{\log\log(m+4)}{\log(m+2)}\right)
                                                                    \tag{2}
\]
on the activation and bottom bits. A PA proof that its outputs
agree with the stream semantics on all inputs has cost
\[
             O\!\left(m^2\sqrt{\log(m+2)}\right)              \tag{3}
\]
in written symbols. Under the syntax and valuation interfaces
of §7 the same additional charge suffices for the joint tautology
step with nested jobs.

The input must already give the **processed intervals** as roots,
including any removal of initial universal binders or of an
unmatched portion at the left. The statement does not convert
all intervals of the raw Euler grammar to (1) in linear size.
Formation, the identification of matching intervals and opaque
atoms, and the connection to the literal formula words are
separate costs. Consequently (3) is not an improved universal
upper bound for the original \(F(k,n)\).

## 2. The Boolean circuit

For each stream \(S\) form externally its list \(D_S\) of
distinct labels in first-occurrence order, ignoring no-event
tokens. Use a hit flag and, on a hit, the one-based rank of the
first active label in \(D_S\). On a miss use rank zero.

At \(S=A[:L]B\), let \(c=|D_{A[:L]}|\). The list for the
retained prefix consists of the first \(c\) entries of \(D_A\).
If \(A\)'s rank is between 1 and \(c\), choose the left branch
and retain this rank. Otherwise choose the right branch on a hit
in \(B\), and no branch on a miss. For a chosen right rank \(r\)
the new rank is
\[
 f(r)=c+\#\{j:1\le j\le r,\ D_B[j]\notin D_A[:c]\}.          \tag{4}
\]
Here the prefix notation on lists counts entries. A chosen label
cannot duplicate a retained left label, since it is active and
there was no left hit. Thus (4) gives the correct rank. The map
is nondecreasing. The right-miss case returns zero separately.

For a job, chronologically merge the lists for the two sides by
their actual first positions, tagging entries by side and placing
the left entry first at equal positions. The two
embeddings into this merged list are strictly increasing. Apply
them to the ranks on the hitting sides and choose the smaller
merged rank. One bit at that rank gives the preceding parity.
The default uses the bottom bit and a single constant. This
also handles empty streams. All computations in this paragraph
are ordinary finite nonuniform choices when building the circuit.
We neither store a full list of ranked label identities in the
proof nor assume PA has already certified the choices in (4).

### Circuit size of a monotone map

Pad an input range of size \(O(m)\) by repeating its last
value, with a separate convention for empty maps. Outputs are
also \(O(m)\). Let \(h\) be a power of two with
\(\log_2 m/8 < h\le\log_2 m/4\) for sufficiently large \(m\).
The finitely many smaller sizes can use direct truth tables.
Group consecutive inputs in blocks of \(h\). Keep each initial
value and a pointer or zero in a directory. For a block whose
span is at most \(h^2\), list all offsets in \(O(\log(h+2))\)
bits per input. Reserve zero offsets in that table for exceptional
blocks. The sum of the block spans is at most the output range,
so there are \(O(m/h^2)\) exceptional blocks. Store their full
outputs in a separate dense table addressed by the directory
pointer and the within-block index. These tables together have
\(O(m\log(h+2))\) bits, including any padding to multiples of
\(h\). All three lookups may be performed with masked defaults
before selecting the result.

A fixed table of \(N\) rows and \(w=O(\log m)\) output bits
in this construction has a lookup circuit of size
\[
 O\big(\lceil N/h\rceil w+2^h\operatorname{poly}(h)
                                      +\operatorname{polylog}m\big).
\]
Pad its address range to a power of two, at least \(h\).
Decode the high address bits by sharing the conjunctions of
successive prefixes. On the low \(\log_2 h\) bits build each
of the \(2^h\) possible Boolean functions once. Each output
column of each high-address block selects one of these functions
by a **static wire**. AND with its high selector and OR over
blocks. This is a bounded-fan-in circuit, including the cost of
the final ORs. The group arithmetic uses shifts, selection and
addition on \(O(\log m)\)-bit words. Since \(2^h\le m^{1/4}\),
each monotone map costs \(O(m\log\log(m+4)/\log(m+2))\) gates.
The one-bit parity lookups are covered by the fixed table bound.
There are \(O(m)\) maps, giving (2).

## 3. Path coordinates and the need for all cuts

A structural path starts at a specified root, visits a strictly
decreasing sequence of rule indices and takes one child at each
join, ending at a one-token terminal. It has two bits per rule,
\(a_i^*,b_i^*\), for a left and a right turn respectively, both
zero off the path. Use \(L_i=0\) at terminals. The proposed
position, starting at zero, and the clipping conditions are
\[
 p=\sum_i b_i^* L_i,\qquad
 a_i^*=1\ \Longrightarrow\
             \sum_{j<i} b_j^* L_j<L_i.                       \tag{5}
\]
Indeed the lower-index turns on the path compute the position
in the chosen child. A right turn adds the retained left length.
A left turn is legal exactly when the child position survives
the cut. Induction upward from the terminal proves that a
structural path satisfying (5) selects an actual occurrence
at \(p\). Conversely each position in the root has a unique
such path by descending into the proper child at each join.

A range check only at the root would fail. In a rule retaining
the first symbol of the stream \(xy\) and adjoining \(z\), the
discarded path to \(y\) has the same raw position as the valid
path to \(z\).

Let \(P_i\) be a proposed parity of the retained left prefix
at each join. Given correct \(P_i\)'s, the parity strictly before
the selected occurrence is
\(\bigoplus_{i:b_i^*=1}P_i\). This follows by the same path
induction. Sections 4 and 5 give the arithmetic and Boolean
certificates for (5). Section 6 checks the proposed parities
without assuming their correctness.

## 4. Charging many selected fixed lengths

A unit in the following calculation is one fixed template
specialization, gate law, static projection or definition with
boundedly many references. Set \(b\) to the largest power of
two at most \(\sqrt{\log_2 m}/2\) for \(m\ge16\). Thus
\[
 b=\Theta(\sqrt{\log(m+2)}),\qquad 2^{b^2}\le m^{1/4}.
\]
Use \(b=1\) and direct constructions for smaller \(m\).
Pad the length array by zero rows to \(n=b\lceil m/b\rceil\).
Use \(\Delta=2^b\) and \(c=\lceil(m+1)/b\rceil\) digits.
A stream of at most \(m\) rules has length at most \(2^m\)
by (1), so these widths suffice. The sum of at most \(n\)
numbers below \(\Delta^c\) fits in
\[
                w=bc+\lceil\log_2(n+1)\rceil+2
\]
bits, including headroom for comparisons. The following construction
handles a fixed number of families of selection bits
\(\lambda_i\), even when the selections are results of other
circuits. It produces the sum in each group of \(b\) consecutive
rows and all prefix sums of **whole groups** in \(O(m^2/b)\)
units.

### 4.1. Static data and projections

Write \(L_i=\sum_{t<c}\Delta^t d_{it}\) with
\(0\le d_{it}<\Delta\). Represent a digit by one reference to a
successor term \(U_j=S^j0\), with terms available for the
consecutive indices up to at least \(2\Delta+2\). Use the same
indices for the other static tables, enlarging the pool once
to the largest needed row, bit or gate number. As in
[the slot calculation](NEAR-QUADRATIC-CONVERSION.md#22-ground-tables-and-indices),
the one-hole strings for successors and the identities
\(S^i(x)=x+U_i\) give each true static sum or order comparison
of indices in a bounded number of records. The \(\Delta=2^b\)
identity uses \(b\) doublings. Keep \(\Delta^t\) as a term by
successive multiplication, and prove its power graph by the
fixed recurrence. The concrete list of rules and digit rows
has suffix-list terms and one projection proof per entry,
using the fixed cons and tail graphs. A whole length may also
be named by the successive low-part terms
\[
                 L_{i,0}=0,\qquad
                 L_{i,t+1}=L_{i,t}+\Delta^t d_{it}.
\]
These are closed terms with one new definition per slot.
Prove their bounds \(L_{i,t}<\Delta^t\) as the terms are built.

Include the actual stream lengths. At each rule check its
length sum and the inequality \(L_i\le |X_{a_i}|\), the latter
by supplying digits of the nonnegative difference. Equal lengths
of a job's two roots can be checked by identical digits. For
a sum \(X+Y=Z\), use the static identities
\[
         d_{X,t}+d_{Y,t}+\epsilon_t
                       =d_{Z,t}+\Delta\epsilon_{t+1}
\]
with carries zero or one and both outer carries zero.
They use only the small index sums above. Induct on the low
parts with the invariant \(X_t+Y_t=Z_t+\Delta^t\epsilon_t\).
The number of units for all these data, bounds and comparisons
is \(O(mc)=O(m^2/b)\). There is no bit-by-bit projection of
every length at every rule.

### 4.2. Shared small products with selection bits

In a group \(G\) and column \(t\), call its \(b\) digits a tile.
Its required value is
\[
                         A_{G,t}=\sum_{i\in G}\lambda_i d_{it}.
\]
Within one group the input **bit predicates are the same at all
columns**. For this group prepare the bit calculations for all
\(2^{b^2}\) possible tiles, or just the ones used. For a particular
tile, select each constant digit or zero by the corresponding
bit and add the results. A width of
\(b+\lceil\log_2(b+1)\rceil+1\) suffices since
\(A_{G,t}<b\Delta\). Each calculation needs only
\(\operatorname{poly}(b)\) gates and arithmetic instances by the
fixed bit and ripple laws. Its arithmetic arguments are the
actual group bits and those particular small digit constants.
The cost of the dictionaries over all groups is
\[
  O\big((n/b)2^{b^2}\operatorname{poly}(b)\big)=o(m^2/b).
\]

For precision, use an arithmetic graph for the partial sum on
a group, the group bits taken from fixed projections of the
current test trace. For a tile type store its \(b\) digits by
the same \(U_j\)'s and the same order of rows. Its partial-sum
recurrence and the bit formulas are specialized once in that
group. For an occurrence at column \(t\), the \(b\) digit
projections of §4.1 identify its coefficients with the chosen
tile. Induction through those \(b\) summands identifies the
two sums at \(O(b)\) units. The bits of the tile output are
then available by literal references or equality in the fixed
bit predicate. We do not substitute fresh operands in a tile's
expanded gates at every occurrence. A different vector of
selection bits gets its own dictionary.

### 4.3. From digits to a group sum

Add the incoming carry to each tile output and take its low
\(b\) bits and remaining high bits. Start the carry at zero.
Every carry is below \(b\), since the sum of at most \(b\)
digits and a carry is at most \(b(\Delta-1)+b-1\).
The group sum thus takes \(O(b)\) further units per column,
rather than a full \(w\)-bit addition for each column.

The PA connection can be made using the invariant
\[
 \sum_{i\in G}\lambda_i L_{i,t}
           = Z_{G,t}+\Delta^t e_{G,t},                      \tag{6}
\]
where \(Z_{G,t}\) is the low part already emitted and \(e\)
the incoming carry. Inserting one digit into the left side adds
\(\Delta^t A_{G,t}\). To derive this identity use the \(b\)
low-part equalities for the rows, distributivity and the fixed
partial-sum recurrence, one instance per row. The new digit
and carry on the right are exactly the remainder and quotient
by \(\Delta\). Their bit laws are the usual shifts and the
small ripple sum. To identify a bit of the final group sum,
one may maintain a bounded universal saying that below \(bt\)
the value has the emitted bits. Use the fixed low-part extension
lemma and collect the \(b\) new indices by successor steps.
Equivalently, at each column prove equality modulo
\(\Delta^{t+1}\) of the final sum and its emitted low part, by
(6) and the fact that the remaining row digits are multiples
of \(\Delta^{t+1}\). For this last fact precompute row suffix
terms by reverse Horner recursion. The identity
\(L_i=L_{i,t}+\Delta^t L^{\rm suffix}_{i,t}\)
uses one step per row and column. In either version the earlier
bits are not re-proved one at a time in later columns. The
terminal carry gives the missing high bits. Index offsets
\(bt\) advance by addition of \(b\), and the \(b\) bit indices
in each digit use the same small index identities as §4.1.

There are \((n/b)c\) group-column occurrences, each costing
\(O(b)\) units. The group totals fit width \(w=O(m)\).
Their \(n/b\) successive cumulative sums use ordinary \(w\)-bit
additions. This proves the \(O(m^2/b)\) unit bound for all
group totals and whole-group prefixes. It would not justify
computing every within-group prefix as a separate wide word.

## 5. A short guard for all clipping conditions

Use the group sums of §4 for the right-turn bits \(b_j^*\).
Let \(p_G\) be the sum in lower-index groups. For a structural
path the tests in a group are
\[
 p_G < L_i-\sum_{\substack{j\in G\\j<i}} b_j^* L_j
                   \quad\text{for each }i\in G\text{ with }a_i^*=1 .
\]
The term on the right depends on only the local \(2b\) turn
bits and the static lengths. Externally choose a selector of
an eligible minimizing index \(\sigma_G\), using the first
index if no left turn occurs. Its truth table on \(2b\) bits
costs \(O(2^{2b}\operatorname{poly}(b))\) gates per group.
This is \(o(m^2/b)\) gates over all groups. A binary local index
is always in range because \(b\) is a power of two. For \(b=1\)
take the sole index.

Write \(\sigma_G\) for the resulting absolute row index after
adding the fixed group offset. The Boolean guard for this group is
\[
 a_{\sigma_G}^*=1\ \Longrightarrow\
    p_G+\sum_{\substack{j\in G\\j<\sigma_G}} b_j^* L_j
       <\sum_{j\in G}{\bf1}_{j=\sigma_G} L_j .               \tag{7}
\]
The two within-group quantities are group totals for two more
vectors of bits, obtained by masking the right turns and decoding
the local index. Computing all the local masks by ordinary binary
equality and order costs \(O(n\log(b+2))\) gates. Two more
applications of §4 and one \(w\)-bit addition and comparison per
group fit the same budget. No signed subtraction needs to be
implemented in (7).

There are two distinct correctness obligations.

* For a propositional valuation satisfying the actual gate laws,
  the chosen selector really minimizes by its finite truth table.
  Thus (7) in every group is equivalent to all of (5), including
  when several cuts could fail.
* PA needs the implication **from a genuine path to the guard**.
  For this implication any in-range selector works. A genuine
  path meets every applicable inequality, so (7) follows at the
  selected index. Use the fixed arithmetic fact about a prefix
  sum split into whole groups and one local prefix, with the bit
  identities of §4. PA need not certify minimization of the chosen
  truth table.

This permits the selector circuit to be charged by its actual
gate records. No list of the \(2^{2b}\) wide minimum values is
printed.

## 6. Verification at a queried node or job

Let \(\Gamma\) be the concrete acyclic network of §2. Its inputs
are the activation and bottom bits, taken here as arbitrary.
Expose its per-node hit and branch flags and the result bits
of the jobs. PA is given a coded gate list and the fixed graph
of a run of \(\Gamma\). Prove the following universal tests by
the finite-slot argument. They involve a fixed number of queried
indices and structural paths, independent of \(m\).

**Structural guard.** For a supplied path check its root, its
termination at a one-token node and its child choices, with no
flags at other nodes. For example propagate a selected-root bit
in descending rule order. An active join must choose exactly one
branch and sends its bit to that child. Accumulate incoming bits
by OR. Inactive nodes must have no turns and an empty terminal
cannot be reached. Induction in descending order gives exactly
the one path. The number of edges is linear. Test clipping by
(7). Its position is the full right-turn sum in (5). To select
a length such as the retained length at an arbitrary queried
rule, take a further weighted sum with a one-hot vector by §4.
A query must not perform \(m\) separate full-width lookups.
A root, rule, label, flag or branch chosen by a small index can
use a direct selector over \(O(m)\) exposed entries, costing
\(O(m\log(m+2))\) units. Static dependencies at individual
rules have their own known indices.

**Prefix parities.** Supply one bit \(P_i\) per join. For an
arbitrary \(i\) with \(L_i=0\) require \(P_i=0\). Otherwise for
every guarded path in \(X_{a_i}\) at position \(L_i-1\), require
that \(P_i\) equal the right-turn parity of that path XOR its
terminal flip. These tests hold for the actual parities. Inside
PA each such position has a genuine path by the length bounds
and (1). The path satisfies (7). Induction in rule order,
using the earlier \(P_j\)'s, proves the retained prefix parities
correct. The whole parity is then \(P_i\) XOR the whole right
child parity, with the evident terminal cases.

**Branch checks.** For every assignment and every queried
terminal check its hit flag directly. At each queried join,
if the left child has no hit, choose right when the right
child hits and none otherwise. If the left
child hits, use every guarded path from it that follows the
network's selected branches to an active terminal. Choose left
exactly when its position is below \(L_i\). Otherwise choose
right on a right hit and none on a miss. Require the hit flag
to be equivalent to making a nonempty choice. These are
implications on query and path bits. They hold propositionally
by the external rank computation. In PA induct on the rule
index. For a hitting child the induction hypothesis supplies
a genuine path to the first hit following its selected branches.
Consequently the path guard cannot make the test vacuous where
a left-hit check is needed. The tested choice is correct, and
in the hitting cases extending the chosen child path gives a
genuine first-hit path at the parent. For a miss both candidate
pieces have been excluded. No numerical rank law for (4) has
been assumed inside PA.

**Job checks.** For any job request a guarded selected path in
each hitting root, ending at an active label. Use its position
to identify the winning side. On a left win the selected path
already gives the preceding parity. On a right win request
also an arbitrary guarded path at the same position in the
left root, without requiring it to follow a hit. Require the
output to equal one XOR the parity so obtained. When both
miss require the bottom XOR the whole left parity. In PA the
preceding inductions supply every required selected path, and
the equal lengths supply the arbitrary parity path. Hence
the tested bit is the actual job value.

### Why the universal tests have the stated cost

At the arithmetic level each test is an implication under the
valid query, assignment and run hypotheses. At the Boolean
level include the actual bit laws for all static constants,
connections and guard computations. A length digit enters the
sum through its chosen tile calculation. Its constant bits occur
in the shared calculation, with a wire to that output at each
use. One must include the actual wires in the gate hypotheses.
An arithmetic assertion of the tile's value alone would leave
the Boolean inputs to the carry chain unconstrained. Inputs outside range are
accepted by an explicit guard. For every bit assignment
satisfying these laws the candidate network is the chosen
circuit of §2 and each test holds: (7) filters out all
spurious paths, and the rank maps and final parities were
chosen by the true first positions. Thus the implication from
the bit laws to the guarded test is an **actual Enderton
tautology**. The free data include arbitrary path and assignment
bits. They are never restricted by an unproved assertion that
a supplied circuit is correct.

Use the same arithmetic bit predicates wherever a wire is
shared, or include and prove the relevant equivalences. Under
the common run hypothesis project each concrete gate law,
using a fixed number of PA instances per gate as in
[the earlier ledger](NEAR-QUADRATIC-CONVERSION.md#23-from-bit-gates-to-pa-proofs).
For arithmetic sums use §4 in place of a generic wide
computation. Conjoin by named prefixes and apply the tautology.
Use run existence and generalize the query variables. The
ordinary arithmetic conclusions about genuine paths follow
from the second implication of §5. There is one proof of
each universal test, rather than a copy per join.

All large tables used as circuits can be represented by a
list with one fixed-fan-in gate record per node. Its indices
are closed successor terms. Earlier-operand comparisons and
projections cost a bounded number of units per gate by §4.1.
The directory of exposed output ports has \(O(m)\) entries,
so an index into the full gate list is used **statically**
at each port. No dynamic selector over the full list is used.
The proof does not charge PA with generating a circuit for
a given monotone map or with checking its compressed table
description in addition to the gate list. Its correctness is
obtained by the universal tests above. Any bounded universal
collection of arithmetic slot conditions is built in index
order with one generalization template per slot.

Combining (2) with §§4–5 gives
\[
 O\left(m^2\frac{\log\log(m+4)}{\log(m+2)}
        +\frac{m^2}{b}
        +m\,\operatorname{polylog}m\right)
       =O(m^2/\sqrt{\log(m+2)})
\]
units. There are polynomially many names and premise numbers,
each costing \(O(\log(m+2))\) characters. This proves (3)
in a common namespace of polynomial size. If appended to a
previous proof, its length must also be included when bounding
the widths of the references.

## 7. Nested jobs and the remaining interface

Suppose that the supplied data connect these stream evaluations
to ordinary syntactic Boolean evaluation, with valid atoms,
correct common valuation bits, and the physical side children
and bottoms of each job referring only to earlier completed
labels or the initial atoms. This includes the ending and
stripped-prefix cases from
[the path decomposition](NEAR-QUADRATIC-CONVERSION.md#53-identifying-the-opaque-atoms).
Charge the proof of that interface separately. A fixed
finite-sequence induction in PA can now apply §6 to the
activation vector built from the actual labels at any valuation.
There is no requirement of statistical or logical independence
of the sides.

A subtlety is that a **discarded** part of a left child can
mention a later label. Directly connecting the inputs back to
the circuit outputs could then form a cycle. Instead take
independent propositional letters for the proposed label bits.
Compute the activation vector from those guesses and run the
acyclic circuit on that vector. Include equalities between the
guesses and the corresponding outputs as hypotheses of the
final propositional implication. Any assignment satisfying
them agrees, by induction on the **visible** dependencies,
with the true job values. The rank circuit computes the right
answer even on the discarded labels' arbitrary bits. Requiring
the full designated tautology outputs is consequently a
propositional consequence whenever the original designated
fields are genuine tautologies under the chosen atom
identifications.

For the arithmetic application the guesses are the actual
syntactic label bits. Obtain the run by gate induction and
the required output equalities by §6 and the verified
interface. Thus the constraints have witnesses. Apply the
final tautology under these hypotheses, then quantify over
the valuation to get the ordinary syntactic tautology
assertion. There are only \(O(m)\) connections besides the
circuit laws. This argument checks the joint decision step
without assuming small grammars for the merged event orders.

In particular the proof saves a factor of order
\(\sqrt{\log m}\) in this module compared with explicitly
listing all first-event ranks with their charged references.
It does not reduce the cost of finding general interval
roots, aligning two arbitrary unverified token streams or
certifying the rest of an Enderton proof file.

## 8. Finite replay

Run `python -B verify_rank_map_decisions.py` with assertions enabled.
The script checked all 5,004 nondecreasing maps of lengths one
through six into nine values, including 464 with exceptional
groups at the test block size. It compared the full and
selected clipping guards and checked tile sums on 23,328
turn vectors. A deliberately clipped path has the same
position as a valid path in a different child.

The random replay covered 134,400 paired evaluations, 4,051
legal paths and 3,344 clipped paths. It also checked 32
assignments on two length-250 disjoint event schedules and
all 256 guesses in a five-job example with hidden dependencies,
finding exactly one consistent output vector per input. A
130-bit position was computed without expanding its stream.
These are tests of the recurrences and small packed lookups.
They do not generate PA proof files, verify the asymptotic
operation count or supply a general Euler-to-stream conversion.
