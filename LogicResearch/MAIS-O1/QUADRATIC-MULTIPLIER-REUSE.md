# O1 — one arithmetic comparison for all product slots

This note sharpens the **nonaligned** numeral bridge in
[the near-quadratic conversion](NEAR-QUADRATIC-CONVERSION.md).
It retains the precise implementation assumptions and the other
syntax and certificate obligations there. The resulting classical
candidate for that realization is
\[
                    F(k,n)=O((k+2)^2)
\]
uniformly in the sentence cap. No matching lower bound, proof-file
compiler, or fully checked PA implementation is claimed.

## 1. The external input and the proof-length measure

The only additional circuit-complexity input is the existence,
for each $w$, of a Boolean multiplication circuit with $2w$ input
bits, $2w$ result bits and $O(w\log(w+2))$ bounded-fan-in gates.
David Harvey and Joris van der Hoeven,
[Integer multiplication in time $O(n\log n)$](https://annals.math.princeton.edu/2021/193-2/p04),
Annals of Mathematics 193 (2021), 563–617, explicitly include
the Boolean circuit model in the first paragraph of
[their introduction](https://www.texmacs.org/joris/nlogn/nlogn.pdf).
A fixed finite basis change to negation and implication changes the
gate count by at most a fixed factor. Use the circuit statement
directly. Simulating a general multitape machine gate by gate could
lose a logarithm.

The existence result is used in the metatheory to choose a finite
circuit for the particular width. We need no PA formalization of
its construction or correctness proof. Instead compare this circuit
propositionally with a schoolbook circuit **once** and generalize
over the index of the product in the trace. In the stated Enderton
calculus an arbitrary propositional tautology, including a circuit
equivalence with arithmetic atoms as inputs, is an axiom instance.
A circuit is printed by one literal definition per gate in
topological order, with the output names used in the asserted
formula. This costs a bounded number of paid names and punctuation
symbols per gate. The expanded axiom is the actual tree formula.
No extension axiom equating a free letter to a gate is needed.

## 2. A reusable product formula

Let $T$ code a list of records, each containing the two operands and
the claimed full product. Use total fixed arithmetic projection
graphs with a default zero value on malformed entries. Write
$X(T,j),Y(T,j),Z(T,j)$ for these projections. The symbols in this
paragraph are shorthand for formulas using the fixed graphs. In
particular every bit predicate is a fixed formula with arguments
$T,j,i$. Across all applications use the same literal realization
of each bit predicate, with consistently renamed bound variables.

For the chosen width take these input atoms, $0\le i<w$:
\[
    b_i=\operatorname{bit}_i(X(T,j)),\qquad
    e_i=\operatorname{bit}_i(Y(T,j)).
\]
Let $S_i(b,e)$ and $C_i(b,e)$ be the output formulas of the
schoolbook and chosen fast circuits, respectively, for $0\le i<2w$.
With the macro spelling above,
\[
                  \bigwedge_{i<2w}(S_i\leftrightarrow C_i)
\]
is a single tautology axiom. For **every** assignment to the input
bits the two output words are the same ordinary integer product.
This holds before the arithmetic substitution. Arbitrarily large
tautology-checking time does not enter the written symbol cost.

Here is a direct way to attach the schoolbook side to PA. Write
$P_j(T)$ for $X,Y<2^w$ and $Z=XY$ at that record. For
$0\le s\le w$ use the partial value
\[
 R_s=X(T,j)\big(Y(T,j)\bmod 2^s\big).
\]
These are graphs of fixed primitive-recursive arithmetic expressions
with $s$ as an argument. Fixed PA theorems give $R_0=0$,
$R_{s+1}=R_s+2^s X e_s$ with $e_s$ read as zero or one,
and $P_j(T)\Rightarrow R_w=Z<2^{2w}$.
At each of the $w$ additions the bit of the shifted addend at
position $i$ is zero for $i<s$, and otherwise is $e_s$ conjoined
with $b_{i-s}$, or zero above the $w$-bit input range under
$P_j(T)$. The arithmetic bit laws for a ripple sum, with carry
defined by overflow of the lower bits, are fixed PA theorems.
Use the named successive indices, shifts and comparisons of
[the finite-slot ledger](NEAR-QUADRATIC-CONVERSION.md#22-ground-tables-and-indices).
For each pair $(s,i)$, $0\le s<w$, $0\le i<2w$, a bounded
number of template instances gives the local bit and carry laws
under the common hypothesis $P_j(T)$. All arguments other than
the two free variables are closed index terms or fixed contexts
around them. Multiplications inside the arithmetic definitions of
$R_s$ are not evaluated by a ground computation. The recurrence
follows from distributivity and the next-bit remainder identity.

Include the zero bits of $R_0$, the zero entering carry for each
row, and the $2w$ output equivalences from $R_w=Z$. These boundary
steps cost $O(w)$ records. Use a fixed formula $p\to p$ and its
negation for the two circuit constants.

Conjoin the laws using prefix macros. Their propositional consequence
under the common hypothesis is
$\bigwedge_{i<2w}(\operatorname{bit}_i Z\leftrightarrow S_i)$.
The induction on the circuit here only verifies externally that
the implication from the laws is a genuine propositional tautology.
Taking the conjunction with the comparison axiom and using another
tautology and modus ponens gives the following literal formula,
which does not contain the schoolbook gates:
\[
 \forall j\,\left(P_j(T)\ \longrightarrow\
   \left[ Z(T,j)<2^{2w}\ \land\
    \bigwedge_{i<2w}(\operatorname{bit}_i Z(T,j)
                          \leftrightarrow C_i(b,e))\right]\right).       \tag{A}
\]
The variable $T$ is left free for use under the eventual trace
hypothesis. The number of records and references for the entire
derivation through (A) is $O(w^2+1)$, before charging the binary
length of each reference. This uses (A) only once at this width.

## 3. Charging every application

Use a list of $O(m)$ product records in the modular computation
trace, with a fixed number of product slots per binary grammar rule
including the quotient times the modulus. If necessary use a fixed
number of parallel lists for different slot types. Their legal
entries are defined by the fixed remainder recursion. Under the
trace hypothesis PA has each $P_j(T)$ by projection of that
recursion. Operand copies can be bound to the intended parent
or child slots by their bit equalities, costing $O(w)$ records per
slot with statically given indices. No random lookup by a variable
record number is repeated inside an application.

To specialize (A) at a concrete index use a closed term $U_j$.
The literal instance of the universal-elimination axiom contains
the generic (A), obtained by a reference, and the specialized
formula. Reprint **only the fast circuit** on the specialized input
atoms, by fresh gate names referring to earlier gates in that
copy. This is literal substitution after expansion: there is no
claim that a string macro can itself take arguments. All the bit
contexts have fixed size except the referenced index terms. A
fixed number of axiom records and modus ponens steps using the
two formulas costs $O(w\log(w+2)+1)$ occurrences of names and
punctuation per application, including the cost of building its
fresh macros. The list of all $2w$ specialized output equivalences
and their conjunction have the same bound. The slow circuit is
absent from every specialization, including its enclosing axiom.

Write $H$ for legality of the trace and $B_j$ for the bracketed
formula on the right of (A). For each application first use
$H\to P_j(T)$ and $P_j(T)\to B_j$ to derive $H\to B_j$.
In the final propositional implication include the **actual bit
equivalences** from $B_j$ in its antecedent. Including only
$P_j(T)\to B_j$ would allow a Boolean assignment to falsify the
arithmetic guard. Under $H$ all of the required unguarded bit
equivalences have now been proved.

Use these specialized bit equivalences as the product conditions on the
bit traces in the universal modulus comparison of
[§7.2](NEAR-QUADRATIC-CONVERSION.md#72-a-product-verifier-for-the-modular-bridge).
The remaining additions, inequalities, and equalities use
$O(w+1)$ bit laws per row, extending by a fixed number of carry
bits where necessary. On Boolean inputs the fast formulas force
the full product of the operand words. Hence every Boolean
assignment satisfying the reduction equations, range tests,
terminal conditions, and wiring equalities is a genuine residue
computation for its chosen modulus. The conclusion comparing the
two root residues is a propositional consequence for the actual
matching words. The arithmetic argument applies this tautology
to the PA-provably existing legal trace. The entire final
implication references the specialized tests as literal macros
or their named conjunctions. Any guards on the final comparison
use the legal modulus range as in §7.2. The subsequent least
common multiple argument is unchanged. To go from root bit equalities
back to integer equality use the finite-index induction of §2.2 of
the earlier note to collect the bounded universal over indices below
$w$, then apply bit extensionality with the established width bounds.
This adds $O(w)$ records.

## 4. Cost and dependencies

With $m=\Theta((k+2)/\log(k+2))$ and
$w=O(1+\min(m,\log(n+2)))$, the product part now costs
\[
 O\left((w^2+m(w\log(w+2)+1))\log(m+2)\right)
      =O(m^2\log^2(m+2)).
\]
The last factor pays for all premise indices and fresh names,
including when appended to the original proof. The individual
slot numbers are $O(m)$ and the total number of macros is
polynomial in $m$. Adding the other syntax costs from §§2–6 and
the final unbounded derivability argument gives the candidate
quadratic bound. No uniform construction of fast circuits inside
PA has been assumed. The proof depends essentially on the
all-tautologies axiom and on the literal-macro convention. The
concrete finite-slot arithmetic templates, including the syntax
proof outside this bridge, remain to be implemented and audited.
This changes the upper-bound analysis only. The full joint growth
question is open.

The independent AI proof check found no additional logarithmic charge
for reprinting the fast formula. The finite replay
`python -B verify_multiplier_reuse.py` compared serial and balanced
addition circuits on all 5,460 assignments at widths one through six,
checked 120 fresh index substitutions and 2,865 modular reduction
slots, and rejected five mismatched integer comparisons.
These small circuits exercise the comparison and reuse mechanism.
They do not implement the asymptotic multiplication family or check
PA proof files.
