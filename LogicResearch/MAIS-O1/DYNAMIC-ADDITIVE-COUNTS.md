# O1 — dynamic additive counts by integer elimination

Use the [charged Enderton conventions](NEAR-QUADRATIC-CONVERSION.md#1-statement-and-implementation)
and the [finite slot argument](NEAR-QUADRATIC-CONVERSION.md#2-charging-finite-slots-and-universally-indexed-tests).
This note removes the dependence on the number of names in the
**additive** part of the [substitution test](BLOCKED-BINDER-CERTIFICATES.md#4-binding-and-term-substitution).
The position of a surviving binder is a separate problem.

## 1. The count query

Number the vertices of a fixed directed acyclic graph from \(1\)
through \(m\), with at most two edges from each vertex to earlier
vertices. Count parallel edges separately. Write \(A_{ih}\) for
the multiplicity of the edge from \(i\) to \(h\), and put
\[
       N=(I-A)^{-1}=I+A+\cdots+A^{m-1}.
\]
For two **input** bit vectors \(\lambda,\mu\) of length \(m\),
compute the exact nonnegative integer
\[
                  F(\lambda,\mu)=\lambda^{\mathsf T}N\mu.       \tag{1}
\]
Equivalently, set \(c_i=\mu_i+\sum_{i\to h}c_h\) in increasing
order and return \(\sum_i\lambda_i c_i\). This counts paths of
length zero as well. We have \(c_i\le 2^i-1\), so
\(F<2^{m+1}\).

**Claim.** There is a bounded-fan-in Boolean circuit for (1) with
\[
          O\left(\frac{m^2\log\log(m+4)}{\log(m+2)}\right)       \tag{2}
\]
gates. Under the stated finite slot assumptions the same bound
holds in PA units, including certification of correctness for
all inputs on the given graph. Each unit has a bounded number of
references, hence costs \(O(\log(m+2))\) symbols in a common
polynomial namespace. A fixed number of queries fits the bound.
The circuit returns a **single sum**. It need not output all
\(m\) wide intermediate counts.

## 2. A bound on the sizes of the pivots

Set \(L=\lceil\log_2(m+2)\rceil\), \(B=2^L\).
Starting with the rational matrix \(R=N\), while some entry
has absolute value greater than \(B^2\), take a maximum absolute
entry \(p=R_{ab}\). Record the column \(u=R_{\cdot b}\) and
the row \(v^{\mathsf T}=R_{a\cdot}/p\), then update
\[
                       R\gets R-uv^{\mathsf T}.
\]
This zeros row \(a\) and column \(b\) permanently, so there are
at most \(m\) steps. Use \(j\) to index the steps, and \(s\) for
their number. Write
\[
        t_j=\lceil\log_2 |p_j|\rceil,\qquad Q_j=2^{t_j}.
\]
In particular \(t_j>2L\). We claim
\[
               \sum_{j=1}^s t_j\le 3m,\qquad s\le m/L.           \tag{3}
\]

For the sharper rank bound in (3), consider the lists \(I_0,J_0\)
of selected row and column indices in pivot order. Elimination
on the minor \(N[I_0,J_0]\) has the recorded pivots in that
order, since every update restricted to these entries is the
same outer product subtraction. Its determinant is the product
of the pivots. Let \(E_I,E_J\) have the corresponding coordinate
unit vectors as columns. In the matrix
\[
      \begin{pmatrix} I-A & E_J\\ E_I^{\mathsf T}&0\end{pmatrix}
\]
subtract \(E_I^{\mathsf T}N\) times the top block of rows from
the bottom block. The resulting diagonal blocks are \(I-A\) and
\(-N[I_0,J_0]\). The former has determinant one. In the original
matrix each top row has sum of absolute values at most four
and each bottom row has sum one. The absolute determinant is
at most the product of these row sums, by expansion over
permutations. Thus
\[
                    \prod_j |p_j|\le 4^m .
\]
As each \(|p_j|>2^{2L}\), this proves the rank bound.
Rounding the logarithms up costs at most \(s\le m\),
giving the first inequality in (3). The argument applies to
every initial pivot list, including the empty list.

Only exact integer calculations are needed to find these data.
If \(D\) is the signed product of previous pivots, each entry of
\(W=DR\) is an integer. For a row and column still available,
append them to the previous pivot lists. Elimination on that
minor gives determinant \(D R_{ih}\). The other entries are zero.
Starting with \(D=1,\ W=N\), the new denominator is \(W_{ab}\)
and the new numerator entries are
\[
                   (W_{ih}W_{ab}-W_{ib}W_{ah})/D .
\]
The preceding minor argument proves exact divisibility. These
elimination computations belong to the external construction.

## 3. A coarse approximation with exact recovery

Use signed integer columns
\[
 U_{ij}=\lfloor u^{(j)}_i\rfloor,\qquad
 V_{hj}=\lfloor Q_j v^{(j)}_h\rfloor .
\]
Maximality of the pivot gives \(|u^{(j)}_i|\le Q_j\) and
\(|v^{(j)}_h|\le1\). In particular the two rounded integers
have magnitude at most \(Q_j\), even for negative entries.
Each rounded outer product differs from the corresponding
exact one by less than two in each entry, by
\[
 |u_i v_h-U_{ij} V_{hj}/Q_j|
 \le |u_i-U_{ij}|\,|v_h|
         +|U_{ij}|\,|v_h-V_{hj}/Q_j|.
\]
The final residual has entries at most \(B^2\) in absolute value.
Consequently
\[
   \left|N_{ih}-\sum_j U_{ij}V_{hj}/Q_j\right|
                         \le B^2+2m<2B^2.                      \tag{4}
\]
Put \(t_*=\max(\{0\}\cup\{t_j\})\), \(Q=2^{t_*}\). The signed
integer
\[
       Z=\sum_j 2^{t_*-t_j}
           \left(\sum_i \lambda_i U_{ij}\right)
           \left(\sum_h \mu_h V_{hj}\right)                    \tag{5}
\]
satisfies \(|Z/Q-F|<2B^4\), since there are at most \(m^2\)
selected pairs. In particular these data can lose polynomial
absolute precision per entry.

Compute the true residue \(r=F\bmod M\), \(0\le r<M\), for
\(M=16B^4\) by the defining count recurrence using only the low
\(4L+4\) bits at each gate and in the final sum. The output is
\[
                r+M\left\lfloor
                   \frac{Z-Qr+QM/2}{QM}\right\rfloor .         \tag{6}
\]
Indeed \(F=r+Mk\) for an integer \(k\), and the quotient inside
the floor is strictly between \(k\) and \(k+1\) by (4)–(5).
This also covers \(s=0\), when \(Z=0\). The floor is signed
division by a power of two. It can be realized by dropping low
bits in sign-extended two's complement.

## 4. Boolean charge

The modular pass takes \(O(mL)\) gates. We describe how to
obtain all the inner sums in (5). For the positive and negative
parts of \(U\) separately, concatenate the nonnegative entries
of each row using one field of width \(t_j+L+1\) per column.
Do the same for \(V\). By (3) each of these four arrays has
\(m\) rows of common width \(O(m)\). A bit-selected sum of rows
has each field below \(m2^{t_j}+1\), safely within its width.
Hence no carry crosses the field boundaries. Subtract the two
parts to obtain each signed sum.

Here the packed row words need only specify wiring in a Boolean
circuit. The following cost is for a sum of \(m\) such fixed
words under arbitrary input bits. Take
\(g=\max(1,\lfloor L/4\rfloor)\). Pad to groups of \(g\)
rows. For each group build once the population count of every
subset of its \(g\) input bits. Computing the counts independently
costs
\[
             O((m/g+1)2^g g\log(g+1))
\]
gates in total. At bit position \(a\), the number of selected
ones in that group is one of these population counts. Its
index is the fixed subset of rows having a one there. Connect
the corresponding wires to the column addition. For every
column, add the incoming carry to this count, emit the low
bit and pass on the high bits. Starting at zero, the carry
stays below \(g\). Each column takes \(O(\log(g+1))\) gates.
Retain any final carry. The group sums and their final wide
addition cost
\[
          O((m/g+1)m\log(g+1))
\]
gates. This gives (2), since \(2^g=O(m^{1/4})\). Only a fixed
number of instances of the construction is used. The references
to a subset's count reuse its actual input bits in that group.

For column \(j\) the multiplication in (5) has width
\(O(t_j+L+1)\). One can multiply the unsigned magnitudes by
splitting at half width and recursively multiplying the two
low parts, the two high parts and the sums of parts. Subtract
the first two products from the last for the middle coefficient.
This uses three products of width at most \(\lceil w/2\rceil+1\)
at width \(w\), and \(O(w+1)\) gates for the rest. Using a
fixed base case above width four, or shifting the size by
three before bounding the recursion depth, gives
\(O((w+1)^{\log_2 3})\) gates. The total over all columns is
\(O(m^{\log_2 3})\) by (3). The \(s\) additions after shifts
cost \(O(sm)=O(m^2/L)\). For example every absolute shifted
summand is at most \(m^2 2^{2t_*}\), and their absolute sum
at most \(m^3 2^{2t_*}\). Width \(2t_*+6L+10\) suffices for
signed accumulation and the numerator and final operations
in (6). The final answer may be taken in \(m+2\) bits, extending
by zeros as necessary. These costs prove the Boolean claim.

## 5. PA certification by addition and the singleton recurrence

Use a finite Boolean gate list \(C\) with the implementation
of §§3–4, both masks as inputs and \(m+2\) answer bits. Give
the list as explicit static data with its earlier wire indices.
Use a fixed PA evaluation graph for a bounded-fan-in gate list.
It has total, unique evaluations on bit vectors by induction
on the list. For any such list, PA proves that the next two
properties imply it computes (1) on the given graph.

* For all \(\mu\), the zero first mask returns zero. For every
  vertex \(i\), with child slots \(a_i,b_i\) and missing slots
  denoted by \(0\), require
  \[
        C(e_i,\mu)=\mu_i+C(e_{a_i},\mu)+C(e_{b_i},\mu),
        \qquad e_0=0 .
  \]
  Here \(e_i\) for \(i>0\) is the singleton mask.
* For all \(\mu,\lambda,\kappa\) with disjoint first masks
  \(\lambda,\kappa\), require
  \[
        C(\lambda\lor\kappa,\mu)=
                           C(\lambda,\mu)+C(\kappa,\mu).
  \]

Induction on \(i\) identifies all singleton values with the
finite count recurrence. Induction on successive prefixes of
a mask, adjoining a singleton precisely at its set bits, gives
the requested sum. This is a fixed PA argument with the list,
graph and length as parameters.

To prove the two properties for the actual list, use the
[universal gate test](NEAR-QUADRATIC-CONVERSION.md#23-from-bit-gates-to-pa-proofs).
For the first property, allow an arbitrary vertex number in
range. An ordinary scan of the \(m\) rows with \(L\)-bit
indices retrieves the two child slots. Form each singleton by
comparing the index with \(1,\ldots,m\), so a missing slot
gives the zero mask. Obtain \(\mu_i\) by selecting the indicated
input bit. This uses \(O(mL)\) extra units. The second property
uses an arbitrary pair of masks with a disjointness guard.
Compare answers after zero extension, keeping the extra carry
bits on the right sides to impose integer equality.

In each test a constant number of copies of the list are
connected to the indicated mask bits. Under the arithmetic run
hypothesis use one projection of a concrete gate and a fixed
bit-law specialization per gate per copy. Include the shared
input and output identifications, literal constants, guards and
comparison gates. The implication from the conjunction of these
bit laws to the guarded conclusion is an actual Enderton
tautology by §§2–4, for every assignment of the input bits.
Apply it under the run hypothesis, then use existence of runs
and generalize. This step costs a bounded number of units per
gate and wire. The explicit list with its projections and
earlier-index proofs has the same charge by the
[ground table argument](NEAR-QUADRATIC-CONVERSION.md#22-ground-tables-and-indices).
In particular the packed coefficient arrays determine which
population-count wires occur in the list. They need no
independent digit projection proofs. The determinant estimate,
rounding argument and multiplier correctness are used externally
to justify the tautologies.

It follows that PA can replace each required count in a further
universal test by the output of this list on the corresponding
masks. The semantic identification uses the proved recurrence
and additivity. Each additional occurrence of the list in a
Boolean test pays for its gate projections afresh. A bounded
number of occurrences preserves (2).

## 6. Intervals and names

In a concatenation grammar use \(\mu_i=1\) exactly at terminal
rules representing a term-variable leaf with queried name \(x\).
The class identifiers use the previously checked
[name labels](BLOCKED-BINDER-CERTIFICATES.md#3-parsing-and-syntax-witnesses).
All \(m\) equality and type checks cost \(O(mL)\) units.
Then the path recurrence counts the desired occurrences in a
whole rule.

For a strict prefix ending just before a specified position,
take a structural path to that position. Each right turn
contributes its whole left child. Give **each possible turn**
a separate auxiliary vertex with one edge to its left child
and zero input \(\mu\). This allows two turns to contribute
the same grammar rule twice. The graph still has \(O(m)\)
vertices. The first mask selects exactly the auxiliary vertices
of the right turns. A whole-word prefix can select the original
root, and an empty prefix can select nothing. The interval
count is the difference of two prefix counts on the same
root. The fixed descent and subtraction identities hold in
PA by the ordinary path induction. Arbitrary subsequences of
a fixed \(O(m)\)-slot chunk array work the same way, using one
auxiliary vertex per slot.

Thus in an unprotected term prefix the count \(X\) in the
weight \(N_{\rm term}-X+XT\) can be supplied for any queried
name \(x\) at the cost (2). The term-opening count and
replacement length use the same construction or the earlier
static sums. A fixed number of products of width \(O(m)\)
fits (2). This handles the dynamic count even if distinct
substitution instances use different names. It does not by
itself decide which occurrences are protected or give a
complete conversion estimate for unrestricted names.

## 7. Finite replay

Run `python -B verify_dynamic_additive_counts.py` with assertions
enabled. The integer replay checked 69,888 mask pairs and
353,808 disjoint unions over all four-vertex ordered child
lists. It also checked 576 cases on deeper graphs with up to
five retained pivots, including negative factors, repeated
children and values exceeding the modulus. The packed
population counts were compared with direct selected sums.
There were 4,080 interval and name tests against literal words.
These tests exercise the arithmetic and the certification
identities. The PA cost statement is conditional on the
indicated proof templates. No PA proof file or formalized
checker is produced here.
