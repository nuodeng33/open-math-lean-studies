# O1. Sharing exact-value tests in the syntax certificate

Research note, 12 December 2026. This gives a logarithmic saving in the candidate upper bound for the natural charged Enderton realization. It uses the implementation assumptions of [Near-quadratic conversion, §1](NEAR-QUADRATIC-CONVERSION.md), including PA-provable correctness of the natural unbounded proof predicate and the stipulated lexer and numeral conventions. The proof is classical. The arithmetic template and proof-file audit obligations of that note remain. The improvement for unlike bases uses an additional external preprint result, identified separately below.

## 1. Bounds

Let $F(k,n)$ have the original joint meaning. Write $K=k+2$, $\lambda=\log_2 K$, and fix a sufficiently large padded bound $m=\Theta(K/\lambda)$ on the packed grammar, output fields and essential proof records. The first claim, which requires no new multiplication theorem, is a joint charged syntax certificate costing
\[
                     O(m^2\log(m+2))=O(K^2/\lambda).          \tag{1}
\]
This gives the same bound on $F$ throughout the fixed-width aligned formula-code realization. For direct positional codes generally, let $M_{\rm bit}(w)$ be an upper bound on the size of a bounded-fan-in Boolean circuit giving the full product of two unsigned $w$-bit words. We can take a nondecreasing bound by padding. With $w=O(1+\min(m,\log(n+2)))$ the claim is
\[
 F(k,n)=O\big((m^2+mM_{\rm bit}(w))\log(m+2)\big).            \tag{2}
\]
Thus the published $O(w\log(w+2))$ multiplier alone gives (1) also for unlike bases when $\log(n+2)=O(K/\lambda^2)$, and preserves the previous quadratic bound for the other caps. Using the external circuit estimate of §4, for every fixed $0<\eta<1/2$ the general candidate becomes
\[
 \boxed{F(k,n)=O_\eta\!\left(
     \frac{K^2}{\lambda^{1/2-\eta}}\right)}
 \quad\text{uniformly in }n.                                 \tag{3}
\]
For example, $\eta=1/4$ saves the fourth root of the logarithm. This is $o(k^2)$. No fixed power saving $O(k^{2-\delta})$ or matching joint estimate follows.

## 2. Lookup of a table of small integers

The $O(m^2\log m)$ Boolean work estimate in [the earlier §6](NEAR-QUADRATIC-CONVERSION.md#6-assembling-unbounded-derivability) includes a rectangular table with $O(m^2)$ entries, each carrying a bounded number of small integers. Scanning every entry bit by bit on every universal lookup costs one logarithm before the cost of references. The following argument replaces only that part of the earlier proof. It does not apply to an arbitrary table of $m^2$ unrelated long words.

Fix a power $q=2^b=\Theta(m)$ large enough for both axes, every field of an entry, all tags and the designated absent value. Tables may have a fixed number of channels. Pad to $q\times q$ with legal default entries, separating channels when necessary. One channel is the concrete map
\[
             A:\{0,\ldots,q-1\}^2\longrightarrow\{0,\ldots,q-1\}.
\]
There are only a fixed number of **dynamic** lookups per universal test. A test may have further statically addressed dependencies. The same arithmetic formula for the lookup is used at all concrete entries.

### 2.1. Paying for the data

Use the closed successive terms $U_0=0,\ U_{a+1}=S(U_a)$ and the nested list pairing terms from [the earlier §2.2](NEAR-QUADRATIC-CONVERSION.md#22-ground-tables-and-indices). Encode a table entry $a$ by **one reference to $U_a$**. Store a list of row codes, each a list of $q$ such entries. In a row build suffix lists from the end and project them from the full list in a forward pass. The next suffix follows from the preceding suffix by one tail and the head by one cons identity. Do this also for the outer row list. Fixed PA projection and composition lemmas therefore certify every assertion
\[
                \operatorname{Entry}(A,U_i,U_j,U_{A(i,j)})
\]
with a bounded number of records per cell in addition to a bounded number per row. The list codes are closed terms with references to earlier literal definitions. Their possibly huge arithmetic values are never printed as numerals. A bounded number of records per cell also checks that its value lies below $U_q$, by the previous index-difference macros $S^{q-a}[-]$. Successive bounded universals over columns and then rows collect the well-formedness clauses. There are $O(q^2)$ definitions, projections and proof steps in total. Each has a fixed number of references, with $O(\log(m+2))$ symbols per reference. This charges the $\Theta(q^2 b)$ possible bits of table information once at the symbol level.

Use the decoded table of naturals in the arithmetic verifier. Its mathematical predicates, including bounds, presence, order checks and inverse slots, do not require a particular bit serialization of this auxiliary data. These are witness tables for **unbounded** ordinary derivability. They are not injected into the original raw proof as uncharged fields. Where bit outputs are required the next paragraph connects the arithmetic slots to their binary values.

### 2.2. A single dynamic lookup

Let the input words be $X,Y$ and the result word $Z$, each $b$ bits. They are fixed arithmetic projections from the query and its trace. Write $H$ for the common arithmetic hypothesis saying that the trace follows the specified arithmetic operations on the concrete data. In particular it implies $X,Y,Z<q$ and $\operatorname{Entry}(A,X,Y,Z)$. A possibly invalid address can be masked to a default and flagged by separate guard logic before this lookup. In a computation with wider indices, represent the address by its low $b$ bits and an overflow test, using the actual index only in the valid case. This costs $O(m)$ bit operations for each of the fixed number of wide inputs. Padding cannot silently turn an out-of-range certificate into a valid one.

For each $i<q$ define once the literal conjunction
\[
 E_i(X)=\bigwedge_{h<b}
   \begin{cases}
    \operatorname{bit}_h(X)&\text{if bit }h\text{ of }i\text{ is }1,\\
    \neg\operatorname{bit}_h(X)&\text{otherwise}.
   \end{cases}
\]
Use the exact same input bit predicates as in the other gates of the test. Define $E_i(Y),E_i(Z)$ in the same way. These are separate literal macros on these particular operands. They have no argument-substitution privilege.

For each $i$ derive under $H$ the equivalence $E_i(X)\leftrightarrow X=U_i$ and similarly for $Y,Z$. The bit values of all $U_i$ are available from the halving identities in the earlier §2.2, at $O(qb)$ records. In the forward direction the prefix of length $s$ gives agreement of all bits below $U_s$ with $U_i$. Extend this bounded universal by the next conjunct and the ground bit fact. At $s=b$ use PA bit extensionality below $2^b$. Conversely each bit follows by equality in a fixed arithmetic bit predicate and its ground value. Use shared prefix conjunctions to keep a bounded number of references per step. The equality $U_q=2^b$ uses the $b$ doublings among the same indices. This takes $O(qb)$ records and references, paid once per lookup, not per table cell.

At a cell $(i,j)$ with known value $a$, the two projected address equalities, the concrete entry from §2.1 and the functionality of the fixed graph give $Z=U_a$. Composing with the three already proved equivalences uses a bounded number of propositional and fixed arithmetic steps. Thus PA proves under $H$ every clause
\[
           (E_i(X)\land E_j(Y))\longrightarrow E_{A(i,j)}(Z).
                                                                    \tag{4}
\]
The heads of the clauses are references to the **shared exact-value formulas**. No bit of a $b$-bit cell is copied separately at this step. Conjoin all the clauses using named prefixes. The total number of steps and name occurrences for the lookup, including the dictionaries, is $O(q^2+qb)=O(m^2)$.

In the final Enderton tautology use (4) itself in the antecedent, after proving $H$ implies its conjunction. The arithmetic hypothesis $H$ alone would put no propositional restriction on arbitrary output bits. For any assignment to the actual bit letters, exactly one of the $q$ address tests for $X$ and exactly one for $Y$ holds. Their clause forces all bits of $Z$ to the right value. This is an ordinary Boolean argument on the **expanded** literal formulas. It works with data-dependent addresses, including outputs of preceding lookups, because the test computation is acyclic. The same argument covers multiple output fields with a fixed number of channel copies. A fixed number of instantiations therefore costs $O(m^2\log(m+2))$ characters in all.

## 3. Why the other syntax terms fit (1)

Here is the inventory required to apply §2 to the earlier construction. Count a unit for a constant-size template and a bounded number of references before charging their binary names. A single bit operation with its PA law has this cost by [the earlier §2.3](NEAR-QUADRATIC-CONVERSION.md#23-from-bit-gates-to-pa-proofs).

| Object or pass | Units |
|---|---:|
| Packed grammar and ordinary proof records, lexical fragments, root and template intervals, name and opaque-atom representatives, adjacent name-order witnesses | $O(m)$ rows with $O(m)$ bits each |
| Bracket and rank queries, variable-dependent protection and term weights, searches on the unmatched opening and closing streams, first appearances and parity | A fixed number of passes of $O(m)$ operations on $O(m)$-bit words |
| Boundary data and cut lengths of the two streams | $O(m)$ rows with $O(m)$ bits each |
| Ordered first-event lists and inverse tables, including dynamic probes for an arbitrary queried event and its neighbor | $O(m^2)$ cells in a fixed number of channels as in §2 |
| Decision chains for all joins in normal and stripped modes | $O(m^2)$ fixed gates with statically addressed predecessors |

In particular, the event slot stores a side, a previous label, a preceding parity bit and possibly a presence flag. Its inverse stores a slot or absence. The full $O(m)$-bit first-occurrence rank is recomputed only for the constantly many entries named by a query as in [the earlier §5.4](NEAR-QUADRATIC-CONVERSION.md#54-decision-tables-and-the-cost-of-ordering). The stream search for a queried label compares it to the local data of an earlier stream rule, not to every event in the large tables on each descent. The small static fields of $O(m)$ grammar rows may still be unfolded into bits. The $O(m^2)$ decision-chain gates are a different use of the large table. When writing their projection laws, take the actual row and column, use the preproved entry projection once, and specialize the fixed recurrence to its earlier output slot. The earlier label and the slot indices are closed $U_a$ terms. No binary decoding of those indices or new dynamic access per decision gate is needed. The recurrence is Boolean after those static projections. A table of input labels, if queried dynamically, has only $O(m)$ entries.

A flattened address for a whole two-dimensional table is unnecessary. The row and column fields of the annotations are already separate. Padding rows, the two evaluation modes and the two sides are handled by a fixed number of channels. No table with a growing third dimension is used. Small indices requiring a full set of bit proofs range over $O(m)$ values, with the exception of long data genuinely processed bitwise in the first three rows of the inventory. A proof line number is a written reference, never an arithmetic slot whose entire bit table must be certified. The bounded-index induction to collect $O(m^2)$ decision laws can use row and column bounds in succession.

Consequently the total is $O(m^2)$ units and $O(m^2\log(m+2))$ written symbols. The arithmetic proof of the implication from the verified data to ordinary derivability is unchanged, apart from using the numerical entry graph above. This proves (1) for the syntax part. The aligned numeral bridge costs no more by [the earlier §7.1](NEAR-QUADRATIC-CONVERSION.md#71-obtaining-the-two-expressions).

## 4. The unlike-base comparison

### 4.1. Dependence on Boolean multiplication

Use the width and residue graph of [the earlier §7.2](NEAR-QUADRATIC-CONVERSION.md#72-a-product-verifier-for-the-modular-bridge). Computing $w$ uses actual relevant word lengths. The upper bound on $w$ is independent of a possibly much larger printed cap. In [Quadratic multiplier reuse, §§2–3](QUADRATIC-MULTIPLIER-REUSE.md), replace the fast multiplication circuit by any bounded-fan-in circuit of size $M_{\rm bit}(w)$ with the required full product. The schoolbook comparison with free slot variable costs $O(w^2+M_{\rm bit}(w))$ units once. A literal specialization reprints only the fast part and its inputs and outputs, costing $O(M_{\rm bit}(w)+w+1)$ units. Under the legal arithmetic trace derive the output bit equivalences at each slot. These actual bit equivalences, the bounds as bit tests, the wires and the reduction equations go into the antecedent of the universal residue implication. Use propositional constants such as $p\to p$ and its negation if the circuit has constant wires.

There are $O(m)$ products. The cost of this bridge is therefore
\[
 O\big((w^2+m(w+1+M_{\rm bit}(w)))\log(m+2)\big)
\]
for the polynomial circuit sizes in use. Since $w=O(m)$, (1) absorbs the $w^2$ and $m(w+1)$ terms. This proves (2), including the subsequent lcm argument and the literal $\Box P$ step. Retaining the original proof as a prefix and appending MP costs at most an additional $O(k+\log(m+2))$. The padded $m$ makes the logarithmic reference bound valid in the combined file.

### 4.2. External input for (3)

The needed estimate is
\[
       M_{\rm bit}(w)=O_\eta\big(w(1+\log(w+2))^{1/2+\eta}\big) .
\]
This is a statement about ordinary Boolean gates. It does not follow by simply substituting a multitape time bound. [Zhou Kangyun, *Uniform Quantum Fourier Transforms from Fast Integer Multiplication*, Proposition 3, p. 5](https://hexagonmath.org/pdf/2611.01104v1#page=5) gives this circuit statement directly. A second route is [Tejasvi Singh Tomar, *Lower bounds for inner product and Kronecker powers*, Theorem 5.34(ii), pp. 62–63](https://hexagonmath.org/pdf/2612.00225v4#page=62), absorbing the extra iterated logarithms into an arbitrarily small power of the logarithm. These are recent preprints. For clarity the second route can be reduced to the following specific external algebraic result.

Use the field-uniform upper bound for formal polynomial multiplication from [OpenAI, *The logarithmic exponent of finite Fourier transforms*, theorem source, lines 9–15](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/packing.tex#L9-L15). For each $\alpha>1/2$, the product of two length-$d$ polynomials has a division-free arithmetic circuit of $O_\alpha(d(1+\log d)^\alpha)$ binary operations over a field, uniformly in that field and including scalar multiplications. The following is Tomar's block reduction with the smaller word products priced by [Harvey and van der Hoeven, introduction and Theorem 1.1](https://www.texmacs.org/joris/nlogn/nlogn.pdf#page=1).

For $w\ge4$ let $h=\lceil\log_2 w\rceil$ and $d=\lceil w/h\rceil$. Use base-$2^h$ input digits as polynomial coefficients. Each nonnegative integer convolution coefficient is less than $d2^{2h}\le 2^{3h}$. Choose a prime $2^{3h}<p<2^{3h+1}$ by Bertrand's postulate. Thus the outputs over $\mathbb F_p$, written as least residues, are exactly these integer coefficients. Constants of the Boolean circuit can depend on $w$.

Set $s=3h+1$. Addition or subtraction modulo $p$ takes $O(s)$ gates. For multiplication let $v$ be the ordinary product of two least residues and hardwire $a=\lfloor 2^{2s}/p\rfloor$. Since $v<2^{2s}$, the candidate $\lfloor va/2^{2s}\rfloor$ is the correct quotient or smaller by one. Subtract its multiple of $p$ and make one conditional correction. This uses a fixed number of $O(s)$-bit ordinary multipliers, shifts and linear-size arithmetic, hence $O(s\log(s+2))$ bounded-fan-in gates by the published Boolean multiplier theorem. Recombine the convolution coefficients shifted by their digit positions. Group them by position modulo three so that the at most $3h$ bits in each shifted coefficient are disjoint within its group. Two linear-size additions suffice. The total is
\[
 O_\alpha\big(d(1+\log d)^\alpha h\log(h+2)+w\big)
       =O_\eta\big(w(1+\log(w+2))^{1/2+\eta}\big)
\]
by taking $\alpha=1/2+\eta/2$. Small widths have fixed circuits.

This use of the field-uniform result concerns existence of circuits in the metatheory. The arithmetic proof compares the chosen finite circuit against the schoolbook one, so no primality search, field construction or asymptotic theorem is invoked in the generated PA proof. Neither the external preprint nor its formalization has been independently reverified here.

### 4.3. Substitution of the bounds

From (2) the more detailed upper bound is
\[
 O_\eta\left(K^2/\lambda+
 K\,w(1+\log(w+2))^{1/2+\eta}\right).
\]
Substituting $w=O(K/\lambda)$ gives (3). With only the published $O(w\log(w+2))$ circuit, substituting $w=O(K/\lambda^2)$ instead gives $O(K^2/\lambda)$ as claimed in §1. The syntax saving is independent of either recent preprint. The full unlike-base saving uses the stated additional mathematical input. The original file grammar, admissible axioms and formula coding have not been changed.

## 5. Limits

The bit-level PA cost model, the Euler fragment invariants, the finite trace specialization and the proof-predicate assumptions of the earlier notes are still needed. No concrete PA proof generator or Lean formalization of this result is supplied. The improvement in §2 depends on a fixed number of dynamic queries into a concrete table with small output labels. It gives no claim that repeated arbitrary-address RAM accesses have constant proof cost. The term $m^2$ remains in the number of event and decision slots and the bit cost of grammar descents. The result is a subquadratic upper-bound candidate in the little-oh sense and leaves the growth at arbitrary joint inputs open.

## 6. Review and exact replay

Independent AI review checked the local selector charges, the
specialization count and both substitutions into (2). The cited
statements were checked in Zhou Proposition 3, Tomar Theorem 5.34(ii),
and the field-uniform polynomial theorem source. This is a check
of their hypotheses and conclusions, not an independent proof of
those external circuit bounds.

Run `python -B verify_o1_selectors.py`. The seeded replay checked
the clauses on 1,040 concrete tables and 295,040 bit assignments,
including every one-bit table. It also checked 1,470 integer products
through the digit convolution with the reciprocal correction and
three disjoint-shift groups. The implementation uses direct finite
convolution as a reference. It does not verify the external
asymptotic circuit theorem, the PA templates or the claimed overall
proof length by execution.
