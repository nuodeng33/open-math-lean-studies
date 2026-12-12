# O1 — equality certificates with carries bounded only at equality

Use the arithmetic and charged proof conventions of
[the joint letter problem](INDEXED-PARITY-CERTIFICATES.md)
and the [path circuits](JOINT-LETTERS-BY-PATH-CIRCUITS.md).
The latter exact circuit test computes a weighted sum at
**all** Boolean inputs. Here we do not need the value of
that sum even at the desired inputs. We need a Boolean test
with auxiliary signed carries. There is a small carry witness
whenever the actual position equality holds. Every accepted
witness forces equality. It is harmless for some other paths
to have very large true carries.

The main application gives linear PA units, including all
the arithmetic identification of the weights, when the
word-grammar left lengths and consecutive address gaps are
jointly sparse in certain **nonbinary** place systems.
These include Fibonacci lengths, variable partial quotients,
and an expanding recurrence with arbitrary long backward
edges. No binary digit sparsity assumption is imposed on the
lengths. The unit charge becomes a character charge by a
factor $O(\log(m+2))$ for polynomial-size certificates.
This is a classical template bound with the previous checker
assumptions. It is not a verified arithmetic proof file.

## 1. Input and criterion

Let the positive place values have a description
\[
  q_0=1,\qquad q_k=b_k q_{k-1}+\chi_k q_{p(k)}
       \quad (1\le k\le n),                                   \tag{1}
\]
where $b_k\ge1$ are integers, $\chi_k=0,1$,
$0\le p(k)<k-1$ when $\chi_k=1$, and $\chi_1=0$.
An absent extra edge contributes zero. Put
$L_b=\sum_{k=1}^n\lceil\log_2(1+b_k)\rceil$.

For a Boolean input take a signed sum of occurrences
\[
           D=\sum_{i=0}^n d_i q_i,\qquad
           d_i=\sum_{a\in E_i}\epsilon_a z_a ,                 \tag{2}
\]
where $\epsilon_a\in\{-1,1\}$, $z_a$ are Boolean ports
(possibly constants, repeated or correlated), and $s_i=|E_i|$,
$S=\sum s_i$. The lists are static. All prices below include
these occurrences. We specify a usable test of $D=0$.

Suppose nonnegative integers $B_j$ for $1\le j\le n$ satisfy
\[
  \sum_{i<j}s_i q_i+
  \sum_{\substack{k>j,\ \chi_k=1\\p(k)<j}} B_k q_{p(k)}
                                      < (B_j+1)q_j .           \tag{3}
\]
One may always choose them in decreasing order by flooring
the ratio of the left side to $q_j$. The sum of these bounds
matters. We prove a joint cost of
\[
              O(1+n+L_b+S+\sum_{j=1}^n B_j)                    \tag{4}
\]
units. In particular this is linear in $1+n+L_b+S$ in
each of the following two cases.

* **Adjacent extra terms.** All present extra terms have
  $p(k)=k-2$ and each $b_k=1$ at $k\ge2$ has an extra term.
  The first quotient can equal one. The standard recurrence
  $q_0=1,q_1=2,q_k=q_{k-1}+q_{k-2}$ is included.
* **Long extra terms.** Every $b_k\ge3$. Each extra edge
  can reach any allowed earlier index. There is no bound on
  how many later rules choose the same extra index.

A stated cost in units always counts all repeated occurrences
of a digit, with no free large coefficient in (2). The large
quotients in (1) have a different cost because each multiplies
one carry only.

## 2. Why a small witness exists

Starting at the top, replace each occurrence of $q_k$ by
(1). Denote its signed coefficient immediately before that
elimination by $C_k$. Thus
\[
 C_j=d_j+b_{j+1} C_{j+1}
            +\sum_{k:\chi_k=1,\ p(k)=j} C_k ,                 \tag{5}
\]
where the consecutive term is omitted at $j=n$.
At the end $D=C_0$. At the cut immediately before eliminating
$j\ge1$, one has the stronger exact identity
\[
     D=C_j q_j+\sum_{i<j} d_i q_i+
         \sum_{\substack{k>j,\ \chi_k=1\\p(k)<j}} C_k q_{p(k)} .
                                                                    \tag{6}
\]
Indeed the consecutive term from $j+1$ has reached $j$
and is already in $C_j$. The only contributions bypassing
$j$ use the extra edges. Substitution of (1) gives the next
identity by (5). If $D=0$, descending induction using (3),
$|d_i|\le s_i$ and integrality gives $|C_j|\le B_j$.
Let $B_0=0$ for the equality test. Conversely any integers
satisfying (5) and $C_0=0$ give $D=0$ by (6), without any
condition on their sizes.

### Total mass of the bounds

For the adjacent case $q_{j+2}\ge 2q_j$ and the sequence is
nondecreasing. Set $U_j=\sum_{i<j}s_i q_i/q_j$. Thus
$\sum_{j=1}^n U_j\le 3 S$ since
$\sum_{l\ge1}2^{-\lfloor l/2\rfloor}=3$.
Use the floor choice of (3). At most the edge from $j+1$
bypasses $j$, contributing $B_{j+1} q_{j-1}/q_j$ to the
ratio. With $B_{n+1}=0$,
\[
 B_j\le U_j+(q_{j-1}/q_j)B_{j+1}
     \le\sum_{k=j}^n(q_{j-1}/q_{k-1}) U_k .
\]
The inner geometric sum in the reverse direction, including
distance zero, is at most four. Hence $\sum B_j\le12S$.

In the long-edge case $q_{i+l}\ge3^l q_i$. Therefore
$\sum_j U_j\le S/2$. For one extra edge the total coefficient
of $B_k$ in the summed ratios at the intermediate cuts is
\[
               \sum_{p(k)<j<k}q_{p(k)}/q_j\le 1/2 .
\]
Adding the floor inequalities now gives $\sum B_j\le S$.
This estimate is insensitive to the ordering of different
long edges and to their lengths.

## 3. Checking all cuts at the claimed price

Use the [addition-output count terms](IMPLICIT-INSTANTIATION-WITNESSES.md#3-nonnegative-and-signed-counts).
Supply the $q_i$ by binary doubling and adding the previous
place for the nonzero bits of $b_i$, then adding the extra
place if required. The distributive identities with the
prefixes of $b_i$ give (1) in $O(n+L_b+1)$ units. To supply
a static product $a q_i$ for a nonnegative multiplier $a$
one may also use $a$ additions, with one distributivity
instance per increment. For the $s_i$ and $B_k$ the total
cost of the latter construction for all products in (3)
is $O(n+S+\sum B_k)$: a bound $B_k$ is used against its own
place and at most one extra place. The small multipliers
can use the common sequence of successor terms.

In particular (3) requires no fresh long sum at each cut.
Supply prefix sums of $s_i q_i$. For each present extra
edge insert the fixed product $B_k q_{p(k)}$ at cut $p(k)+1$
and remove it at cut $k$. Keep the sum of insertions and
the sum of removals separately. Add removals to the right
in (3), and compare by the implicit true comparison lemma.
There are at most two events per edge. Equality with the
indicated crossing sum follows by the following fixed
arithmetic scan rule: edges entering before or at the
current cut and leaving strictly later are exactly the
ones being counted. At an advance add the entering bucket
and subtract the leaving bucket. This is induction on the
cut for finite indexed lists. To charge the buckets explicitly
one can keep, at each possible extra destination, the list
of its sources. Insert the source indices in increasing order
when scanning the rules. Use the empty list initially, keep
one current head per destination, and perform one cons for
a present edge. Equivalently, the resulting buckets can be
checked by a single linked-list test. Each present source
points to the next smaller one with the same destination,
or to zero. Each destination has a head or zero. Check
destinations, decreasing indices, and that each source has
one incoming link from a head or another source. The last
property can be supplied by an inverse pointer list, checking
both composites at the static indices by projection. Following
inverse links must end at a head by strict increase in the
finite range. Thus every source occurs exactly once. The
product sums in those lists use one addition per link.
The leaving bucket is the source rule itself. The same
list conventions apply to (5) and the occurrences in (2).

All these graph laws use the
[finite-slot implementation](NEAR-QUADRATIC-CONVERSION.md#2-charging-finite-slots-and-universally-indexed-tests).
For clarity, when the list theorem needs a universal assertion
over actual indices, the proof uses one projection instance
per index followed by the prefix implication extending a
bounded universal from $i$ to $i+1$. The signed form is
represented by differences of nonnegative pairs. Induction
on the elimination index proves (6) for arithmetic inputs,
using the same fixed bucket law with signed products.
For (3) all comparisons are of **static**, correct
addition outputs after moving negative terms across.
No assertion about an unknown carry field has been accepted
as an arithmetic axiom.

## 4. Boolean guard and PA completeness

Take one port per summand of (2), respecting the specified
identifications. For $C_j$ use two lists of $B_j$ bits, the
first with weight $+1$ and the second with weight $-1$.
The represented integer is their signed sum. In PA any
integer $C_j$ with $|C_j|\le B_j$ can be represented by
the two masks of initial ones of lengths $(C_j)_+$ and
$(-C_j)_+$. This is a single fixed finite-sequence lemma,
including empty lists. The guard does not need to require
the initial-ones convention. For $C_0$ the two lists are
empty, so its value is forced to zero.

At row $j<n$ write
\[
   N_j=1+B_j+s_j+\sum_{k:\chi_k=1,\ p(k)=j}B_k+B_{j+1},
\]
omitting the final term at the last row. Then
$\sum_{j=0}^n N_j=O(1+n+S+\sum B_j)$. Test the equation
\[
     C_j-d_j-\sum_{k:\chi_k=1,\ p(k)=j} C_k=b_{j+1} C_{j+1}
                                                                    \tag{7}
\]
where the right side is zero at $j=n$.

The left side and $C_{j+1}$ together require at most $2N_j$
signed input bits. To count a list of bits use a complete
balanced binary addition tree padded to a power of two.
At height $h$ the outputs need $h+1$ bits. The number of
gates **and** arithmetic specializations for its local
bit laws is linear in the number of leaves: sum the
$O(h+1)$ charges at $O(N_j/2^h)$ nodes. The arithmetic
quantities are the counts in the corresponding sublists.
Each join uses the fixed concatenation law, width bound
and the bit recurrence for addition with carry. Supply the
actual sublists by binary joins of the designated port
occurrences, identifying leaf positions by the static
projections. This also proves that a copied count is the
same sum each time. Use separate counts for the two signs.

If $b_{j+1}>N_j$, require the left side and $C_{j+1}$ both
to be zero. This is equivalent to (7) since the left side
has absolute value at most $N_j$. The static inequality uses
the same count terms as §3. Otherwise both factors on the
right have $O(\log(N_j+1))$ bits. Use an ordinary schoolbook
multiplication on the nonnegative parts and compare after
moving both negative parts across the equality. All
intermediate results fit $O(\log(N_j+1))$ bits with fixed
headroom. The bit and carry specializations cost
$O(\log^2(N_j+1))=O(N_j)$ units by the
[schoolbook certificate](QUADRATIC-MULTIPLIER-REUSE.md#2-a-reusable-product-formula).
The small static multiplier bits follow from the binary
prefix construction of §3 in reverse, using the one-step
remainder law. The choice of case is static in each row.
All comparisons retain their full carries. The total
unit cost of the guard and these proofs fits (4).

Here the auxiliary carry bits have a specific use. For any
actual input satisfying $D=0$, PA forms the path-independent
elimination sequence by (5), proves (6) and the bounds by
§§2–3, and takes the arithmetic masks just described.
The guard is then true for them by the proved bit laws.
For soundness of a propositional implication consider
**any** Boolean values of the carry bits and gate bits
satisfying the actual gate laws and the guard. The ordinary
integer sums (7) give (5) and $C_0=0$, so (2) is zero
externally. No propositional assignment needs to produce
a witness for a false input. In particular one must not
replace an arithmetic equality premise by an unproved
assertion that a guessed guard will hold.

### Deterministic version

The same price gives an **actual circuit** for equality,
without witness inputs. Run (5) downwards. At each row compute
the signed sum, reject on leaving $[-B_j,B_j]$, and pass
zero after a rejection if needed to maintain the range.
If $b_{j+1}>N_j$ and $C_{j+1}\ne0$, reject immediately:
even subtracting all available terms cannot give a value
in the prescribed interval, by the definition of $N_j$.
Otherwise use the same counting and multiplication bounds.
To feed the next rows the two unary masks from a bounded
binary magnitude, decode all values through the binary
prefix tree on its low $\lceil\log_2(B_j+1)\rceil$ bits.
There are $O(B_j+1)$ nodes. The prefix flags mean equality
with a fixed prefix, and suffix ORs of the decoded flags
give the initial-ones masks. A zero bound needs no bits.
The gate laws plus the local bound checks establish all
of (7) on acceptance. In PA the direction from acceptance
to equality needs only the verified guard on the produced
bits, while the other direction can use either (6) with
the checked decoding, or the following implication. The
existential guard and the gate laws for both lists imply
acceptance of the deterministic list propositionally. Indeed
any admitted witness satisfies the unique downward recurrence
(5) within the same bounds, so no deterministic rejection
can occur. Apply that tautology to the PA witnesses above.

## 5. Joint letter tests and additional uses

Take $m$ as a bound on the original binary grammar size,
address grammar and explicit requests. Assume each left
length of a nonempty word join and each gap before a request
has a supplied **signed** expansion into places, with $S$
terms in total. We do not need the final gap in this
assumption. Allow a $q_0$ occurrence for each preceding
slot and charge these $O(m)$ bits as well. The identifications
with the supplied lengths or gaps each take constant units
after their positive and negative lists have been added.
Use true unary equality after moving negative terms across.
Use either a system in §1 or an arbitrary system (1) with
the certified bounds of (3). Compute (3) for the entire
static occurrence list.

On one arbitrary one-hot request and one arbitrary structural
path to a letter, compare the sum of left lengths at right
turns with the requested address. In (2) use the right-turn
bit at every occurrence of the corresponding length and
the negative sign for the address. The flags for gaps
through the selected request and for slots strictly before
it use just one suffix OR scan of the request vector. PA
connects these bits to the index by the successor recurrence.
[The path theorem](JOINT-LETTERS-BY-PATH-CIRCUITS.md#1-arithmetic-and-boolean-interfaces)
supplies the structural guard, label, position identity,
and existence for in-range coordinates. To identify the
signed sum with the actual difference of positions, distribute
the right-turn and gap bits over their digit lists. Each
labelled term contributes either its known signed value or
zero by multiplication by a bit. One can keep the original
order and the place order as two lists, with the occurrence
bijection and inverse certified by projections as in §3.
The invariance of finite sums under this permutation is
a fixed PA lemma. Thus the identification costs $O(m+S)$.

The external implication from the structural and carry guards,
the gate laws and the one-hot condition to the specified
letter is a genuine tautology when all answers are true.
Indeed every admitted path is to the specified position
by soundness of (7). For the actual witness path the equality
holds arithmetically, hence PA has the required masks and
gate witnesses by completeness. Applying the implication
and then projecting at all the requested indices proves
the joint test in
\[
                      O(m+n+L_b+S+\sum B_j)
\]
units. In the two classes of §1 this is $O(m)$ if
$n+L_b+S=O(m)$. This gives the corresponding arithmetic
tautology bound for the supplied spines of
[the indexed-parity reduction](INDEXED-PARITY-CERTIFICATES.md#2-from-letters-to-the-decision-list)
when their parity and gap grammars satisfy these hypotheses.

**Indexed address diagrams.** Alternatively supply a Boolean
circuit of size $I$ on a one-hot node of the actual address
addition grammar. Its outputs are signed place occurrences
on a common list of length $S'$ representing that node's value.
The representation need not be unique. This costs
$O(m+n+L_b+S+S'+I)$ units in the two classes of §1, with $S$
now counting just the word's left lengths. Indeed run the
address circuit on an arbitrary node and its children by
[the one-hot static maps](JOINT-LETTERS-BY-PATH-CIRCUITS.md#one-hot-inputs-and-static-edges).
Use the deterministic check above on the difference of the
parent and the sum of the children, and check zero and one
terminals against their prescribed values. For a correct
circuit acceptance on every actual node is a propositional
consequence of the gate laws, the one-hot rules and these
static connections. Here the verifier is deterministic, so
this implication does not suppose existence of unguarded
Boolean witnesses. The arithmetical soundness of acceptance
then proves the recurrence. Induction on nodes gives the
correct values. Use that circuit for the one requested
address in the path comparison, with a fresh carry guard.
Only constantly many tests use the common digit list, and
a constant number of copies changes (4) by at most a constant
factor for the two classes. No conversion of Fibonacci or
other place words into ordinary binary words is required.

As an example, take two one-letter words $W_0,W_{-1}$,
$W_1=W_0 W_{-1}$ and $W_j=W_{j-1}W_{j-2}$ for $j\ge2$.
One may exchange the children independently or use different
earlier words of the appropriate two lengths. Use
$q_0=1,q_1=2,q_j=q_{j-1}+q_{j-2}$. All left lengths
are individual places. A list of up to $m$ gaps each equal
to one such length, in arbitrary order subject to fitting
inside the queried word, needs just one term per gap.
This yields a linear-unit test in the joint grammar and
request budget. More generally the cost uses the total
number of signed occurrences over the entire list.

The result does not give a sparse place description or a
small indexed address circuit for all addition grammars.
It leaves the general joint letter problem and the full
joint asymptotic for O1 open.

## 6. Checks

Independent AI review checked the two mass bounds, the
arithmetic cut costs and both applications. Run
`python -B verify_equality_carries.py` for 30,375 signed
arrays including 597 equalities, 192 longer constructed
tests and extra cases with quotients through $2^{1000}$.
The replay checks all cuts and the early rejection for
oversized multipliers. It does not generate PA proofs.
