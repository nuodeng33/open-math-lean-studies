# O1 — joint letter tests by path and address circuits

We use the [joint letter problem](INDEXED-PARITY-CERTIFICATES.md#1-a-joint-letter-test)
with its ordinary PA proof templates, exact literal strings,
implicit witnesses and paid namespaces. A binary word $W$
has a concatenation grammar. The $q$ requested addresses
$t_i$ are given by an addition grammar from zero and one,
for instance by accumulating the supplied gaps. Their claimed
letters are $b_i$. Let $m\ge2$ bound the numbers of rules and
requests up to constant factors. We charge the input grammar,
auxiliary data, records, indices and definitions. One unit is
a gate, static projection, grammar rule or fixed template with
a bounded number of references. For polynomial sizes one unit
costs $O(\log(m+2))$ symbols.

Here are two bounds for **arbitrary** such tests, assuming the
claimed letters are true. All circuits have bounded fan-in.

1. Suppose a circuit of size $P$ takes a one-hot request index
   to the branch choices of the actual path to $t_i$. There
   is a joint proof using $O(m\log(m+2)+P)$ units. This applies
   even if the path circuit comes from an unverified method.
   Always $P=O(m^2/\log(m+2))$ is possible. No assumption on
   the left lengths or the query gaps is needed.
2. For each join $j$ let $L_j$ be the length of its left child.
   Let $C$ be the size of a circuit for the exact unsigned sum
   $\sum_j z_j L_j$ on arbitrary input bits $z$. Let $I$ be
   the size of an indexed circuit returning the value of any
   requested **node** of the address addition grammar, including
   its internal nodes. The joint proof uses $O(m+C+I)$ units.
   The exact variant allowing a different address representation
   is in §3.

In particular we get a **linear** $O(m)$-unit test under the
following two conditions simultaneously.

* The left lengths have a total of $O(m)$ signed binary digits
  of nonzero weight, using positions of size $O(m)$. There is
  no sparsity requirement on the right lengths or on the
  total lengths of the joins.
* All requested $t_i$ are integer linear combinations of a
  fixed number of arbitrary $O(m)$-bit integers with coefficients
  bounded by a fixed polynomial in $m$. The coordinates may
  be unrelated across requests. Only the existence of such a
  description matters.

The first condition includes arbitrary binary decision diagrams
in which each node of height $k$ has two children of height
$k-1$, and any additional joins with sparse left lengths.
There is no fixed bound on the number of nodes at a height.
The second includes arbitrary arithmetic progressions, with
an unrestricted $O(m)$-bit step and initial address. Section 5
gives families in this class where even the joint grammar of
the actual **binary address digits** requires
$\Omega(m^2/\log m)$ rules. The same lower bound holds for
the list of branch words and for the cut-word representations
of the [simultaneous cut obstruction](TIGHT-JOINT-CUT-OBSTRUCTION.md).
Thus the linear proof can bypass all three explicit descriptions.

## 1. Arithmetic and Boolean interfaces

Use the [finite slot convention](NEAR-QUADRATIC-CONVERSION.md#2-charging-finite-slots-and-universally-indexed-tests).
A concrete Boolean gate list has a fixed PA evaluation graph.
Static earlier-index comparisons and list projections cost
constant units per gate. For a constant number of runs, prove
the input, output and local gate laws of their bit predicates
by specializing fixed formulas. If the actual laws imply a
Boolean conclusion for every assignment to the underlying input
bits, the implication from their conjunction is an Enderton
tautology. This gives the conclusion in PA by the proved laws,
existence of runs and generalization. We only invoke this
principle for the concrete gate lists below.

Use the [unary count terms](IMPLICIT-INSTANTIATION-WITNESSES.md#3-nonnegative-and-signed-counts)
for the word lengths and address additions. They give one
recurrence per rule, and a constant number of units per
true equality of two addition outputs by literal successor
identity. Certify the word lengths as counts in the string
grammar by the concatenation laws. Small indices needed only
as static slots need no binary expansion. All arrays can be
given as suffix lists with their actual projections. Positions
are zero based. Empty children can be bypassed by static
aliases with the empty-word and concatenation identities.
If there are no requests the statement is vacuous. Otherwise
the root is nonempty. Use an $O(m)$ bit width with headroom
for the sum of all grammar lengths and for the requested
addresses, each at most exponential in $m$.

### One-hot inputs and static edges

A one-hot vector has one set bit. We also allow the all-zero
vector for an absent index. PA can define the vector for a
variable index $a$ by the bit predicates $a=j$ at the
successive closed indices $j$. For a positive index range
$1,\ldots,n$, the cumulative OR through $j$ is
$0<a\le j$. The new bit excludes all preceding ones.
With this recurrence and a range check we can connect the
arithmetic singleton to the Boolean one-hot condition in
$O(n)$ units. In particular there is no repeated binary
comparison of an $O(\log n)$-bit address at all $n$ slots.

A fixed partial map $f$ on the indices sends a singleton $e_i$
to $e_{f(i)}$, with $e_0=0$ for absence. Use one OR per
preimage, with empty OR zero. The total gate cost is linear.
For the arithmetic connection one can instead supply the two
singleton masks as inputs with their one-hot laws and, for each
$i$, the local implication that the input bit at $i$ forces
the output bit at $f(i)$ or the absence flag. The latter
implications follow from the actual static projections of
$f$ in a bounded number of records per $i$. Include a sentinel
bit for absence, tested as the zero case. This realizes the
same map and proves both directions required for a genuine
arithmetic query. The convention also handles two child slots
mapping to the same earlier index.

### A structural path

Represent the path to one letter by visited and turn bits in
the original grammar. In decreasing topological order propagate
the visiting bit from a selected root to exactly the indicated
child of each visited join, accumulating incoming bits by OR.
Forbid nonzero choices away from the path. The two edges are
distinguished even at a join of identical children. The process
reaches one terminal and returns its label. This uses $O(m)$
gates. For a fixed rule list the gate laws are precisely the
specializations of this descent recursion. One may scan the
outgoing edges instead, maintaining incoming ORs at their fixed
destinations. There are two edges per join and all incoming
lists together have linear size. The structural induction in PA
uses acyclicity and the child projections.

For the vector $z$ of right turns the position is
\[
                           X(z)=\sum_j z_j L_j .                \tag{1}
\]
A fixed PA induction on concatenation proves the formula and
that every in-range position has a path. We do not allow
prefix truncations in this lemma. A path can start at a
variable root via a one-hot input. In particular, always taking
the right edge from a nonempty root $U$ gives a right-turn
vector $D(U)$ with $X(D(U))=|U|-1$.

## 2. Positive verification of supplied path circuits

For a one-hot request index $i$, run the proposed path circuit
and check the structural conditions and the terminal label
$b_i$. Once the output is known to be a path, it remains to
prove the **positive identity** $X(z)=t_i$. Compute both sides
modulo an arbitrary auxiliary input $2\le p\le 4(M+2)$, where
$M=O(m)$ is a padded count large enough that both numbers
are less than $2^M$. For a path, (1) is bounded by the word
length. Alternatively use the bound on the sum of every left
length. A fixed linear multiple of the rule count plus a
constant suffices.

Run the word-length and address addition recurrences on
residues, each step by one addition and at most one
conditional subtraction of $p$. Sum the selected residues
in (1) the same way. Select one terminal bit or requested
residue by the one-hot bits. These operations use
$O(m\log(m+2))$ gates with their ordinary PA addition,
comparison and remainder laws. For example a residue of a
join is the corresponding child sum modulo $p$ by the fixed
residue addition lemma. The static child projections are
independent of the chosen modulus. The range guard and
intermediate sums include an extra carry bit.

The implication from all the gate laws to the guarded
structural test, correct label and modular equality is a
tautology on the actual lists. In PA the path run is fixed
**before** generalizing over $p$. Thus the same position
equals $t_i$ modulo all these integers. The lcm of the
integers through $2a$ is at least $2^a$ since the central
binomial coefficient divides it and is at least $2^a$, as in
[the earlier modular bridge](NEAR-QUADRATIC-CONVERSION.md#72-a-product-verifier-for-the-modular-bridge).
Use $a=M+2$ to infer equality and then the requested letter.
The structural path, its output letter and the queried
address use the same index. Specializing the resulting
universal assertion to all requests costs $O(q)$ units by
the index projections. This proves the first bound.

For existence of the asserted worst-case $P$, use the
[packed lookup](SMALL-RESIDUES-AND-SAMPLED-RANKS.md#2-packed-tables-and-monotone-maps)
on the actual array of $O(m)$ path-bit rows of width $O(m)$.
To apply the formula for shorter rows, split the columns
into groups of $O(\log(m+2))$. The per-group additive cost
is $O(m^{1/4}\operatorname{polylog}m)$, so even over all
groups it is $o(m^2/\log(m+2))$. Convert a one-hot input to a
binary address by a priority tree. At height $j$ a vertex
uses $O(j+1)$ gates to select a relative index. Summing over
the tree gives $O(m)$ gates. In particular if the actual
path map has a linear circuit, §2 gives $O(m\log(m+2))$ units.

Using just one guessed residue to guard an implication about
an arbitrary path would not work. A wrong position can agree
at that residue. Here the proposed paths give the same
answers for **all** moduli, so the implication certifies
positive equalities.

## 3. A linear-cost way to use exact circuits

### The left lengths alone

Let $C(z)$ denote a proposed Boolean list of size $C$ for
(1), including its answer bits. To certify it in PA test:

1. $C(0)=0$.
2. $C(z+y)=C(z)+C(y)$ on disjoint bit vectors.
3. At every join $j$ with left child $U$, require
   \[
                           C(e_j)=1+C(D(U)).                   \tag{2}
   \]

All equalities are integer equalities with carries checked.
For (2) take one arbitrary join index, choose its left child
by the one-hot rule, and generate $D(U)$ by the all-right
descent. This costs $O(m)$ auxiliary gates. Apply the gate
implications separately to the three tests with a bounded
number of copies of the list. They are complete by (1).
For soundness PA first obtains linearity on bit masks by
adjoining singletons in increasing order. By induction on
the joins, all right turns in $D(U)$ have earlier indices
and their singleton values have already been identified.
Consequently (2) gives $C(e_j)=|U|$. No separate lookups of
the binary expansion of a left length are used. The list
with no join slots is treated as the constant zero map.

### The address list

Take a nonnegative addition grammar allowing a bounded number
of extra constant terminals, each with an $O(m)$-bit
expansion. Give an exact circuit $I(e_j)$ for the value of
a single requested node of that grammar. The universal tests
are just zero on an absent index, the prescribed constant at
a terminal and the sum of the two child results at a join,
again keeping carries. Use an arbitrary one-hot node and
a constant number of child singleton queries. Terminal
comparisons can share the same binary constant for each
of the bounded types. These assertions imply the true
recurrence at every node, hence correct output by induction.
The price is $O(m+I)$ units. Each nonstandard constant
terminal here means a fixed natural number depending on the
input, with its actual bits supplied. It has a linear-unit
proof of its value by binary doubling and addition, using
the unary count terms to identify it with any equal
addition output. Proving its bit values can use a chain of
successive quotients by two and the fixed shift identity
at the low bit, with $O(1)$ instances per digit. Equivalently
use the ordinary $O(m)$-bit constant slot representation.

We may use an auxiliary positive addition grammar with two
designated outputs $u_i,v_i$ per request, provided that
\[
                              u_i=t_i+v_i .                    \tag{3}
\]
The equalities have constant cost per request by literal
unary equality once the addition grammars have been given.
Only this auxiliary grammar needs the indexed circuit. Its
size and its $O(m)$-bit constant descriptions are charged.
This permits a wholly different representation from the
original addition grammar inside the proof.

### Applying the circuits

Take one arbitrary request and an arbitrary structural path.
Guard the claimed letter comparison by
$C(z)+v_i=u_i$ using the exact indexed outputs. The implication
holds for every assignment satisfying all the actual gate laws,
because it concerns exactly the paths to the stated letter.
No unknown arithmetic input is assumed to satisfy an equality
propositionally. PA now has the identifications of the two
circuits and (3). Every actual request has an in-range position,
as can be certified by the unary comparisons or the gap sum.
The PA descent argument therefore supplies a path satisfying
the guard. The resulting universal proof and its projections
cost $O(m+C+I)$ units. This proves the second bound.

## 4. Linear applications

**Sparse signed digits.** Write each $L_j$ as a signed sum of
powers of two of exponent $O(m)$, and suppose these expansions
have $S$ summands in all, with $S$ polynomial in $m$. Then
$C=O(m+S)$. For each sign form the sum of the input bits
shifted by the indicated exponents, using one copy of $z_j$
per summand of $L_j$. Within a column three bits reduce to a
bit and a carry in the next column using constant gates.
Each reduction lowers the total number of bits by one. Once
there are at most two bits per column, one wide addition
suffices. The intermediate width is $O(m)$ by the polynomial
bound on $S$. Subtract the negative sum from the positive.
Section 3 verifies the output without having to supply PA
with a separate expansion certificate per summand.

**A bounded number of large basis integers.** Suppose
$t_i=\sum_{j=1}^d c_j v_{ij}$ for fixed $d$, with $c_j$
nonnegative integers of $O(m)$ bits, and $|v_{ij}|$ at most
a fixed polynomial in $m$. Signs of basis elements can be
absorbed into coefficients. Split signed contributions
between $u_i$ and $v_i$ of (3), using a different index
for the coefficient $v_{ij}$. Split each coefficient
magnitude into a bounded number of digits in base $m+1$.
Replace each $c_j$ by the bounded list of basis integers
$c_j(m+1)^k$ at these digit positions. Each still has
$O(m)$ bits. The only facts PA needs about the new constants
are their bits and the true identities (3).

For each new basis integer $c$, make nodes $0,c,2c,\ldots,mc$
by repeated addition. Join the selected multiples in each
positive and negative output by a bounded number of additions.
All nodes of this auxiliary grammar have externally known
coordinates in the new bases between zero and $m$ per slot.
Use separate slots for the different original indices and
digit positions, even in case of numerical equality. There
are $O(m)$ nodes. For one queried node extract the coordinate
of each slot by OR over the preimages of $0,\ldots,m$ and
a linear-size priority tree as in §2. There are only a fixed
number of such extractions.

It remains to multiply a fixed $O(m)$-bit number $c$ by
an input of $\ell=\lceil\log_2(m+2)\rceil$ bits. For
$b=\max(1,\lfloor\ell/3\rfloor)$ tabulate all multiples
of the input by $0,\ldots,2^b-1$ by repeated addition,
using $O(2^b\ell)=O(m)$ gates. Write $c$ in radix $2^b$.
Choose the digit multiples by fixed wires from this table
and shift to the digit positions. They have at most
$\ell+b$ bits. Group by digit position modulo
$\lceil(\ell+b)/b\rceil$, so within each group the shifted
words are disjoint. This is a bounded number of channels,
each of width $O(m)$. A bounded number of linear additions
therefore computes the product, and then the indexed answer,
in $O(m)$ gates. This proves the linear case.

The result covers the address case of
[the repeated-block automaton example](INDEXED-PARITY-CERTIFICATES.md#4-a-linear-family-of-arithmetic-answers)
and arbitrary arithmetic progressions on its full table.
A supplied prefix of a dyadic table can be treated by the
whole table followed by a single prefix comparison, charging
the given grammar sizes and the one cut. No divisibility,
special binary blocks or fixed automaton width are required.

## 5. A simultaneous obstruction to explicit binary addresses

Here the linear case applies even though a grammar for
the list of binary digits cannot be used at linear cost.
For all sufficiently large $r$ put
\[
      h=\lceil8\log_2 r\rceil,\qquad
      H=r+\lceil\log_2(r+1)\rceil .
\]
There is an integer $2^{r-1}\le c<2^r$ with the following
properties. Use the first $2^H$ Thue–Morse bits as $W$,
and addresses $t_i=i c$ for $1\le i\le r$. Both the grammar
and the address additions take $O(r)$ rules, including any
required gaps. The dyadic grammar uses powers of two as its
left lengths. The joint test has an $O(r)$-unit proof by §4
for its true answers. Yet each of the following requires
$\Omega(r^2/\log r)$ binary rules.

* The $H$-bit words of all $t_i$, even restricted to odd $i$.
* The words of left and right turns for the requested leaves
  in the dyadic grammar.
* A prefix or suffix of $W$ supplied at every requested cut,
  allowing either orientation at each cut.

To prove existence take $c$ uniform on the indicated half
interval, so it is uniform modulo $2^a$ for $a\le r-1$.
For odd $i$ consider the length-$h$ binary windows of $i c$
starting at low-bit offsets $0\le j\le r-1-h$. If two
different pairs $(i,j),(i',k)$ with $j\le k$ give equal
windows, then
\[
      \operatorname{dist}\big((2^{k-j}i-i')c,
                             2^{k+h}\mathbb Z\big)<2^k .
\]
This follows by removing the two low remainders. The multiplier
is nonzero, and its power of two divisor $2^e$ is one when
$j<k$, at most $r$ when $j=k$. Modulo $2^{k+h}$ the product
is uniform among the multiples of $2^e$. Thus the probability
of this event is at most $(r+2)2^{-h}$, by counting the
multiples in the indicated neighborhood of zero. Over all
pairs of windows the probability of any collision is
$O(r^5 2^{-h})=o(1)$. Therefore there are $\Omega(r^2)$
distinct factors of length $h$ in the joint words with
probability tending to one. Each binary rule can account
for at most $h-1$ different such factors by the lowest
concatenation crossing the chosen factor. This proves the
first bound. The path words in this grammar are exactly
the padded addresses in most-significant-first order.

For the third bound use also the following separation. For
each $1\le d\le r$ and $h\le k\le r-1$, the probability of
\[
                 \operatorname{dist}(dc,2^k\mathbb Z)
                                \le 2^k/r^6
\]
is at most $2/r^6+r2^{-k}$ by the same counting. The sum
of these probabilities is $o(1)$. Fix a $c$ avoiding all
these events and all window collisions. For $r\le k\le H$
the distance is at least its value at $r-1$, thus at least
$2^k/(4(r+1)r^6)$. The same lower bound holds from $h$
through $H$. Apply the [endpoint-weight argument](TIGHT-JOINT-CUT-OBSTRUCTION.md#3-charging-rules-by-distance-to-an-endpoint)
with $5\cdot 2^h$ in place of the base distance $5D$, and
$32(r+1)r^6$ in place of $16HD$ in its large-node threshold.
Indeed at node length $s$ take $k=1+\lfloor\log_2(s/5)\rfloor$.
A large node satisfies $h\le k\le H$, and the lower bound
on separation exceeds $s/(20(r+1)r^6)$. Thus this rule
cannot be large near two of the chosen endpoints. The
base distance and threshold are polynomial in $r$, while
every supplied side has length at least $2^{r-1}$.
The logarithmic weight at each root is $\Omega(r)$ and
each unexpanded node contributes $O(\log r)$. Taking the
more numerous orientation gives the third bound.

This construction shows why the indexed circuit can save
even when supplying all digit strings has a sharp joint
cost. The lower bound concerns those descriptions only.
It does not prove hardness of arbitrary PA proofs.

## 6. Scope

The proof templates are conditional, and no arithmetic
proof file is generated. The general obstruction remaining
in §3 is the cost of an exact subset sum circuit for the
left lengths and of an indexed circuit for the address values.
Their underlying addition grammars have linearly many nodes,
which by itself gives no linear bound here on these Boolean
circuits. Section 2 trades these computations for a circuit
of the actual paths and small modular checks. Neither argument
settles the general linear joint test or the full aligned
conversion.

Run `python -B verify_path_letters.py` in this directory.
The finite replay checked 192 singleton equations, 23,328
disjoint unions, 1,140 all-modulus comparisons and 14,360
signed combinations. For three seeded long examples it
checked 41,760 address windows for distinctness within each
example, 88,960 phase inequalities and 576 corresponding
letter tests without expanding the full words. These checks
exercise the integer constructions and the Boolean identities.
The asymptotic charges and PA templates are mathematical
arguments.
