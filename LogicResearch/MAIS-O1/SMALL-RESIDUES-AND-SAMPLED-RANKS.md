# O1 — small residues and sampled ranks

Use the same assumptions and charges as in
[uniform compressed syntax](UNIFORM-COMPRESSED-SYNTAX.md).
Write $K=k+2$, $\lambda=\log_2(K+2)$, $m=\Theta(K/\lambda)$,
$L=\lceil\log_2(m+2)\rceil$. All logarithms in estimates are
base two. For each fixed $\varepsilon>0$ our **conditional
improvement** is
\[
  O_\varepsilon\left(\frac{m^2(\log(L+2))^\varepsilon}{L}\right)
       \quad\text{PA units for the syntax certificate}.           \tag{1}
\]
In the aligned fixed-width realization it gives
\[
        F(k,n)=O_\varepsilon\left(
          \frac{K^2(\log(\lambda+2))^\varepsilon}{\lambda^2}
                            \right)                              \tag{2}
\]
uniformly in $n$. Section 7 further reduces the factor
$(\log(\lambda+2))^\varepsilon$ to a product of squared
iterated logarithms. No bound on the number of queried names
is added. For different radices this improves only the syntax cost.
The changes affect Boolean circuits whose correctness in PA uses
the earlier universal tests. None of the nonuniform tables below
needs an additional arithmetic copy.

The prior cost $O(m^2\log(L+2)/L)$ in units has two sources of
the growing factor. The first is addition of static columns under
input masks. The second is the interval circuit, including monotone
maps, choice of a local winning component, and ranking a promised
key. We treat all four operations.

## 1. Selected sums in logarithmic groups

Keep the power-of-two group size $h=\Theta(L)$, $h\le L/32$
of [the group-sum certificate](UNIFORM-COMPRESSED-SYNTAX.md#2-logarithmic-groups-of-fixed-wide-columns).
There are $O(m)$ fixed unsigned words of width $O(m)$ with one
input bit per word. We need the selected sum in each group of
$h$ rows, then optionally the prefixes of whole groups.
Zero padding is understood. Finitely many small $m$ can use
direct circuits.

Let $b=\lceil\log_2(h+1)\rceil$. Divide the columns into
consecutive digits of $b$ bits. In one group at one digit,
write $d_i$ for the row digits and $z_i$ for the input bits.
We need
\[
                    D=\sum_{i=1}^h z_i d_i < 2^{2b}.             \tag{3}
\]
We will compute this exact value for
$O_\varepsilon(b^{1+\varepsilon})$ gates per digit after a
shared preparation in the group. Choosing an arbitrary digit
vector as a single lookup index would require $hb$ bits.

### Small moduli and shared tables

Choose pairwise coprime integers $q_j\ge2$ of size at most
$4b+2$ with product $P\ge2^{2b}$ and
$\sum_j\lceil\log_2 q_j\rceil=O(b)$. Indeed take the maximal
prime powers up to $4b+2$ and stop at the first product that
reaches the threshold. Their full product is
$\operatorname{lcm}(1,\ldots,4b+2)$. For $a=2b+1$ the central
binomial coefficient $\binom{2a}{a}$ divides this lcm because
the exponent at a prime $p$ is a sum of zeros or ones, one per
power of $p$ at most $2a$, by counting multiples in factorials.
Also $\binom{2a}{a}=\prod_{i=1}^a(a+i)/i\ge2^a$.
The final multiplier at the stopping point is at most $4b+2$.
Taking ceilings costs at most one bit per modulus and there are
$O(b)$ moduli.

Let $\ell=\lceil\log_2(4b+3)\rceil$ and
$r=\max(1,\lfloor h/\ell\rfloor)$. Split every group into
subgroups of at most $r$ rows. For each subgroup and each
$q_j$, prepare a circuit on these particular input bits
for every vector of residues $a_i\in[0,q_j)$ in that subgroup.
Its output is $\sum_i z_i a_i\bmod q_j$. Simple additions with
one conditional subtraction at each step suffice. For large
$h$, $q_j^r\le2^h$. The preparation for every modulus and
subgroup together costs at most $2^h\operatorname{poly}(h)$
gates per group.

For a given digit select by static wires the residue vectors
$d_i\bmod q_j$. Sum the subgroup answers modulo $q_j$. There
are $O(\ell)$ subgroups. The additions over all moduli cost
$O(b\log(b+2))$ gates per digit. The tables are shared across
all digits, using exactly the same input bits within a subgroup.

### Reconstructing a digit sum

For clarity, multiplication on $v$ bits has a Boolean circuit
of size $O_\delta((v+1)^{1+\delta})$ for each fixed $\delta>0$.
Split into $a$ blocks for a sufficiently large fixed $a$ with
$\log_a(2a-1)<1+\delta$. Evaluate the two block polynomials
at $0,1,\ldots,2a-2$ and multiply recursively. Interpolation
with a fixed common denominator recovers the coefficients.
Each evaluation, linear combination, shift, carry and division
by the fixed denominator costs $O_a(v+1)$ gates. For division
read bits from high to low, maintaining the remainder in a
fixed finite range. Use signed arithmetic for intermediate
linear combinations. The $2a-1$ child widths are at most
$\lceil v/a\rceil+O_a(1)$, so the recurrence gives the claim
by shifting the width by a sufficiently large constant and
using fixed base cases. This is a deterministic circuit
version of the [fixed-point product calculation](NEAR-QUADRATIC-CONVERSION.md#72-a-product-verifier-for-the-modular-bridge).

Using the residues of (3), compute
\[
       c_j=((D\bmod q_j)(P/q_j)^{-1})\bmod q_j,\qquad
       Y=\sum_j c_j P/q_j ,
\]
where the inverse is taken modulo $q_j$. These inverses are
constants. All $c_j$ together cost $O(b\log(b+2))$ gates by
ordinary small multiplication and binary division with a
remainder of $\lceil\log_2 q_j\rceil+1$ bits.

Use a binary tree balanced in the number of moduli. For a set
$S$ in the tree put $P_S=\prod_{j\in S}q_j$ and
$Y_S=\sum_{j\in S} c_jP_S/q_j$. Leaves output $c_j$. For two
children $A,B$ compute
\[
                 Y_{A\cup B}=Y_A P_B+Y_B P_A .
\]
The static products $P_A,P_B$ are constants. As
$Y_S<|S|P_S$, the widths required per node are
$O(\sum_{j\in S}\lceil\log_2 q_j\rceil)$, summing to $O(b)$
at each level. With $\delta=\varepsilon/2$ the cost per level
is $O_\varepsilon(b^{1+\varepsilon/2})$. There are
$O(\log(b+2))$ levels. Finally $Y/P$ is below the number of
moduli, so reduce by testing and conditionally subtracting
the shifts of $P$ in descending order at cost
$O(b\log(b+2))$. The residue modulo every $q_j$ agrees with
$D$, and $0\le D<P$. Hence the result is exactly (3).
This proves the claimed cost per digit without a multiplication
theorem as an external input.

Add the incoming carry to $D$, emit the low $b$ bits and
pass the high bits onward. The carry starts at zero and
stays below $h$, since $D\le h(2^b-1)$. Emit the final carry
too. In total there are $O((m/h+1)(m/b+1))$ digit sums.
The preparation over all groups costs
$O((m/h+1)2^h\operatorname{poly}(h))$ and the whole-group
prefixes cost $O(m^2/h)$. This gives (1).

The circuit can also be used in
[dynamic additive counts, §4](DYNAMIC-ADDITIVE-COUNTS.md#4-boolean-charge)
for each of the four selected packed words. That lemma's
other operations fit (1). The rankwise products there cost
$O(m^{\log_2 3})$, the shifted additions $O(m^2/L)$ and the
low-bit pass $O(mL)$.

## 2. Packed tables and monotone maps

We use the following consequence of the
[packed Boolean lookup](RANK-MAP-DECISIONS.md#circuit-size-of-a-monotone-map).
An arbitrary static array of $N=O(m)$ rows with
$W=\operatorname{poly}(L)$ bits per row has a lookup of cost
\[
          O\left((1+N/L)W+m^{1/4}\operatorname{poly}(L)\right).
                                                                  \tag{4}
\]
Indeed split into blocks of a power-of-two length between
$L/16$ and $L/8$ for large $m$. Decode the high address once.
Prepare all Boolean functions of the low address on the same
bits. Each column of each block chooses one function by static
wiring. Mask and combine the outputs in that column. This works
also for a polynomial number in $L$ of different arrays, with
the additive polynomial increased accordingly. Give safe defaults
at unused addresses.

For any nondecreasing map with $O(m)$ inputs and integer outputs
in $[0,O(m)]$, use input groups of $\Theta(L)$ consecutive
indices, padding with repetitions of the last value. In each
group let $d$ be the difference between its last and first
values. The sum of all $d$ is $O(m)$. For $d\le L^2$, encode
the increments from the preceding value, using increment zero
at the first entry. Write an increment $a$ as $a$ zeros and
a one. The word length equals the group size plus $d$.
Bucket these words by their lengths rounded **up** to a power
of two, padding to that width. Their total padded width over
all groups is $O(m)$. For $d>L^2$ there are $O(m/L^2)$ groups,
so storing the full binary values of every entry of each such
group also takes $O(m)$ bits. A directory with one row per
group supplies its first value, bucket type and local address,
using $O(m)$ bits.

Look up the directory and one row in each bucket using (4).
There are $O(\log(L+2))$ buckets and each row has width
$O(L^2)$. Decoding the selected row and adding the count of
zeros before the requested one to the first value costs only
$\operatorname{poly}(L)$ gates. The exceptional case uses a
direct selector. Thus a monotone map costs $O(m/L)$ gates.
This applies to all full-stream rank updates and to the
monotone embeddings of the two first-event lists.

## 3. Choosing the winning component

We use the [static interval decomposition](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns)
with $O(m)$ jobs. All endpoints and contributing-turn subsets
here are fixed when building the circuit. The input activation
bits remain arbitrary. Keep the nearby-pair comparisons with
gap at most $L^2$ and use individual comparisons for larger
gaps and the final endpoint of each interval. The former cost
$O(m\operatorname{poly}(L))$. Since each interval has
$O(m/L^2+1)$ individual comparisons of $O(L)$ bits, these
together cost $O(m^2/L)$.

Use rule blocks of $g=\lfloor L/8\rfloor$ positions at large
sizes. As before, for every block and every subset of its
positions precompute on the common dynamic inputs the hit
and first winning local position among the subset **excluding
its last member**, applying the successive-pair tests. This
costs $O((m/g+1)2^g\operatorname{poly}(L))$ gates. For each
interval and block, use only the hit flag of its prescribed
subset for now. Combine with the actual last-member hit by
a single OR, with an empty block set to miss. Find the first
hitting block using a priority tree. At height $j$ a vertex
needs $O(j+1)$ gates for its relative index, giving $O(m/g+1)$
per interval. The initial terminal has priority as usual.

The local winner is needed only for the chosen block. For
each interval store its $g$-bit static subset masks by block,
at most $O(m)$ bits altogether **per interval**. Use (4) to
retrieve the mask at its winning block at cost $O(m/L)$.
Now route one request per interval to the precomputed local
answers, keyed by block and mask. Use the
[sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly)
with sources for all block-mask pairs, including dummy sources.
There are $O((m/g+1)2^g+m)$ records, each of $O(L)$ bits,
so the $O(L^3)$ gates per record are within $O(m^2/L)$.
Return the earlier winner when present. Otherwise return
the last member of the retrieved mask, which must have hit
if this block was chosen and no earlier member hit. Misses
and initial-terminal wins use separate flags. The second
routing to the full-child ranks is unchanged. This recovers
the original component output while paying for a local
index only at the winning block.

## 4. Ranking a promised key

For a fixed sorted set of at most $m$ distinct $O(L)$-bit
keys, we give a circuit of size
\[
                O\left(m(1+\log\log(L+2))/L\right)              \tag{5}
\]
that returns the sorted index of a **promised member**. No
behavior on other keys is prescribed. All widths are fixed
in the external construction. This suffices for the initial
terminal or winning pair $(i,r)$ of
[the interval construction](INTERVAL-RANK-ROUTING.md#4-from-one-local-rank-to-the-rank-in-a-whole-interval).
The promise there follows because the first hit is the first
occurrence of its label. Handle an empty set separately.

Partition the sorted keys into outer blocks of $R=L^2$
successive keys, with a possibly shorter last block. Compare
with the first key of each block and select the last eligible
block at cost $O((m/R+1)L)$. We give a description of width
$O(R(1+\log\log(L+2)))$ per outer block, decodable in
$\operatorname{poly}(L)$ gates. Lookup by (4) on these rows
then gives (5).

### Prefix fingerprints and a sampled trie

In a block of $n\le R$ keys sample local indices
$0,d,2d,\ldots<n$, with $d=\lceil\log_2(L+2)\rceil$.
Use a compressed binary trie of the samples, whose entry
at each vertex is their longest common prefix in its subtree.
A leaf's prefix is its full key. An internal split is at the
next bit after the common prefix. Each vertex has a contiguous
interval of samples.

Encode all prefixes of all $n$ promised keys as fixed-width
binary strings by padding and appending the prefix length.
There are $O(L^3)$ such strings of length $O(L)$. For each
outer block choose a binary linear map into $D=O(\log(L+2))$
bits injective on this finite set. Indeed with independent
fair matrix entries each unequal pair collides with probability
$2^{-D}$. Choose $D$ large enough that the sum of these
probabilities is less than one, uniformly in the blocks.
The choice of matrix can be different in each block. Its
$O(L\log(L+2))$ description bits fit in $O(R)$.

Store each trie vertex by its prefix length and fingerprint,
the range of its sample ordinals, a tag and child indices.
Every field costs $O(\log(L+2))$ bits and there are
$O(1+R/d)$ vertices, giving $O(R)$ bits total. A promised key
can test membership in a vertex prefix exactly by applying the
map to its own prefix of the recorded length. All visited
comparisons are between prefixes covered by the injectivity
condition.

The root prefix might already fail. Otherwise descend from
a matching internal vertex toward the child indicated by the
next bit. On reaching a matching leaf the predecessor sample
is that leaf. At the first failed prefix the key lies strictly
on one side of the entire sample interval at this vertex,
since it differs from their common prefix. Moreover its
predecessor sample is either the last sample of the vertex
or the sample **immediately preceding** the vertex's first.
For the root this follows from the full range. For a child,
the query shared its parent's prefix and took the child's
split bit. Samples outside the child all lie outside this
binary prefix interval, which contains the key and all
samples of the child. This proves the two alternatives.
The first key is sampled so a promised predecessor always
exists. One additional bit for that key selects the right
alternative. Given also its local rank modulo $d$, the exact
rank is the predecessor sample ordinal times $d$ plus this
remainder.

### Retrieving the extra bits

For each promised key we therefore need
$t=1+\lceil\log_2 d\rceil$ bits. To retrieve these without
an explicit key dictionary per block, take one shared binary
matrix with $2^D$ rows and $2R$ columns indexed by full-key
fingerprints. Choose the individual prefix maps first.
A matrix exists whose rows at the $n$ promised fingerprints
in **each** outer block of this map are linearly independent.
For independent uniform rows the probability of failure in
one block is at most
\[
             \sum_{i=0}^{n-1}2^{i-2R} < 2^{-R}.
\]
There are at most $m+1$ blocks, so the union bound suffices
for large $m$. Rows shared between blocks cause no problem.
The matrix has $\operatorname{poly}(L)$ bits and can be
wired once per promised search circuit.

For each block and each of the $t$ output bits, choose a
$2R$-bit vector whose dot products with the promised rows
give the desired bits over $\mathbb F_2$. Existence follows
from the row independence. Store those vectors, in total
$2Rt$ bits per block. For a query, take its full fingerprint,
select a row in the shared matrix and take the $t$ dot
products. These operations, as well as traversing the
retrieved trie by multiplexers and checking the prefixes,
use only $\operatorname{poly}(L)$ gates. The direction bit
may be arbitrary on an exact sample. This proves (5) and
charges all data that vary with the block. The proof uses
finite existence of the maps and vectors. Exhaustive finite
search would also find them.

## 5. PA verification and total charge

For §1 use [the singleton digit and disjoint-mask tests](UNIFORM-COMPRESSED-SYNTAX.md#22-pa-certificate-for-the-actual-list)
on the new group-sum gate list. The singleton digit **in this
test** still has $h$ bits. Its width is independent of the
internal $b$-bit digits used to build the Boolean implementation.
The $O(m^2/L)$ static cells, exact-value selectors and output
comparisons fit (1). The zero mask and disjoint-mask tests,
including all output carries, are unchanged. When the same
Boolean operation occurs inside the dynamic additive count
circuit, use that circuit's own singleton recurrence and
additivity tests. In either use the external proof of (3)
ensures the necessary gate implications are propositional
tautologies. No CRT data are supplied as unverified premises
of those implications.

For §§2–4 retain the exposed ports of the
[static interval certificate](INTERVAL-RANK-ROUTING.md#5-a-short-pa-correctness-test-without-a-promise-assumption).
Full-stream hit and branch bits, interval hit and winning
indices, and merged job outputs agree with their former
semantics for every assignment. The PA checks still use
actual positions, earliest occurrences and tags or parities.
The promised-key condition and the two finite matrix choices
are used only to build the circuit and justify the external
tautologies. The PA proof uses a bounded number of copies
of the gate laws and has no randomness or promise hypothesis.
The same full-stream improvement applies within
[dynamic interval hits](DYNAMIC-INTERVAL-HIT.md), whose
additional ternary maps already cost $O(m^2/L)$ gates.

For completeness, in the
[remaining inventory](UNIFORM-COMPRESSED-SYNTAX.md#3-audit-of-all-uses-of-the-group-size)
there are $O(m)$ static wide rows of $O(m/h)$ digits each.
Every mask and prefix call can use §1. Local truth tables
on at most $3h$ bits cost
$O((m/h+1)2^{3h}\operatorname{poly}(h))$ gates.
The wide additions and comparisons outside the selected
sums cost $O(m^2/h)$, and other small selectors and scans
cost $O(m\operatorname{poly}(L))$. These fit (1).
The $O(m)$ promised searches cost
$O(m^2(1+\log\log(L+2))/L)$ by (5), which also fits (1)
for every fixed $\varepsilon>0$. No change to the
occurrence matching, growth implications, binder tests or
valuation arguments is made. Charging $O(L)$ characters
per unit and using the same aligned numeral bridge and
fixed derivability implication gives (2).

The claim remains conditional on the underlying PA templates.
It does not give an $O(m^2)$ symbol bound, a linear conversion
or the joint asymptotic up to constants.

## 6. Finite replay

Run `python -B verify_small_residues.py` from this directory.
The replay checked 10,406 digit reconstructions in 228 group
sums, 15,420 monotone lookups, 640 routed winners and 1,451
promised ranks. Both sides of a failed prefix were exercised
as well as a failure at the root, exact samples and exceptional
spans. The script materializes only the queried residue vectors
and shared matrix rows. It also checked 63 products of widths
through 1,024 bits by the dyadic circuit calculation of §7.
These tests use ordinary integer operations and decimal
approximations for preparing the dyadic constants. They do
not generate a PA proof or test the asymptotic cost by timing.

## 7. A sharper elementary version

Set $\ell_1(v)=\log_2(v+2)$ and
$\ell_{i+1}(v)=\log_2(\ell_i(v)+2)$. In (1) the factor
$(\log(L+2))^\varepsilon$ can be replaced by
\[
                    \ell_2(L)^2\,\ell_3(L)^2 .                 \tag{6}
\]
In (2) replace the corresponding factor by
$\ell_2(\lambda)^2\ell_3(\lambda)^2$. We give the arithmetic
argument here so that this refinement, like (1), requires
no outside multiplication bound.

### A dyadic multiplication circuit

Two $v$-bit unsigned words, $v\ge2$, can be multiplied by a
bounded-fan-in Boolean circuit of size
\[
                     O(v\ell_1(v)\ell_2(v)^2).                  \tag{7}
\]
Put $k=\lceil\log_2(v+2)\rceil$ and use radix $2^k$ digits.
Zero pad both digit vectors to length $N$, the smallest power
of two at least $2\lceil v/k\rceil$. Then $N\le4v$ and
$N\log_2 N=O(v)$. Transform at the $N$ powers of a primitive
complex $N$-th root of unity, multiply the corresponding
values and transform at the inverse powers. Division by $N$
recovers the coefficient convolution because the geometric
sum of the powers of every nontrivial $N$-th root is zero,
and the degree is less than $N$. In each transform separate
the even and odd coefficients recursively. For a frequency
and its translate by $N/2$, the two outputs are the even
transform value plus and minus a unit complex multiplier
times the odd transform value. This gives $\log_2 N$ stages
of $O(N)$ operations each, also for the unnormalized inverse.

Here are error and width details for a Boolean implementation.
Write $A=(4v)^5$. Every exact intermediate transform value
has magnitude at most $A$. A digit is less than
$2(v+2)\le4v$, each forward transform grows by at most a
factor $N$, and the inverse transform grows by at most $N$
on the products. Use $p=128k$ fractional bits. Supply dyadic
approximations of all the unit multipliers and round each
complex multiplication result to the same grid, in both
cases with error in complex magnitude at most $\eta=2^{1-p}$.
Additions are exact on this grid. If the maximum incoming
error at a transform stage is $e$, the outgoing error is
at most
\[
                        3e+(A+1)\eta .
\]
Indeed the first summand's error contributes at most $e$,
the approximate multiplier has magnitude at most two, and
its own error against the exact operand contributes at most
$A\eta$ before rounding. A whole transform therefore takes
error $e$ to at most $N^2(e+(A+1)\eta)$.

In particular the forward error $e_0$ is at most
$N^2(A+1)\eta<1$. The pointwise product error is at most
$(2A+1)e_0+\eta$. The inverse transform now gives error at
most $4N^4(A+1)^2\eta<1/4$ even before division by $N$.
The same estimates bound every preceding stage. Hence a
constant multiple of $k$ bits suffices for every signed
dyadic operand, including integer parts, with full double
width and sign headroom for unrounded products. These
intermediate products can use four real integer multiplications
and exact additions before rounding. Division by $N$ is a
binary shift, and nearest-integer rounding of the real part
gives the exact coefficients. Each coefficient is below
$(4v)^3\le2^{6k}$, so the shifts by digit positions can be
assembled in six disjoint channels by position modulo six
and recombined with $O(v)$ gates.

The $O(v)$ arithmetic operations use words of $O(k)$ bits.
With ordinary schoolbook multiplication this first gives
$O(v\ell_1(v)^2)$ gates. Using this just-proved bound on the
$O(k)$-bit multiplications in the same construction gives
$O(vk\ell_1(k)^2)$ gates, proving (7). The dyadic constants
are a finite nonuniform choice and their bits are included
as wires. Only the external Boolean correctness argument
uses complex numbers.

### Substitution into the product tree

At each level of the CRT tree in §1 the total multiplicand
width is $O(b)$ and each width is $O(b)$. Thus (7) gives
$O(b\ell_1(b)\ell_2(b)^2)$ gates per level and
$O(b\ell_1(b)^2\ell_2(b)^2)$ per digit including all levels
and the earlier small-modulus operations. With
$b=\Theta(\ell_1(L))$, the same number of digits as in §1
gives (6). The promised-key overhead in (5) is
$O(\ell_2(L))$, so all other charges still fit the result.
The gate-list verification and the conditional nature of
the PA estimate are unchanged.
