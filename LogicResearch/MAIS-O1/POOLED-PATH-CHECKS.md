# O1 — pooled numerical checks and variable-width name bands

Use the [spectral path-count verifier](SPECTRAL-PATH-COUNTS.md),
the [finite-slot assumptions](NEAR-QUADRATIC-CONVERSION.md#2-charging-finite-slots-and-universally-indexed-tests)
and the [one-row interface](CIRCUIT-INTERFACE-CONVERSION.md#2-verifying-a-circuit-by-a-single-choice-of-row).
Write $m\ge2$ for the joint parameter and
$L=\lceil\log_2(m+2)\rceil$.

**Theorem.** For a common acyclic graph of size $O(m)$
with at most two children per vertex, put
\[
              F(\lambda,\mu)=\lambda^\top(I-A)^{-1}\mu ,
\]
where $A$ counts directed child edges, allowing repetitions.
A list of $G=O(m^{1/5})$ such calls on pairs of bit masks
admits a Boolean verifier of size $O(m^{9/5})$, with totality
and unique answers at the same cost in PA units. For adaptive
calls, include also the ordinary circuit that produces the masks
from external inputs and earlier numerical answers. Section 2
specifies the required dependence and its proof. The witnesses
may be nonunique.

Consequently all the original one-row checks of the
[signed-suffix assembly](SIGNED-SUFFIX-BOUND.md#3-from-the-jobs-to-a-proof-length-estimate)
fit
\[
                         O(m^{9/5}L^2)                         \tag{1}
\]
in units. This includes the unrestricted name comparisons,
which also need a change in the advice construction. For a
joint literal evaluator of price $J(m)$ in units satisfying
the same interface, the resulting written charge is
\[
                     O(m^{9/5}L^3+J(m)L).
\]
At the [sparse-fork price](SPARSE-FORK-BLOCKS.md#4-assembly)
the joint term still dominates. This note alone changes only
the arithmetic part of the conversion.

## 1. Checking many calls on one graph

### Spectral parameters

As in [the spectral proof, §§1–2](SPECTRAL-PATH-COUNTS.md#1-a-short-representation-of-a-solution),
reduce to both degrees at most two. Pad the resulting size
to $n=\Theta(m)$, including a sufficiently large absolute
minimum, and write $M=I-A^\top$ on this adjusted graph.
Use the **same** two correction systems for every call,
with
\[
 H=\lceil n^{41/100}\rceil,\qquad
 s,d=O(n/H)=O(n^{59/100}).
\]
Here $s$ counts the singular values $\sigma_j>2^H$ of $M^{-1}$
and $d$ counts their correction columns. For each retained
direction use the exponents from zero to
$t_j=\lceil\log_2\sigma_j\rceil$ in steps of $H$, including
the last endpoint. The bounds follow from
$\sum_j t_j\le3n$ as before. In particular we no longer use
$d=O(H)$.

For clarity, the two systems test
\[
              Mw+Bc=\lambda,\qquad
              M^\top\widetilde w+\widetilde B\widetilde c=\mu
\]
with integer witness entries of magnitude below $2^{16H}$.
The entries of the fixed $n$ by $d$ matrices $B,\widetilde B$
have magnitude at most five. Equations (3)–(10) of the
spectral proof still apply with these parameters. Indeed
the coefficient bound follows from scaling a retained singular
direction by at most $2\sigma_j$ and rounding to integers.
The maximum-volume inverse has entries of magnitude at most
$\sqrt n$. The errors in normalization and scalar extraction
with $64H$ fractional bits are bounded respectively by
\[
 s\big(1+d+(\sqrt n+1)d\big)2^{2-48H},
       \qquad d^2 2^{-32H}.
\]
Both are below $1/4$ for sufficiently large $n$. The bound on
the recomputed witness is
\[
          2^H\sqrt n+s(1+s n2^H)+d(2^H+3n^2)<2^{16H}.
\]
These follow because all factors outside the powers of two
are polynomial in $n$ and $H/\log n\to\infty$. Thus the
combining circuit still works on arbitrary passing inputs,
and the rounded scalar remains exact. The empty correction
case uses the triangular part alone.

### Shared rectangular products

Consider the products $Bc$ in the acceptance tests for all
calls. Write one short signed integer as a row of $O(H)$
binary magnitude digits times its sign. Concatenate the $G$
digit matrices **horizontally**. Then a single matrix product
has dimensions
\[
                     n,\quad d,\quad O(GH).
\]
Its consecutive column blocks encode the same products as
separate calls. Do this also for $\widetilde B\widetilde c$.
For the extraction term $B^\top\widetilde w$ the dimensions
are $d,n,O(GH)$. These are the only products requiring the
shared rectangular algorithm. Every digit input has magnitude
at most one. Partial and final digit sums are $O(n)$ in
magnitude. Summing the blocks in a split inner dimension and
recombining the shifted digits takes
$O(GnH L^2)$ gates, using the disjoint positions by sign
and residue class from [the digit calculation](RECTANGULAR-DIGIT-PRODUCTS.md#2-applying-it-to-the-actual-rectangular-arrays).

We use [François Le Gall, *Faster Algorithms for Rectangular
Matrix Multiplication*, arXiv:1204.1111v2, Table 1,
page 4](https://arxiv.org/pdf/1204.1111v2#page=4),
specifically the row $k=1.50$ giving
$\omega(1,1,3/2)\le2.800116<2.81$. As in
[the rectangular bit-cost argument](RECTANGULAR-DIGIT-PRODUCTS.md#1-the-external-matrix-input-and-bit-costs)
take the rational field and permute the dimensions by the
trilinear form. For dimensions $p,p,p^{3/2}$, round $p$ up
to the next power of a fixed square $b^2$. At block dimensions
$b^2,b^2,b^3$ choose a fixed rational bilinear algorithm of
rank strictly below $(b^2)^{2.81}$ and above $(b^2)^{5/2}$
by rank padding if necessary. Such a size exists by the
strict exponent gap, restricting the arithmetic bound to
square values of its size parameter and taking bidegrees
as in the cited argument. Clearing the fixed denominators
produces an integer multiple of the product. After $j$ levels
the scale is the $j$-th power of this fixed multiple. The
integer intermediates have $O(1+j)$ bits for bounded inputs,
as each level of linear combinations increases magnitudes by
at most a constant factor. At depth $j$ the linear overhead
per top recursion is $O((b^2)^{5j/2})$ scalar operations.
The strict rank gap absorbs bit-operation logarithms and
the final exact division. Thus $O(p^{2.81})$ gates suffice.

Pad both short dimensions to order $p=n^{61/100}$, which
covers $d$ and $GH$. Split the long dimension into
$O(1+n/p^{3/2})$ blocks, zero-padding the last. Splitting
an output dimension concatenates results. Splitting the
inner dimension adds the partial results. The exponent in
the total cost of these products is at most
\[
         1+(61/100)(2.81-1.5)=1.7991<9/5 .                    \tag{2}
\]

### Other calculations

Use the [fixed-block scalar multiplication](SMALL-RESIDUES-AND-SAMPLED-RANKS.md#reconstructing-a-digit-sum)
with exponent $1+1/200$. Put $r=1+s+d=O(n^{59/100})$.
The remaining charges allow even $G$ copies of the scalar
arithmetic in the spectral proof.

* The short dyadic tables, normalizations and dense short
  terms of (10) use $O(Gr^2 H^{1+1/200})$ gates, with
  exponent $1.79205$. For example a dense $d$ by $d$
  dyadic matrix times a vector needs $O(d^2)$ products
  with accumulation in $O(H+\log n)$ bits. Its fractional
  widths and all sign bits are included.
* The long terms of (10), collecting the shifted chunks,
  the final dyadic sum and rounding cost
  $O(Gr n^{1+1/200})$ gates, with exponent $1.795$.
  In particular the long part uses only $O(s)$ products
  per scalar. Storing the full matrix of long inner
  products would invalidate this estimate.
* The input, range, triangular and digit bookkeeping is
  $O(GnH L^2+nd)$ gates. The first exponent before
  logarithms is $1.61$. All fixed tables are included.

In particular the estimates cover a bounded number of
**single-call** verifiers, extractors and combining lists
at this new width, taking the same padded products with one
live call. For these single lists the totality and arithmetic
identification proof of [the spectral verifier, §4](SPECTRAL-PATH-COUNTS.md#4-pa-verification)
is unchanged. It uses actual Boolean implications for merging
singletons and disjoint unions, followed by the vertex and
mask inductions. We use this generic theorem on arbitrary masks
without producing a separate copy per slot.

## 2. Totality and adaptive calls

Let $V$ denote the verified single-call test and extractor,
with acceptance bit and full answer. Let $V_G$ be the
pooled version with one acceptance bit and answer per slot.
All are deterministic finite gate lists on their inputs,
including the auxiliary witness bits. Outside acceptance
one can use any fixed-width defaults. A valid numerical call
always has some passing witness on every pair of masks.

**Comparison at one slot.** Given the complete vectors of
masks and witnesses, select one slot by a one-hot index.
Compare its acceptance in $V_G$ with $V$ on the selected
inputs and require equal answers on acceptance. This is a
propositional consequence of the two lists' gate laws for
all assignments, by the digit-product calculation and the
common numerical functions. Bits at different slots need
not be related. The input and output selection costs
$O(G(nH+dH+n)L)$ gates at most. The slots are explicit
blocks. For each bit position use the OR of its $G$ masked
copies, with the one-hot laws. The finite-slot projection
proof uses the same wires and named indices. PA thus proves
the comparison for every slot by generalizing the single
comparison with the two lists fixed. It proves existence of
passing witnesses for the full list by finite choice from
the generic theorem, and uniqueness and identification of
every scalar for all passing lists. This step consumes a
constant number of full run-law families.

**Adaptive form.** Let $T$ be an ordinary acyclic gate
list on external input $x$ and a tuple $a$ of proposed
numerical answers, using the fixed output widths. It produces
the mask pairs $T_j(x,a)$, $0\le j<G$, and may also emit the
ordinary output fields. Require that the $j$-th mask pair
depends on $a$ only through slots strictly before $j$.
A forward computation with answer wires replaced by inputs
has exactly this form. Masks must not depend on future
witnesses or on the particular encoding of a passing
witness. The extra charge beyond (2) and the other costs
of §1 is $O(|T|+GnL)$ in units.

To verify the dependence use two copies of the run laws
with the same $x$. At an arbitrary one-hot index $j$,
agreement on the answer slots before $j$ implies equality
of the two selected mask pairs. Prefix conjunctions of
bit agreements and one-hot selection suffice. This is an
actual tautology on the laws, since the claim holds even
for arbitrary proposed answers. PA obtains the corresponding
arithmetic assertion for every index. The gate lists are
total independently of any path verifier.

In PA build a solved prefix, meaning that each included
answer equals $F$ on its mask pair in the zero completion.
The empty prefix is solved. Extend by the true scalar on
the next masks of that completion, using the generic theorem.
Earlier masks and the current mask are unchanged by this
extension. Finite sequence induction gives a full solution
to
\[
                         a_j=F(T_j(x,a)).
\]
The same dependence and uniqueness of the single scalar
give uniqueness by induction on the prefix. Now choose
passing witnesses on these fixed masks and use the comparison
at one slot. For the actual Boolean test take $a$ and the
witnesses as inputs, run $T$, then $V_G$, require every slot
to pass and all proposed answers to equal the extracted bits.
There is no directed cycle in this gate list. Conversely any
passing assignment solves the equations by the same comparison.
One such full accepted computation can be fixed before
testing any arbitrary position. This proves the promised
totality and identification even when the number of
adaptive restarts grows.

The applications use a bounded number of common graphs.
Signed data have two channels and repeated slots can use
separate unary copies on the common graph. Pad unused
calls with zero masks. If genuinely new arithmetic path
witnesses are introduced between tests, take separate pools
on the two sides of that step. The number of such families
below is bounded. Arbitrary externally supplied path or mark
bits are treated as inputs to $T$, with the original
eligibility guards retained.

## 3. Local guards, bracket summaries and dynamic interval hits

Take $b$ a power of two of order $m^{4/5}$ and use
$O(1+m/b)=O(m^{1/5})$ groups.

* In [polynomial path guards](POLYNOMIAL-PATH-GUARDS.md#1-exact-quantities-and-local-choices)
  keep the sign-preserving representatives on
  $O(b\log(b+2))$ bits, now at this smaller group size.
  All selector scans together cost $O(mbL)$. For each group
  use a bounded number of exact sums for its selected
  quantities. Their masks on the common addition graph
  are zero outside the indicated slots. Invoke one pool
  and pay $O((1+m/b)m)$ for wide connections and combining
  successive results. On a guessed path the per-group
  minimizing left turn has the same one-way eligibility
  guard as before. The four comparisons for proposed
  contributing turns keep their preceding-mark indices
  and incoming ends. The pool certifies the exact quantities
  in these tests without a PA assumption about local order
  preservation.
* For the unmatched counts, keep all local prefix indices
  fixed before querying one arbitrary group and prefix.
  The full-group balances and selected greatest deficits
  use the pooled sums, followed by the same exact outer fold.
  Checking the queried index, its predecessor, the next
  chunk and the corresponding whole-group answer takes
  a bounded number of additional single calls and ordinary
  scans. The induction of
  [the local prefix argument](POLYNOMIAL-PATH-GUARDS.md#3-bracket-summaries-for-arbitrary-intervals)
  applies because the numerical answers are unique even
  when witnesses vary. A name-dependent count may still
  use two arbitrary masks. The bounded number of ordinary
  wide substitution products fits (1).
* In [the sampled interval verifier](SAMPLED-BOUNDARY-PATHS.md#3-all-near-predecessors-at-a-single-boundary)
  take the near window to have $b$ indices. All its tests
  cost $O(mb+m^{3/2}L)$. There are $O(1+m/b)$ far slots
  including the sentinel. Generating the selected whole-child
  paths and routing the answers takes $O(m(1+m/b)L)$
  gates. Use a pool for the bounded number of exact sums
  at each slot, including any defaults, then do the actual
  wide comparisons. The final selected path and the arbitrary
  test positions use only a bounded number of other calls.
  Input path guards and the verification on proposed marks
  are covered by the first item. The PA argument still uses
  genuine input paths and mark scans, with the original
  universal tests at the output and at an arbitrary active
  competitor. No assertion of totality for arbitrary guesses
  of legal paths is needed.

This covers the original static signed inventory, including
arbitrary queried fields, at the cost (1). The only remaining
use of many restarts in the one-row calculation is the name
test.

## 4. Adaptive bands for first differences

Use the [overlapping comparison lemma](FIRST-DIFFERENCE-BANDS.md#1-a-shared-formula-for-overlapping-comparisons)
for the $O(m)$ requested pairs of distinct equal-length
ordinary words. As there, lengths have $O(m)$ bits and
empty children are removed. Put
\[
             w=\lceil m^{1/5}\rceil,\qquad
             R_*=\lceil m^{3/5}\rceil.
\]
Count rules by the integer exponent
$\lfloor\log_2 |X|\rfloor$ of their positive lengths.
A band of exponents $[u,v)$ represents lengths
$[2^u,2^v)$. A single exponent containing more than $w$
rules is a **heavy** band by itself. In each remaining
consecutive range form maximal consecutive **light** bands
greedily from low to high, subject to both
\[
               v-u\le w,\qquad n_j\le w,
\]
where $n_j$ counts the rules in the band. Include empty
exponents between used ones and begin at zero.

There are $O(m/w)$ heavy bands. Any two consecutive light
bands with no heavy band between them have combined width
or combined population greater than $w$. Charge disjoint
adjacent pairs within each light range to total width or
total population, both $O(m)$. At most one leftover band per
range costs another $O(1+m/w)$. Hence the total band count
is $O(m^{4/5})$. The use of **both** limits is important.
An isolated heavy exponent will cost only one digit bit
for a comparison.

### Advice

Run the external descents of
[the opportunity construction](FIRST-DIFFERENCE-BANDS.md#2-descents-at-geometric-scales)
in decreasing band order. Write $S=2^u$, $t$ for the later
of the two current origins, $d_0$ for the true discrepancy,
and $q=d_0-t$. At entrance both remaining words have length
less than $2^v$, so $0\le q<2^v$. The digit
$\lfloor q/S\rfloor$ takes at most $v-u$ bits.
If $q\ge S$, both entrance nodes are in this band and the
earlier path has a first right split $B_0>t$ within it.
Indeed otherwise the path reaches a word of length below
$S$ with origin at most $t$, or a bottom leaf there, which
cannot contain $d_0$. This supplies the same opportunity
with split rule $X$, later entrance rule $Y$ and
$Q=2^{\lfloor\log_2 q\rfloor}$.

Use opportunities only on light bands. Group them by
$(X,Y,\log_2 Q,\lfloor4(B_0-t)/Q\rfloor)$. There are at most
$8(v-u)n_j^2$ possible groups in this band, since
$S\le Q<2^v$ and $0<B_0-t\le q<2Q$. In a group the starts
$t-B_0$ have span at most $Q/4$. Thus the same at most
three wide constants suffice to express $d_0$ as either
$t$ or $B_0$ plus the indicated constant. The number of
light groups over all bands is at most
\[
               8w\sum_{j\ {\rm light}} n_j^2
                     = O(mw^2)=O(m^{7/5}).
\]
Choose a fixed sample of $O(m^{4/5}L)$ groups hitting the
first $R_*$ light opportunities of every pair having that
many. For example sample independently at rate
$\min(1,4\ln(m+2)/R_*)$, take a union bound over the
pairs and allow twice the expected size. The opportunities
of one pair are distinct because their bands differ.
Store the sample's wide constants for $O(m^{9/5}L)$ bits.

Stop at the first selected opportunity, if any. Before
stopping pay the digit on each heavy band and each earlier
light opportunity. Other light digits are zero. This is at
most
\[
             O(m/w+wR_*)=O(m^{4/5})
\]
bits per pair. As in the original descent store also the
skip and stop indicators, the last node and outgoing turn
on each path, the small probe displacements and the sample
choice where used. All identifiers and grid exponents fit
$O(L)$ bits per band. For the packed digits give each band
its pointer or zero flag. Reading one pair's advice by
one-hot selection over all pairs costs $O(m^{9/5}L)$.
Even scanning its entire paid list of digit **records**
per band fits the price. There are $O(m^{3/5})$ light digits
of at most $w$ bits and $O(m^{4/5})$ heavy single bits.
Use separate padded arrays for the two types. Padding every
heavy digit to $w$ bits would lose the saving.

### Grids and restarts

Group consecutive whole bands starting at the lowest
exponent, ending a batch upon first reaching total width
at least $b$ or upon exhaustion. There are $O(1+m/b)$
batches of width at most $b+w$. At the start of each
descending batch use the two exact path masks for the
origins. These masks contain only the turns chosen before
entering the batch. Recenter by subtracting one exact
origin from both and round down to the grid
\[
              2^{u_0-p},\qquad
       p=\lceil\log_2(128(m+1))\rceil ,
\]
where $u_0$ is the bottom exponent of this batch, using
$m$ large enough to bound the number of rules. The width
is $O(b+L)$ since both entrance intervals contain the
discrepancy. Add the rounded left lengths for right turns.
Each rule has one grid constant, in its own batch. Until
a wrong decision the error is at most $S/128$ on a band
starting at $S$, since at most $m+1$ roundings contribute
to either endpoint and $S\ge2^{u_0}$.

The [interior probes](FIRST-DIFFERENCE-BANDS.md#3-rounded-descent-with-exact-restarts)
use only the lower scale $S$ of the current band.
The final node of an advancing path has length at least
$S$ and permits the same recorded quarter-scale shift
placing the probe at least $S/8$ inside. In a stopping
band the probe $t+Q/2$ is at least $Q/2$ inside $X$.
These margins dominate both rounding errors. At the
designated final node use the recorded turn directly.
Thus the true descent, including any skipped bands,
is recovered. After a stop freeze remaining turns and
use the designated mask for the exact base. At most one
lookup in the wide sample is needed. On an unstopped
pair a final exact origin gives the discrepancy at its
reached leaf.

Scanning each vertex once per path and building the probe
words costs $O(mbL)$ gates. Copying full turn masks and
adjusting the initial grids cost $O(m(1+m/b)L)$ gates.
The $O(1+m/b)$ exact restarts and final origin form an
adaptive list as in §2. Use safe defaults and fixed
truncations for unpromised inputs. At each batch the
mask pair uses earlier answer slots only, regardless of
their values. After obtaining a full accepted run, apply
the [original universal digit tests](FIRST-DIFFERENCE-BANDS.md#4-the-pa-proof-and-the-name-comparison)
on that same run, first for range, then for the stated
difference and all earlier equalities. A bounded number
of additional single-position checks suffices. All costs
fit (1). This proves the one-row estimate under the cited
implementation assumptions.

## 5. Finite checks

Run `python -B verify_pooled_path_checks.py` in this directory.
The script uses only standard-library Python and the existing
first-difference test helpers. It compares both ways of splitting
the long dimension against individual integer products, checks
prefix dependence on completed answer arrays, rejects corrupted
witness slots and verifies the scalar identities on small
triangular examples. It uses explicitly chosen small correction
matrices and exact long solutions there. The separate spectral
replay tests the choice and normalization of spectral witnesses.

The variable-width test obtains external advice from actual
words, forces both stopping and no-stop choices and replays
the descent using rounded splits and exact restarts. A run
checked 204 digit products, 68 adaptive scalars, 16 rejected
slots and 2,676 name comparisons, including 188 sampled stops
and 448 rounded lengths. These are finite identity checks.
They do not implement the cited rank algorithm, establish
the asymptotic sampling estimate by experiment or generate
PA proof files.
