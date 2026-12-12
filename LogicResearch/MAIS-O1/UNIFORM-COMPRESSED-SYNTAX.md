# O1 — uniform compressed syntax and the aligned conversion

Use the [same implementation assumptions](NEAR-QUADRATIC-CONVERSION.md#1-statement-and-implementation)
as in the earlier conversion. In particular the abbreviation
mechanism is literal, the calculus has Enderton propositional
tautologies as axioms, syntax has the indicated finite-state
lexer, unary binding and bounded arity, and PA proves the stated
checking, derivability and diagonalization lemmas. Keep the
[finite-slot cost conventions](NEAR-QUADRATIC-CONVERSION.md#2-charging-finite-slots-and-universally-indexed-tests).
One unit is a fixed template instance, projection, gate law
or definition with boundedly many references. We bound the
length of an existing proof without a bound on search time.

**Conditional result.** Put $K=k+2$, $\lambda=\log_2(K+2)$.
For an arbitrary reflection proof of length at most $k$ with
sentence consequent $P$, the charged syntax certificate for
unbounded provability of its last expanded formula costs
\[
          O\left(\frac{K^2\log(\lambda+2)}{\lambda^2}\right)
                    \quad\text{written symbols}.                \tag{1}
\]
With the aligned fixed-width formula coding and numeral
convention of the earlier proof this gives
\[
       F(k,n)=O\left(\frac{K^2\log(\lambda+2)}{\lambda^2}\right)
                   \quad\text{uniformly in }n .                  \tag{2}
\]
There is **no restriction on the number of queried names**,
on self-containing substitutions, on the number of distinct
axioms or on expanded formula depth beyond what the original
file cost implies. For other positional codes the syntax saving
does not remove the additional radix conversion cost. This
is a candidate bound under proof-template assumptions, without
a generated PA file or matching asymptotic lower bound.

There are two separate improvements. The unrestricted syntax
reduction in §1 already gives $O(K^2/\lambda^{3/2})$ with
the earlier square-root blocks. The group-sum verification
in §§2–4 allows logarithmic blocks throughout and gives (1).

## 1. Removing the name restriction

Let $m=\Theta(K/\lambda)$ denote the padded size from the
packing argument. Use the [blocked binder proof](BLOCKED-BINDER-CERTIFICATES.md)
with its name-independent summaries and all its syntax tests
except those querying a separate first unmatched binder position
or term count for each name. The numerical summaries for balance
and forest matching use no variable parameter. Replace the
name-specific steps as follows.

* For variable leaves use the
  [integer elimination construction](DYNAMIC-ADDITIVE-COUNTS.md)
  for two **input** masks and one total. No record needs a
  projection of the full vector of path counts.
* For sentencehood and side conditions use
  [competing events](COMPETING-FREE-EVENTS.md). The name is
  one input to a universal test, constrained to the record's
  variable when appropriate. The outer tree bits computed for
  that name also supply the labels for the dynamic subtree test.
* For substitution including $x\mapsto Sx$ use
  [strict growth along the source tree](SUBTREE-LENGTH-PROPAGATION.md).
  Subtract all leaves named $x$ from the node count. Every
  replacement of such a leaf by $t\ne x$ increases this measure.
  Require growth to propagate from a growing parent to every
  child having a locally free $x$, including each separate
  maximal term argument. A universal implication selects just
  one arbitrary edge. The child free bit uses
  [a dynamic interval hit](DYNAMIC-INTERVAL-HIT.md) on each
  stream, comparing the earliest binder of the queried name
  with the earliest successful side. No per-name stack tables
  remain. Include the root test, unchanged and growing argument
  checks, exclusion of enclosing forbidden binders, literal
  identity case and witness existence as proved there.

This uses a constant number of universal test families and
simultaneous copies of the earlier modules. Their arithmetic
witness and path existence arguments are unchanged. With the
previous block sizes the total is $O(m^2/\sqrt{\log(m+2)})$
units before references, proving the first improvement.

## 2. Logarithmic groups of fixed wide columns

Write $L=\lceil\log_2(m+2)\rceil$. Let $h$ be a power of two
of order $L$ with $h\le L/32$ for large $m$. Direct constant
constructions suffice for smaller sizes. Let $n_0=O(m)$ be a
multiple of $h$ by padding and let $w=O(m)$ be a positive
multiple of $h$. Given arbitrary **static** unsigned $w$-bit
integers $a_i$ and **input** bits $z_i$, we need all group
totals
\[
        C_G(z)=\sum_{i\in G}a_i z_i,\qquad
        G=[jh,(j+1)h).
\]
We may also request every prefix of **whole groups**. The
following bound includes correctness in PA relative to the
actual static digit table:
\[
                  O(m^2\log(L+2)/L)\quad\text{units}.            \tag{3}
\]
Only $O(1)$ such arrays are needed per test. Signs or fixed
bounded integer coefficients use separate nonnegative channels.

### 2.1. External circuit

Use the subset counts of
[the additive circuit, §4](DYNAMIC-ADDITIVE-COUNTS.md#4-boolean-charge).
For each group compute the population count of every subset
of the $h$ actual input bits. A separate ripple counter for
each subset costs in total $O((n_0/h)2^h h\log(h+2))$ gates.
At each column of the static $a_i$ the count of selected ones
is one such precomputed word, wired by the fixed column mask.
Beginning with carry zero, add the count to the incoming
carry, output the low bit and carry the quotient by two.
Each carry is less than $h$ by induction. Emit the last
carry above the $w$ low bits. This takes
$O((n_0/h)w\log(h+2))$ additional gates, giving (3).
Ordinary prefix additions of the resulting group totals
cost $O((n_0/h)(w+L))$ more. Use
$w+\lceil\log_2(n_0+1)\rceil+2$ bits per total including
leading zero padding.

### 2.2. PA certificate for the actual list

Use a coded gate list for the group outputs. The following
universal properties suffice for **any** deterministic gate
list with these inputs and outputs.

1. The zero input gives the zero vector.
2. On input the singleton $e_i$, output group $G$ gives
   $a_i$ if $i\in G$ and zero otherwise.
3. On disjoint masks $z,y$, the result at $z\lor y$ is the
   componentwise sum of the results at $z,y$.

PA derives the defining sums by induction on the length of
successive mask prefixes, adjoining one singleton at a time.
It need not verify the intermediate column masks or interpret
a population-count wire as a number of selected rows.
Properties 1 and 3 use a constant number of copies of the
list and $O((n_0/h)(w+L))$ additional units for comparisons,
including carry bits. Arithmetic existence and uniqueness
of the runs follow by induction over the fixed list.

The important detail of property 2 is to compare **one
digit** at an arbitrary input index $i$, group index and
digit index at a time. Store all $a_i$ in digits of $h$ bits.
There are $n_0(w/h)=O(m^2/L)$ digit cells. Use the same closed
terms, projection laws, low-part identities and static sum
certificates as in
[the static digit calculation](RANK-MAP-DECISIONS.md#41-static-data-and-projections),
now with radix $2^h$. The pool of small successor terms covers
$2\cdot2^h+2$ and all required indices, within (3).
Arbitrary table **addresses** use an adaptation of
[the exact-value lookup](SUBQUADRATIC-SELECTOR-CERTIFICATES.md#22-a-single-dynamic-lookup).
Pad the row and digit axes independently to powers of two.
For the address and output words make all exact-value predicates
once. There are $O(n_0+w/h+2^h)$ of them, each needing $O(L)$
units for the predicate and its PA equality proof. For each
cell one implication from its two address predicates to its
one output predicate costs a bounded number of units. There
is no square padding to the larger axis. Consequently the
lookup with all arithmetic projections fits (3).

Select one actual output group by a multiplexer with
$O((n_0/h)(w+L))$ gates and select one digit of that wide word
by a second multiplexer. Require equality to the static digit
for $i$ when in the group, zero otherwise, and zero high bits
above width $w$ on singleton inputs. The singleton mask itself
takes $O(n_0L)$ gates. Generalization over digit indices and
extensionality at radix $2^h$ give property 2. The arithmetic
relation between a digit and the block of bits uses the fixed
bit and shift lemmas with the chosen digit offset. Equivalently,
test each possible digit index by a selector with the successive
offsets $0,h,\ldots,w-h$. All these offset identities and
the selection of the desired $h$ bits on the one queried word
use $O(m\operatorname{polylog}m)$ further units.

Each of the three implications from the concrete bit laws is
an actual Enderton tautology by §2.1. Projecting static gate
records and specializing fixed gate laws under the arithmetic
run hypotheses costs a bounded number of units per gate.
The quantified properties therefore apply to the arithmetic
gate-list graph for the same arrays. The singleton test does
not copy all $w$ bit predicates for each individual row.

## 3. Audit of all uses of the group size

Replace the old $b$ by $h$ in each **application** of the
group sums, using §2 in place of the enumeration of tiles
of $b^2$ bits. In particular no $2^{h^2}$ dictionary is used.

* Static lengths, counts, cut witnesses, offsets, differences
  and endpoint comparisons total $O(m)$ wide rows in each
  of a bounded number of arrays. The original digit and
  carry calculation costs $O(m^2/h)$ units.
* A constant number of selected paths and their sums, including
  one-hot queries for lengths and arbitrary left cuts, use (3).
  The [clipping guard](RANK-MAP-DECISIONS.md#5-a-short-guard-for-all-clipping-conditions)
  uses local minimizers on $2h$ bits and one wide comparison
  per group. The PA implication from genuine path to guard
  still holds for any eligible choice.
* For [name-independent bracket summaries](BLOCKED-BINDER-CERTIFICATES.md#21-short-descriptions-of-the-summary-of-a-block)
  retain $\ell,r$ and the additive channels only. Each local
  prefix has a table of coefficient masks on $h$ selection
  bits. Full prefix outputs and the query of one arbitrary
  local update use (3). The outer fold costs $O(m^2/h)$.
* For [dynamic contributing turns](DYNAMIC-INTERVAL-HIT.md#1-path-and-boundary-data)
  there are $3h$ turn and mark bits per block, a constant
  number of local selectors, and a constant number of
  selected sums or wide comparisons per group. Guessed ends
  cost $O(m^2/h)$ bits. All local tables in these three
  applications together cost at most
  $O((m/h+1)2^{3h}\operatorname{poly}(h))$ gates. The ternary
  path maps in the comparison stage already cost $O(m^2/L)$.
* The rank maps, promised-key searches and all static interval
  comparisons use the independent sizes in the
  [interval construction](INTERVAL-RANK-ROUTING.md).
  Those gate counts already fit (3). Their proof tests require
  only the replaced sums, truth tables on short blocks and
  $O(m\operatorname{polylog}m)$ further units.
* Dynamic additive counts have (3) directly, by the bounded
  minor argument and the actual low bits. The bounded number
  of $O(m)$-bit products in the substitution test costs
  $O(m^{\log_2 3})$ by the earlier product verification,
  which also fits (3).

At every use of an auxiliary gate list, specialize its bit
laws for the bounded number of runs required in that test.
Use its PA correctness at the actual arithmetic inputs. The
external tautology uses only genuine gate laws. Partial selector
or mark tests are used with actual arithmetic witnesses whose
existence is proved independently. Thus (3) is the joint
charge in units.

## 4. Converting to symbols

Complete the expanded derivation by the
[original assembly](NEAR-QUADRATIC-CONVERSION.md#6-assembling-unbounded-derivability).
For the aligned numeral bridge use the literal bit-word comparisons
by paths and the affine one-hole evaluation identities of
[the blocked proof](BLOCKED-BINDER-CERTIFICATES.md#6-total-cost-and-remaining-scope).
The fixed provability implication applied to the certified
reflection theorem gives $\Box P$ and the supplied reflection
proof then gives $P$. The number of names and premise numbers
is polynomial in $m$ including the given file. Paying $O(L)$
per unit gives $O(m^2\log(L+2))$ symbols. Substituting
$m=\Theta(K/\lambda)$ proves (1)–(2) including the original
$k$ characters.

For an arbitrary positional formula code the same derivation
instead gives the syntax term (1) **plus** the multiplier cost
from [the separate bridge](SUBQUADRATIC-SELECTOR-CERTIFICATES.md),
$O(m L M_{\rm bit}(w_0))$ with
$w_0=O(1+\min(m,\log(n+2)))$. No new fast multiplication
result is needed for (1)–(2). This note does not give the
joint asymptotic up to constants or resolve the implementation
assumptions for all possible arithmetic presentations.

## 5. Verification scope

Independent AI audits checked the four unrestricted-name
modules, the logarithmic group replacement and the cost
inventory above. Run `python -B verify_uniform_syntax.py`
for 28,582 singleton digit checks and 15,386 disjoint-mask
tests with group prefixes, including long carry chains.
Use the [research index](README.md) for the component replays.
These computations test finite identities. They do not construct
the Hilbert derivation or check the asymptotic claim by execution.
