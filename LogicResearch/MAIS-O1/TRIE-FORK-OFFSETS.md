# O1 — choosing the neighboring fork inside the subset table

Use the [independent suffix jobs](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem),
with the shared signed addition graph of lengths and cuts.
Let $m\ge2$ bound the rules, labels, jobs and graph nodes
up to fixed factors, and put $L=\lceil\log_2(m+2)\rceil$.
Use the [literal formula interface](LITERAL-PAIR-FORMULAS.md)
with the finite-slot totality charges there.

**Theorem.** All simultaneous answers, including ties and
the first side's strict prefix parity, cost
\[
                         O(m^{7/4}L^5)                           \tag{1}
\]
units in a bounded number of ordinary gate and literal
formula layers. This is an upper bound for that representation
with fragment abbreviations. It makes no assertion of the
same size for ordinary bounded-fan-in circuits.

The saving over [packed exit markers](PACKED-EXIT-MARKERS.md)
comes from the dense forks. At a winning fork $k$, the
available list of fresh labels can depend on its next larger
contributing ancestor $h$. The locator tells us $h$. But
charging a different address column for every choice of $h$
would give too many columns. We keep the label slot and $k$
in the column, and recover $h$ again **inside the static word**
from the path to the left endpoint. A finite-state calculation
on nested portions of the path has small enough descriptions.

## 1. Parameters and the other branches

Take a power of two $b\asymp m^{1/4}$ with $b^4\ge m$,
padding by fixed factors. Use the shorter word $X$ and
longer-side interval $Y[p:q]$ of the same length. Use $C=b^3$
for the shorter-side exit groups, and $B=b^2$ for consecutive
subset groups in children-first order on $Y$. The following
components retain their earlier proofs.

* The [single packed shorter-side word](PACKED-EXIT-MARKERS.md#1-a-single-sampled-word-for-all-shorter-side-fields)
  uses $O(mC L^3+m^{5/3}L^3)$ units, including the common
  sampled word for all groups. There are $O(bL)$ image
  requests per job. As before group the reads in a bounded
  number of batches, each with a common positive stride $K$
  having a nonnegative addition graph. For example the
  strict parity image may have its own stride.
* The [cut-suffix locator](CUT-SUFFIX-LOCATOR.md) returns
  the winning fork $k$ on $Y[p:q]$, the label and payload,
  or the separate initial-letter and miss cases, at
  $O(m^{7/4}L^4)$. Also return the next larger contributor
  $h$ if present. In each recovered block retain the
  preceding contributor in the descending scan. Initialize
  the largest contributor's partner by the first index of
  the next block in increasing order, or an absence flag.
  This costs a short field per block. Explicit long blocks
  can store the partners directly. There are
  $O(m(1+m/b)L)$ blocks and $O(m^2/b)$ entries of long
  blocks, so the additional routing fits the price.
* Keep the three classes of
  [the sparse marker construction](PACKED-EXIT-MARKERS.md#3-one-marker-for-a-sparse-list-of-surviving-prefixes).
  A top is the largest contributor of a nonempty **subset**
  group in this job. For other contributors the next larger
  one $h$ lies in that same group. Declare a nontop sparse
  if $h-k>b$ or if more than $b$ labels in its piece were
  absent from the part of the interval preceding it. The
  remaining contributors are dense. Each job has $O(m/B)$
  tops and $O(m/b)$ sparse incidences, by the sum of gaps
  and disjointness of fresh sets. Use the corresponding
  static lists for the winning class test.
* For tops use individual whole-sibling markers. For sparse
  incidences concatenate their true prefix markers in
  increasing order, after placing each at its own shift
  modulo the completed period and giving it length zero
  modulo that period. These two branches keep the earlier
  right-turn table. Their subset-table price beyond shared
  graphs is $O((m/B)(m+B^2))$. The individual reads use
  $O((m^2/B)bL)$ slots. There are $O(mB)$ possible sparse
  types $(k,h)$ with a joint $O(mB)$ signed graph for their
  lengths, giving $O(m\sqrt{m+mB}\,L^2)$ additional units
  for compiling the prefix markers. The concatenations
  cost $O(m^2/b)$ across the jobs, shared by the fields.
  All these powers are at most $7/4$.

The dense branch below is a separate construction. For a
fixed $(k,h)$ the surviving right prefix at $k$ is fixed by
[the consecutive-turn lemma](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns).
The preceding part from $p$ is a suffix of the retained
left child of $k$. Thus among dense occurrences of this
pair the fresh label sets are nested, and their union has
size at most $b$. Include a constant true label when needed
and ignore blanks. List the distinct labels in this union
in any fixed order with slots $r=0,\ldots,b-1$, marking
unused slots. There are at most $b$ possibilities for $h$
per $k$. On a dense win the supplied label is fresh, so
routing the selected list by $(k,h)$ and testing the
label gives its slot $r$. Even routing all $b^2$ list
positions of the selected $k$ costs $O(mb^2L^3)$ by
[sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly).

Write $t_{k,h,r}$ for the first position of that label
in the **whole** right child of $k$, using zero on dummy
slots. The winning first position lies in the retained
prefix. These $O(mb^2)$ static numbers have a joint signed
addition graph of size
\[
                  O(m\sqrt{m+mb^2}\,L^2)=O(m^{7/4}L^2)
\]
by [sparse first positions](RIGHT-TURN-TABLES.md#3-supplying-the-offset-within-the-winning-piece).
This applies also when different lists name the same first
position. The next task is to use the graph without needing
$mb^2$ dynamic columns.

## 2. Recovering the neighbor from the path digits

Write a slot for each rule on $Y$. The slot contains a
two-bit symbol, equal to 1 for a visited left turn, 2 for
a visited right turn and 0 otherwise. The low bit is the
left bit. At each join the path is the actual clipped path
to $p$. For the subset groups insert $\log_2(Bb)$ spare
zero bits after each group. All slots and groups increase
in significance with the rule index. Denote the resulting
integer by $d$ and the number of bits by $a=O(m)$. Section 4
supplies the required shifted reads of $d$ without a graph of
the individual path numbers.

Fix a possible $k$ in group $g$ and put
$u=\min(k+b,\text{last index of }g)$. Consider candidates
$j=k+1,\ldots,u$. For a join $Y_j=Y_{a_j}[:L_j]Y_{b_j}$
with $L_j>0$, follow the path in $Y_{a_j}$ to $L_j-1$.
Keep $j$ as a candidate only if this path turns right at $k$.
Use the pattern on slots $[k+1,j]$ consisting of

* the fixed path symbols on slots strictly between $k,j$,
  with zeros at unvisited rules, and
* the symbol 1 at $j$.

The patterns are static. In order from low to high slots
they form a prefix trie with at most one candidate per
depth. Their total length per $k$ is $O(b^2)$.

**Largest-match rule.** Whenever $k$ is dense, $h$ is the
largest candidate whose pattern agrees with $d$.

Indeed $h$ agrees because the last position of its retained
left child follows the same intervening path as $p$ and
then turns right at $k$. Suppose $j>h$ agreed as well.
Let $B_i$ denote the actual origin on the path to $p$ plus
the cut $L_i$. A visit going left at $j$ caps the surviving
exclusive end at $B_j$. Since $h$ contributes, $B_h<B_j$.
The path to the last retained left position of $j$ would
have to take the same intervening turns as $p$, including
the left turn at $h$. This is impossible since the absolute
coordinate $B_j-1$ is at least $B_h$. Here the comparison is
inside the occurrence of the left piece of $j$, even if its
end was clipped higher up. The intervening turns fix the
same occurrence of $h$ in that piece. Smaller patterns
can agree because of redundant cuts. It is essential to
take the largest match.

### Reading the patterns in reverse

The ordinary table will branch on the more significant
digits first. When reading slots $u,u-1,\ldots,k+1$,
keep the **largest viable candidate** already started,
or a dummy value. Just before reading slot $i$, a started
candidate $j>i$ is viable when all its symbols on
$[i+1,j]$ have matched. If $v$ is the largest viable one,
the other viable candidates are precisely the candidates
$i<j<v$ for which their pattern on $[i+1,j]$ equals
the restriction of $v$'s pattern. The observed symbols
on that range are known from the pattern of $v$. No
larger candidate can become viable again.

Consequently the next state on a symbol is obtained by
filtering the known viable set at slot $i$, adding $i$
if it is a candidate and the symbol is 1, then taking
the largest result. Starting with the dummy state yields
exactly the largest full match. There are $O(b)$ states
per level and $O(b)$ levels. Their transition targets
for the four possible symbols can be computed externally.
The invalid symbol 3 may use any consistent default.
This costs $O(b^2)$ transition records per $k$, irrespective
of the number of paths. In particular, deciding viability
does not require a separate list of $b$ comparisons in each
printed transition.

## 3. Inserting a label offset in the subset table

For one batch concatenate the requested ordinary images
and a final zero as in
[the scaled address construction](SIGNED-SUFFIX-BOUND.md#1-the-interface-supplied-by-exact-dispatches).
Call this word $U$ of length $H$. A request for job $j$ and
field $f$ has starting address $\alpha_{jf}$ in $U$, including
its image origin. Thus $U[\alpha_{jf}+K T]$ is the desired
bit at the winning relative position $T$ on the branches
using this request. We have $\alpha_{jf}\ge0$ and the target
address is in $[0,H)$ there. The true position on a dense
win is
\[
  T=-p+L_k+t_{k,h,r}+\sum_{i>k}d_i^R L_i,                     \tag{2}
\]
where $d_i^R$ is the right bit of rule $i$. This follows by
summing the right turns above $k$ and then entering its right
child.

For every right digit use a nonnegative weight $w_i\ge K L_i$
congruent to $K L_i$ modulo $H$. All other digit weights are
zero. Also take nonnegative
\[
                u_{k,h,r}\ge Kt_{k,h,r},\qquad
                u_{k,h,r}\equiv Kt_{k,h,r}\pmod H .
\]
Use zero for the dummy state and for missing entries.
For nonnegative parts $A,D$ of a signed value $A-D$
one can take $A+(H-1)D$. This is the
[modular lift](MODULAR-HIT-MARKERS.md#1-a-marker-need-only-have-the-right-residue)
using the ordinary length of $U$ before its final zero.
Copy each source graph with the common unit $K$ once
before lifting. The large numerical graphs and image words
are shared throughout this construction.

Let
\[
   E=\sum_{k,h,r}u_{k,h,r},\qquad S=E+\sum_i w_i,\qquad
              F=H(1+S),\qquad J=F+S .
\]
Supply all $E-u_{k,h,r}$ by prefix and suffix sums.
Construct $U^{1+S}$ by reinterpreting the completed
numerical graph of $1+S$ with unit $U$, once. It is
the common leaf of length $F$. This use of the already
built $U$ is acyclic.

### The join and the one extra padding operation

As in [right-turn tables, §2](RIGHT-TURN-TABLES.md#2-reading-a-subset-sum-in-a-literal-table),
at digit position $l$ use children of equal length
$2^lJ-R$, where $R$ is the remaining reserve, initially
$S$. For weight $w$ of the current digit and
$\ell\in\{0,w\}$ make the word
\[
                  0^w\,W_0\,0^{R-\ell}\,W_1\,0^\ell .        \tag{3}
\]
Its length is $2^{l+1}J-(R-w)$. The origins for branches
zero and one are $w$ and $2^lJ+w-\ell$ respectively.
Reduce $R$ by $w$. Use $\ell=0$ through slot $k$, and
$\ell=w$ for slots above it. All digit suffix sums are
shared, in versions with and without $E$.

For fixed $k,r$ insert **one** operation just after both
bits of $k$ in this increasing-significance construction.
For each possible final state $h$ of §2 make a version
\[
                   0^{E-u_{k,h,r}}\,W\,0^{u_{k,h,r}},         \tag{4}
\]
where $W$ is the common word through slot $k$. Reduce $R$
by $E$, without consuming a digit. The new length is
independent of the state. The origin is displaced by
$E-u_{k,h,r}$. No state-specific words are needed below
this point.

Construct the next slots $k+1,\ldots,u$ from low to high.
For each state just **before** the slot in the reverse
scan, use the four transition targets' lower words, already
built for the states just **after** that slot. Combine
symbols 0 and 1 by (3), then 2 and 3 the same way, and
combine these two results by (3) at the higher bit. The
lower bit has weight zero. The higher bit pays $w_i$
on a right turn by using $\ell=w_i$ at that digit.
The words for the targets can differ, but have the same
length by construction. At the top of the window retain
only the reverse scan's initial dummy state. If the
window is empty use the dummy version of (4). The remaining
slots up to the end of this subset group use ordinary
copies of (3).

The spare bits after this group select a variant $(k,r)$,
by combining all $Bb$ variants in a binary tree of (3)
with zero weights, least significant selector bit first.
All variants have spent the same reserve by this stage.
Above these bits use the common remaining digits with
$\ell=w$. Digits reserved for other groups have weight
zero. The lower digits before the chosen group are common
with $\ell=0$ and the extra reserve still present. Padded
slots can use the same construction with zero payload shifts.

The resulting group word $U_g$ has length $2^a J$.
If $e_g$ is the first spare position of group $g$, set
\[
        d'=d+2^{e_g}\operatorname{slot}(k,r),\qquad
   \operatorname{slot}(k,r)=b(k\bmod B)+r .
\]
The zero spare bits prevent carries. Following the address
digits from high to low chooses the variant, then the
state $h$ by §2, and at last the common leaf. Summing
the origins in (3)–(4), this leaf begins at
\[
                  Jd'+S-\sum_{i>k}d_i^R w_i-u_{k,h,r}.
\]
Thus the read
\[
                 U_g[Jd'+S+\alpha_{jf}-Kp+K L_k]              \tag{5}
\]
has local offset
\[
 \alpha_{jf}+KT+
       \sum_{i>k}d_i^R(w_i-KL_i)+(u_{k,h,r}-Kt_{k,h,r}) .
\]
It lies in $[0,H+S)\subseteq[0,F)$ by the choice of lifts.
Reducing modulo $H$ proves (5) gives the desired bit.
This proves the address identity without any claim that the
winning label slot would be correct for another neighbor.

### Size

Each group takes $O(m)$ common digit operations. There are
$O(mb)$ choices of $k,r$ in all groups together. Each uses
at most $O(B)$ ordinary local digit operations, $O(b)$
padding versions (4) and $O(b^2)$ operations at the reverse
scan states. The selector trees add $O(mb)$ operations.
All blank powers use the common nonnegative graphs above.
Thus, beyond the shared arithmetic and input words, the
total cost is
\[
              O((m/B)m+mb(B+b^2))=O(b^7).                    \tag{6}
\]

## 4. Reading the packed address and selecting the column

Concatenate the group words $U_g$ with initial blank
padding $K2^{m+1}$, taking $m$ large enough to cover the
original number of rules. This dominates $Kp$ by doubling.
Write $O_g$ for the group origin and $H_*$ for this whole
word's length. Use $m+2$ copies as a periodic dictionary.
In a group of the path-code grammar the turn bits are
contributed by the true edges of the original grammar
of $Y$, irrespective of the subset group selected for (5).

For a left or right edge from $i$ put respectively
$J2^{l_i}$ or $J2^{l_i+1}$ on it, where $l_i$ is the
position of its low bit. Let $f_i$ be the sum on the
all-left descent, zero at terminals. Give left edges zero
new weight. Give a right edge from $i$ to $j$, with original
weight $e$, the new weight
\[
                   H_*+e+f_j-f_i.
\]
All the weights and complements have nonnegative graphs.
Indeed each $f_i$ uses distinct slots and has size below
$2^aJ$. Store the masks of set powers and their complements
among the $a$ slots by a persistent binary tree as in
[the exit-code calculation](CLIPPED-EXIT-ORDER.md#2-a-short-graph-of-the-first-codes-and-their-gaps).
The mask of $f_i$ is obtained by setting one fresh bit of
the left child's mask. Start with the zero tree, store
the sums of set and unset powers with unit $J$, and update
$O(L)$ nodes per rule. Use the unset sum plus $J$ for
$2^aJ-f_i$, and add the remaining group lengths and padding
for $H_*-f_i$. The single-edge complements work the same way.
Then $H_*+e+f_j-f_i=(H_*-f_i)+e+f_j$ and the complement
in $3H_*$ is $f_i+(H_*-e)+(H_*-f_j)$. The additional
copies only require multiples of $H_*$. This costs $O(mL)$
in addition to the given graphs.

For a root $v$ the sum of new weights plus $f_v$ is
$Jd$ plus one period $H_*$ per right turn by telescoping.
Use [the signed sampled word](BOUNDARY-LEAF-CHARGE.md)
for the dictionary. For each required branch its input
offset
\[
           z=f_v+O_g+J2^{e_g}\operatorname{slot}(k,r)
                         +S+\alpha_{jf}-Kp+K L_k
\]
is nonnegative by the initial padding. After adding the
new path weights the address lies in the repeated dictionary
by (5) and the bound on the number of right turns.
If $A_v,J_*$ denote the resulting sampled base and stride,
the actual ordinary word is now read at a sum of two shifts
\[
 \underbrace{A_v+J_*p+f_v+S+\alpha_{jf}-Kp}_{\text{row }(j,f)}
       \quad+\quad
 \underbrace{O_{g(k)}+J2^{e_{g(k)}}\operatorname{slot}(k,r)+K L_k}
             _{\text{column }(k,r)}.                         \tag{7}
\]
There are no neighbor or label-dependent quantities left
in (7) other than the chosen label slot. Products of a
common stride with field families use one numerical graph
copy with that stride as unit, and selector multiples are
built by successive sums. The sampled construction itself
costs $O(m^{5/3}L^3)$ beyond the supplied words and weights.

Apply [two-index padding](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions)
to these rows and columns. There are $O(mbL)$ rows and
at most $b^5$ columns after padding the rule indices to
$b^4$. Write the selected column index as $b^3u+r_0$.
Construct one marker per job for the low part $0\le r_0<b^3$,
at multiples of the common column stride. Use this same
marker for all fields and $b^2$ possible high parts $u$,
then select by the true high part. The
[single-template read](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts)
charges $O(m(b^3+bL\,b^2)L^2)$ units for this step beyond
the shared graphs. Only the selected high part on a
dense-winning branch must have the intended meaning.

All uses of shifts, graph copies and literal templates
in these constructions are in a bounded number of
families. The reverse scans occur in **static** ordinary
word grammars. They require no new layer of arithmetic
vector variables per digit. Return the original order,
ties, payloads and strict prefix parity as in
[the packed construction](PACKED-EXIT-MARKERS.md#4-dense-columns-and-assembly),
using the separate initial-letter, empty and miss cases.
The costs in §§1–4 give (1) including the prior logarithmic
allowances and literal graph totality. With
[pooled numerical checks](POOLED-PATH-CHECKS.md) this new
joint term is below the existing $9/5$ one-row exponent.
No unconditional PA implementation or matching lower
bound is asserted here.

## 5. Finite checks

Run `python -B verify_trie_fork_offsets.py`. For small
windows the replay compares the reverse scan against direct
prefix matching on every string of two-bit symbols. For
actual clipped grammar paths it checks the largest match
against the true consecutive contributor. The numerical
test builds the ordinary word by child lengths and origins,
then follows each dense address through those joins,
including the reserved padding and the carry-free selector.
It compares the recovered leaf residue to the expanded
word's first position of the winning label.

The run checked 310,141 reverse scans and 7,659 image
addresses. It included 297 cases with more than one matching
candidate and ten fork-slot choices with genuinely different
offsets across neighbors. The complementary replays
`verify_cut_suffix_locator.py`, `verify_packed_exit_markers.py`
and `verify_signed_strided_lookup.py` check the surrounding
constructions. No test generates a full PA proof.
