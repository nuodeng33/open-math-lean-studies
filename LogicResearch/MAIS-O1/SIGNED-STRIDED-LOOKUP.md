# O1 — exact sampled tables for clipped paths with arbitrary signed lengths

Use [clipped paths](STRIDED-PATHS.md), with $m\ge2$ bounding
the number of rules and the size of the signed addition graph
from zero and one for all true cuts. Children precede parents.
Remove empty left pieces by aliasing, and retain unary
prefixes where appropriate. Letters have length one.
Thus every nonempty rule is a letter or
\[
                 X_i=X_{a_i}[:L_i]X_{b_i},\quad L_i>0,
\]
allowing an empty right child. Write $L=\lceil\log_2(m+2)\rceil$.
All positions in this note are zero-based integers.

**Theorem.** Let $U$ be an ordinary binary table of length
$H\ge1$. Give right turns nonnegative weights $w_i\le H$
and left turns zero weight. The costs of $U$ and of ordinary
nonnegative addition graphs for $H,w_i,H-w_i$ are counted
once. Let $d_v(p)$ be the sum on the true path to position
$p$ in the whole word of rule $v$. In
\[
                            O(m^{7/4}L^3)                    \tag{1}
\]
additional ordinary grammar and nonnegative addition nodes
one can supply a common binary word $W$, a common stride
$J$ and bases $A_v$ such that
\[
        W[A_v+Jp+z]=U[z+d_v(p)]                               \tag{2}
\]
whenever $0\le p<|X_v|$, $z\ge0$ and $z+d_v(p)<H$.
The queried coordinate in $W$ is in range. **Neither $p$
nor $z$ need be known** when constructing the word.
A zero-weight version reads the actual data letter instead.
The stride depends on the common construction sizes and $H$,
not on the weights or contents of $U$.

All the cuts may have arbitrary cancellation in their
signed graphs. Even the nonnegative graphs for the whole
word lengths are unnecessary. The proof below uses two
ordered parameters, a group of rules and an upper scale
for the current residual coordinate. A transition always
finishes one group or reduces the scale, possibly after
a short exact threshold search. No iteration over the
expanded lengths occurs in the output grammar.

## 1. A finite descending program

Use $B=\lceil m^{1/4}\rceil$, $a=\lceil\log_2(8B+8)\rceil$,
$h=B+a$. Split the rules in order into consecutive groups
of at most $B$ joins, with letters taken as outputs at the
bottom. Scale $s$ has upper endpoint $U_s=2^{(s+1)h}$
and $D_s=2^{sh}$. Take $0\le s\le\lfloor m/h\rfloor$.
The largest endpoint exceeds all true lengths by doubling.
A state $(i,s)$ requires $0\le x<U_s$ and $x<|X_i|$.
It asks for the turn sum from $i$ at coordinate $x$,
plus the table argument carried so far. It need not have
$x\ge D_s$. Incorrect states will never be used.
All state coordinates are below $M=2^{4(m+h+L)}$.

A step from a state dispatches according to a static
list of consecutive runs in $x$. Each run specifies a
destination state, an additive change of coordinate
and an addition to the carried argument. The changes
can be stored as sums on a grammar path. Details of
this representation and its compilation follow below.
A transition to a letter uses its final table, with the
remaining position zero. Ignore values on infeasible
branches, using dummy destinations if needed.

### Inactive group and scale pairs

For $s>0$ put $q=2^{sh-a}$, and for $s=0$ put $q=1$.
Call a group and scale pair active if there is a join in
the group with $q\le L_i<U_s$. Each join makes at most
a constant number of pairs active, since the logarithmic
bands have width at most $h+a$ and advance by $h$.
In particular only $O(m)$ pairs are active.

In an inactive pair, at positive scale send $x<D_s$
to the same join one scale down, without a turn.
For $D_s\le x<U_s$ every cut at least $U_s$ takes
the left turn and every cut below $q$ takes the right.
Indeed the sum of all small cuts on the path is less
than $Bq<D_s/2$ for $s>0$. Thus the path through
the group is fixed, down to its first exit, where we
use the **same** scale. For $s=0$ use this fixed route
on the whole domain since no positive cut is below one.
A route that would go to an empty right child on an
invalid position can take a dummy result. By a bottom-up
pass through the group, all these routes have a joint
linear number of additions for the sums of true right
cuts and weights, with pointers to their exit nodes.
We subtract the cut sum from $x$ and add the weight
sum to $z$. The only run lengths are powers of two or
$U_s-D_s$. They have a shared graph by doubling and
sums of consecutive powers.

### Active pairs

In an active pair construct dispatches on the coarse
coordinates $y=\lfloor x/q\rfloor$ for **all** $x<U_s$.
There are $P=U_s/q$ cells, a power of two with
$O(h+a)$ bits. When descending inside this group the
running coarse coordinate is obtained by subtracting
$c_i=\min(P,\lfloor L_i/q\rfloor)$ at coarse right
turns only. Write $u$ for it at the current join, and
$r$ for the true remaining coordinate. While the turns
made so far are correct,
\[
                        -Bq<r-qu<q                            \tag{3}
\]
since the initial remainder is in $[0,q)$ and each
subtraction introduces error of magnitude less than $q$.
We never turn right on a cut capped to $P$.

When $q=1$ follow the exact test $u<c_i$ for left
and the complementary test for right. Otherwise use
the following three cases.

* If $u<c_i$ go left. Then $r<q(u+1)\le L_i$.
* If $u\ge c_i+B+1$ go right. Then by (3)
  $r>q(u-B)\ge q(c_i+1)>L_i$.
* Otherwise stop at the current join without taking
  its turn. Hand this join and its **true** coordinate
  $r$ to the search in §2. Then $|r-L_i|\le(B+1)q$.

An exit from the group before a stop uses its true
coordinate and the same scale at the destination, since
coordinates never increase. In particular an arbitrarily
small cut is not automatically deleted on a path from
an active pair.

## 2. A narrow interval needs only a linear list

For every possible stopped join $i$ the exact search
has an input $r$ in the integer interval
\[
        [L_i-(B+1)q,L_i+(B+1)q]\cap[0,U_s)\cap[0,|X_i|).
\]
This interval has diameter less than $D_s$. In particular
$s>0$. There is **one** search per stopped join and scale,
independent of the starting node in the group and the
number of ways to reach this stop.

Maintain a remaining subinterval in the original $r$
coordinates, a current join in the group and the sum $C$
of true right cuts since the stop. At join $j$ the exact
test is $r<C+L_j$. If it divides the remaining interval
nontrivially, put the right part on the output list,
with destination $b_j$ at scale $s-1$ and coordinate
$r-C-L_j$. Indeed this coordinate is nonnegative and
less than $D_s$, by the diameter bound and the presence
of a point strictly below the threshold. On the left
part continue at $a_j$. If the whole interval takes
the same turn, continue on that turn, adding the true
cut on a right turn. Include the true weight of each
right turn in the output or continuation as appropriate.
At the first group exit send the remaining interval
to that node at scale $s$, or finish at a terminal.

At each split only **one** part needs any more work in
this group. Thus there are at most $B+1$ nonempty
output intervals in order. All splitting thresholds are
true sums of at most $B$ cuts. All destinations are
strictly earlier by group or by scale. Implement the
ordered list by a balanced search on its internal
thresholds with $O(B)$ states and $O(\log(B+2))$ depth.
A search state tests just one exact inequality $r<\theta$
on the unchanged search input. An internal branch adds
nothing and the final branch applies the stored affine
translation and weight. A one-item list uses a single
unconditional translation. One may extend the first and
last intervals to cover $[0,M)$, since the input promise
was established at the dispatch. No length between
two close thresholds will be needed.

Schedule primary states by increasing sum of group number
and scale. For each sum build its search states, deepest
first, immediately **before** its primary states. Search
outputs point to lower sums, primary exits to lower sums
or to that sum's searches. Allow empty stages to be
skipped, retaining a dummy unconditional row to the
bottom if there are no joins, so that the final stride
is always positive. This gives $O((m/B+m/h+1)L)$ stages, with a
common bottom of terminal answers. The construction of
§4 lets a transition call **any** earlier stage.

## 3. Grammar of dispatch runs

Use a local ordinary binary grammar with unary edges
permitted. A leaf has a positive integer run length
$c$, destination $v$ and translation $(d,w)$. At
local offset $x$ in this leaf it requests coordinate
$x+d$ in $v$ and adds $w$ to the table argument.
An edge of a unary or binary join can also carry a
translation, **added to the eventual leaf translation**.
These edge translations do not affect which child of
the dispatch is used. Thus at an offset $x$ in a
parent, if the chosen child starts at $e$, passing to
it replaces $x$ by $x-e$ inside the dispatch, and the
edge adds to the final translation separately. To slice
such a grammar at an endpoint, keep all translations
on surviving edges, including any edge becoming unary.
For a leaf shortened on its left by $t$, add $t$ to
its coordinate translation. This gives exactly the same
dispatch on the retained interval in local coordinates.

For a primary state of an active pair build one word
of length $U_s$ for each join of the group, in rule
order. A reference outside the group uses a single
run of length $U_s$ carrying the identity to that
destination. The runs and slices use physical lengths
in multiples of $q$. With $c=c_i$ and
$e=\min(P,c+B+1)$ for $q>1$ (use $e=c$ for $q=1$),
the three pieces in order are as follows.

1. Take the left word restricted to $[0,qc)$.
2. For $e>c$ take one run of length $q(e-c)$ dispatching
   to the search at $i$ with translation $(qc,0)$.
3. For $e<P$ take the right word restricted to
   $[q(e-c),q(P-c))$, adding the edge translation
   $(qc-L_i,w_i)$.

Indeed the third piece looks up the child word at
the old physical address minus $qc$. Its coordinate
output must be adjusted by $qc-L_i$ to pay the
true cut instead. This proves by induction that a
stop receives the true remaining coordinate, including
all earlier corrections. The middle piece's $qc$ restores
its local offset to the input at this join. If an
unused row has an impossible search or exit, the
corresponding leaf can point to the bottom with zero
translation. For a true query the path argument in
§1 excludes such uses.

Form the joins with bounded extra height per true rule.
A restriction preserving unary edges has no greater
height than its source. It copies at most two boundary
paths, with unaffected full subtrees referenced once.
Thus the height is $O(B)$ and the total new local
nodes per active pair are $O(B^2)$. All new lengths
and boundary corrections in this construction are
multiples of $q$ by integers of $O(h+a)$ bits, or
use the original signed cuts. In particular the
short multiples have joint nonnegative graphs by
supplied powers of two and binary spelling. The leaf
lengths and their predecessors are nonnegative in
this representation. Original signed differences occur
only in translations, never as run lengths.

For inactive primary states the first run on $[0,D_s)$
uses no correction. When present, the other run starting
at $D_s$ adds this start to its coordinate translation
before subtracting the fixed cut sum. A search test
$r<\theta$ uses **two runs of length $M$ each** and its
row is queried at $x=r+M-\theta$. The translations on
the left and right runs add $\theta-M$ and $\theta$,
respectively, to recover $r$ before applying their
branch translations. An unconditional search uses a
single run of length $M$. Thus each row is queried
at its supplied argument plus a nonnegative fixed
offset (zero except at the tests). We price these
offsets explicitly in §5.

## 4. Compiling all stages into one ordinary table

The following construction uses no logical operations
inside a table, just concatenation. At the start of
one stage let $V$ be the current dictionary of length
$D$ and $J$ the current stride. A previously built
state $v$ answers valid requests at
\[
                          A_v+Jx+z \quad\text{in }V ,
            \qquad 0\le x<M .
\]
The base is nonnegative and at most $D$. Initially use
$V=U$, $D=H$, $J=0$ and $A_v=0$ for all terminals.
A true terminal call needs $x=0$. For letter lookup
with zero weights and $z=0$, use the two-letter initial
dictionary $01$ and the appropriate terminal bases
zero or one instead. For multiple calls with the same
layout use the same initial dictionary length.

Take $F=C D$, $C=2^{16(m+h+L)}$. For an edge translation
$(d,w)$ write $\ell=Jd+w$. For a leaf with this translation
and destination $v$ put $\ell=A_v+Jd+w$. We will use
nonnegative additions for $F\pm\ell$. In particular
$|\ell|\le F$. Section 5 verifies both facts. Choose a
polynomial $n$ larger than the number of local nodes of
any stage plus two, common to all constructions of the
same shape. Assign offsets $R_u$ to local nodes, multiples
of $F$ with $0\le R_u\le nF$, increasing by at least
$F$ from each parent to each child. Reverse topological
order suffices. Set
\[
       P=(n+2)F,\qquad J'=J+(2n+4)F,\qquad
                       K=(J'-J)/D=(2n+4)C .
\]
Every local node $u$ of physical length $c$ gets an
image of length $J'c-2R_u$. The intended local query
at $x$ is
\[
                       J' x+P-R_u+\delta ,                    \tag{4}
\]
where $\delta$ starts as $z$ and accumulates the
$\ell$ values of the edges traversed inside this row.

At a binary join $u$ with left and right children
$l,r$, write $\ell_l,\ell_r$ for the edge translations
in these units. Concatenate their images in order,
using leading, intervening and trailing blank lengths
\[
       R_l-R_u-\ell_l,\qquad R_l+R_r+\ell_l-\ell_r,\qquad
                       R_r-R_u+\ell_r .                        \tag{5}
\]
These are nonnegative. The left origin is the first
quantity, and the right origin is
$J'c_l+R_r-R_u-\ell_r$ for left length $c_l$.
Thus subtracting the correct origin implements (4)
at the child, adding its $\ell$ and subtracting the
ordinary child offset from $x$. The total length is
exact. At a unary join use just the leading and trailing
lengths for its one edge.

At a leaf of length $c$ use
\[
  0^{P-R_u-\ell}\quad V^{\,K(c-1)+C}\quad
                      0^{Jc+(n+1)F-R_u+\ell}.                 \tag{6}
\]
The length is $J'c-2R_u$. After subtracting the first
padding in (6) the query (4) has address
\[
            K D x+\big(Jx+\delta+\ell\big).
\]
The parenthesis is exactly the required earlier address.
Indeed it includes $A_v$, the true destination coordinate
times $J$ and the total adjusted argument. By induction
it lies in $[0,D)$ on every valid call. Since $x<c$
the repeated word in (6) supplies this copy. Checking
the intermediate indices **backwards** from the leaf
now proves all uses of the child origins in (5) valid,
even if the partial $\delta$ at an internal node was
negative.

Prepend and append $R_u$ blanks at each row root.
This gives length $J'c$ and removes $-R_u$ from (4).
A row beginning at $O$ in the new dictionary now has
base $O+P+J' t$, where $t$ is its fixed test offset
from §3. It satisfies $0\le t<c$ and $P<J'$.

### No copying cost for skipped stages

Start the next dictionary with
\[
                            V^{\,K(M-1)+1}.
\]
Then concatenate all the new completed rows, and append
a blank word of length $J'$ for convenience. The new
stride is $J'$. Every **old** base stays unchanged:
\[
               A_v+J'x+z=KD x+(A_v+Jx+z).
\]
The initial repeated word contains this address for
every valid old call, since $x<M$. This keeps the
entire collection of earlier states available in
one operation per repetition graph, without copying
each old state separately. It handles arbitrary jumps
across groups and scales. It also ensures that a
terminal reached early gives the same answer.
Induction gives (2) at the largest scale after all
stages. The dictionary lengths, strides and offsets
are independent of the contents and weights when the
layout and base length are fixed.

## 5. The nonnegative addition accounts

This section is needed because an absolute bound or
a known sign alone would not justify printing a long
blank run. In one stage let $s$ denote the total
local description size, counting also the short
binary spellings in §3 and the fixed-route and search
sums. We can use $O((m+s)L)$ additions and ordinary
rules in this stage. Copies with a changed unit below
are copies only of the indicated **local numerical**
graphs. A previously built dictionary, length, stride
or power serves by reference.

* Run lengths have positive constructions from powers
  of two and short multiples, with binary additions
  for concatenations. A positive predecessor is obtained
  simultaneously by decreasing one positive child by
  one at each positive sum. Include $M$ and the shared
  powers up to $M$ at cost $O(m)$ per stage. Form
  $Jc,J'c$ by local graph copies with the respective
  unit. For (6) build $V^C,V^K$ by doubling and
  addition, then use $V^K$ as the unit in the predecessor
  graph, followed by $V^C$. The waiting power uses the
  same rule and $M-1$. All multiples of $F$ of polynomial
  index need only $O(L)$ nodes each by doubling.
* Any coordinate translation and any test threshold
  is a difference of nonnegative parts. Split the
  original signed graph into two channels by swapping
  them at a subtrahend. Each original part is at most
  $2^m$. Local translations use $M$, coarse displacements,
  and sums of at most $B$ original cuts. Slicing only
  adds lengths of removed initial portions to leaf
  offsets. Slices of a slice remove disjoint portions
  of that same leaf. Keep unary edges rather than
  multiplying sums by path counts. Thus each part
  of a translation, including the correction of a
  test branch, is at most $8M$ and its graph has size
  $O(m+s)$. For a genuine splitting threshold the parts
  are at most $m2^m\le M/2$, since only the original
  cut sum enters it.
* For a nonnegative translation graph with outputs
  $u\le 8M$, also supply $16M-u$ jointly by
  [the slack lemma](SLACK-ADDITIONS.md), with relative
  slack $1/2$, in $O((m+s)L)$ additions. The same
  procedure at capacity $M$ for threshold parts
  gives $M-\theta$, by adding the negative part after
  complementing the positive one. This justifies
  the offset $t$ and its product with $J'$. The
  complement graphs here use ordinary integers from
  zero and one **before** scaling. They do not recurse
  into the large dictionaries.
* The lengths $D-J$ and $D-H$ are available by positive
  sums. The first uses the last padding of the previous
  stage (and $J=0$ initially). The second uses the fact
  that each dictionary starts with at least one copy
  of the previous one. We also need $D-A_v$ for earlier
  bases. At creation of a new base the rest of its row
  has length $J'(c-t)-P$, available as
  $J'(c-t-1)+(J'-P)$. For unshifted rows take the
  predecessor of $c$. At a two-run test $c=2M$ and
  $c-t=M+\theta$ has the same positive construction
  as $M-\theta$ with signs exchanged. Add the lengths
  of later rows and final padding by shared suffix sums
  at that stage.
  To advance any such complement to the current
  dictionary add the intervening length increases.
  Each increase has a positive expression from the
  waiting copies **after the first**, the new rows and
  final padding. All intervals of these increases
  needed online use $O(L)$ additions per request:
  store sums for aligned binary blocks when their right
  end is reached, and use the usual dyadic decomposition
  of an interval. This has linear total tree overhead.
* Finally, let $d=d_+-d_-$. We can supply
  $16M D-Jd_+$ by $16M(D-J)+J(16M-d_+)$,
  and likewise for $d_-$. For a weight sum $w$ on
  at most $m$ edges we have $mD-w$ using $D-H$,
  the given individual complements and omitted copies
  of $D$. This costs the size of the sum graph plus
  $O(L)$ per requested result, keeping the number of
  terms at each sum. For an optional base $A_v$ use
  its complement in $D$. Allocate $16M D$ for the
  coordinate part, $mD$ for the weight and $D$ for
  the base. To form $F-\ell$ complement each positive
  term in its allocated capacity and add the negative
  part. For $F+\ell$ complement the negative coordinate
  part instead and add the positive terms, retaining
  the full $(m+1)D$ allocated to the weight and base.
  The unused
  capacity $(C-16M-m-1)D$ uses $O(m)$ shared additions.
  This proves the promised nonnegative constructions
  and the bound in §4. All gaps (5) and (6) are sums
  of these $F\pm\ell$ values and nonnegative multiples
  of $F$, with $Jc$ added where indicated.

These charges use no re-expansion of a large signed
integer in binary beyond the stated short multiples.
In particular the bit lengths of the final table
addresses need not be $O(m)$. They are bounded by
the size of the constructed grammar up to the supplied
input costs.

## 6. Total cost and use

The inactive pairs use $O(m(1+m/h))$ local nodes
including the fixed-route sums. The few distinct run
lengths per scale use the shared powers per stage.
Each active pair uses $O(B^2)$ local grammar nodes
and $O(B^2)$ search states over its joins. Even pricing
each search path's sums afresh at $O(B)$ per output
uses $O(B^3)$ operations there. The numerical spellings
for active dispatches use $O(B^2(h+a+1))$ additions
per pair. These counts sum over all stages. In each
stage we may include the entire original signed cut
graph just once. Thus the total in §5 is bounded by
\[
 O\left(
    \big[m(1+m/h)+m B^2(h+a+B)
              +m(1+m/B+m/h)L\big] L^2\right),
\]
where $m^2/B$ and $mB^3$ are both $O(m^{7/4})$.
This proves (1). The extra logarithm permits separate
dyadic sums and power multiples. If an inactive pair
needs $U_s-D_s$ use the shared interval sums of the
powers of two, not a fresh $h$-bit list per node.

The common stride, joint bases and even the **length**
of the dictionary can be generated using only the
original structure and table length. For several equal
length output tables with the same underlying grammar,
fix the same group, scale, search and padding choices.
Then both the bases and stride are common. The true
weight changes only the internal offsets (5)–(6).
Thus (2) has precisely the sampled-access behavior
needed in the two-master comparison, with a common
word and a base per root in place of separate image
words. All stages above construct static ordinary
words. They introduce no new layers of propositional
computation per group or per scale.

This theorem concerns ordinary grammars for sampled
addresses. It does not convert arbitrary signed graphs
to positive graphs for their exact outputs. In particular
no assertion about the power of literal formulas in an
ordinary bounded-fan-in Boolean circuit is being used.

## 7. Finite checks

Run `python -B verify_signed_strided_lookup.py`.
The replay builds the dispatch run DAGs and the nested
ordinary tables with exact integer lengths. It reads
the resulting words by descent, reporting the exact
terminal address instead of just the output bit. Across
666 assembled stages, 5,225 queries agreed with direct
clipped descent, including 741 cut equalities and 1,803
reads at the final base-table position. There were 448
narrow searches with multiple thresholds. Powers are
represented as repetitions for this check. The replay
verifies the address arithmetic and actual branch
routing, without constructing all the addition-only
auxiliary graphs in §5 or generating PA proofs.
Two independent AI reviews checked the proof. The
quarter-power choice of group size uses the same
construction, balancing the two main costs.
