# O1 — arbitrary insertions between two repeated copies

Use the ordinary right-aligned jobs and the
[literal proof interface](LITERAL-PAIR-FORMULAS.md).
The missing case in [ordinary winner comparison](ORDINARY-WINNER-COMPARISON.md)
has shorter first word $X$ and longer second word $Y$.
At the first hit in $Y[p:]$, $p=|Y|-|X|$, we must read
the strict prefix parity of $X$ at the hit position
relative to $p$. There are $O(m)$ rules, labels and
jobs, a shared arbitrary activation mask with constant
ports allowed, and arbitrary first-side flips. Write
$L=\lceil\log_2(m+2)\rceil$.

**Theorem.** On the longer second side allow a family
of chains, each of the form
\[
             Y_i=A_i\,Y_{i-1}\,B_i\,Y_{i-1}\,C_i,
                             \qquad 1\le i\le n .             \tag{1}
\]
Use any $Y_i$ as a job root. The total number of levels
is $O(m)$. The base word is nonempty. The base and
each inserted word $A_i,B_i,C_i$ have length at most
$W$, with empty insertions allowed. The three insertions
need not agree or have equal lengths. There are no
further assumptions on labels, the other orientations,
or the first-side grammars.

For $W=O(m^{1-\rho})$, $0<\rho\le1$, all outputs cost
\[
                 O((m^{9/5}+m^{2-\rho/4}) L^3)                \tag{2}
\]
literal proof units. For bounded insertions the exponent
is $9/5$. The result imposes no limit on the number
of potentially winning forks. In particular it includes
the [binary column grammar](BINARY-COLUMN-SUFFIXES.md)
whenever its blank insertions meet the width bound
(use the first nonempty word as base),
and permits arbitrary symbols instead of blanks.
Already one or two fresh terminal inserts at every
level can give quadratic total edge span. Jobs can
have distinct starts in exponentially long words.

The proof uses two separate forms of repetition.
Period arithmetic recovers distances to the end of a
chosen copy, with small integer corrections. The two
equal subwords in (1) also restrict which internal
level can supply a first hit in the next copy.

## 1. A short description of the selected event

Enlarge $m$ by a constant so it bounds the total
number of levels and the total original node count.
Set $b=\lceil m^{\rho/4}\rceil$. Partition each
chain into successive blocks of $b$ levels, possibly
padding the last block with dummy slots. Chains with
$n<b$ can be handled separately. Even exact ordinary
suffix words there cost $O(m(b+W))$ rules by following the
starting path in each job, assembling the required right
siblings and spelling any remaining portion of one short
insertion. For longer chains the combined number of
blocks is $G=O(m/b)$. We can spell all short inserts
explicitly at $O(mW)$ cost. Empty jobs give fixed bits.

Fix one job. On descent to $p$ in its root $Y_r$
there is a lowest visited level $d$, where the letter
lies in an insertion, or $d=0$ if in the base.
The suffix of that copy of $Y_d$ from $p$ to its
end can be supplied by $O(W+1)$ ordinary rules per
job. In addition to a short tail this uses only
whole inserts and whole earlier words. If this suffix
hits, use it as the marker at shift zero in the
[shifted letter test](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts)
on the first root's strict parity word.

Thereafter the portions of the suffix occur in
order $i=d+1,\ldots,r$. At such a level let
$b_i=0,1$ according as the path to $p$ uses the first
or second main copy of $Y_{i-1}$. Let $s_i$ be the
exclusive end of that copy in root coordinates.
The portion at level $i$ starts at $s_i$ and is
\[
              R_i =
              \begin{cases}
                B_i Y_{i-1} C_i,& b_i=0,\\
                C_i,& b_i=1 .
              \end{cases}                                     \tag{3}
\]
If this is the winning portion, put $\theta=s_i-p$
and write $t$ for the offset of its first hit.
We need the parity at $\theta+t$.

We know the winning level on hits outside the initial
piece. Indeed use the [ordinary one-sided calculation](ORDINARY-PATH-GROUPS.md#5-one-sided-decisions-on-arbitrary-intervals)
with a fixed ordinary bracketing at each level of (1).
The left turn supplying the winning sibling is the
divergence of $p$ and the hit. If the latter lies
in (3), this divergence is a join at level $i$
itself. All individual decisions and the comparison
against the first word therefore still fit
$O(m^{9/5}L^3)$ units.

### Sparse left turns

Handle separately each left turn $b_i=0$ with no
lower left turn $b_j=0$ at $d<j<i$ and $i-j\le b$.
There are $O(1+m/b)$ such turns per job by spacing.
Each such turn uses $R_i$ directly as the marker
template. We describe its shift without supplying the
address of a repeated occurrence. Let $h_0$ be the
greatest multiple of $b$ strictly below $i$.

If $h_0<d$ there is at most one such sparse turn in
this job. Make $\theta$ directly by the length of
the initial suffix followed by at most $b$ lengths
from (3), and read the parity word of $X$ at the
template's first hit shifted by $\theta$. Otherwise
the path at all levels $h_0<l<i$ goes right. Therefore
for the end $e$ of the actual $Y_{h_0}$ copy,
\[
       s_i=e+J_0,\qquad J_0=\sum_{h_0<l<i}|C_l|\le b W.
\]
If $|Y_{h_0}|<b W$ then $\theta\le2bW$ and we may
give it directly by $O(L)$ binary additions.

In the remaining case $1\le\theta\le2|Y_{h_0}|$.
Use [the reversed-anchor read](REVERSED-ANCHOR-PARITY.md#2-reading-a-parity-without-the-occurrence-origin)
at this copy, adding $J_0$ **outside** the stride.
With $U$ the concatenation of all requested strict parity
words, $H=|U|$, take stride $K=H+1$ and replace
the anchor by $U^{|Y_{h_0}|}0^{|Y_{h_0}|}$. In
the reversed, stretched root read at
$K(|Y_r|-1-p)+c_X+1+J_0+t$ where $c_X$ starts
the requested parity word in $U$. Relative to the
anchor this is
\[
      H(e-1-p)+(c_X+\theta+t).
\]
The first factor uses $0\le e-1-p<|Y_{h_0}|$, since
the chosen copy contains $p$. The second summand
is a valid index in $U$ on a hit. This gives the
correct bit even when $\theta>|Y_{h_0}|$.

Use a separate transformation per possible level
$h_0$ of each chain. There are $O(m/b)$ such levels
on the longer chains, costing $O(m^2/b)$ rules in
all. The $J_0$ values use $O(L)$ additions per sparse
turn. All the shifts and marker lengths use the
same signed padding method as the reversed-anchor
read. Evaluate one bit per sparse turn, selecting
it by winning level on the relevant jobs. Including
the scan and the initial exceptions this costs
$O((m^2/b+mb)L)$ units.

### The remaining offsets

For a right turn the offset $t$ is below $W$. For
a remaining left turn, some $Y_{j-1}$ with $i-j\le b$
has already occurred in full in the portion $R_j$.
It missed. Consequently any first hit in the whole
$Y_{i-1}$ of (3) occurs in an insertion at a level
$l\ge j$. Before reaching that insertion the canonical
first-hit path in $Y_{i-1}$ always uses the **first**
main copy at each descent. A hit in a second copy
would have an identical earlier hit in the first.

Put $\ell_l=|Y_l|$. Thus in all these cases
\[
 t=D_i+\tau,\qquad
 D_i\in\{0\}\cup\{\ell_{l-1},2\ell_{l-1}:
                   \max(1,i-b)\le l\le i\},
 \qquad 0\le\tau\le (b+5)W .                                  \tag{4}
\]
For a hit in $B_i$ use zero large part, and for
$C_i$ on a left turn use $\ell_{i-1}$. In a lower
insertion the large part is zero, one or two whole
child lengths according as the insertion is $A_l$,
$B_l$ or $C_l$. The remaining distance consists of
the initial $B_i$, the skipped $A$ words, a possible
$B_l$ and the offset in the insertion. These data
are available by whole-word hit flags and scans of the
at most $b$ lower levels. The initial whole copy
$Y_{\max(0,i-b-1)}$ of such a scan can be treated as
missing when the preceding-left-turn condition applies,
since it is contained in $Y_{j-1}$. Equivalently use the
first hitting insertion in the order just described.
Short insert offsets are computed directly once for all.

## 2. Local path information

Consider a selected level $i$ in the block with
highest actual level $h$. We use the path to $p$
extended to the root $Y_n$ of this chain by taking the
first main copy above $Y_r$. Write $\bar p$ for its
coordinate there. This adds $\sum_{j>r}|A_j|$ to
$p$, so all extended coordinates are jointly signed
additive at linear cost. Write $\bar s_i$ for the
corresponding end and $o_h$ for the actual origin
of $Y_h$ on this path. Then
$\theta=\bar s_i-\bar p$. In particular
\[
                         1\le\theta\le\ell_{i-1}.              \tag{5}
\]

The following are available using the ordinary path
theorem and static short records.

* We can read the branch bits from level $h$ down
  through level $i$, and the branch at $i-1$ if that
  is another main-copy descent. If $i-1=d$ we instead
  know the final component of $Y_{i-1}$ from the
  job's static starting path.
* For any fixed $O(L)$-bit modulus $J$ we can compute
  $\theta\bmod J$. Supply $(o_h-\bar p)\bmod J$ once
  per job and block, and add the actual local start
  increments from $h$ through $i$ plus $\ell_{i-1}$,
  all reduced modulo $J$. At level $l$ the increment is
  $|A_l|+b_l(\ell_{l-1}+|B_l|)$.

To check the price, put all insert grammars first,
then use a bounded number of consecutive main joins
per level in each chain, skipping empty pieces. Apply
[ordinary path groups](ORDINARY-PATH-GROUPS.md) with
group parameter $\lceil m^{2/5}\rceil$, on the
**original linear-size grammar**, before any explicit
expansion of the short words. Since
$2\ell_{l-1}\le\ell_l\le2\ell_{l-1}+3W$,
the sizes of the main words and of the relevant
bracketing joins in $O(b)$ consecutive levels are
within a factor $2^{O(b+L)}$. Here bracket by adjoining
$A_l$ to the first main word, then $B_l$, the second
main word and $C_l$, so all these joins contain an
entire main child. Their nodes therefore meet only a
bounded number of length bands. Within any such band
the nodes form a consecutive sublist of $O(b)$ entries
in the filtered topological order. Hence a bounded
number of path-group requests recovers all the
required turns. The two main copies are distinguished
by the turn joining the second one. The band and
group IDs and local slots needed for this conversion
are static per level. Local masks, length residues,
hit flags and insert offsets can be fetched in
$O(mb^2L^3)$ gates by
[sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly)
on $O(m)$ records carrying a bounded neighborhood
of $O(b)$ consecutive levels around each index.
One can also list the needed local slots at each
index and use the same route, then scan the larger
path groups. Even a direct comparison of all local
indices with the selected path slots fits $O(m^{9/5}L^3)$.
There are $O(m^2/b)$ job-block records. Thus no
full path or full absolute origin has been charged
for every job.

## 3. A common nominal scale

Use the rational lengths
\[
                  \pi_l=\ell_n 2^{l-n}.
\]
Then $0\le\pi_l-\ell_l\le3W$ by summing the geometric
series of omitted insertion lengths. The actual start
increment into the second main child at level $l$
differs from $\pi_{l-1}$ by at most $5W$, and the
first increment differs from zero by at most $W$.
Thus
\[
          o_h=a_h\pi_h+E_h,\qquad |E_h|\le5mW
\]
for an integer $a_h$, by descent from $Y_n$.
Supply $e_h=\lfloor E_h\rfloor$ in each job-block
record. We use neither $a_h$ nor the numerator of
$E_h$ as advice.

Define the static integer for this job and block
\[
                 v=\left\lfloor(e_h-\bar p)\bmod\pi_h
                                                   \right\rfloor ,
                                                                  \tag{6}
\]
using nonnegative remainders. In particular
$0\le v\le U_h=\lfloor\pi_h\rfloor$. These $v$ have
one joint signed addition graph costing $O(m^2 L/b)$.

Indeed for a chain use $D=2^n$ and reduce
$D(e_h-\bar p)$ modulo $D\pi_h=\ell_n 2^h$.
For each block make one copy of the original joint
position graph in which the unit is $D$ and each
output is reduced modulo that block's modulus.
At a sum of residues subtract the modulus zero or
one times, using an externally chosen carry.
Subtractions similarly add a modulus on a borrow.
Include the small signed corrections $e_h$ by
$O(L)$ operations per job. Each modulus and $D$
takes $O(m)$ additions or fewer per block.
To get (6) take the floor of the resulting nonnegative
residue divided by $D$. For this fixed shift a copy
of the addition graph suffices with one low-digit
carry per addition, or one borrow per subtraction.
For signed outputs this also follows by shifting
the two nonnegative parts and taking a final borrow.
There are $O(m/b)$ blocks across all chains. This
proves the price. Values for jobs from other chains
may be set to zero.

## 4. Reducing the exact address to a coarse residue

For the selected level $i$ set
\[
 \begin{gathered}
    F=2^b,\qquad d'=h-i+1,\qquad
    \mu=U_h/2^{d'},\qquad M_i=F\mu,\\
    V=Fv,\qquad w= V\bmod M_i,\qquad u=w/F .
 \end{gathered}
\]
Here $1\le d'\le b$, $M_i$ is an integer,
$0\le V\le 2^b M_i$, and $|\ell_{i-1}-\mu|\le4W$.
The letter $u$ here denotes a real remainder.

Let $C=20(b+1)W$, increasing $W$ to a positive
integer as necessary. We have
\[
                    |\theta-u-z\mu|\le C                      \tag{7}
\]
for some integer $z$. In fact, in the local descent
from $o_h$ to $\bar s_i$ use $\pi_{l-1}$ for a
second-child increment and zero for a first-child
increment, then add $\pi_{i-1}$ for the final length.
This gives $M\pi_{i-1}$ with integer
$1\le M\le 2^{d'}$ and aggregate error at most
$(5b+3)W$. Replacing $\pi_{i-1}$ by $\mu$ costs
less than one after multiplying by $M$.
Also $o_h-\bar p\in(-\pi_h,0]$, and more precisely
\[
             a_h\pi_h+e_h-\bar p\in(-\pi_h,0]
\]
because $\bar p$ is an integer position within that
copy and $0\le E_h-e_h<1$. By (6) this last quantity
is $v+\epsilon$ or $v+\epsilon-\pi_h$ for
$0\le\epsilon<1$. Replacing $\pi_h$ there by
$U_h=2^{d'}\mu$ costs less than one. Combining these
bounds, $v$ differs from $u$ by an integer multiple
of $\mu$, proving (7). The replacement of the root
scale by an integer has been made only **after**
reducing the large position.

If $\mu\le 100C$, then $\theta+t=O(C)$ by (3) and (5).
For example $1000C$ bounds this sum. Read $\theta$
itself by §2 with a power of two $J$ strictly above
$2000C$ and at most $4000C$. The needed values in
(4) are small as well. A direct lookup in the first
$1000C+1$ positions of each parity word, padded if
shorter, costs $O(mCL)$ gates.

Otherwise $z\in\{-1,0,1\}$ by (5) and (7). We
determine it without precision loss. Call $p$ early
in the selected main child $Y_{i-1}$ if in its
initial insertion or its first main copy, and late
otherwise. In this case $i-1>0$ since $\ell_0\le W$.
By the two equal copies, early implies
$\theta>\mu/3$ and late implies $\theta<2\mu/3$.
Indeed the earlier region ends within $O(W)$ of the
midpoint, with error at most $6W$ using the displayed
length bounds. Thus (7) gives the exact choices
\[
 z=\begin{cases}
      1 & u<\mu/4\ \text{and early},\\
     -1 & u>3\mu/4\ \text{and late},\\
      0 & \text{otherwise}.
    \end{cases}                                                \tag{8}
\]
For instance $z=1$ forces $u\le C+4W$ and
$\theta\ge\mu-C$, and under the first guard neither
other value can give $\theta>\mu/3$. The second guard
is the reversed inequality.

With this $z$ let
\[
            \gamma=\theta-\left\lfloor
                          (w+zM_i)/F\right\rfloor .
\]
This is an integer of absolute value at most $C+1$.
The residue of $\theta$ from §2 and the residue of
the floor modulo $J$ recover $\gamma$ uniquely via
the signed representative nearest zero. Section 5
supplies the tests on $w$ and the latter residue.
Putting $c=\gamma+\tau$ gives the exact formula
\[
       \theta+t=\left\lfloor(w+zM_i)/F\right\rfloor+D_i+c,
                          \qquad |c|\le 2C .                  \tag{9}
\]

## 5. Period tables

First we describe the static words read at $V$ to
obtain the two comparisons in (8) and the low digits
for all three choices of $z$. Each such word repeats
a period of length $M_i$ exactly $2^b+1$ times. Thus
the read is at position $w$ in a period even at the
maximum permitted $V$. Repeating a given word that
many times costs $O(b)$ joins.

The two comparison periods are constant runs split
at the appropriate quarter. For a digit $l$ below
$\log_2 J$, the desired period spells
\[
        t\longmapsto
          \mathrm{bit}_l\left(\lfloor (t+zM_i)/F\rfloor
                                    \bmod J\right),
                    \qquad 0\le t<M_i .
\]
Use repetitions of
$0^{F2^l}1^{F2^l}$ starting at the rotation
$zM_i\bmod (F2^{l+1})$, with the required last
partial repetition. This works even for negative
arguments by Euclidean remainder. A rotated copy
and a partial one each use at most three runs with
lengths of $O(b+L)$ bits, costing $O(b+L)$ rules by
binary spelling.

For completeness the number of full copies
$\lfloor M_i/(F2^{l+1})\rfloor$ can be huge.
In each block, for each digit, make the first count
by $O(m)$ binary additions. The remaining counts
double and add one static bit if needed since $M_i$
doubles from one level to the next inside the block.
For this digit the rotated word may change with $i$,
so a shared count graph alone does not immediately
give all its powers. Instead use the **unrotated**
word in this doubling grammar. Spell the desired
segment by its possible initial partial run of a
period, the intervening full unrotated periods and
a possible trailing partial period. The full count is
the original count or one less (or zero). Propagate
both $q$ and $\max(q-1,0)$ in the same doubling pass.
For $q>0$ if the next count is $2q$ use the sum of
$q$ and $q-1$ for its predecessor, and if it is
$2q+1$ use $2q$. At zero use zero for the predecessor.
The outer partial periods still have $O(b+L)$-bit
lengths. Constant-run lengths at the quarters use
the same doubling rule with fixed divisors, or the
lengths $M_i$ shifted two bits with one rounding bit.
Thus all these auxiliary tables have ordinary
grammars of size $O((m^2/b+m(b+L))L)$.

### The final letter

Concatenate all requested strict first-side parity
words $P_X$ in a fixed order into $U$. These words
are obtained with two incoming parity states per
ordinary first-side node. Let $c_X$ be the starting
coordinate of the relevant $P_X$ in $U$, and replace
every bit of $U$ by $F$ copies to form $\widehat U$.
Put $K=F|U|+1$ and use the table for level $i$
\[
                  \left(\widehat U^{M_i}\,0^{M_i}\right)^{2^b+1}.
\]
Its periods have length $K M_i$. These tables jointly
cost $O(m^2/b+mb)$ rules. The powers $M_i$ start with
one $O(m)$-bit count per block and double within it,
and the outer exponent needs $O(b)$ rules per level.

Read this table at
\[
                   KV+F c_X+zM_i+F(D_i+c).                    \tag{10}
\]
To verify the address, remove the periods counted by
$\lfloor V/M_i\rfloor$. What remains is
\[
       (K-1)w+\big(w+zM_i+F(c_X+D_i+c)\big).
\]
By (9) the quantity in parentheses divided by $F$
and rounded down is $c_X+\theta+t$, a valid coordinate
of $U$. Thus the parentheses give an actual coordinate
in one copy of $\widehat U$. Since $0\le w<M_i$,
this is the desired bit in that period. This is the
same shift by one extra slot as in
[the reversed-anchor read](REVERSED-ANCHOR-PARITY.md#2-reading-a-parity-without-the-occurrence-origin).
It avoids a prefix cut of the parity words at every
possible scale.

## 6. Selecting the table without enumerating all job-level pairs

Here are details for the dynamic reads of §5.
For the last read use one row for each block, level
in the block, possibility in (4) for $D_i$, choice
of $z$ and signed correction $|c|\le2C$. Its source
word is the level table and its signed row shift is
$zM_i+F(D_i+c)$. Order the rows in equal consecutive
groups of $R=O(b^3W)$ per block, using dummy rows.
Indeed there are at most $b$ levels, $O(b)$ choices
of the long shift, three choices of $z$ and $O(bW)$
corrections. All these row shifts are jointly additive
in $O(mR)$ nodes or fewer. Use scaled copies of the
original length graph, and generate the consecutive
small multiples of $F$ by addition.

Use one column per job and block. Its shift is
$KV+F c_X$. The joint signed graph for $V$ is given
by §3, scaling its unit to $F$ and then to $KF$
for the product, with $K,F$ built separately. The
$c_X$ use prefix sums. Neither $V$ nor any of these
products is written as a separate binary string per
job-block pair.

Apply [the two padded indices](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions)
to read these data in a single ordinary word at
positions $P+C_0 i'+C_1 k'$ for row and column
indices $i',k'$. The construction costs linear size
in the two lists, the ordinary table grammars and
the signed offset graphs. In particular it accepts
negative row shifts and only requires the requested
coordinate in range. If desired pad the lists to
the same length. Let $a$ be the selected block
number and $l<R$ its local row index, all zero-based.
For job $j$ the address has the form
\[
               P+C_0 a R+C_1(jG+a)+C_0 l .                   \tag{11}
\]
Use one marker template per job with its unique
active position at $C_0 l$, decoded with $O(R)$
gates and rules using the common gap $C_0-1$.
For **each** possible $a$ use the same template in
the [literal letter test](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts)
at the corresponding static base in (11). These bases
use progressions of common difference $C_0R+C_1$.
Select the output of the appropriate block by ordinary
gates. Unselected addresses can give arbitrary data.
All padded reads are well formed. The price beyond
the shared grammars and arithmetic graphs is
$O(m(R+G)L)$ or less.

For each auxiliary bit the same construction uses
$O(b)$ rows per block, one level table per row with
no row shift, and columns shifted by $V$. Thus
$O(L)$ copies give the residue and guard data of
§4 in a single parallel layer. Thereafter use ordinary
gates to compute (8), (9) and the record index in
(11), followed by the last literal reads. All input
codes outside the required cases can use dummy indices.
The number of literal and intervening Boolean stages
is bounded independently of $m$.

Combining these estimates with §§1–2 gives
\[
     O\left(\left[m^{9/5}+m^2/b+mb^3W\right]L^3\right)
\]
units, proving (2). Under the [aligned PA hypotheses](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope)
the written cost is
$O(m^{79/40}L^3 + m^{2-\rho/4}L^4)$ for witnesses
whose ordinary master jobs meet these conditions.
The semantic verification uses the original one-row
calculation. No proof of the nominal scales or long
tables is needed.
No unrestricted bounded-fan-in circuit bound is
asserted. Without repeated identical main copies,
a preceding missed sibling need not restrict the
possible offsets of the next one as in (4). Arbitrary
internal prefix cuts are a separate problem.

## 7. Finite checks

Run [`python -B verify_repeated_insert_parity.py`](verify_repeated_insert_parity.py).
The replay compares 28,800 word, start and activation
mask combinations against literal first hits. It includes
3,669 sparse turns with 755 reversed reads. On longer
chains it checks the numerical addresses at 10,140
constructed offsets through 160 levels and at 327
additional actual first hits under a common one-hot
activation on each chain. The large-scale comparisons
include all three cases of (8). An independent padding
check tests (11) on 1,088 in-range reads. A regression
with a five-letter anchor and a six-letter offset
checks the unscaled tail correction. The replay
uses exact integer arithmetic and compressed position
identities on the long examples. It does not emit
PA proofs or validate asymptotic costs by timing.
