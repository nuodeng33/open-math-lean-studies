# O1 — unequal block lengths and the cost of independent shifts

Use the [interval pair model](DYADIC-INTERVAL-PAIRS.md).
Each job has arbitrary static intervals of equal length
in two masters $X,Y$. The activations come from one
shared mask. A hit returns its payload XOR the parity
of **first-side** flips strictly before it in the aligned
interval. The first side wins ties. A miss returns the
whole first-side parity with a false hit flag. We include
both output bits. Here $m$ bounds the number of rules,
labels and jobs. Write $L=\log_2(m+2)$.

We give a circuit extension beyond dyadic words and an
obstruction to extending it by a bounded-ratio condition
alone. All master grammars in the statements are ordinary
concatenation grammars. Drop empty children first.

* **Upper bound.** In the first grammar assume
  $\big||U|-|V|\big|\le m^{O(1)}$ at every join $UV$.
  In the second grammar allow arbitrary joins with total
  logarithmic edge span $O(m)$ as defined below. All answers
  together cost $O(m^{9/5}L^3)$ bounded-fan-in Boolean gates.
  This includes arbitrary master lengths with the first
  grammar splitting into floor and ceiling halves and the
  second having any fixed bound on child length ratios.
  No arithmetic relation between the master lengths or
  starting offsets is assumed.
* **Periodic flips.** The same upper bound holds with
  only the edge span bound on both sides if the first
  interval's flips have a short period as in §4.
  This includes arbitrary bounded-ratio grammars
  on both sides when there are no flips.
* **Lower bound for unpriced offsets.** Even with the
  second grammar exactly dyadic and all first-side splits
  within a factor of two, some batches need
  $\Omega(m^2/L^2)$ gates. Both masters have the same
  power-of-two length. The first side has only flips, and
  each variable activation label occurs once on the
  second side. At most $O(\log m)$ joins have a child
  length discrepancy greater than one. Even there it is
  at most twice the square root of the parent length.

The lower bound charges **no description of the endpoints**.
It does not apply to the joint addition graph in the
[original suffix problem](INDEPENDENT-SUFFIX-PAIRS.md),
to proof sizes or to the original Löb overhead.

## 1. Two scales for the upper bound

Write
\[
  H=\sum_{U\to V}\log_2(|U|/|V|)
\]
over the two outgoing edges at each second-side join,
counting both even if their targets agree. Take $D\ge1$
bounding the first-side child length discrepancies and
write $f=\lceil\log_2(2+mD)\rceil$.
We prove the more flexible bound
\[
   O\left(\left[m T^2+
       \frac{m(m+H)t}{T}+\frac{m(m+H)f}{t}\right] L^3\right) . \tag{1}
\]
Here $t,T$ are positive integer parameters with $4t<T\le m$
and $2^t\ge 16(mD+1)$. When their asymptotic choices
are used, small $m$ can use direct priority lists.

Pick a fine height $s\in[t,2t]$, put $B=2^s$, and
use the following partitions of whole master words.

1. On the first side with root length $N\ge B$, descend
   all branches to depth $d=\lfloor\log_2(N/B)\rfloor$.
   Put $w=N/2^d$, so $B\le w<2B$. At depth $j\le d$
   every length differs from $N/2^j$ by at most $D$.
   The previous length error is halved and the split
   costs at most $D/2$. Thus no path ends prematurely.
   Number the blocks $h=0,1,\ldots$ from the left,
   with physical origins $U_h$. Then
   \[
           |U_h-hw|\le dD\le O(mD).                          \tag{2}
   \]
   Indeed a block origin sums at most $d$ left lengths
   on right turns, with their ideal values summing to
   $hw$. For $N<B$ use one block and take $w=B$.
2. On the second side stop at the first node on each
   path whose word has length at most $B$. A block other than a
   short root comes from an edge crossing the threshold
   from above. Its length has no positive lower bound
   beyond being nonempty.

Choose $s$ so the total number of first-side rules in
the length range $[2^{s-1},2^{s+2}]$ plus the number of
second-side crossing edges is $O((m+H)/t)$. This is
possible by averaging. Each first-side rule belongs to
at most four such ranges and a second-side edge $U\to V$
crosses at most $1+\log_2(|U|/|V|)$ integer heights.
This bounds the total number of possible
block types, apart from the short-root exception.

On the second side alone choose a coarse height
$u\in[T,2T]$ likewise, with $O((m+H)/T)$ crossing
edges. Stop at length at most $2^u$. The fine partition
refines the coarse one since both are by first passage
through a length threshold in the same derivation.
The coarse origin of a fine block is its containing
coarse block's origin.

For each of the three partitions in each job keep both
possible partial blocks at the interval boundaries and
only the first complete block of each type fully inside
the interval. Use the original grammar rule as type.
A short root costs only one block per request even if
there are many such roots. A removed block cannot hold
the first hit because every letter in it has an earlier
copy in the interval. The same rule applies to both
second-side partitions independently. Retain physical
coordinates and the original flips everywhere.

The numbers of retained fine and coarse records are
therefore $O(m(m+H)/t)$ and $O(m(m+H)/T)$ respectively.
Every block is a static interval of length at most $2^u$
for large $m$. Empty jobs need no records.

## 2. Which coordinates cost wide words?

On each partition compute the first hit, if present,
its payload and its offset **in the full containing
block**, including for a partial block. We will need
the costs below for doing this.

* Supply one query per distinct full rule of length at
  most $2^u$ and one per clipped boundary block. There
  are $O(m)$ such queries, since partial blocks number
  at most two per interval per partition. Use the
  [short-window circuit, §§1–3](WINDOW-SUFFIX-PAIRS.md#1-small-factors-at-a-split)
  with one window per query and no opposite events.
  Its construction returns the offset from the window
  start as well as the payload. For a partial block
  add its static left endpoint in the block. The total
  cost is $O(mT^2 L^3)$. This avoids assuming small
  tree height just because a block is short.
* By static wires each retained record has its hit flag.
  A priority scan per partition chooses the first hit
  and selects its record. A fine record uses $O(f+L)$
  bits and a coarse record $O(t+L)$ bits, as detailed
  below. Only after this selection fetch the winning
  offsets and payload by the chosen query IDs, using
  [sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly).
  There are $O(m)$ sources and requests with
  $O(T+L)$-bit records.
* On the first side we will also read the prefix parity
  at one dynamic coordinate inside any one selected
  **full** fine block per job. This can include a block
  discarded in the first-hit scan. Use
  [the parity descent](WINDOW-SUFFIX-PAIRS.md#4-the-parity-query)
  on the full-rule queries. More explicitly, take one
  starting-slice record for each full short rule, fetch
  it by the selected ID, and enter the downward sweep
  at the appropriate level with the supplied offset.
  Use the cited rule for cancelling a prefix before
  the starting slice. This uses at most $O(m)$ reads
  per level with the same static split tables and
  $O(mT^2 L^3)$ gates in all. No source is duplicated
  for every occurrence of its rule.

For a hit on the second side, let $y$ be its offset
in the coarse block and $x$ its offset in the fine
block. Both scans find the very same physical letter.
Hence
\[
                         \Delta=y-x                           \tag{3}
\]
is the offset of the fine block's origin inside its
coarse block. In particular $0\le\Delta<2^u$.
We never have to store $\Delta$ separately on each
of the many fine records.

## 3. Recovering the alignment phase

Write $p_X,p_Y$ for the two interval starts. Let $A$
be a second-side coarse block's physical origin minus
$p_Y$. It may be negative. Its sole long field is
\[
             r=\lfloor (p_X+A)\bmod w\rfloor ,
\]
using the nonnegative remainder for the positive rational
$w$ of §1. This field uses $s+1=O(t)$ bits. Store once
per job the fixed-point approximation
\[
             w'=2^{-u-4}\lfloor 2^{u+4} w\rfloor .
\]
Thus $w'\ge B$, and the job data take $O(T)$ bits.
For the chosen second-side blocks compute
\[
      q=\lfloor(r+\Delta)/w'\rfloor,\qquad
      r'=r+\Delta-qw' .
\]
Integer division after scaling by $2^{u+4}$ uses
$O(T^2)$ gates per job by ordinary shifted subtraction
and comparison, with $O(T)$ bits throughout.

For each retained second-side fine block list the
actual first-side fine blocks it intersects inside the
alignment, **including removed blocks** on the first
side. There are at most four since the second-side length
is at most $B$, and all first-side lengths are at least
$B-D$ except in a one-block root. For each listed
first-side block $h$ the desired shift is the integer
\[
               \chi=p_X+A+\Delta-U_h .
\]
It suffices to have two small static fields per
intersection, a bounded signed integer $c_0$ and
an $O(f)$-bit signed correction $e_0$, such that
\[
                   \chi=\lfloor r'+c_0w'\rfloor+e_0 .         \tag{4}
\]

To prove this, set $q_0=\lfloor (p_X+A)/w\rfloor$
and $c_0=q_0+q-h$ externally, using the actual
containing coarse block and true $\Delta$ for this
fine record. Put $p_X+A=q_0w+r+\epsilon$ with
$0\le\epsilon<1$. Then
\[
 \chi-(r'+c_0w')=
       \epsilon+(hw-U_h)+(q_0-h)(w-w').
\]
Intersection gives $|\chi|\le 3B$. By (2),
$|(q_0-h)w|\le 3B+2B+2^u+1+O(mD)$, so the
last term is $O(1)$. The entire difference is
$O(1+mD)$. Thus $e_0$ has the asserted size and,
since $0\le r'<w'$ and $w'\ge B$, $c_0$ is bounded.
This argument uses local distances after cancellation.
One cannot approximate $hw$ outright to this precision
using $w'$ when the physical block index $h$ is huge.

Apply (4) to each listed intersection of the selected
second-side block. Choose the unique $h$ with
$0\le x+\chi<|X_h|$, where $X_h$ here denotes the
actual first-side block. The length bounds for this
test are fetched by the listed block IDs from the
$O(m)$ full-rule sources in §2, in constantly many
reads per job. The coordinate in that block is
$x+\chi$. Give common ordered short ranks to the
first-side blocks retained or listed in a job, with
equal ranks for the same physical block. We now have
for each hitting side a rank and an offset in a
first-side block. Compare lexicographically and
favor the first side on equality.

For every retained or listed first-side block include
the XOR of its original prefix parity at $U_h$ and
at $p_X$. Combine it with the full-block strict prefix
parity at the winning coordinate from §2. This cancels
any extra prefix before $p_X$ and accounts for every
omitted block. XOR the result with the winning payload.
Single hits need no comparison, and a double miss uses
the static whole first-interval parity. All fine fields
take $O(f+L)$ bits per record, including the IDs and
ranks. The three scans and the shared short-word
calculations prove (1).

For $H=O(m)$ and $D$ polynomial in $m$, take
$t=\lceil m^{1/5}\rceil$, $T=\lceil m^{2/5}\rceil$.
More generally, if $H=O(m^{1+\beta})$ and
$f=O(m^\alpha L)$ for $\alpha,\beta\ge0$ with
$\alpha+2\beta<1/2$, a power saving follows by
choosing $t,T$ of orders $m^v,m^z$ where
\[
            \alpha+\beta<v,\qquad v+\beta<z<1/2 .
\]
The same [aligned proof application](DYADIC-INTERVAL-PAIRS.md#6-application-and-limitations)
works whenever these masters realize the required
outputs. In the first example the new circuit charge
is below the existing one-row cost.

## 4. Two arbitrary length partitions for periodic flips

There is a stronger result when first-side flips have
a short period on each aligned interval. Use $H$ for
the **sum of both grammars' spans**, with no condition
on either grammar's split discrepancies. Suppose the
first-side flip string of each nonempty interval, from
its own start, is a prefix of repetitions of its first
$r$ flips, where $1\le r\le2^t$ can vary by job and
does not exceed the interval length. Then
\[
          O\left(\left[mT^2+\frac{m(m+H)t}{T}
                       +\frac{m(m+H)}{t}\right]L^3\right)      \tag{5}
\]
gates suffice, for $4t<T\le m$. This gives the same
$O(m^{9/5}L^3)$ bound for **two** arbitrary bounded-ratio
masters with constant flips, including the free-occurrence
jobs without flips. It also covers periods through
$2^{\lceil m^{1/5}\rceil}$ with $H=O(m)$.

Use first passage through length thresholds on **both**
sides. Choose common fine and coarse heights by averaging
the combined crossing counts as in §1. Perform the four
priority scans. For each side take the two offsets $x,y$
as in §2. In a coarse record retain its origin $A$
relative to the queried start on that side, reduced
separately modulo $4B$ and modulo $2r$. Both have
$O(t)$ bits. The origin of the winning fine block is
$A+y-x$, so we know its residue modulo $4B$.

Assign common short ranks to the starts and ends of
the retained fine blocks on both sides, in aligned
coordinates, before clipping by the job interval.
On two hits, disjoint blocks are ordered by these
ranks. For overlapping blocks the difference of the
origins lies strictly between $-B$ and $B$ since both
lengths are at most $B$. Its residue modulo $4B$
therefore fixes it exactly. Compare the two actual
hit positions using this difference and the fine
offsets. As usual the first side wins ties.

The winning coordinate is $A+y$, so its residue
modulo $2r$ is available with $O(T^2)$ division gates
per job. Each pair of complete periods cancels in
prefix parity. XOR the parity of one period if the
residue is at least $r$, then read the strict prefix
parity at the reduced coordinate modulo $r$ in the
first period. This is the same short-window parity
descent as §2 on one prescribed window of length $r$
per job. No physical alignment grid is used. The
scans charge $O(L)$ bits per fine record and $O(t+L)$
per coarse record. All other costs fit the first term
in (5), proving the result.

This isolates the difficulty in using edge spans
alone with arbitrary flips. In that setting a hit
on the second side can request parity in a first-side
block omitted from both scans. For the comparison
without that parity request, the two independently
selected fine blocks suffice.

## 5. Independent bits from two nearby periods

We now prove the lower bound. At height $h$ set $n=2^h$.
There will be two flip words $W_h,V_h$ of lengths
$P_h,Q_h=P_h+1$, where
\[
       P_0=4,\qquad P_{h+1}=8P_h^2,\qquad
                           \log_2 P_h=5\cdot 2^h-3 .
\]
Both have total parity zero. There is a common list
$D_h$ of $n$ increasing offsets, beginning at zero.
For **every** binary vector of length $n$ there is a
single nonnegative shift $\delta$ such that in both
words the strict prefix parities at the coordinates
$\delta+D_h$ are those bits. All these coordinates
are less than $P_h$.

Start with $W_0=1100$, $V_0=11000$, $D_0=(0)$.
Shifts zero and one give the two possible parities.
At a transition abbreviate $P=P_h$, $Q=P+1$, and
$J=4P^2$. With $0$ denoting a zero flip, use
\[
 \begin{aligned}
  U&=W_h^{2P}\,0^{2P^2},\\
  V&=V_h^{2P}\,0^{2P^2-2P},\\
  W_{h+1}&=U V,\qquad V_{h+1}=U V 0,\\
  D_{h+1}&= D_h\ \text{followed by}\ (J+D_h).
 \end{aligned}                                                 \tag{6}
\]
Both $U,V$ have length $J$. The final zero in the
longer version is built into the last padding.

Take shifts $\delta_1,\delta_2$ giving the two halves
of the target vector at height $h$. Since $P,Q$ are
coprime, choose $0\le\delta<PQ$ congruent to
$\delta_1$ modulo $P$ and to $\delta_2$ modulo $Q$.
For instance take
$\delta=\delta_1+P((\delta_1-\delta_2)\bmod Q)$,
using $P\equiv-1\bmod Q$ and $\delta_1<P$.
For every $d\in D_h$,
\[
                    \delta+d<PQ+P\le 2P^2 .
\]
Thus all shifted coordinates in the first section lie
inside the repeated $W_h$, and those in the second
inside the repeated $V_h$. The previous section and
all complete periods have zero parity. Reduction
modulo the respective periods therefore gives exactly
the two requested vectors. This proves the induction.
In particular the shifts and all offsets fit even in
the first $J+2P^2$ positions of the new word.

### Grammar costs and size of the splits

At each transition the two repetitions use equal-child
doubling since $2P$ is a power of two. All constant
padding words, including both versions of the last
padding, can be built by splitting into floor and
ceiling halves in $O(\log P)$ joins. At any one depth
there are at most two lengths in each such construction.
Form the two versions of the second section by joining
the same repeated word to the two padding words.
Then join them separately to $U$. Across all levels
the flip grammar has $O(n)$ rules. Only the two joins
forming the second sections at each transition can
have length discrepancy greater than one. Their two
child lengths are $2P^2+2P$ and $2P^2-2P$ or
$2P^2-2P+1$. The discrepancy is at most $4P$,
twice the square root of the shorter version's
parent length. The larger-to-smaller ratio is at
most $(P+1)/(P-1)\le5/3$. All splits of blanks can
have ratio at most two, as can the base cases.

On the second side use a word of length $P_h$ with
one activation at each offset in $D_h$, all with
different labels and payload zero. All other positions
are blank. This word is **exactly dyadic**. At each
induction step put the two independently labelled
previous words at the beginnings of the two halves of
length $J$ and right-pad each to that length by
successive doublings with blank right children.
All lengths used here are powers of two. The number
of rules obeys $G_{h+1}\le2G_h+O(\log P_{h+1})$,
hence is $O(n\log(n+2))$. The two final masters thus
have equal power-of-two length, with $O(\log(n+2))$
exceptional joins as claimed.

### Counting

Use $h\ge1$ and $q=\lceil n\log_2(n+2)\rceil$ jobs.
Fix an arbitrary ordered Boolean matrix of $q$ rows
and $n-1$ columns. For each row prefix a zero bit
and take its shift $\delta$ in $W_h$. Use intervals
of equal length $J+2P^2$ starting at $\delta$ in
$W_h$ and at zero in the marker word, with $P=P_{h-1}$
and $J=4P^2$. They fit since $\delta<P(P+1)\le2P^2$.
The zero bit fixes the parity before $\delta$ to zero.
Activate just the label of the desired noninitial
offset. Every job hits on the second side, and its
value is exactly the chosen matrix entry. The same
argument works with suffix alignment if each second
root may be prefix-truncated at the unpriced length
$P_h-\delta$ in a final rule.

For $m=\Theta(n\log(n+2))$ this gives $2^{q(n-1)}$
different output maps. There are at most
$2^{O((s+m)\log(s+m+2))}$ descriptions of circuits
with $s$ bounded-fan-in gates and these named outputs,
by listing predecessors in topological order and
the output addresses. Hence some maps require
$\Omega(qn/\log(m+2))=\Omega(m^2/L^2)$ gates.
Padding covers intermediate sizes since successive
parameters have bounded ratio. The independent shifts
carry the information in this count, so it gives no
such conclusion for jointly described shifts.

## 6. Finite checks

Independent AI review checked the phase equation, the two
orders of retained blocks, the period construction and the
counting scope. Run [`python -B verify_near_dyadic_shifts.py`](verify_near_dyadic_shifts.py).
The replay compares 28,000 unequal-block job-mask pairs
and 2,880 periodic-flip pairs with direct scans. It includes
1,258 ties in the first batch and 2,000 extra phase checks
with 181-bit root lengths, using exact integer arithmetic.
It compares 262,411 literal prefix parities against
the recursive periods in (6), then checks 51,860 shifted
bits including 256-bit target vectors. All checks passed.
The replay uses direct reads of selected blocks. The
gate bounds, routing cost and counting argument are
mathematical claims, separate from the finite checks.
