# O1 — separate groups for finding a fork and reading its offset

Consider the [two clipped suffixes](SIGNED-SUFFIX-BOUND.md)
with arbitrary independent label activations and flips, and
the same parameter $m\ge2$ for the joint stream and signed
addition data. Write $L=\lceil\log_2(m+2)\rceil$.

**Joint literal bound.** All hit flags, orders, priorities
and parity-corrected answers cost
\[
                         O(m^{13/7}L^5)                       \tag{1}
\]
in finite-slot units, with a bounded number of interleaved
ordinary gate and literal formula layers. This applies without
a condition on the paths or on the signs of the internal
arithmetic graph. It does not bound the ordinary bounded-fan-in
circuit minimum by that same number.

**Conditional proof-length consequence.** For the aligned
quotation and PA implementation in
[the signed-suffix assembly](SIGNED-SUFFIX-BOUND.md#3-from-the-jobs-to-a-proof-length-estimate),
uniformly in $n$,
\[
       F(k,n)=O((k+2)^{13/7}\log^{29/7}(k+4)).                \tag{2}
\]
This uses the [spectral verifier](SPECTRAL-PATH-COUNTS.md)
for the other part of that assembly. It also transfers under
[the one-way quotation assumptions](QUOTATION-TRANSFER.md).
The exponent $13/7$ bounds the combined argument, leaving the
joint lower-bound question open.

## 1. The two choices of scale

As before take $X$ to be the shorter word in the comparison
and $Y[p:q]$ the longer-side interval restricted to the
comparison length. Use the exact path to $p$ when the interval
is nonempty. Choose a power of two $b$ of order $m^{1/7}$.
Use the following consecutive groups in children-first order,
padding the last group with unused slots.

* On $Y$ use $D=b^3$ positions per group for **locating**
  the winning fork. These groups will be called large.
* On the very same $Y$ use $B=b^2$ positions per group for
  the **subset-sum tables** and the short lists. Call these
  groups small. Each large group contains $b$ small groups.
* On $X$ use $C=b^6$ positions per group for **exit order**.
  Only $O(m^{1/7})$ such groups are needed.

The integer $d$ encoding the path in $Y$ has one bit per
rule plus spare bits after each **small** group, in the
order of [the right-turn construction](RIGHT-TURN-TABLES.md).
With $s(i)$ the position of a rule bit, the extra bits do
not change the sequence of actual turns. We obtain the
needed static reads via sampled words rather than writing
all the $d$'s.

## 2. Locating the winner using the large groups

Contributing turns of $Y$ give nonempty pieces in increasing
rule order, each a surviving prefix of a right sibling.
Within any large group these pieces form a single interval,
possibly empty. Use [static interval unions](STATIC-INTERVAL-UNIONS.md)
to test these intervals for every job. There are
$O(m+m^2/D)$ intervals, so the cost is
\[
      O(m^{4/3}(m+m^2/D)^{1/3}L)=O(m^{13/7}L).
\]
Check the initial letter separately, and select the first
hitting group by priority if necessary. All group endpoints
for this test are external static choices of wiring. They do
not require addition graphs.

### One shared group marker for many digits

For each job we need the $D$ rule bits of its selected large
group. Use the [five probes](SHIFTED-LITERAL-DIGITS.md#2-reading-a-digit-using-the-same-table-for-every-scale)
of the Thue–Morse word at $d+t2^{s(i)}$, $0\le t\le4$.
For each probe use the common signed sampled construction with
turn weights $2^{s(i)}$ as in
[the signed dispatch application](SIGNED-SUFFIX-BOUND.md#1-the-interface-supplied-by-exact-dispatches).
This makes the row of each job static, with column shifts
$t2^{s(i)}$. The [boundary charge](BOUNDARY-LEAF-CHARGE.md)
gives $O(m^{5/3}L^3)$ additional units per probe type.

Let $J$ denote the number of large groups, padded to a power
of two. In [the two additive paddings](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions)
order the columns by slot $u$ first and then group $g$, so
their indices are $uJ+g$ for $0\le u<D$, $0\le g<J$.
The desired $D$ addresses of a single row $i$ now have form
\[
                P+C_0 i+C_1 J u+C_1 g .
\]
The term with the only dynamic index, $C_1 g$, is **common**
to the $D$ requests. Decode $g$ once to a marker at $C_1 g$
with $J$ candidate positions. Zero gaps of length $C_1-1$
are available by the positive padding construction. The other
terms are static, with $D$ consecutive multiples of $C_1J$
made by additions. Reuse exactly this marker for all $D$
slot reads in the row. This is a direct instance of
[the one-template letter lemma](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts).
No per-slot low-index decoder is used. The remaining price
is $O(m(J+D)L)$, with $JD=O(m)$. Dummy columns can have
zero shift. Only real slots in the selected group matter.

### Recovering the fork

Use the largest contributing index in each large group per
job, if any, and the [consecutive-turn property](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns).
A record for the selected group gives all $D$ child pairs,
the right-turn memberships of the endpoint paths at its
cuts restricted to the group, and the hit flags for the
right prefixes indexed by two contributing turns in that
group. The largest contributing turn uses its job-specific
prefix instead. There are $O(mD+mJ)$ such prefix tests
in total. Even treating them as arbitrary static intervals
fits $O(m^{13/7}L)$ since $D\le O(J)$. A record has
$O(D^2 L)$ bits. Route one per job by the sorting and
reverse-routing construction, retaining the job-specific
fields separately.

Start at the supplied largest contributor. Descend the true
path within the group using the decoded digits. At a lower
visited left turn $i$ with previous contributor $h$, mark
$i$ exactly when the path to $L_h-1$ in the left child of
$h$ turns right at $i$. This is the first separation from
the current last surviving letter. At a mark use the flag
for the pair and replace $h$ by $i$. The innermost hitting
mark is the first hitting piece. The resulting fork $k$ is
a true rule index, so its **small** group and slot can now
be read directly. The scan and record routing cost
$O(m D^2 L^3)=O(m^{13/7} L^3)$ as in
[the original locator](RIGHT-TURN-TABLES.md#1-locating-the-winning-fork).
The whole hit at the right sibling of $k$ supplies its first
label and payload. Its location within that sibling is $t$.

## 3. Reading the offset at the small scale

The [subset table](RIGHT-TURN-TABLES.md#2-reading-a-subset-sum-in-a-literal-table)
for a given small group uses the original $B$ rule slots
and its own $\log_2 B$ spare digits. If $d_i$ is the
digit for rule $i$, the winner's relative position remains
\[
               T=-p+L_k+t+\sum_{i>k}d_iL_i .
\]
The last sum uses **all** rule indices above the winner,
including those in earlier parts of the descending path.
Thus changing the locator has no effect on the table, and
no sum per large group is required. Preserve the scaled
reads, positive root padding and arbitrary-width addresses
of [the signed-suffix argument](SIGNED-SUFFIX-BOUND.md#1-the-interface-supplied-by-exact-dispatches).
As there, an initial-letter winner uses relative position
zero, and unused rows may return arbitrary values.

Apply the [fresh-label criterion](RIGHT-TURN-TABLES.md#3-supplying-the-offset-within-the-winning-piece)
using the **small** groups, including when their top
contributor is internal to a large group. The exceptional
pairs are those largest in their small group or having
more than $B$ fresh labels. Each job has $O(m/B)$ of
them by disjointness. For a nonexceptional winner its
next larger contributor lies in the same small group.
Thus the nesting argument still gives at most $B^2$
possible fresh labels per $k$ in the ordinary case. No
list for a largest contributor of a small group is needed.
Select the exceptional branch by the actual fork and job.

The number of image reads needed per job is
$O((1+m/C)L)=O(\sqrt B L)$, including parity. Hence
the small-group bounds of that proof give the following
charges apart from at most $O(L^4)$ factors:

| Item | Charge | Power of $m$ |
|---|---:|---:|
| All group subset tables | $O((m/B)(m+B^2))$ | $12/7$ |
| Exceptional and ordinary group reads | $O(m^2/\sqrt B)$ | $13/7$ |
| Local column marker decoders | $O(mB^3)$ | $13/7$ |
| Short-list first positions | $O(m^{3/2}B)$ | $25/14$ |
| Routing the selected lists | $O(mB^2)$ | $11/7$ |

In particular the decoder cost is not $mD^3$.
All the small groups for a job share the low marker in
the ordinary case. Exceptional demands reuse a whole-prefix
marker, with the period chosen after the dictionaries are
finished. A fixed number of sampled-table applications here
cost $O(m^{5/3}L^3)$ beyond the supplied images and offset
graphs. These quantities do not multiply the table prices
by the number of large groups.

## 4. Shorter side and assembly

Use [the clipped exit comparison](CLIPPED-EXIT-ORDER.md)
with groups of size $C$ on $X$. Its first-code dictionaries
and flags cost $O(m C L^3)$. For each of $O((m/C)L)$ fields
the sampled image has additional cost $O(m^{5/3}L^3)$
by (1) of [the boundary proof](BOUNDARY-LEAF-CHARGE.md).
Their joint additional cost is therefore
$O(m^{38/21}L^4)$, since $1/7+5/3=38/21<13/7$.
Use common bases and strides on the equal-length dictionaries.
The earlier exit comparison at $T$ then applies as written,
including the first-occurrence bit at equality of ranks.
Order the sides back into the original tie convention and
use the actual strict prefix parity on the first side or
the whole parity on a miss. The extra orientations cost
a constant factor. All ordinary routing uses circuits in
a bounded number of stages between literal lists. This
proves (1) with its finite-slot totality accounting.

Under the stated PA hypotheses the [arithmetic checks](SPECTRAL-PATH-COUNTS.md#5-repricing-the-original-one-row-tests)
cost $O(m^{37/20}L^2)$ in units, with $37/20<13/7$.
The original signed graph inventory, joint independent
answers and one-row identification are unchanged.
Including identifiers, the written charge is
$O(m^{13/7}L^6)$, giving (2) by
$m=\Theta((k+2)/\log(k+4))$. One can again use the actual
reflection spectrum cutoff $R(k,n)$ instead of $k$ since
the eligible set is unchanged. No matching lower estimate
or general nonaligned formula-radix conversion follows.

## 5. Checks

Run `python -B verify_two_group_forks.py`. The replay
uses the slot-major column permutation and a common group
offset, reconstructs the large-group turns and reads the
small-group subset address at the actual winner. It also
checks the case of an exceptional small-group top that is
not the top of its large group. The numerical addresses
are checked by integers. The replay covered 29,624 digits
and 791 winning addresses, with 51 such internal tops.
An independent AI review checked the group and boundary
prices and the use of the spectral one-row estimate.
The tests do not compile PA files.
