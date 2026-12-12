# O1 — reducing shared masks to one selected color per side

Use the [independent suffix problem](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem)
and its joint addition graph for all legal cuts. Here is a
sufficient target with **no activation masks or priority
search among different colors**.

Keep the streams, right alignments, letters and jobs. Each
job now has two input color IDs, one on each side, given
as binary indices. The choices may be unrelated across
jobs. A letter hits exactly when its color is the chosen
one on its side. Blanks never hit, and a reserved absent
ID can suppress a side. Each job returns the same two bits
as before, including the parity strictly before the winner,
first-side priority on ties and the whole parity on a miss.
Payloads and flips can differ at occurrences of one color.
Let $D_2(m)$ be the maximum minimum circuit size under
these rules. Unused input codes need no behavior guarantee.

**Theorem.** Let $m\ge2$, $L=\log(m+2)$ and $1\le b\le\sqrt m$
be an integer. For an absolute constant $c$,
\[
  S(m)=O\left((1+b)D_2(cm)+m^2 b^{-1/3}L+mb^2L^3\right).     \tag{1}
\]
In particular if $D_2(m)=O(m^{2-\delta})$ with
$0<\delta\le1/2$, then $S(m)=O(m^{2-\delta/4}L^3)$,
using $b=\lfloor m^{3\delta/4}\rfloor$. The reduction is
one-way. A shared mask in the original problem cannot
simply be set separately for each job.

The first $O(b)$ calls use an even simpler task. Only
one side has a selected color. There are no flips and
the opposite word is blank. The last call alone uses the
pair comparison and parity. All calls are on static
grammars of linear size with joint addition graphs of
linear size. In particular they receive no arbitrary
long coordinates as input.

## 1. A membership test for the starting path

Number the rules $1,\ldots,M$ with children first and
$M=O(m)$. A nonempty suffix of $X$ starts at zero-based
coordinate $p$. On its path to that letter each join
$i$ has an origin $o_i$, exclusive surviving end $e_i$
and cut coordinate $C_i=o_i+L_i$, where
$X_i=X_a[:L_i]X_d$. The end is clipped by all ancestors.
At a **contributing** turn,
\[
                           p<C_i<e_i .                         \tag{2}
\]
As in [interval routing](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns)
the suffix is its first letter followed by the nonempty
prefixes $X_d[:e_i-C_i]$ of these turns in *increasing*
index order. Only joins with both pieces nonempty can
contribute.

For each word imagine a block of $M$ blank slots per
original letter. In every occurrence of a two-piece
join $i$ put a marker of color $i$ in slot $M-i$
(zero-based) at its start, with payload zero, and in
the same slot at its cut, with payload one. Clip on
whole blocks. Only surviving markers are retained.
These slots never conflict. Overlapping occurrences
of distinct rules use distinct slots, and occurrences
of the same rule are disjoint since the grammar is
acyclic.

**Marker test.** The first marker of color $i$ strictly
after the entire block of $p$ has payload one exactly
when $i$ contributes. A missing marker counts as zero.
Indeed an occurrence containing $p$ has a surviving
later cut exactly in (2). Every occurrence starting
later supplies its start marker before its cut, even if
that cut is clipped away. A prefix clip cannot retain
the cut of an occurrence while discarding its start.
Occurrences ending at or before $p$ supply no later
marker. This proves the test also when $p$ is the first
letter of an occurrence or is exactly at its cut.

## 2. Keeping the marker grammar and cuts small

For nonempty $X_i$ store the marked spelling omitting
the first $M-i$ slots of its initial block. Those slots
are blank inside this rule. Denote the result by $Z_i$,
of length $(|X_i|-1)M+i$. Empty words remain empty
and a terminal gives $i$ blanks. Write $0^k$ for $k$
blank slots, $s_i,t_i$ for the two markers. For a
two-piece join the spelling is
\[
  Z_i=s_i\,0^{i-a-1}\, Z_a[:(L_i-1)M+a]\,
             0^{M-i}\,t_i\,0^{i-d-1}\,Z_d .                  \tag{3}
\]
Indeed its first block has length $i$, and the right
child's first block, including the separator padding
and cut marker, has length $M$. Any intervening full
blocks retain all their slots. A single surviving
piece $X_a[:u]$, renaming the child if needed, uses
$0^{i-a}Z_a[:(u-1)M+a]$. Empty pieces need no labels.
This describes all $Z_i$ by $O(m)$ prefix and join
rules, using common blank powers through $M$.

For a suffix of length $j>0$ the marker test needs the
last $(j-1)M$ slots of $Z_{\rm root}$. Align with a
blank word of just that length. One blank word obtained
by $O(m)$ doublings is long enough to prefix-truncate
for all jobs. Original stream lengths are supplied
by the recurrences $|X_i|=L_i+|X_d|$, and the shorter
length $j$ is one of the two lengths chosen statically.
Scale the joint addition graph by $M$ by replacing
its unit by $M$, and supply the small constants and
the additions and differences in (3) and the job lengths.
All costs are linear including the auxiliary full cuts.
For empty suffixes use a fixed empty job. Thus the test
uses genuine $D_2$ instances under the charged-cut rule.

## 3. Locating one winning color on each side

Work on each original suffix separately. Treat an
always-active letter as an ordinary color whose shared
activation bit is fixed to one in this stage. Keep the
first letter separate. Partition the rule indices into
consecutive groups of $b$, padding the last. In the
suffix decomposition each group's contributions form
one contiguous interval, possibly empty. Compute the
hit flags of all these intervals by
[static interval unions](STATIC-INTERVAL-UNIONS.md).
If the first letter hits its color already wins. Otherwise
choose the first hitting group, using a dummy on a miss.
This selection uses only fixed intervals and a scan
with short IDs.

We also require a small set of prefix flags. For two
successive contributors $i<h$ the contribution from $i$
has length determined by $(i,h)$ alone. Indeed in the
left child of $h$ descend to $L_h-1$. This path turns
right at $i$ and the zero-based offset there in its
right child is $e_i-C_i-1$. Between $h$ and $i$ every
right turn preserves the end, and a noncontributing
left turn does not shorten it. Thus the letter just
before $C_h$ and the original starting letter follow
the same intervening turns, as in the
[pair property](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns).

Precompute the following flags under the shared mask.

* For each $i<h$ in a common group use the corresponding
  prefix hit flag, with any default on impossible pairs.
* For the **last** contributor of each nonempty group in
  each suffix use its actual prefix hit flag, irrespective
  of the next group. Store this last flag with the group
  in the initial scan.

Together with the group intervals there are
$Q=O(mb+m+m^2/b)=O(m^2/b)$ requests. The interval
theorem costs $O(m^{4/3}Q^{1/3}L)=O(m^2 b^{-1/3}L)$
with padding and a constant number of batches as needed.
It permits arbitrary static intervals here. Those
intervals are wiring choices of the interval theorem
only, never unpriced cuts supplied to $D_2$.

For every whole original rule compute its first hitting
color or an absent flag by the
[whole-rule branch circuit](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit).
Propagate color IDs through the selected branches in
topological order. The cost $O(m^{3/2}L)$ fits (1).
When a contribution hits, its first color is exactly
the whole right child's first color, since the
contribution is a prefix.

For each suffix with a selected group, read the $b$
contribution bits in that group by $b$ copies of the
marker test. One copy per local slot suffices for the
whole batch since each job may request its own color.
Pad by absent IDs when no test is needed. Fetch also
the group's table of pair flags and whole right-child
colors. There is one record per group and one read per
suffix, costing $O(mb^2 L^3)$ gates by
[sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly)
with $O(b^2 L)$ bits per record. The records depend
only on the initial mask.

The contribution bits determine which local indices are
successive. For each contributing index use its pair
flag with the next one if present, otherwise use the
group's last flag. A descending scan maintaining the
next index and a multiplexer over the row of pair flags
at each slot cost $O(b^2 L)$ gates per suffix. The
dynamic marker IDs can be formed by scaling the group
number by $b$ and adding the slot number. Even a
shift-and-add circuit with padding flags costs
$O(mbL^2)$ gates for all these IDs. Select
the first hitting contribution and its color. This
produces each side's true first active color, honoring
the separate initial letter and the absent case.
No physical position or list of all its earlier inactive
colors is output.

## 4. Merging the two sides

Use one last $D_2$ on the original stream grammars,
requesting the two selected colors per job. The first
occurrence of a winning color is its first active event,
even when different occurrences have different payloads.
An absent side remains absent. All flips remain unchanged,
so the output bits, including on ties and misses, are
correct. The earlier scans and the marker calls have
no dependence on this last call. Summation gives (1).

This also gives a separate one-sided conclusion. If
only the first active **color** or its own payload is
needed on each suffix, with no flips, only the one-sided
color probes are required, including for a final payload
read. For the full [aligned proof reduction](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope)
a bound on $D_2$ as in the theorem would give written
cost $O(m^{79/40}L^3+m^{2-\delta/4}L^4)$ under the same
PA hypotheses. One still verifies only the original
one-row semantics there. This note does not establish
the required power saving on $D_2$. In particular the
[binary column example](BINARY-COLUMN-SUFFIXES.md)
already fits its one-sided probes with a common color,
and heterogeneous digit choices are allowed here.

## 5. Finite checks

Independent AI review checked marker identity, truncation,
choice of per-job probes, joint cut costs and exponents.
Run [`python -B verify_color_pair_reduction.py`](verify_color_pair_reduction.py).
The replay compares the stretched marker words with the
direct path decomposition, including all suffix starts of
small random clipped rule systems. It then selects a group,
routes its pair flags, queries the chosen markers and
compares the final two-color scan with the shared-mask scan.
It passed 703,824 membership bits, 3,709 adjacent pairs in
common groups, 5,619 winning group reads and 18,432 paired
outputs, including 3,681 misses. The finite replay uses
literal interval flags and whole-word colors and checks
the reduction. It does not implement an improved $D_2$
circuit or generate PA proofs.
