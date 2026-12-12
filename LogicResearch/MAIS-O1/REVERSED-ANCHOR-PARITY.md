# O1 — cross-stream parity using the end of a repeated occurrence

Use the ordinary masters and [literal output model](ORDINARY-WINNER-COMPARISON.md).
Here $X$ is the **shorter first** root, carrying arbitrary
flips. Its interval is the whole word. The longer second
root $Y$ uses its suffix starting at $p=|Y|-|X|$.
The activation mask is arbitrary and common. With $O(m)$
rules, jobs and labels and $L=\lceil\log_2(m+2)\rceil$,
the comparison and both individual winners are already
available in $O(m^{9/5} L^3)$ literal proof units.

This note supplies the remaining parity at the first
hit of $Y[p:]$ under a condition on where its possible
winners occur. A power saving in the total number of
potentially winning forks over all jobs suffices. It
permits arbitrary child length ratios
and arbitrarily many earlier and later copies of the
anchor nodes used below. Their **absolute origins** will
not be supplied to the construction.

## 1. Candidate intervals and anchors

Handle $p$ separately if the suffix is nonempty. For each
job give a list of nonempty intervals $[a,b)$ with
$p<a<b\le |Y|$. Require the intervals to cover all first
occurrences in the suffix of potentially active labels
other than those first seen at $p$. Overlap is allowed.
Unused portions of the suffix can have arbitrary lengths.
The following data are sufficient for each interval.

1. A template spelling the activation stream of $Y[a:b]$
   as an ordinary word, using the original mask. Let $g$
   be the joint grammar size of all templates, sharing
   rules as desired.
2. An occurrence of an **anchor** $v$, an original node
   of $Y$, with exclusive absolute end $e$ in $Y$ and
   \[
                    1\le a-p\le |v| .                        \tag{1}
   \]
   The occurrence specifies an external choice. It need
   not contain $p$ or the entire template. Give the signed
   number $\lambda=e-a$ by a joint signed addition graph
   of size $h$ for all the intervals.

Write $Q$ for the total number of listed intervals. Assume
$Q,g,h$ are polynomial in $m$, so IDs have width $O(L)$.
The additional cost of the remaining parity bits is
\[
                   O(m\sqrt{Q+1}+Q+g+h)                      \tag{2}
\]
literal units. The endpoint coordinates $a,b,e$ and
the paths used to choose the anchors need not themselves
be printed. The assumptions on the words, masks and
relative shifts are actual mathematical conditions, with
the final output still checked by the
[original one-row calculation](LITERAL-PAIR-FORMULAS.md#2-using-the-list-in-the-arithmetic-proof)
when used in the aligned proof.

## 2. Reading a parity without the occurrence origin

For every first-side root $X$ let $P_X$ be the binary
word of the same length whose bit at $i$ is the parity
of flips strictly before position $i$. These words have
a common linear grammar. Keep for each node the two
variants for an incoming parity of zero or one. Its
right child receives the incoming parity XOR the whole
left parity. A terminal outputs its incoming parity.
Let $U$ be a fixed concatenation of all requested $P_X$
and let $c_X$ denote the beginning of the relevant
copy. Put
\[
                         H=|U|,\qquad K=H+1 .
\]
Empty jobs can be discarded, so suppose $H>0$.

Select a subset of anchor nodes. Reverse each $Y$ and
give each original letter $K$ blank slots, except that
upon reaching a selected node $v$ stop and put the word
\[
                         U^{|v|}\,0^{|v|}                      \tag{3}
\]
in its place. This replacement has exactly $K|v|$ slots.
Use ordinary reversed joins at unselected nodes, retaining
the same order of bits in each replacement. All replacement
words together are available in $O(m)$ rules by interpreting
each source terminal as the whole word $U$ to get the
powers, and separately as one blank to get the padding.
A blank word of length $K$ uses the length grammar of
$U$ and one extra letter. Thus one such selection needs
$O(m)$ rules for all transformed roots.

Suppose $v$ is selected and no strict ancestor of the
chosen occurrence is selected. The interval occupied
by this copy of (3) starts at $K(|Y|-e)$. If the template
hits, let $t$ be its zero-based first hit position.
Read the transformed root by the
[shifted literal letter test](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts)
at coordinate
\[
             K(|Y|-1-p-\lambda)+c_X+1+t .                     \tag{4}
\]
The template itself supplies the first marker. Later
markers cannot affect the result. Use the adjacent XOR
of the transformed binary word with zero sentinel for
the table flips, and its initial bit as the payload
of each marker. Two constant choices of template
payload suffice throughout. If the template misses its
letter-test output is unused.

To check the coordinate put $j=a-1-p$. Relative to
the occurrence, (4) becomes
\[
              Kj+c_X+1+t = Hj+(c_X+a-p+t).                    \tag{5}
\]
Here $0\le j<|v|$ by (1), and
$0\le a-p+t<|X|$ by the actual aligned interval.
The parenthesized quantity is therefore an index of
$U$. Equation (5) lies in the repeated part of (3)
and gives precisely $P_X[a-p+t]$. Neither $j$ nor
the position of the occurrence has been constructed
arithmetically.

The static part of (4) is jointly additive. For the
factor $K$, reinterpret the unit of the joint length
and shift graph as $K$, using zero unchanged and the
usual nonnegative pairs for signs. The original
unscaled $c_X$ are prefix sums of first-root lengths.
This uses $O(m+h+Q)$ nodes including the final
additions. The blank powers needed for the two-sided
padding of the letter test follow the same graphs.
All reading data thus have their actual unit charges.

## 3. Isolation and selection

Number all second-side nodes in child-before-parent
order. Partition them into groups of $s$ consecutive
indices, with a possible shorter last group. Make one
transformed grammar per group, selecting **all** nodes
of that group. These grammars cost $O(m+m^2/s)$.

For a demand with anchor $v$, let $v'$ be the first
node on its root-to-anchor path in the group of $v$.
Only the copy of $v'$ is required in that group's
transformed root. No selected ancestor can cover it.
Its length is at least $|v|$, so (1) holds with $v'$.
Write $e'$ for its exclusive end. The path from $v'$
to $v$ has fewer than $s$ edges, all inside this group.
On each left turn the exclusive end decreases by the
right sibling's length, while right turns preserve it.
Therefore
\[
          \lambda'=e'-a=\lambda+
              \sum_{\text{left turns from } v'\text{ to }v}
                                |\text{right sibling}| .
\]
This costs $O(Qs)$ signed additions jointly. Use (4)
once per demand with $\lambda'$ and the group's
transformed root. No other group is read for that demand.
This is where ordinary untruncated sibling lengths enter.

Taking $s=\max(1,\lceil m/\sqrt{Q+1}\rceil)$ bounds
the combined $m+m^2/s+Qs$ by $O(m\sqrt{Q+1}+Q)$.
No occurrence rank or bound on ancestral visits is
needed.

Use ordinary shared hit flags for the template grammar.
If the letter at $p$ hits, the desired parity is zero.
Otherwise select, in order of increasing $a$, the first
template with a hit. It contains the actual first
active position. Indeed its start is no later than
that of a covering template for the actual winner.
Its end must be past the actual winner because it
contains a hit. This proves the assertion also with
overlap. If the suffix misses use the static miss
convention. All these selections need only one bit
and the hit flag per template. The literal reads and
the preceding and following bit gates use a bounded
number of layers as in the
[literal graph proof](LITERAL-PAIR-FORMULAS.md#1-a-finite-list-of-literal-formulas).
This proves (2).

### A condition on the actual forks

As one choice, use the first letter and the right
siblings of left turns along the path to $p$. Keep
only those siblings containing a first occurrence of
a label in the suffix. For a retained sibling $R$ at
a fork $v$ take $v$ itself as anchor. Its cut is $a$,
and $\lambda=|R|$. The distance $a-p$ is at most its
left length. Thus (1) holds with $g+h=O(m)$, regardless
of the number of copies or lengths of the siblings.

For this choice $Q$ is just the total number of retained
forks, counting multiplicity across jobs. For example
with $Q=O(m^{8/5})$ the overall cost is still
$O(m^{9/5} L^3)$ units. More generally $Q=O(m^{2-\delta})$
for fixed $0<\delta\le1$ gives an additional cost of
$O(m^{2-\delta/2})$ units. These claims require no
limit on how many distinct activation labels are in
one sibling.

To illustrate, take $V=0^N R$ with a blank left word
and a word $R$ of $n$ different labels. Let
$Y=V^{2^n}$, with $N=2^n$. Start in the blank part of
any interior copy. The only retained fork is $V$,
since the first $R$ already exposes all labels. There
can be exponentially many earlier and later copies
of this anchor. For a linear-size batch, suffix lengths
can for instance have the form
$j(N+n)+i+n$ with $1\le i\le n$ and a common
$j=2^{n-1}$. The first roots of these lengths can
contain arbitrary flips subject to the joint grammar
size. This example illustrates which occurrences are
allowed. It gives no lower bound for other methods.

### Grouping the forks into windows

The same result can cover many more forks with short
windows. Fix $1\le T\le m$. Group the retained siblings
in physical order into $Q$ clusters in total, replacing
the previous count. A cluster can be one entire sibling
of any size. Otherwise require that the span from its
first sibling's start through its last sibling's end
be at most $2^T$, including intervening omitted pieces.
Use that whole span as template. Keep the anchor at
the first sibling's fork, with $\lambda$ just that
sibling's length. It is important here that (1) only
uses the template start, even when the template runs
past the anchor's end.

The [short-window states](WINDOW-SUFFIX-PAIRS.md#2-counting-partial-states-under-nested-clipping)
give ordinary template grammars for all the short
spans in $O(mT^2+QT)$ rules. A state spells the
concatenation of its at most four child states, with
the base of length at most two. The only boundary
positions used to form these grammar rules are external.
This yields a total additional cost of
$O(m\sqrt{Q+1}+mT^2+QT)$ units. Thus even with
quadratically many individual retained forks, a
fixed power saving holds if $Q=O(m^{2-\delta})$
and $T$ is of order $m^\alpha$ with
$0<\alpha<\min(1/2,\delta)$.

### Scope

This also combines with the
[ordinary compilation for internal cuts](END-RESERVES.md#4-applications-to-the-paired-jobs)
if the conditions are imposed on the resulting grammars.
For the [aligned conversion](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope)
at the original linear grammar scale the written cost
under these conditions is
\[
   O\left(m^{79/40} L^3+(m\sqrt{Q+1}+Q+g+h)L\right).
\]
The earlier ordinary comparison charge fits the first
term. The external anchor choices and equal lengths
are used only to construct the actual formulas on all
candidate inputs. They are not assumed to be arithmetical
facts without a proof.

On unrestricted ordinary suffix pairs the number of
potentially winning forks can be linear per job. For
example the [binary construction](BINARY-COLUMN-SUFFIXES.md#1-one-binary-word-for-all-rows)
with all labels independent, started at a block
boundary, exposes a fresh label at each enclosing
level. In the spelling where that level first joins
the chosen lower copy to its following marker, these
are different eligible forks. The present method
does not prove a subquadratic bound on (2) in general.
For one selected fork the group adjustment can be
a sum over many actual right siblings of the starting
path. Recovering the path's **bits** in the selected
group does not by itself build all those exact shifted
letter reads at the same cost.

## 4. Finite checks

Run [`python -B verify_reversed_anchor_parity.py`](verify_reversed_anchor_parity.py).
The replay checks the grouped replacements on repeated
subtrees and both disjoint and overlapping template lists.
It passed 2,402 anchor reads including 503 negative
relative shifts and 852 anchors not containing the
initial position. There were 2,248 left and 2,028 right
adjustments, 4,800 mask tests and a separate 512 tests
of small overlays parsed as literal formulas. It tests
the finite identities and does not generate PA files
or verify the asymptotic cost by experiment.
