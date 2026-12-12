# O1 — all ordinary suffix pairs via grouped occurrence tables

Use the [literal output interface](LITERAL-PAIR-FORMULAS.md)
and the [independent suffix problem](INDEPENDENT-SUFFIX-PAIRS.md)
with **ordinary** masters. Thus jobs have two roots,
align them at their right ends and use the common
suffix length. Every nonempty rule is a letter or a
concatenation of two earlier rules. There are $O(m)$
rules, labels and jobs, a common arbitrary activation
mask, constant ports, arbitrary payloads and arbitrary
first-side flips. Put $L=\lceil\log_2(m+2)\rceil$.

**Theorem.** All output bits cost
\[
                       O(m^{13/7} L^3)                        \tag{1}
\]
literal proof units. This includes both possible length
orders, ties and misses. There is no condition on length
ratios, occurrence ranks, fresh labels or the number of
candidate forks. The two children may be completely
unrelated.

Two ideas are useful. Inside a group of grammar nodes,
a descendant that occurs many times is small enough to
pack separate tables for **every** possible local fork.
For a fixed fork, the possible labels newly visible
there from different suffix starts form a nested family.
This latter fact limits the number of offsets required
for the dynamic first hit of its right child.

These are literal formulas interleaved with ordinary
gates, with totality in the stated finite-slot model.
We do not claim a bounded-fan-in circuit of (1), nor
that all prefix-truncated masters have small ordinary
grammars.

## 1. The outstanding orientation

By [ordinary winner comparison](ORDINARY-WINNER-COMPARISON.md)
we know both hits, their order, labels, payloads and
the individual parity corrections, at cost
$O(m^{9/5}L^3)$. When the second root is shorter or
equally long that result also gives the first-side
parity at the second winner. The remaining case has
shorter first root $X$ and longer second root $Y$,
with $p=|Y|-|X|$. At a second-side hit the required
parity is the bit of the first root's strict prefix
parity word $P_X$ at the winning coordinate relative
to $p$. Empty jobs are immediate.

Remove empty children and use the one-sided construction
in [§5 of the ordinary path lemma](ORDINARY-PATH-GROUPS.md#5-one-sided-decisions-on-arbitrary-intervals)
on $Y[p:]$. If position $p$ itself hits, the desired
parity is zero. Otherwise the first hit lies in the
right sibling $R_k$ of a left turn at a known join
$k$ on the path to $p$. This is the **fork** supplied
by that calculation, the first turn from inside out
with a hitting right sibling. Write $A_k$ for the
left child, $c$ for the absolute start of this
occurrence of $R_k$, and $t$ for its whole-word
first hit position, indexed from zero. Thus
\[
                         1\le c-p\le |A_k|,
         \qquad             0\le c-p+t<|X| .                 \tag{2}
\]
The desired bit is $P_X[c-p+t]$. We use the ID of
$k$ and the winning label. The construction avoids
reading $c$ or the full digits of $t$ at runtime.

## 2. A table construction given a short list of offsets

Fix $1\le B\le m$, and suppose each join $k$ has a
static list of at most $E$ possible offsets $t$ in
$R_k$, with one joint signed addition graph of size
$D$. List positions are called slots. We need answer
(2) only when given the correct slot of a listed
offset for the chosen fork. All jobs can choose
independently. Assume sizes polynomial in $m$.
We show that this additional task costs
\[
         O\big((m^2/B+mB^4 E + mB^5+D)L^3\big) .             \tag{3}
\]
Take $E\ge1$. A bounded number of lists of literal
reads plus gate layers will suffice.

Concatenate all requested $P_X$ into one word $U$
and put $H=|U|$, $K=H+1$. Write $a_X$ for the origin
of the appropriate $P_X$ in $U$. Keep both choices
of incoming parity on every first-side rule to build
$U$ in linear grammar size. We discard empty jobs
and can assume $H>0$. All powers $U^{|v|}$ and blank
words of lengths $|v|$ or $K|v|$ for second-side
nodes $v$ are available in $O(m)$ rules by terminal
substitution in the original grammar.

Partition the second-side nodes in child-before-parent
order into $G=O(m/B)$ consecutive groups of at most
$B$ nodes. For each group $g$ form two images of all
second-side roots. In both, reverse the order of children
and give each letter $K$ slots. Outside $g$ concatenate
these reversed child images, with blank defaults at
terminals. Upon first reaching $v$ in $g$ replace it by
a specified word of length $K|v|$, without reversing
the bits inside this replacement. Such a copy begins
at coordinate $K(|Y|-e_v)$ where $e_v$ is its original
exclusive end. This is the
[reversed-anchor convention](REVERSED-ANCHOR-PARITY.md#2-reading-a-parity-without-the-occurrence-origin).
The outer images cost $O(m)$ rules per group besides
the replacements.

For the group of the selected $k$, let $v$ be the
first node of this group on the actual path to $p$.
All nodes from $v$ to $k$ belong to the same group,
since the group is consecutive. Definitions below are
relative to this entry $v$, and are made for all
possible entries in their own groups.

### 2.1. Before the first frequent descendant

In the subtree of one copy of $v$ call a node $u$
frequent if it has at least $M=4B^2$ occurrences
there. Only nodes of $g$ are considered, and the
count is by node ID. Occurrences of a fixed node
are disjoint by acyclicity. The entry itself is
infrequent.

Starting at $v$ traverse the occurrences of nodes
of $g$, stopping when a frequent node is reached or
the path leaves the group. At most $BM$ infrequent
occurrences can be processed, with at most twice that
many edges to inspect. Record the exclusive end gaps
$e_v-e_w$ of visited occurrences $w$ relative to the
entry end. At a right turn retain the gap, at a left
turn add the right child's length. This uses $O(BM)$
new additions per entry. No absolute location in the
original root is used.

The first image uses the replacement
\[
                             U^{|v|}0^{|v|}.
\]
If the fork occurs **before** any frequent node on
the path from $v$, it is an enumerated occurrence
with
$\lambda=e_v-c=(e_v-e_k)+|R_k|$.
Read the first image at
\[
            K(|Y|-1-p)+a_X+1 \ - K\lambda + t .               \tag{4}
\]
Relative to the replacement this is
\[
    K(c-1-p)+a_X+1+t = H(c-1-p)+(a_X+c-p+t).                   \tag{5}
\]
The second summand lies in $[0,H)$ by (2), and the
index of the copy of $U$ is nonnegative and less
than $|A_k|\le |v|$. Thus (4) reads the required
bit. There are $O(B^2 M E)=O(B^4 E)$ possible signed
shifts $-K\lambda+t$ in a group, counting all entries,
enumerated fork occurrences and slots.

### 2.2. After reaching a frequent node

Suppose the path reaches a first frequent $u$ at or
before $k$. Its occurrence was a stop in the preceding
traversal. The gap $\alpha=e_v-e_u$ is available.
For a given job and group, the first such $u$ is fixed
by the static path to $p$, independently of which
fork wins.

For every frequent $u$ in $v$ and each possible
$k$ in $g$ make a section of length $K|u|$. In this
section spell $u$ in reverse child order, with $K$
blank slots per letter **except** that at $k$ stop
and substitute $U^{|k|}0^{|k|}$. Subtrees outside the
group can be replaced by their full blank powers.
Indeed a path leaving the group below $u$ never
returns. Hence a section needs at most $O(B)$
rules, with no dependence on occurrence count.
For the **second** image of $v$ concatenate all
these sections and pad with blanks on the right
to length $K|v|$. Write $K\sigma_{v,u,k}$ for
the starting coordinate of a section relative to
the replacement. The $\sigma$ values are prefix
sums of the corresponding $|u|$.

Here are two ways to justify the padding charge.
With $B$ sections per frequent $u$ including dummies,
the total of section lengths is at most
$K B^2 |v|/M\le K|v|/4$. One may use
[the slack calculation](SLACK-ADDITIONS.md).
There is also a direct ordinary-grammar proof.
Choose $B$ disjoint copies of each frequent $u$,
jointly disjoint over all choices. Process these
node types in decreasing rule order. For a previous
type $w$ the chosen copies of $w$ exclude at most
a $B/M$ fraction of all copies of $u$ in $v$ since
each $w$ contains the same number of $u$ copies
and there are at least $M$ disjoint $w$ copies.
A later $u$ cannot contain a chosen $w$. The total
excluded fraction is at most $B^2/M=1/4$, leaving
at least $B$ copies. This proves the selection.
Delete those chosen subtrees from the blank image
of $v$ to get exactly the required padding length.
Only their ancestor paths need new joins, at most
$B^2$ paths of at most $B$ nodes apiece. The
surviving letters are all blanks, so their order
does not matter. The entire second replacement
costs $O(B^3)$ per entry, or $O(mB^3)$ jointly.

Read the second image at
\[
 \underbrace{K(|Y|-1-p-\alpha)+a_X+1}_{\text{job and group}}
   +\underbrace{K(\sigma_{v,u,k}-|R_k|)+t}_{\text{local choice}} .
                                                                  \tag{6}
\]
In the selected section the actual occurrence of
$k$ starts at $K(e_u-e_k)$ relative to the section.
It is not suppressed by any other occurrence of
$k$, again by acyclicity. Subtracting this, the
section start $K\sigma_{v,u,k}$ and the outer
origin $K(|Y|-e_v)$ from (6) gives exactly (5).
This time $c-1-p<|A_k|\le |k|$, so the read lies
in the required replacement inside the section.
The second term of (6) has $O(B^3 E)$ possibilities
per group. It does not include the particular
occurrence of $u$, since $\alpha$ is already in
the first term.

### 2.3. Indices and joint reads

We specify how to select the correct occurrence record
without paying $B$ gates at each job-group pair.
For each job and group use one static $O(L)$-bit
record. On the path to $p$, record the entry and
the **last visited record** of the stopped traversal
of §2.1, with a flag for a stop at a frequent node.
This can be an occurrence number in a list of size
$O(B^2 M)$ over the group. A group not visited gets
a dummy. Selecting by the group of $k$ costs
$O((m^2/B)L)$ gates.

If the last record is frequent, the second case
applies exactly for $k$ at or below its node in rule
order, since both lie on the chosen path. Otherwise
the first case always applies. For the first case,
the last record determines its entire prefix of
enumerated occurrences, hence the record at $k$.
Supply a static directory by last record and local
fork index in each group, with defaults for impossible
choices. There are $O(B^3 M)=O(B^5)$ short fields per
group. In the second case the entry, frequent node
ID and local fork ID already determine the section.
Route the selected group's directory by
[sorting and reverse routing](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly)
with $O(m)$ sources and queries at width $O(B^5 L)$,
then use a direct local lookup. This costs
$O(mB^5L^3)$ gates and also suffices to identify
the desired local shift index from its record and
slot in rectangular lists. Thus no unpriced path
address is used.

For each case separately use $O(mG)$ rows, one per
job and group. A row carries the relevant image of
that job's root and the signed base, the first term
of (6) or the corresponding term of (4) with
$\alpha=0$. For unused high cases choose a default
gap. The image grammar size across all rows is
$O(mG+mB^3)$ since each transformed node is made
just once per group. The bases cost $O(mG+mB^3)$
additions including enumerated gaps. For multiplying
the length expressions by $K$, copy their graph
with unit $K$ and zero unchanged. There is no need
to write out their digits. Use the same trick for
the local shifts. For each case pad the shift list
to $R=O(B^4E)$ slots per group, with dummy offsets.
The $GR$ columns cost $O(GR+mB^3+D)$ additions
including the offset graph.

Apply [two additive paddings](DYNAMIC-SHIFTED-TABLES.md#1-encoding-both-indices-as-equally-spaced-positions).
This gives one ordinary binary word read at
\[
           P+C_0(jG+g)+C_1(gR+l),                              \tag{7}
\]
with job $j$, selected group $g$ and its local
choice $l$, numbered from zero. The construction
is linear in the row and column counts and the
joint sizes of the words and signed shifts. It
uses the literal words only at valid addresses.
Other padded pairs may return arbitrary values.

For every job decode $l$ to one hot. Use **one**
marker template of $R$ possible positions at spacing
$C_1$ with this decoder, hence a single hit at
$C_1 l$. All blank gaps $C_1-1$ are available from
the padding sums. For every possible group use
[the literal test](SHIFTED-LITERAL-DIGITS.md#1-a-boolean-letter-table-read-by-additive-shifts)
with this same template at the remaining static
base in (7). All bases cost $O(mG+L)$ additions
by progressions. Select by the actual group in
ordinary gates, and finally by the actual case.
This costs $O(m(R+G)L)$ additional units. In
particular $l$ is the local choice for the
**selected** group and need have no relevance
to any of the other groups being read. These
bounds prove (3).

## 3. Why short lists suffice

For the fork $k$ of a potential job, let $u$ be the
local coordinate of $p$ in the left child $A_k$.
Let $C(W)$ denote the set of activation labels
in a word, including a common true label if needed
and excluding blanks. The possible new labels in
its right sibling are
\[
              F_{k,u}=C(R_k)\setminus C(A_k[u:]).             \tag{8}
\]
Indeed the interval of the job from $p$ up to $c$
is precisely that suffix of $A_k$. If the first
hit is in this occurrence of $R_k$, its label must
belong to (8), as the same activation bit is used
at every occurrence. This is a necessary condition,
which suffices for the construction.

For one job, over its left turns, these fresh sets
are pairwise disjoint. They describe the labels
first encountered in different successive siblings.
So there are at most $O(m/E)$ turns with more than
$E$ fresh labels. For all these **large** cases use
the [reversed-anchor reads](REVERSED-ANCHOR-PARITY.md#3-isolation-and-selection)
on just the indicated whole siblings. The fork
itself is the anchor with relative shift $|R_k|$.
These reads need not cover the other winners, since
the individual-winner calculation gives the actual
fork, and we use the corresponding read only if it
wins. The total demand count is $O(m^2/E)$ and
the joint templates and relative shifts are linear.
Hence the charge is $O(m^2 L/\sqrt E+mL)$ with
the scans by fork ID. The same scans identify
whether the selected occurrence is large.

For all **other** cases, fix a node $k$ across
the entire batch. As $u$ increases the suffix sets
$C(A_k[u:])$ only decrease. Thus (8) is a nested
family for this one node. The union over all cases
with at most $E$ fresh labels also has size at
most $E$ since it is empty or one largest member of
this finite chain. No bound on the number of
different suffix starts is needed.

Use this union as $k$'s list of labels. The offset
for a label is its first position in the whole
$R_k$. There are $O(mE)$ such positions. Each
is the first occurrence of its particular terminal
node in that root, even if different terminals can
carry the same label. By
[the ordinal-origin lemma](ORDINAL-ORIGINS.md#1-addresses-of-selected-rule-occurrences)
at rank one and stride $\lceil\sqrt{m/E}\rceil$,
they have a joint addition graph of size
\[
                      D=O(m^{3/2}\sqrt E\,L+mL)
\]
for $1\le E\le m$. Use the actual first label in
the known right sibling to select the correct slot
in the other cases. This needs $O(mEL^3)$ gates
by routing one list per fork, then a direct match.
Repeated terminal labels cannot cause an ambiguity.
The first active event in the whole right sibling
must be the first occurrence of its label.
This proves the hypotheses used in (3) wherever
the large cases do not already supply the answer.

## 4. Conclusion and limitations

Choose $B$ of order $m^{1/7}$, $E=B^2$, rounding
down and using $B=1$ for small sizes. Then $m^2/B$,
$mB^4 E$ and $m^2/\sqrt E$ are $O(m^{13/7})$, and
the remaining powers, including the comparison cost,
are no larger. Apply the retrieved bit only when a
second-side win needs this correction. Keep the actual
winning payload, tie rule and miss parity from §1.
The literal reads, their decoders and the ordinary
gate lists use a bounded number of layers. The
[literal graph proof](LITERAL-PAIR-FORMULAS.md#1-a-finite-list-of-literal-formulas)
therefore prices totality as well as the formulas
in (1). All uses of particular occurrences, fresh
sets and orderings are external and the resulting
formulas work on **all** activation masks.

Under the [aligned proof hypotheses](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope)
this gives the earlier one-row order
$O(m^{79/40} L^3)$ in written characters when the
required independent jobs have ordinary masters of
linear total size. Each actual row is verified as
before. More generally if ordinary masters of size
$g\ge m$ supply the same functions on those inputs,
with $g$ polynomial in $m$, the two charges give
\[
                 O(m^{79/40} L^3+g^{13/7}L^4).
\]
For example this handles [end-reserve compilation](END-RESERVES.md#4-applications-to-the-paired-jobs)
of internal clips with polynomial reserve bound and
arbitrary final alignments. The general internal-cut
problem remains. In particular (8) uses an entire
fixed left child and a fixed start of a right sibling.
A binding ancestor clip can also interrupt one of
the replacement sections, which would invalidate
the overlap-free length calculation.

## 5. Finite checks

Run [`python -B verify_ordinary_suffix_parity.py`](verify_ordinary_suffix_parity.py).
The replay checks 99,840 job-mask pairs by direct
descent, including 32,430 infrequent and 5,320 frequent
reads of the transformed coordinates. For 8,108 large
demands it also tests the grouped coordinate identities
with the actual offset supplied directly. The separate
large-demand reduction uses the earlier
[anchor replay](verify_reversed_anchor_parity.py).
The tests include 10,925 adjacent nested-set checks,
1,107 disjoint padding copies and 1,115 valid reads
in the padded layout (7). These checks use coordinates
in the repeated parity word, without constructing its
exponential expansion, and do not emit PA files or
establish asymptotic estimates by experiment.
