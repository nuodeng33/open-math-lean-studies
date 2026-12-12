# O1 — a sharp obstruction to simultaneous cuts and sparse routing

A single cut of a binary string grammar costs at most linear
additional grammar size. For a linear number of cuts the sharp
worst-case **joint** size is
\[
                         \Theta(m^2/\log(m+2))                   \tag{1}
\]
binary rules, where $m$ bounds both the input grammar size and
the number of cuts. This holds even for equally spaced cuts
specified by one small addition grammar. At each cut one can
freely choose whether to supply the prefix or the suffix.

The same worst-case order holds for the literal marking witness
in [sparse first-event routing](SPARSE-FIRST-EVENT-ROUTING.md).
The lower bound occurs on genuine Enderton tautologies. With
the usual paid character grammar the witness alone can require
$\Omega(m^2)$ characters on inputs with descriptions of
$O(m\log(m+2))$ characters. This rules out two particular ways
of proving linear noticing. **It gives no lower bound on
arbitrary proofs of provability or on the shortest proof of
the target.** In particular it does not rule out arithmetic
reasoning about the cuts without supplying the cut strings.

## 1. A matching upper bound

Use a topological ordering of a binary concatenation grammar,
dropping empty children first. A strict prefix ending before
a specified letter consists of the left siblings at right
turns on its root-to-letter path, in decreasing rule order.
A suffix has the corresponding reverse-order description using
the right siblings at left turns, and a possible initial letter.
A general interval with distinct first and last positions takes
these two descriptions strictly below the first divergence of
the boundary paths, with the two endpoint letters. A single
position, a whole word and an empty interval are immediate.

There is thus a fixed ordered list of $O(m)$ candidate siblings
per side shared by all interval requests. Each request selects
a subsequence. Partition each list into groups of
$g=\max(1,\lfloor\log_2(m+2)/2\rfloor)$ consecutive slots.
Within a group supply all subsequences by one concatenation
per nonempty subset, adjoining the last selected slot to the
preceding subset. An empty piece can be omitted. For $O(m)$
requests concatenate the selected group outputs in order.
The total is
\[
        O\big((1+m/g)2^g+m(1+m/g)\big)
                            =O(m^2/\log(m+2))
\]
binary rules, including the original grammar. All roots may
share this description.

In the setting of the sparse routing note an extra mark has
to be attached at each of $O(m)$ specified deferred slots.
Use the same interval construction for the intervening unmarked
pieces, then insert the marked tokens. This gives the upper
bound in (1) for the routing witness on an ordinary supplied
token grammar. Its erasure and marked-slot projection still
have the two positive word-equality proofs of that note.

## 2. A short binary word with widely separated phases

Let $r$ be sufficiently large, $H=2r+1$,
$k_0=\lceil\log_2(4rH)\rceil$, $D=2^{k_0}$ and
\[
     c=\lfloor 2^r/H\rfloor,\qquad
     P=c(2^r+1),\qquad t_i=iP\quad (0\le i\le r).
\]
Take $r>k_0$. The binary word $W$ consists of positions
$0,\ldots,t_r$ of the Thue–Morse sequence $T$, where $T_s$
is the parity of the binary digit sum of $s$. Because
$i c<2^r$, $t_i$ consists of two equal $r$-bit blocks.
In particular
\[
                              T_{t_i}=0.                        \tag{2}
\]
Build prefixes of length $2^j$ and their complements by
doubling with the opposite word as the second child.
Since $t_r+1\le2^{2r}$, one cut gives $W$ with $O(r)$
binary rules. The lengths $t_i$ themselves need only $O(r)$
addition rules by binary doubling for $P$ and repeated
addition of $P$.

Two properties will be used.

**Synchronization.** Equal length-$s$ factors of $T$ with
$s\ge5\cdot 2^{k-1}$ start at positions congruent modulo $2^k$
for $k\ge1$. Indeed $T_{2n}=T_n$, $T_{2n+1}=1-T_n$.
There is no run of three equal symbols. Every length-five
factor has an adjacent equal pair, since an alternating factor
would give a run of three by taking every other symbol and
possibly complementing. Such an equal pair must start at an
odd position, determining the parity of the factor start.
From equal factors starting with that same parity, retain
every second symbol starting at the first one. After a
possible common complementation the two shorter factors
begin at the integer halves of the starts. This proves the
claim by induction. The same congruence holds for the
exclusive ends of equal factors.

**Separation.** For $1\le d\le r$ and $k_0\le k\le 2r$,
\[
     \operatorname{dist}(dP,2^k\mathbb Z)
                            \ge \frac{2^k}{2 H D}.              \tag{3}
\]
For $k\le r$, $dP$ is congruent to $dc$. The number
$d2^{r-k}/H$ is nonintegral since $H$ is odd and $0<d<H$,
so its distance from the integers is at least $1/H$.
Replacing $d2^r/H$ by $dc$ costs less than $r$ in absolute
value, leaving distance at least $2^k/(2H)$ from multiples
of $2^k$. For $k\ge r+k_0$ use $d2^{2r}/H$ instead.
The replacement by $dP$ costs at most $2r\,2^r$, giving
the same bound since $2^{k_0}\ge4rH$. For intermediate $k$
the distance is at least its value at $k=r$, which suffices
for (3).

## 3. Charging rules by distance to an endpoint

Consider a joint grammar with designated roots spelling
intervals of $W$. For each of at least $r/3$ different
indices $i$, an interval of length at least $P-1$ has
exclusive end $t_i$. The argument also works when these
endpoints are all shifted by the same integer within the
word. We prove a lower bound of $\Omega(r^2/\log r)$ rules.

In the unrolled derivation tree of each such root give each
node its actual half-open interval $[a,b)$ in $W$. Put
$s=b-a$, $d=5D+t_i-b$ for this root and
\[
                    \pi([a,b))=\log_2(1+s/d).
\]
At a concatenation the two child weights sum **exactly**
to the parent weight, since the ratio inside the logarithm
is $(5D+t_i-a)/(5D+t_i-b)$. Call the occurrence large if
$s>16 H D\,d$. A node that is not large has weight at most
$\log_2(1+16 H D)=O(\log r)$.

Every large occurrence in this forest uses a different
grammar rule. Within one unrolled tree two occurrences of
the same rule are disjoint by acyclicity, so for equal
length $s$ their ends would be at least $s$ apart. Both
large occurrences must end within $s/(16 H D)$ of their
designated endpoint, which precludes this. Between two
different roots suppose the same rule of length $s$ were
used at large occurrences. Take
$k=1+\lfloor\log_2(s/5)\rfloor$. Then $k_0\le k\le2r$,
$s\ge5\cdot2^{k-1}$ and $2^k>s/5$. Synchronization forces
the two actual ends to be congruent modulo $2^k$.
Their distances back from their respective $t_i$ are both
in $[0,s/(16 H D))$, so their difference in these distances
has absolute value less than $s/(16 H D)$. Hence for the
positive index difference $d'$,
\[
       \operatorname{dist}(d'P,2^k\mathbb Z)
          <s/(16 H D)<2^k/(2 H D),
\]
contrary to (3).

Starting at each root expand just the large nodes, stopping
on every other node. Each such root has weight at least
$\log_2(1+(P-1)/(5D))=\Omega(r)$. By additivity there
must be $\Omega(r/\log r)$ leaves in its stopped tree.
Every expanded node is binary, so the tree has one fewer
large internal nodes than leaves. Across all roots these
are distinct rules by the preceding paragraph. This proves
the lower bound.

There is a symmetric proof for intervals starting at $t_i$
or at a common shift thereof. Use $d=5D+a-t_i$ and the
congruence of factor starts. In particular, for the cuts
just before $t_i$, $1\le i<r$, even if the supplier may
choose the prefix or the suffix independently at each cut,
one orientation occurs at least $r/3$ times. All the
corresponding lengths are at least $P-1$. This proves (1)
for simultaneous cuts. Another application is to the
$r$ open gaps $W[t_{i-1}+1:t_i]$ of length $P-1$.

## 4. Any sparse superset of the required marks

Consider an annotated word with one bit at each position
of $W$, marking at least $t_0,\ldots,t_r$. If it has a
binary grammar of size $g$ and a total of $q$ marks then
\[
                          g+q=\Omega(r^2/\log r).              \tag{4}
\]
To see this, recover all unmarked runs by an $O(g)$-size
grammar. For every rule keep its erased word, the unmarked
prefix and suffix, and the flag for no marks. At a join the
prefix is inherited from the left unless that whole child
is unmarked, in which case concatenate with the right
prefix. The suffix is symmetric. Also retain the left
unmarked suffix followed by the right unmarked prefix.
Every gap between consecutive marked letters is one such
word by the lowest join separating those letters. Empty gaps
need no root.

Each open gap between **required** marks now concatenates
these ordinary unmarked gaps and the intervening extra marked
letters with their mark erased. The additional joint cost
is $O(q)$ rules because the required gaps are disjoint.
The last application of §3 gives (4). In particular even
allowing $O(r)$ extra marks cannot restore a linear witness.

## 5. A genuine family of axiom words

Use the [typed spine notation](SPARSE-FIRST-EVENT-ROUTING.md#2-arbitrary-notimplication-spine-evaluation-reduces-to-a-short-ordered-event-list).
Choose distinct closed arithmetic atoms $C,B_0,\ldots,B_r$,
for example equalities of zero with different canonical
numerals. Their joint string grammar costs $O(r)$ rules by
extending a numeral from the numeral of its binary parent.
Put an outer $R(C)$ first. At each position $s$ of $W$,
supply one of $N$ or $R(C)$, followed by one $L$ slot.
Choose the first operation so the parity of the nonabsorbing
flips just before this $L$ is $T_s$. Explicitly use $R(C)$
at $s=0$. For $s>0$ use $N$ if $T_s=T_{s-1}$ and $R(C)$
otherwise. The previous $L$ contributed one flip. The
deferred atom at $t_i$ is $B_i$, and at every other
position it is $B_0$. Use $\neg C$ as the center.

This is a tautology. If $C$ is false the outer implication
returns true. Otherwise $R(C)$ never absorbs, and if any
deferred atom is true its first activation occurs at some
$t_i$ and gives one by (2). If none is true the final
parity is $T_{t_r}\mathbin{\mathrm{XOR}}1=1$, and the center
is false, again giving one. In particular every one of the
distinguished deferred slots can actually be the first hit
by setting just its atom true with $C$ true.

The prefix of the literal formula comes from a fixed finite
state transduction of $W$, so uses $O(r)$ binary rules.
A transducer uses one output string per rule and incoming
state, and joins these by the appropriate outgoing state
of the first child. On the closing side each slot supplies
its deferred atom and **two** closes, independent of the
choice between $N$ and $R(C)$. Use the reverse slot order,
then one last close for the outer $R(C)$. The filler block
of $P-1$ copies needs $O(r)$ rules by binary doubling, and
the $r$ insertions cost $O(r)$ more. This proves the same
bound for the actual fully parenthesized axiom field, the
two typed streams and the closing-side spelling bridge.
No compressed representation of their convolution is
assumed.

In the annotated prefix of the sparse routing construction
the $L$ marks are the first occurrences of the deferred
labels. A fixed finite-state transducer keeps the flip
parity and outputs it together with the mark bit at each
$L$. On this family the output is exactly $W$ annotated
as in §4. The fixed $R(C)$ markers are ignored. Thus the
routing witness needs $\Omega(r^2/\log r)$ binary rules
even for these tautologies. The same conclusion holds with
any $O(r)$ additional deferred marks. Each marked letter
can be kept as its own fixed token or in a fixed delimited
spelling.

## 6. Scope for linear noticing

By the [paid packing lemma](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md#1-packing-the-charged-string-grammar),
$k$ written characters for a single word or a list of
distinct designated fields yield $O((k+1)/\log(k+2))$
binary rules up to constants. For a supplied list of pure
cut words one can equivalently join them with fixed delimiters
and recover the fields by the run construction in §4. Thus
the preceding witness lower bound costs $\Omega(r^2)$
characters under those conventions, and §1 gives a matching
$O(m^2)$ character upper bound. The example's original file
needs only $O(r\log(r+2))$ characters.

In particular the [implicit instantiation method](IMPLICIT-INSTANTIATION-WITNESSES.md#4-prefixes-suffixes-and-common-remainders)
can omit a remainder when the outer word is supplied. A plan
that supplies at every distinguished cut either the actual
prefix or the actual suffix still encounters (1). This
also applies to the specific canonical letter contexts
$T_u$ of that method when supplied as rooted words or
literal one-hole halves with their digit strings exposed.
A fixed-state scan recovers the successive letter digits
from that spelling, reversing the recovered list if needed.
The bound concerns the materialized words and these literal
representations. An arithmetic proof using other terms,
a different characterization of the true axiom, or an
implicit treatment of both sides of a cut is outside it.

In fact (2) has a direct uniform explanation by the two
equal binary blocks of $i c$. The lower bound on materializing
the marked stream does not make this a hard family for every
proof strategy. Linear conversion for arbitrary aligned
proofs remains open.

## 7. Finite checks

Run `python -B verify_joint_cut_obstruction.py`. The replay
checked 12,800 factor starts at the synchronization thresholds,
732,888 phase comparisons, the multiplicative identity behind
the additive weight, and 1,984 Boolean assignments on small
spines. It also recovered all required gaps on these spines,
with and without extra marks. The asymptotic grammar lower
bound is the counting proof in §3.
