# O1 — priority decisions by unions of stream prefixes

Use the [charged aligned conversion](CIRCUIT-INTERFACE-CONVERSION.md)
with its finite-slot and PA hypotheses and the
[first-difference verifier](FIRST-DIFFERENCE-BANDS.md).
This gives a joint circuit construction for the two
remaining charges $C_F,C_B$. The quantity measured here
is how many prefixes cover **groups of first occurrences
with common output**, allowing duplicates of earlier
labels. It can be small for dense lists of labels even
on branching formulas and with linearly many names.

## 1. A circuit lemma with dependencies

Consider $m$ operations, up to fixed constant factors, ordered
so each can use the outputs of earlier operations. These may
be ordinary bounded-fan-in Boolean gates or the following
stream and decision operations.

* A stream is empty, a letter with an activation bit (an
  earlier wire), or $X_a[:L]X_b$ with earlier streams as
  children and a fixed valid prefix length. Regard unlabelled
  positions as constant false. The stream can be referenced
  as a whole in later streams even though the circuit only
  needs information about its first active position.
* A decision has a fixed list of activation labels, each
  with a prescribed zero or one result, and a default
  earlier bit. Return the result at the first active label,
  defaulting on a miss. The bit for a label is the same
  at each appearance. Erase all but its first occurrence
  before describing a decision. Labels can use different
  wires in different applications by giving them distinct
  names. Repeated labels in streams use the same wiring.
  Label and stream counts are $O(m)$.

For a decision split its resulting list into runs of constant
result. Denote their label sets by $D_1,\ldots,D_r$.
For each run choose a union of **prefixes of earlier streams**
whose set $U_j$ of labels, ignoring unlabelled positions,
satisfies
\[
                  D_j\subseteq U_j
                    \subseteq D_1\cup\cdots\cup D_j .           \tag{1}
\]
Any label can also be used as a singleton prefix once
its activation is available. Provide its terminal once.
New streams built for these covers count in $m$. Require
that the whole earlier stream used for a prefix be
available, including labels hidden beyond that prefix.

Let $Q$ be the sum of the prefix counts over all runs
and all decisions. We can always use $Q=O(m^2)$, by
singletons alone. Use such a cap in what follows.
Under these conditions the joint circuit on the
original input bits uses
\[
                     O(m\sqrt{m+Q}\log(m+2))                   \tag{2}
\]
bounded-fan-in Boolean gates for all decisions, ordinary
operations and all whole-stream hit and branch flags.

**Proof.** One OR per union followed by the priority rule
on runs is correct. Before the first active run, every
label covered by any earlier union is inactive by (1).
An active label in that run is covered, and if there is
no active label, every union misses. The default can
depend on earlier decisions. This costs $O(m+Q)$ gates
given the prefix bits. In particular we need neither a
complement of an earlier set nor tests for hits of each
label individually.

To answer all prefix queries, including those at the
stream joins, put $s=\max(1,\lceil m/\sqrt{m+Q}\rceil)$.
Use the [sampled boundary paths](SAMPLED-BOUNDARY-PATHS.md#1-whole-stream-circuit)
for the $O(m+Q)$ paths to the final letters of nonempty
prefixes. Each path of at least $s$ joins meets a sampled
vertex in its first $s$ joins. Such a set of
$O((m/s)\log(m+2))$ vertices exists by sampling at
probability $\min(1,6\log(m+2)/s)$ and using the union
bound and twice the expected size. At a sampled stream
compute the first active rank in its externally fixed
list of distinct labels by a binary priority tree with
a miss flag. Even computing every local index at full
$O(\log m)$ width is avoidable. Relative indices at
height $j$ require $O(j+1)$ gates per vertex, at most
$O(m/2^j)$ vertices, for $O(m)$ per sampled stream.

An empty prefix misses. Otherwise compare the chosen
first-hit branch to the path to its last letter, stopping
at the first differing turn, a terminal, a miss or a pivot.
At a differing turn the hit is in the prefix precisely if
it went left. At a pivot compare the computed rank to
the number of distinct labels through the static final
position in that pivot. The pivot's whole-stream first
hit is the correct one on agreeing paths since a selected
left child's hit survived its cut, and a selected right
child was used in full. First construct the queried
left-prefix bit at each stream join, then choose the
branch for its whole stream, falling back to the right
child or a miss. This induction proves all the comparisons.
A pivot list uses only activation wires of its own stream,
so can be computed when the stream becomes available.
Every queried path belongs to an earlier stream at the
time its answer is needed. This prevents cycles through
the prior decision outputs.

The resulting cost is
\[
 O\left((m+Q)(s+\log(m+2))+
               (m^2/s)\log(m+2)\right),
\]
which proves (2). The numeric cut lengths, even if wide,
have only been used externally to select wires, pivots and
small ranks.

## 2. Application to the two evaluation circuits

Use the actual [Euler joins](NEAR-QUADRATIC-CONVERSION.md#51-fragment-invariant-and-both-boundary-updates).
Make a separate copy of the streams per evaluation task,
with the corresponding terminal labels, not per decision.
An empty forest has no child event. Entries off the
processed intervals can use any fixed convention consistent
across occurrences of the terminal. In particular whenever
a side event needs a singleton forest one may suppress
the event on longer forests. The two sets of decisions
are the following.

* For the free bit, a binding event uses the input bit
  of that name and has result zero. A successful side
  uses the earlier child's free bit with result one.
  Merge the two sides in the true aligned order on the
  processed intervals, and take the bottom free bit
  as default.
* For Boolean evaluation take the ordinary and stripped
  jobs on formula-rooted labels. A left event uses the
  negated ordinary bit of the earlier antecedent and a
  right event uses the ordinary bit of the earlier
  consequent. Its result is one XOR the parity preceding
  its position. Take the corrected bottom on a miss.
  The all-skipped case simply uses the earlier stripped
  child. Determine the starts, stops and atom labels
  externally as in [the circuit argument](CIRCUIT-INTERFACE-CONVERSION.md#4-boolean-jobs-without-an-inverse-order-table).

On each join the child streams come first, then the
decisions on the crossing tree, then any new terminal
referring to that tree. Earlier label references used
by the bottom are fixed and bounded in number. Merging
the lists and computing parity are external choices of
a circuit, with no charge for a runtime merge.
The checks in PA compute just **one queried row** under
the joint circuit laws. Those checks still use the
original streams, actual dynamic interval answers and
corrected bottom. In particular they require no PA
assertion that a cover obeys (1).

Write $Q_F,Q_B$ for the respective total prefix counts.
Allow at most $O(m)$ auxiliary streams in each construction.
The aligned conversion therefore has written cost
\[
 O\left(m^{79/40}\log^3(m+2)
           +m\sqrt{m+Q_F+Q_B}\log^2(m+2)\right).              \tag{3}
\]
Here we have included the verifier for arbitrary name
spellings. Thus $Q_F+Q_B=O(m^{39/20})$ suffices for
the earlier $O(m^{79/40}\log^3(m+2))$ written bound,
regardless of the number of names or total minority
counts. One can still choose between the minority
circuit and (2) for the free task and between direct
lists and (2) for the Boolean task. The generic
singletons alone give no fixed power saving.

## 3. Charging the cuts only once per interval

A sufficient bound on the prefix counts comes directly
from the original paths. For each nonempty processed
interval $[p,q)$ of either side, express it as the letter
at $p$ followed by prefixes of the right siblings at
the contributing left turns on its path. This is the
[interval decomposition](DYNAMIC-INTERVAL-HIT.md#1-path-and-boundary-data).
Use the path in the actual earlier stream. Every surviving
piece is a prefix of an earlier whole stream or a singleton.
A prefix interval may instead be used as one piece.
Let $D$ be the total piece count and let $r$ be the
total number of runs, over both tasks.

Sweep one job in true order, ending a stage just after
the last first occurrence in a run. On each side, for
each piece intersecting the newly swept segment, take its
prefix up to the end of that stage or the end of that
piece, whichever comes first. Omit all pieces already
finished before the segment. Each label first seen in the
segment is covered. Extra labels came from within the
processed interval no later than the current stage,
so (1) holds. A piece is charged once when finished
and at most one unfinished piece per side is charged
per stage. On the last stage one may stop before the
unneeded tails. Thus
\[
                           Q_F+Q_B\le D+2r .                   \tag{4}
\]
No assumption about the height of other paths is
required. For example, if both the sum of starting-path
lengths and the total run count are $O(m^{39/20})$,
(3) has the stated power saving. An arbitrary number
of repeated side labels is allowed.

## 4. Dense simultaneous example

Take distinct variable names $x_1,\ldots,x_n,y_1,\ldots,y_n$
and equality atoms $E_j=(x_j=0)$, $F_i=(y_i=0)$.
For $i=1,\ldots,n$ form the right-associated words
\[
           W_i=E_1\to(E_2\to\cdots(E_n\to F_i)\cdots).
\]
In the Euler grammar build the common opening stream by
concatenating the implication openings each followed by
the completed $E_j$. At each of $n$ joins use that left
word and the right word consisting of $F_i$ followed by
$n$ closes. The right words use a shared closing string.
The individual splitting of the atoms can be done with
constant extra token rules per atom. Binary payloads for
the names use a shared prefix dictionary with $O(n)$
rules. Thus $m=O(n)$ suffices.

For each $W_i$ the $n-1$ processed antecedents form
one true-output run with no preceding flips. In the free
task they form one success run. A single prefix suffices
for each run and the last implication is the bottom.
All auxiliary jobs inside atoms have bounded size.
The example has $Q_F+Q_B=O(n)$, although
$\sum_i\min(f_i,2n-f_i)=\Omega(n^2)$ and the sum of
distinct antecedent counts is also $\Omega(n^2)$.
Here $f_i=n+1$ counts the names free in $W_i$.
If complete tautology fields are desired one may use
$W_i\to W_i$ with the indicated $W_i$ as completed
children, adding only bounded work per root. This is
a separation of the explicit sufficient conditions on
the given grammars. No lower bound on other circuits,
alternative grammars or proofs follows.

The result leaves open whether every relevant collection
admits short covers or some other joint circuit achieving
the unrestricted power saving. It does not determine the
joint asymptotic of the Löb overhead.

## 5. Verification

Independent AI review checked the dependencies, sweep
accounting and dense family. Run
`python -B verify_prefix_union_decisions.py`.
The replay used 4,769 pieces and 2,325 runs to make
6,830 prefix queries. It compared 27,648 dependent decisions
to direct first events, including negated earlier results,
and 568 one-hot inputs for dense examples. This tests
the run coverage given the interval pieces, separately
from the [path replay](SAMPLED-BOUNDARY-PATHS.md#5-replay).
It generates no PA or Lean proofs.
