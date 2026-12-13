# O1 — two rounds of representative first differences

Under the [pooled single-row assumptions](POOLED-PATH-CHECKS.md),
the one-row bound can be reduced to
\[
                         O(m^{179/100}L^2)
\]
in finite-slot units with $L=\lceil\log_2(m+2)\rceil$.
There are two separate costs to control. An increased
number of exact restarts needs cheaper scalar extraction.
A smaller local band budget leaves too many sampled wide
constants. We replace most of them by pointers to other
requested comparisons.

## 1. Arithmetic at the new exponents

In the [pooled verifier](POOLED-PATH-CHECKS.md#1-checking-many-calls-on-one-graph)
with $n=\Theta(m)$ choose
\[
   G=O(n^{.21}),\quad H=\lceil n^{.395}\rceil,\quad
             s,d=O(n^{.605}).
\]
All decimal exponents here are exact. The size and
correctness estimates of the correction representation
use $H/\log n\to\infty$ and $\sum t_j=O(n)$ as before.
The two short dimensions $d,GH$ both fit $p=O(n^{.605})$.
Use the same [Le Gall bound, Table 1](https://arxiv.org/pdf/1204.1111v2#page=4)
with strict exponent $2.803>2.800116$ on side lengths
$p,p,p^{3/2}$. Split the long side at $p^{3/2}$, taking
$p\asymp n^{.605}$. The bit cost exponent for the pooled
digit products is
\[
                 1+.605(2.803-1.5)=1.788315<1.79 .
\]
As before this allows fixed rational block algorithms and
their exact integer implementation, since the displayed
matrix exponent has strict slack. The generic single-call
normalization and combination proofs need a bounded number
of single copies only. In particular their scalar operations
fit by $.605+1.005<1.79$ and $2(.605)+.395(1.005)<1.79$.

For the pooled extractions we must not charge $G$ copies
of the earlier coarse scalar bounds. Refer to
[the extraction formula, (9)–(10)](SPECTRAL-PATH-COUNTS.md#2-extracting-the-scalar-without-a-dense-array-of-long-words).

* For $Z\widetilde c$ use a common $d$ by $d$ short
  dyadic matrix times $G$ columns. Clear its common power
  of two. Pad $G$ to order $n^{.21}$ and use square
  $G$-blocks. The [fixed rational block construction](SPECTRAL-PATH-COUNTS.md#3-gate-accounting)
  at square exponent $2.4$ works on signed $O(H)$-bit
  entries: intermediate bit lengths are $O(H+\log n)$
  by the same fixed coefficients at each level. The
  final fixed-scale divisions have $O(\log n)$-bit divisors,
  and cost $O(H\log n)$ per output entry. Leaf products
  use the fixed scalar exponent $1.005$. Thus even with
  padding the total charge is
  $O((d+G)^2 G^{.4}H^{1.005}L^2)$, of power
  $1.21+.084+.396975=1.690975$. The added dot products
  with $c$ and the other short scalar products have
  smaller cost.
* For the long terms work at the true lengths $t_j$.
  Each $C_j$ is a signed sum of $O(H)$-bit digits at
  consecutive multiples of $H$ and possibly a final
  irregular exponent. Split positive and negative parts
  and take the regular digits modulo a fixed number
  (say 20) of lanes by their ordinal. Shifted fields
  in one lane are disjoint. The final digit may have
  its own lane. Hence $O(t_j+H+L)$ gates suffice for the
  exact addition, with sign handling and headroom.
  The two multiplications by long integers in direction
  $j$ cost $O((t_j+H+L)^{1.005})$. Sum the dyadics in
  a balanced tree, keeping the integer and fractional
  ranges at a node bounded by constant times the maximum
  $t_j+H+L$ in its leaves. This follows from their shifts
  $-2t_j$ and at most $O(L)$ carry bits. The sum of all
  such widths per level is $O(n)$ as $\sum t_j=O(n)$
  and $sH=O(n)$. Rounding is done once at the end.
  Thus the charge over the $G$ calls is
  $O(G(n^{1.005}+nL))$, well below budget.

All adaptive mask, arithmetic identification and finite
choice arguments are those of
[the pooled totality proof](POOLED-PATH-CHECKS.md#2-totality-and-adaptive-calls).
Set the path and local scan budget to $b\asymp m^{.79}$.
The $O(mbL)$ local and $O((1+m/b)mL)$ routing charges
and the exact calls of the path, bracket and interval
checks now fit.

## 2. Comparisons can pay for other comparisons

For the [variable-width bands](POOLED-PATH-CHECKS.md#4-adaptive-bands-for-first-differences)
choose width and light population bound $w=\lceil m^{.21}\rceil$.
There are $O(m^{.79})$ bands including the heavy singletons
and $O(m^{1.42})$ possible light opportunity groups.
Use the [overlap argument](FIRST-DIFFERENCE-BANDS.md#1-a-shared-formula-for-overlapping-comparisons)
for each group over all original users. Split into at most
three classes. Each class has a common correction
\[
                         d_i-C_i ,
\]
where $d_i$ is the discrepancy for pair $i$ and $C_i$ is
either its later entrance origin $t$ or its distinguished
right-child origin $B_0$, according to the class.
Thus if we stop for user $i$ at a group and choose another
user $j$ there in the same class, we have
\[
                       d_i=C_i+d_j-C_j .                      \tag{1}
\]
Here $C_j$ refers to **this group**, even if $j$ will
later use a different stop. Singleton classes allow $i=j$.

**First round.** Select $O(m^{.84}L)$ groups meeting
the first $\lceil m^{.58}\rceil$ light opportunities of
each input pair with that many, by the same union bound.
Stop at the first selected group, or finish the descent
if none is encountered. In each used class of each
selected group keep a representative **among those
stopping there**. The representative therefore has at
most $\lceil m^{.58}\rceil$ light opportunities through
and including its designated group. All pairs pay at
most $O(m^{.58}w+m^{.79})=O(m^{.79})$ digit bits each,
including heavy bands. Store pointers, not the wide
constants of these groups.

**Second round.** For the $O(m^{.84}L)$ representatives
consider the remaining light opportunities strictly
after their designated groups. Sample $O(m^{.68}L)$
groups meeting their first $\lceil m^{.74}\rceil$ such
opportunities if present. Sampling at rate
$\min(1,C L/m^{.74})$ suffices since groups in any one
descent are distinct. This time store all the wide
constants of the sampled groups for $O(m^{1.68}L)$ bits.

For each representative spell the descent **from the
original roots**, ignoring the second sample up to and
including the designated group. Pay for all digit bits
until the new stop or until termination. The total is
\[
 O\big(m^{.84} L ((m^{.58}+m^{.74})w+m^{.79})\big)
                            =O(m^{1.79}L).
\]
Band instructions with $O(L)$-bit pointers and depths
are within the same budget. Notice the need to store the
reached representative's **actual prefix**, since repeating
an unbounded number of earlier opportunities would not fit.

## 3. One arbitrary pair

Run two descents for one queried pair with the
[interior probes](FIRST-DIFFERENCE-BANDS.md#3-rounded-descent-with-exact-restarts).
The first run produces $C_i$ or the discrepancy directly.
The second is on its selected representative, with any
valid default when unnecessary. While crossing the
designated band in the **ordinary** way, capture the
path mask up to the required base $C_j$. This is
the mask on the later path before entering the band
or on the earlier one just after the designated right
turn. For the latter, the turn is on the true path
because its split is at most $d_j$, and must occur
within the ordinary traversal of this band. The rule
ID and orientation are stored. Each rule need only
retain its final turn bit gated by whether it was
reached before that cutoff, with the designated right
turn included as necessary. Use one extra exact call.
Use the second descent's later stop or final leaf to
recover $d_j$, then apply (1). This also handles a
self-pointer since the second computation makes no
further pointer call.

Both scan budgets are $O(mbL)$ by grouping whole
bands into batches of width at most $b+w$. For the packed
advice, one-hot selection of each complete record costs
at most the size of its table plus routing. In the
larger record even a scan of the entire $O(m^{.95})$
digit string per band costs $O(m^{1.74}L)$.
The $O(1+m/b)$ exact calls have only earlier answer
dependencies. All turns, choices and cutoffs can be
given defaults outside the guards. The PA name and
digit tests of the pooled proof use the same final
answer and universal positions. They do not require
the representative argument to be reproduced in PA.
As before its role is to justify the actual propositional
implications of the bit laws on guarded inputs.

This proves the claimed one-row price. The [neighbor-pattern construction](TRIE-FORK-OFFSETS.md)
supplies all simultaneous literal jobs at $O(m^{7/4}L^5)$ units.
In the [aligned assembly](SIGNED-SUFFIX-BOUND.md#3-from-the-jobs-to-a-proof-length-estimate)
the written charge is therefore
\[
 O(m^{1.79}L^3+m^{1.75}L^6)=O(m^{1.79}L^3).
\]
Using $m=\Theta((k+2)/\log(k+4))$ gives the uniform written
bound $F(k,n)=O((k+2)^{179/100}\log^{121/100}(k+4))$ under
the same aligned PA assumptions. The joint lower
comparison remains separate.

## 4. Checks

Run `python -B verify_representative_descents.py`. This
checks both exact origins using separate zero-correction
stopping calls for the test, comparing the result with
the full-word oracle. It exercised 100 identities including
27 different origins, 28 later stops and 1,556 shifted sums.
An independent AI audit checked the arithmetic charges,
choice of representatives and origin recovery.
The circuit in §3 uses a saved turn mask rather than
redoing a representative prefix. The common digit and
adaptive checks are in `verify_pooled_path_checks.py`.
These finite tests do not implement the fast rank
algorithm, establish the complexity estimate or compile PA.
