# O1 — simultaneous hits in arbitrary static intervals

In the [independent stream model](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem)
let $O(m)$ rules and labels be given. One input bit per
label controls all its occurrences. Constants are allowed.
A request specifies a static root $X$ and a static interval
$[p,q)$ in it. Its answer is the OR of all activations in
$X[p:q]$. One root may occur with many different intervals.

**Theorem.** For $m\le Q\le m^2$, all $Q$ answers together
have a nonuniform bounded-fan-in Boolean circuit of size
\[
                O(m^{4/3}Q^{1/3}\log(m+2)).                  \tag{1}
\]
Pad fewer requests to $m$. Thus $O(m)$ arbitrary intervals
cost $O(m^{5/3}\log(m+2))$. Neither physical lengths,
starting-path lengths nor counts of repeated occurrences
enter (1). The cuts need no joint addition grammar for
this circuit estimate.

## 1. Two orders of occurrence

At a rule $i$ joining $X_{a_i}[:L_i]X_{b_i}$ on the
path to $p$ of a nonempty request let $o_i$ denote the
absolute origin and $e_i$ the exclusive surviving end,
initially $0,q$. Write $B_i=o_i+L_i$. If $p\ge B_i$,
descend right with origin $B_i$ and unchanged end.
Otherwise descend left with unchanged origin and end
$\min(e_i,B_i)$. A [contributing turn](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns)
has $p<B_i<e_i$ and sets aside $[B_i,e_i)$, a prefix
of $X_{b_i}$. These pieces occur in reverse traversal
order after the letter at $p$ with no gaps.

Fix $1\le s\le m$. Select $O((m/s)\log(m+2))$ join
indices meeting the first $s$ **contributing** turns
from the root in every path with at least $s$ of them.
The indices on one path are distinct. Sample at rate
$\min(1,5\ln(m+2)/s)$, use a union bound over at most
$m^2$ requests and allow twice the expected size.
Stop at the first selected contributing turn if any.
Keep all the set-aside prefixes through this turn,
inclusive.

Exactly the following part is still needed at the stop:
\[
               X[p:B_i]=X_{a_i}[L_i-(B_i-p):L_i].           \tag{2}
\]
Indeed $o_i\le p$ and the strict inequality $B_i<e_i$
means that the entire left prefix survived. Thus all
residual requests at $i$ are **suffixes of one fixed
word** $X_{a_i}[:L_i]$. It is important to end this
word at the cut even when the child is longer. With
no stop fewer than $s$ contributions were made and only
the letter at $p$ remains. Empty requests use zero.

At each selected join list the distinct labels of this
fixed word in order of **last** occurrence from right
to left. Compute cumulative ORs along the list including
the empty OR. The labels of (2) form an initial segment
so one static wire suffices per residual request. This
costs $O(m)$ per selected join in total.

For the $O(Qs)$ prefixes use the [sampled prefix bound](PREFIX-UNION-DECISIONS.md#1-a-circuit-lemma-with-dependencies).
Take a second sample on paths to the final letters of
these prefixes and to the original left cuts. A rank by
**first** occurrence costs $O(m)$ per sampled rule.
With stride $t$ each comparison inspects at most $t$
turns before a rank comparison or a leaf. Use the
original cuts first, in topological order to establish
whole-rule hits and branches, then the requested prefixes.
With $t=\max(1,\lceil m/\sqrt{m+Qs}\rceil)$ this costs
$O(m\sqrt{m+Qs}\log(m+2))$ for $Qs=O(m^2)$, including
the $O(Qs)$ output unions. The combined cost is
\[
               O((m^2/s+m\sqrt{m+Qs})\log(m+2)).
\]
Taking $s=\lceil(m^2/Q)^{1/3}\rceil$ proves (1).

## 2. Removing starting-path costs from the run criterion

In the [nonrecursive proof reduction](INDEPENDENT-SUFFIX-PAIRS.md)
form the priority list for each aligned job. Apply the
first-side parity strictly before each event and give
the first side priority on ties. Keep only the first
event of each label and split the list into maximal
runs of common corrected result. For $r$ total runs
over the required batches, the joint hit and value
circuits cost at most
\[
                O(m^{4/3}(m+r)^{1/3}\log(m+2)).              \tag{3}
\]

Indeed, for each run take both prefixes **of the aligned
suffixes** through its final event in the original order.
For a first-side event at coordinate $x$, include $x$ on
that side and stop just before $x$ on the other. For a
second-side event include $x$ on both sides. These are
arbitrary static intervals of the original roots. A
prefix pair hits if and only if some label through that
run is active, since deleting later copies did not change
its label union. Use the first successful run's constant
result. On a miss use the whole static parity. This proves
(3) by (1), with padding and constant factors if needed.

Under the same finite-slot and aligned coding assumptions,
writing $L=\log_2(m+2)$, this gives
\[
 F(k,n)=O\big(m^{79/40}L^3+m^{4/3}(m+r)^{1/3}L^2\big)        \tag{4}
\]
when the indicated bound on $r$ is uniform over the chosen
witnesses. For one particular witness it bounds the resulting
proof of its target. Thus $r=O(m^{77/40})$ suffices for
the first term alone. More generally $r=O(m^{2-\xi})$
gives a fixed power saving for any fixed $\xi>0$. This
removes the starting-path charge from the earlier
[run criterion](PREFIX-UNION-DECISIONS.md#3-charging-the-cuts-only-once-per-interval).
That earlier bound remains useful for cheap prefix covers.
All circuit choices only fix wiring. The PA verification
still tests one original row on arbitrary candidate bits.

A flag does not locate a winner. In particular (1) alone
does not return the first active label, its preceding
parity or its relative order against another stream.
The [alternating example](SPARSE-EVENT-DIFFERENCES.md#4-consequences-and-examples)
can have quadratically many runs. The unrestricted
conversion and the joint asymptotic of O1 remain open.

## 3. Checks

Independent AI review checked (2), both sampling costs
and the choice of $s$. Run
`python -B verify_static_interval_unions.py`. The
[replay](verify_static_interval_unions.py) uses all intervals
on 24 small grammars, including empty intervals, all 16
input masks and nested truncations. It compares 1,230,960
answers with literal scans, using 58,345 suffix references
including 11,740 with strict left cuts. This checks finite
instances and does not generate arithmetic proofs.
