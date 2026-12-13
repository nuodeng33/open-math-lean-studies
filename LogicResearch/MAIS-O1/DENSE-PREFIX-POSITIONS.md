# O1 — shared first positions in dense clipped prefixes

In the [independent suffix setting](INDEPENDENT-SUFFIX-PAIRS.md)
write $Y_i=Y_{a_i}[:L_i]Y_{b_i}$ with children first. Let
$m\ge2$ bound the numbers of rules, labels, jobs and nodes of
the signed addition graph of lengths and cuts up to constant
factors. Write $L=\lceil\log_2(m+2)\rceil$. Use the
[contributing-turn decomposition](INTERVAL-RANK-ROUTING.md#1-a-decomposition-indexed-by-consecutive-contributing-turns)
of each nonempty interval from its starting position $p$.
As usual ignore blanks and include a common always-active
label when needed. A label is **fresh** in a piece of a job
if it occurs in the piece and was absent from the entire
preceding part of that job, including the initial letter.

Fix integers $1\le T\le A\le m$ and $1\le U\le m$. Retain
any collection of incidences in which the piece at turn $k$
has a next larger contributor $h$ with $h-k\le A$, and has
at most $U$ fresh labels. Call $(k,h)$ used if such an
incidence is retained. For each used pair take the union
of the fresh labels of its retained incidences. We want
the first position of each such label in $Y_{b_k}$.

**Theorem.** All these positions have a joint signed
addition graph of size
\[
     O\left(mA(1+U)+m\sqrt{m+Q}\,L^2\right),\qquad
     Q=mU\left(T+A/T\right).                         \tag{1}
\]
A first position is zero-based. The graph can output the
offset for every triple separately. Its only initial
arithmetic data are the given cuts and lengths, zero and
one. Selection of occurrences and other wiring is external.

In particular for $A=U=b^{13},\ T=b^6$ with $b$ a power
of two of order $m^{1/50}$, we have $Q=O(b^{70})$.
The size in (1) is $O(b^{85}L^2)$, below $b^{87}$ up
to logarithms. A direct use of the first-position bound
on $O(mAU)=O(b^{76})$ triples would give $O(b^{88}L^2)$.

## 1. The two inclusions used for sharing

At $(k,h)$ the piece is a fixed prefix of $Y_{b_k}$ by
the consecutive-turn lemma. The preceding part is a suffix
of the fixed retained left word $P_k=Y_{a_k}[:L_k]$.
Consequently the fresh sets for this pair are nested.
Their union on the retained incidences has size at most $U$.
Order the labels in the piece by increasing last occurrence
in $P_k$, with absent labels first and any fixed tie order.
The fresh sets are initial segments of this order.

For each $h$ follow the path in $Y_{a_h}$ to $L_h-1$
through the slots $h-1,\ldots,h-A$, stopping if it leaves
the range or reaches a terminal. A used $k$ is a right turn
of this path. Only $h$ with nonempty retained left word
is needed. Take all coordinates relative to $Y_{a_h}$.
At each right turn $k$ let $o^h_k$ be the beginning of the
occurrence of its right child. These origins are supplied
jointly by adding $L_i$ at the right turns and leaving the
coordinate unchanged at the left turns. The piece for
$(k,h)$ is exactly the interval $[o^h_k,L_h)$.
The following two facts do not require a common job for
two different used pairs.

* At a used $(s,h)$ the set $D_{s,h}$ of labels of the
  piece **absent from all of** $P_s$ has size at most $U$.
  Such labels are fresh in every retained incidence there.
* For fixed $k$ and any join $j<k$, at most $U$ labels
  have to be kept from $P_j$ if we count only those
  requested labels whose first occurrence in $Y_{b_k}$
  lies in a **fully included** occurrence of $P_j$
  inside the relevant piece. Indeed, in a witnessing
  incidence the label is absent from the preceding suffix
  of $P_k$. Every label in $P_j$ with earlier last-occurrence
  rank in $P_k$ (using the same tie order) is also absent
  from that suffix, hence is fresh in the piece. Thus the
  requested label lies among the first $U$ of the fixed
  label set of $P_j$ in this order. We ask directly for
  its first position in $Y_{b_k}$. The location of that
  particular occurrence of $P_j$ need not be common to
  different endpoint paths.

## 2. Reducing the list of first-position requests

For a given $h$ divide the $A$ consecutive **rule slots**
$h-1,\ldots,h-A$ into blocks of $T$ slots, clipping the
last block. For every block containing at least one used
turn of the endpoint path select the smallest such index
$s$. Request the positions of its entire union of at
most $U$ labels directly. This costs at most
$mU\lceil A/T\rceil$ requests over all $h$. Assign every
unselected used turn $k$ to the selected turn of its
own block. Thus $0<k-s<T$ regardless of how sparse the
used turns are.

For the remaining triples $(k,h,\lambda)$ take the first
occurrence of $\lambda$ in $[o^h_k,L_h)$. It is also the
first in $Y_{b_k}$. There are two possibilities.

1. It is at or after $o^h_s$. The whole retained left
   piece $P_s$ along this path lies between $o^h_k$ and
   $o^h_s$. The label therefore belongs to $D_{s,h}$.
   Obtain its first position in $Y_{b_s}$ and add
   $o^h_s-o^h_k$. These base requests use only
   $O(mAU/T)$ positions over the selected $(s,h)$.
2. It is before $o^h_s$. On the path from $Y_{b_k}$
   toward the endpoint, the part before $o^h_s$ is the
   concatenation of the retained left pieces $P_j$ of
   the right turns through and including $s$. Thus the
   occurrence belongs to a fully included $P_j$ for some
   $s\le j<k$. Since $k-j<T$, the second fact in §1
   bounds the total number of direct positions needed here
   by $O(mTU)$ across all $k$ and $h$.

The list of base requests now has size $O(Q)$. Use the
[sparse first-position construction](RIGHT-TURN-TABLES.md#3-supplying-the-offset-within-the-winning-piece)
on this list. It samples initial paths to first occurrences,
where the chosen occurrence stays first inside every visited
child, and uses a deletion sweep at each sampled vertex.
Repeated requests may be identified, so at most $O(m^2)$
distinct root-label pairs ever need that construction.
Computing the saved origins takes $O(mA)$ signed additions.
Recover each requested output from a base position and at
most two more operations. There are at most $mAU$ outputs
up to a constant factor by the nested-set bound. This
proves (1).

## 3. Scope and checks

The graph is static. It supplies the offsets used in
[the subset tables](TRIE-FORK-OFFSETS.md), with no dependence
on the activation bits. The number of dynamic columns and
the other costs in a simultaneous proof are separate issues.

Run `python -B verify_dense_prefix_positions.py`. The
[finite check](verify_dense_prefix_positions.py) uses actual
clipped words to test both inclusions, every recovered
offset, the slot distances and the two direct-list bounds. It
does not verify the asymptotic pivot theorem or PA files.
