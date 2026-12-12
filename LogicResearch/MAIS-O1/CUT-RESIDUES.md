# O1 — turning signed lengths into blank runs by cutting the addition graph

Use [the comparison for two clipped masters](CLIPPED-EXIT-ORDER.md).
A signed addition graph has constants zero and one,
binary addition and subtraction, and no other arithmetic.
Static branches such as the true operand of a minimum
can use aliases. A nonnegative graph permits additions
only. The latter type is needed to spell actual runs of
blanks. This note gives a conversion that permits arbitrary
cancellation, including between exponentially larger
quantities. It charges a property of the arithmetic graph
rather than its output ratios.

Let $m\ge2$ bound the signed graph size including its
outputs. Choose a set $R$ of $r$ vertices. When counting
expansions treat each member of $R$ as an independent
leaf. Give all leaves count one, and each other node
the **sum** of its two operand counts, even for a
subtraction and even for two identical inputs. Suppose
every count is at most $2^d$, where $d\ge0$ is integral.
For instance it suffices to have depth at most $d$
after this cut, but long chains with slow count growth
are also allowed. The **values** assigned to $R$ are
their actual original signed values.

**Arithmetic theorem.** All the nonnegative outputs
have a joint addition-only graph of size
\[
                     O(m(r+d+\sqrt m)).                       \tag{1}
\]
A more flexible estimate allows extra outputs given as
sums or differences of up to $m$ of the original vertices
with repetitions and independent signs, in total $q$
extra outputs with $s$ terms altogether. Assume the
extra outputs are nonnegative. For any $1\le t\le m$
the original and extra outputs together cost at most
\[
 O\left(m(r+d+\sqrt m)+(m+s+q)\lceil m/t\rceil
                       +q(d+\log(m+2)+t)\right).               \tag{2}
\]
Only nonuniform graph size is asserted.

**Application.** If the joint signed length data in
the suffix problem allow $r+d=O(m^{1-\delta})$ with
fixed $0<\delta\le1/2$, all suffix answers, including
order, ties and arbitrary first-side flips with both
masters internally clipped, cost
\[
                 O(m^{2-\delta/8}\log^5(m+2))                 \tag{3}
\]
literal proof units. Neither the job paths nor the
cut paths need any further regularity.

## 1. Positive and negative residues with controlled growth

Set $D=d+\lceil\log_2(m+1)\rceil$. All values in the
original graph have absolute value at most $2^m$ by
doubling. An extra sum is bounded by $m2^m$, so all
targets have at most $3m$ bits. Choose a width $t$.
Supply ordinary powers of two through $3m$ jointly.
For each cut vertex store the ordinary binary digits
of the magnitude of its value. The following **numbers**
for all exponents $e=0,t,2t,\ldots\le3m$ are available
by nonnegative additions in $O(m)$ operations per cut
vertex:
\[
            x_e=|x|\bmod 2^e,\qquad 2^e-x_e .
\]
The first is a cumulative sum over the low set bits.
The second is one plus the cumulative sum on the low
unset bits. Build the two prefix chains once, not once
per exponent. At a negative cut vertex swap the two
channels, giving representatives of $x,-x$ modulo
$2^e$. Zero can use zero on both channels. The same
construction for zero and one is shared globally.

For each positive $e$ evaluate the cut graph on these
two channels, adding the channels separately at a sum
and swapping the two channels of the second operand
at a difference before adding. Do **not** reduce after
any operation. This is an addition-only graph of
$O(m)$ operations for the exponent. Each output
channel on vertex $v$ has the required residue and
lies between zero and $2^e$ times the expansion count
of $v$, by induction. To evaluate an extra signed sum
use the corresponding channel of each term. Thus for
any target $y$ we have a nonnegative representative
$z_e$ satisfying
\[
                   z_e\equiv y\pmod {2^e},\qquad
                   z_e\le 2^{e+D}.                           \tag{4}
\]
For $e=0$ use $z_0=0$ outright. In particular no
nonnegative expression for a small difference of
two large original operands has been presumed.

## 2. Completing the high bits

A zero output needs no further work. If $y>0$ has
binary length $l$, take
\[
         e=t\left\lfloor\frac{\max(0,l-1-D)}{t}\right\rfloor.
\]
For $e>0$, (4) gives $z_e\le 2^{l-1}\le y$. This
inequality also holds at $e=0$ by the special zero
choice. Now $y-z_e$ is a nonnegative multiple of
$2^e$ of bit length at most $l$. Supply it **directly**
by adding a subset of the shared powers at indices
$e,\ldots,l-1$. Their number is at most $D+t+1$.
The external wiring chooses those powers. No graph
operation subtracts $z_e$ from $y$. Add $z_e$ to this
correction to give the exact integer $y$.

For the original outputs choose $t=\lceil\sqrt m\rceil$.
The price is $O(m+mr+m\lceil m/t\rceil+m(D+t))$,
proving (1). For additional sums repeat the residue
pass with their own $t$, using $O(m+s+q)$ operations
per exponent. Reuse the same cut-vertex prefix chains.
Pay the high correction only for these $q$ outputs.
This proves (2). Using just one common width for
both batches could needlessly multiply the number
of original outputs by a large width.

## 3. Applying two different widths inside a layer

Use the layer length cost $h_g$ of
[the strided table theorem](STRIDED-PATHS.md#4-conditions-on-the-length-data).
The signed graph here includes the true lengths and
cuts, as in that theorem. Set
\[
        b=\lceil m^{1-\delta/2}\rceil,\qquad
                       t=\lceil m^{1-\delta/4}\rceil .
\]
There are $O(m/b)$ layers. For one layer include all
original nonnegative outputs and make one extra request
per cut in this layer. The additional length of an exit
is the starting cut minus the sum of cuts at right
turns on its boundary path **within the layer**.
If there is no exit no request is needed. Thus there
are $q=O(b)$ requests with $s=O(b^2)$ terms. Each uses
at most $m$ original terms because the indices on the
path are distinct, strictly below the starting join.
No output of another such request is needed to define
these sums.

Apply (2) afresh to this layer. Even charging the
original graph anew in every layer, the sum of all
$h_g$ is bounded by a constant times
\[
  (m/b)\left[m(r+d+\sqrt m)+(m+b^2)m/t
                               +b(d+\log(m+2)+t)\right]
                  =O(m^{2-\delta/4}).
\]
In fact the repeated original term is $O(m^{2-\delta/2})$.
The extra terms include $m^2 b/t$ and $mt$, both of
order $m^{2-\delta/4}$. This also covers $mb+m^2/b$.
In the [two-master proof](CLIPPED-EXIT-ORDER.md#5-prices-and-scope)
take the number of first-side groups of order
$m^{\delta/8}$. The price for the first-code
dictionaries and the repeated strided calls is
$O(m^{2-\delta/8}\log^5(m+2))$. The other term
$m^{19/10}$ is smaller. This proves (3).

In the aligned application this hypothesis is required
on the signed graph of the actual batches, including
any altered lengths used for boundary and adjacent
letters. If it holds, the written charge including
one-row verification under the
[earlier implementation assumptions](INDEPENDENT-SUFFIX-PAIRS.md#4-assembly-and-scope)
becomes
\[
  O\big(m^{79/40}L^3 + m^{2-\delta/8} L^6\big),\qquad
                             L=\lceil\log_2(m+2)\rceil .
\]
This calculation does not assert the hypothesis for
every shortest proof.

## 4. A criterion on the index spans

A simple sufficient condition uses just the static
arithmetic DAG. Give the nodes a topological numbering
and let $M$ be the sum of the absolute index differences
of its edges, with copies counted. For any integer
$1\le u\le m$ partition the indices into consecutive
blocks of length $u$ with a common shift modulo $u$.
A random shift separates the two endpoints of each
edge with probability at most its index span divided
by $u$. Choose one with at most $M/u$ crossing edges
and include their **lower** endpoints in $R$. Each
uncut dependency path now remains in its starting
block until its last step, so $d\le u$. Taking $u$
of order $\sqrt{M+1}$ (capped at $m$) gives
$r+d=O(\sqrt{M+1})$. For $M=O(m^{2-\xi})$ with
$0<\xi\le1$ this gives (3) with $\delta=\xi/2$.
One may also first mark any exceptional set of vertices
and apply the span estimate to the graph with those
vertices and incident edges omitted, adding their
number to $r$ and allowing the final edge to a marked
vertex. Thus even quadratic span from a few shared
operands is harmless.

For example repeatedly double a value to high bit
length, then take many differences between that
anchor plus various offsets and the same anchor.
All those differences can have exponentially small
relative slack. A topological numbering with bounded
ordinary local spans outside the anchor, or the direct
expansion-count test, can still meet the criterion.
The theorem also allows negative intermediate values.
It leaves open the cost for general signed graphs
with no such decomposition and the sharp joint growth
of $F(k,n)$.

## 5. Finite verification

Run `python -B verify_cut_residues.py`. It checks the
shifted block cuts, all lifted channels and construction
of the high correction by actual nonnegative additions.
There were 15,075 outputs including 1,504 cases with
an operand of absolute value greater than $2^{50}(y+1)$
for target $y$. In 7,253 cases a positive-modulus
lift already contained a whole extra period. No PA file
is generated by this arithmetic test.
