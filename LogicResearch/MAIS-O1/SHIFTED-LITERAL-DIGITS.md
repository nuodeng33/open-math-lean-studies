# O1 — independent digit requests from five shifted letter queries

Use the [literal formula interface](LITERAL-PAIR-FORMULAS.md).
The task isolated by [binary column selection](BINARY-COLUMN-SUFFIXES.md)
admits a power saving in this model even if **each row
independently requests a different column**. A bounded
number of different requested blocks is no longer needed.

There are $q$ static rows $0\le y_j<2^n$, presented as
$y_j=A_j-B_j$ with nonnegative parts in a joint addition
graph from zero and one. General signed addition and
subtraction nodes can first be replaced by nonnegative
pairs with constant overhead. Write $g$ for the number
of graph nodes and $m=g+n+q+2$. The input is a list of
independently chosen binary indices $0\le k_j<n$. The
output for row $j$ is bit $k_j$ of $y_j$, least significant
bit indexed by zero.

**Theorem.** These outputs have literal formulas and a
bounded number of ordinary gate layers of total size
$O(m^{3/2})$ in the finite-slot units of the cited interface,
including the proof of totality of their bit graph.
With identifier charges this costs $O(m^{3/2}\log(m+2))$
written symbols. Their use as outputs of a PA computation
still requires the one-row arithmetic verification when
semantic identification is needed. In the earlier
application this verification uses the original arithmetic
rows, not an arithmetic proof of the construction below.

There is no new bounded-fan-in circuit bound asserted for
this heterogeneous problem. Each output formula may be
exponentially long **after** expanding the literal string
abbreviations. The saving uses the specified Enderton
calculus.

## 1. A Boolean letter table read by additive shifts

Let $W$ be a static binary word of length $N$ in an
ordinary concatenation grammar. Suppose queries indexed
by $e$ have nonnegative offsets $A_e,B_e$ in a common
addition graph, and a template reference $\ell(e)$.
A template is an ordinary word of length $P_\ell$
with exactly one active marker at position $p_\ell$ under
each allowed input. All its event tests are earlier bits
or constants. Different queries may share templates.
Assume
\[
                    0\le A_e-B_e+p_{\ell(e)}<N.              \tag{1}
\]
Jointly, the bits $W[A_e-B_e+p_{\ell(e)}]$ cost only
a constant times the sum of the grammar sizes, addition
node count, number of templates and number of queries,
in units, including the output slots.

For the first word form the flip string
$D_i=W[i]\mathbin{\mathrm{XOR}}W[i+1]$ with a zero
sentinel after $W$, no activations. For each nonempty
grammar node keep two images according to the possible
next bit after its last letter. At a join the right image
inherits that bit and the left image uses the first bit
of the right child. Empty children can be skipped. This
gives linear grammar size. Denote a blank with no event
and no flip by a dash. The two complete words are
\[
  (-)^{B_e}\ D\ (-)^{A_e}\ (-)^{P_\ell},
  \qquad
  (-)^{A_e}\ \mathrm{template}_\ell\ (-)^{B_e}\ (-)^N .
\]
The blank powers of the offsets follow the addition graph.
The template and table lengths follow the corresponding
grammars with one blank per letter. Thus no complements
of exponential lengths have to be spelled separately.

The two lengths agree. Set the marker payload to $W[0]$.
Its match is at $A_e+p_\ell$, in the first word's flip
segment by (1). The strict prefix XOR there telescopes
to $W[0]\mathbin{\mathrm{XOR}} W[A_e-B_e+p_\ell]$.
The [paired literal construction](LITERAL-PAIR-FORMULAS.md#3-paired-decision-formulas)
therefore supplies the requested bit. Neither $p_\ell$
nor the offsets have to be written in binary per query.

## 2. Reading a digit using the same table for every scale

Let $T(u)$ be the parity of the sum of binary digits
of $u\ge0$. The words of length $2^d$ starting at zero
and their complements have a joint two-rule doubling
construction per level, since
$T(2^d+x)=1-T(x)$ for $0\le x<2^d$.

For $Y\ge0,r\ge0$, consider the five bits
\[
                      T(Y+t2^r),\qquad 0\le t\le4 .          \tag{2}
\]
These are the consecutive values at $\lfloor Y/2^r\rfloor+t$
possibly complemented by a common bit, the parity of
the low $r$ digits. Among five consecutive values there
is an adjacent equal pair. In fact $T(2a)=T(a)$ and
$T(2a+1)=1-T(a)$, so three consecutive values cannot
all agree. An alternating factor of length five would
give such a triple on taking every other value and
halving its index. Every equal pair starts at an odd
index, and simultaneous complementation preserves these
tests. Consequently an equal pair at offset $t$ gives
\[
                     \mathrm{bit}_r(Y)=1-(t\bmod 2).
\]
A bounded Boolean expression performs this test. This
is the same synchronization at scale one used in
[the cut obstruction](TIGHT-JOINT-CUT-OBSTRUCTION.md#2-a-short-binary-word-with-widely-separated-phases).

## 3. Shifting the graph instead of copying selector words

Let $h$ be the least power of two at least $\sqrt m$
and write $k_j=b_j h+r_j$, $0\le r_j<h$. For each static
block $b=0,\ldots,\lceil n/h\rceil-1$, put $u=bh$.
For every node of value $x$ supply the shifted value
$\lfloor x/2^u\rfloor$ by a copy of the addition graph.
At a sum $x=y+z$ add the two shifted values and the
**one static carry**
\[
                    \mathbf1_{\{(y\bmod 2^u)+(z\bmod 2^u)
                                                 \ge 2^u\}} .
\]
The shifted unit is zero unless $u=0$. In row $j$ supply
\[
 A_{jb}=\lfloor A_j/2^u\rfloor,\quad
 B_{jb}=\lfloor B_j/2^u\rfloor+
              \mathbf1_{\{A_j\bmod 2^u<B_j\bmod 2^u\}} .
\]
These are nonnegative, with difference
$Y_{jb}=\lfloor y_j/2^u\rfloor$. Even enormous cancelling
parts cause no extra bit cost. Each block uses
$O(g+q)$ additions. The external construction chooses
the carries and borrows at the indicated boundaries.

For each row and $t=0,\ldots,4$ supply one template of
length $P=5\cdot 2^h$, with its sole active position
$t2^{r_j}$. For $t=0$ this is a static marker. Otherwise
use $h$ possible positions $t2^r$ in increasing order
with events controlled by the one-hot decoder of $r_j$.
Decoding costs $O(h)$ gates by a binary tree of prefix
tests. The intervening blank words are **shared**. For
successive positions the gap has $t2^r-1$ blanks,
whose next value is twice the preceding one plus one.
The initial gap has length $t$. The trailing gap has
length $(10-t)2^{h-1}-1$ and uses the same recurrence
with another fixed initial value. Thus one row costs
$O(h)$ references, for all $t$ together. These very
same templates are used at **every** block of the row.

Apply §1 with table the initial $N=2^{n+h+4}$ bits of
$T$, queries $(j,b,t)$, offsets $A_{jb},B_{jb}$ and
template $(j,t)$. The range (1) holds even on nonselected
blocks. By §2 the results recover bit $r_j$ of every
$Y_{jb}$. Selecting $b=b_j$ gives precisely bit $k_j$
of $y_j$. The remaining decode and selection cost
$O(q(1+n/h))$ by a binary tree with padding, since
$h$ is a power of two. Out-of-range inputs can have
fixed defaults. The calculations use a fixed number
of stages, one for the decoders, one for the literal
outputs and one for the final gates. Their combined
cost in units is
\[
           O\big((g+q)(1+n/h)+qh+n+h\big)=O(m^{3/2}).
\]
This proves the theorem.

## 4. What this addresses

For the binary-word construction with shared markers
$a_i,b_i$ of color $i$, the independent per-job color
choice in [the color reduction](COLOR-PAIR-REDUCTION.md)
asks for exactly one digit per row. An absent ID adds
just a guard and the usual blank defaults. The proof
above prices these lookups even when every job can
choose a different digit. It also applies to a sequence
of a fixed number of such layers with newly computed
indices. For example a selected digit may depend on
other earlier input tests through ordinary gates.

In the general color problem the marker order, two
first positions and preceding parity are functions of
arbitrary clipped stream grammars. They have not been
reduced to (1) with short shared descriptions. The
argument proves neither an unrestricted saving for
those jobs nor a lower bound for proofs of the target.

## 5. Checks

Independent AI review checked the shifted addition
and borrow construction, synchronization, template
reuse and the literal size interpretation. Run
`python -B verify_shifted_literal_digits.py`.
The [replay](verify_shifted_literal_digits.py) parsed
960 small literal table reads giving 192 digit
recoveries. It also checked 11,940 independently chosen
digit queries on generated graphs up to 513 digits
with 3,005 nonzero carries and 11 nonzero borrows.
Large reads use the direct parity formula. The replay
does not generate PA files or test a size bound by timing.
