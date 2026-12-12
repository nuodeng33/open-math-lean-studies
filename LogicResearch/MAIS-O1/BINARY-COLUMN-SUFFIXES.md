# O1 — binary column selection in aligned suffixes

Use [independent suffix pairs](INDEPENDENT-SUFFIX-PAIRS.md#1-the-circuit-problem).
The distinction between *arbitrary* static cuts and cuts
with a *joint addition graph* matters for the value output,
even with no flips and one inactive side.

## 1. One binary word for all rows

Let $n\ge1$. Label positions by an input index $i\in[1,n]$
and a payload. Write $a_i$ for payload one, $b_i$ for
payload zero, both activated by the same bit $z_i$. Let
$-$ be a never-active blank. Use no flips. Define
\[
      U_0=\epsilon,\qquad
      U_i=U_{i-1}\,a_i\,(-)^{n-i}\,U_{i-1}\,b_i .
\]
All blank powers through $n$ and all $U_i$ take $O(n)$
ordinary concatenation rules. We have
$|U_i|=n2^i-(n-i)$. In $U_n$ use blocks of length $n$,
numbered $t=0,\ldots,2^n-1$.

**Block identity.** Slot $i$ (one-based) of block $t$ is
blank unless $2^{i-1}$ divides $t+1$. In that case it
contains $a_i$ when bit $i$ of $t$ is zero, $b_i$ when
that bit is one, numbering bits from the least significant
at one. Indeed $U_i$ gives the first $2^i$ blocks using
only slots through $i$, omitting the last $n-i$ blank
positions. Combining two such half words fills slot $i$
of the final block of each half with the indicated letter.
Earlier slot patterns repeat with period dividing the
half length. This proves both identities by induction.

Starting at the beginning of block $t$, the first event
of each label $i$ is in block
\[
            e_i(t)=2^{i-1}\left(\left\lfloor
                  t/2^{i-1}\right\rfloor+1\right)-1 .
\]
This is the end of the group containing $t$ on which
bit $i$ is constant. The indices $e_i(t)$ are nondecreasing
in $i$ by nesting, and ties occur in increasing slot
order. Hence the first occurrences are in increasing
label order. In particular for $0\le y<2^n$ the suffix
of length $n(y+1)$ starts at block $2^n-1-y$ and has
first payloads precisely the bits of $y$ in increasing
order. The bit complement explains the payload convention.

## 2. What arbitrary cuts can encode

Allow arbitrary static prefix cuts charged as a single
rule regardless of their numerical description. Use the
one common first root $U_n$ and a blank second root of
the same length obtained by doubling. Given any ordered
$n\times n$ Boolean matrix, let $y_r$ have its row $r$
as bits, least significant first. Give job $r$ the common
first root and the blank root truncated to $n(y_r+1)$.
This takes $O(n)$ rules, labels and jobs. On the one-hot
input $z_i=1$ the vector of values is column $i$ of
the matrix. Every nonempty mask gives a hit in every
job and selects the column of its least active index.
The empty mask gives zero hits and values.

Thus the arbitrary-cut variant has worst-case circuit
size $\Omega(n^2/\log(n+2))$, even just for values
on one-hot inputs. The $2^{n^2}$ ordered matrices give
pairwise different vectors of functions on those inputs.
Over a fixed bounded-fan-in Boolean basis with unrestricted
fan-out, $s$ gates and $n$ named outputs have at most
$2^{O((s+n)\log(s+n+2))}$ descriptions. List each gate
in topological order with its predecessor indices, then
list the output indices. Comparing counts proves the
claim. The common hit flags alone carry none of this
information, consistently with the
[interval OR bound](STATIC-INTERVAL-UNIONS.md).

## 3. Positive reduction with charged cuts

Now take $q$ static ordered integers $0\le y_r<2^n$
given jointly by $g$ addition nodes from zero and one,
allowing outputs $y_r=A_r-B_r$ with nonnegative parts.
Signed additions or differences can equally be propagated
as pairs using a constant number of additions per node.
Let $m=n+q+g$. A circuit is to output the selected column
of these binary rows on a **common** one-hot input,
or on an arbitrary mask select its least active index
and give zero on the empty mask.

Both versions have size at most $S(cm)+O(m)$ for an
absolute constant $c$. Indeed the cuts $n(y_r+1)$
of §2 have a joint signed addition graph of size $O(m)$.
Build $n$ from one, replace the one of the original
graph by $n$ to scale all outputs, then add $n$ to
each requested scaled difference. The other cuts are
ordinary full lengths supplied by the concatenation
recurrences. All requested cuts are legal by the range
promise. The same one-hot problem also gives the
arbitrary-mask version with $O(m)$ additional gates
by forming the first-active one-hot mask with prefix
ORs and gating all outputs off on the empty mask.

In fact **no proper cuts** are needed if the first root
may vary. For row $r$ use the two whole words
\[
       U_n\,(-)^{nB_r}, \qquad (-)^{n(A_r+1)} .
\]
Their length difference is $n(2^n-1-y_r)\ge0$. This
skips exactly the required prefix of $U_n$ in the first
word. The appended blanks cannot affect the answer.
All blank words are available by interpreting zero as
the empty word, one as $n$ blanks, and addition as
concatenation. This works even when the positive and
negative parts greatly exceed $2^n$.

There is **no counting lower bound here** of the order
in §2. The jointly described matrices have at most
$2^{O(m\log(m+2))}$ descriptions by the same predecessor
count. In fact this common-column task admits a direct
$O(m^{3/2})$ circuit. Partition the digits into blocks
of $\lceil\sqrt m\rceil$ bits. Store one incoming
carry per addition at every block boundary, and one borrow
per final subtraction there. Select the block of the
common input column, route its incoming bits to the
gates, and recompute that block only in topological
order. The $O(m)$ selections among $O(\sqrt m)$ bits,
the local arithmetic and fetching the desired offset
all fit the bound using a common one-hot decoder.
The reductions describe what is encoded, with no
hardness claim for jointly generated rows.

### A bounded number of different requests

Even if row $r$ can request its own dynamic column $k_r$,
under a promise of at most $d$ distinct columns,
$1\le d\le m$, the same arithmetic gives
\[
             O(m^{3/2}\sqrt d\,\log^2(m+2))
\]
gates. It suffices to promise at most $d$ different
**blocks** at width $b=\lceil\sqrt{m/d}\rceil$, with
different requested offsets allowed inside each block.

To see this, sort all requests by block index, flag
the first at each new index, and sort the flagged records
first. Keep $d$ slots padding with dummy requests for
block zero as needed. Use [joint reads](INTERVAL-RANK-ROUTING.md#3-retrieving-local-ranks-jointly)
on $O(1+m/b)$ sources of $O(m)$ bits each, one source
per block holding all incoming carries and borrows.
This costs $O((m^2/b+md)\log^2(m+2))$, including the
preliminary sorts. Run the block calculation in each
slot. For each row use its original requested block to
select the matching slot and its offset to select a bit.
One can scan all slots in parallel for the row and take
the OR of matching values. Duplicated dummy slots at zero
give identical values there. The evaluations and scans
cost $O(dm(b+\log(m+2)))$ and fit the claim. Arbitrary
heterogeneous indices can exhaust the block count, so
this gives no general fixed power saving for those indices.

## 4. Realizing the columns at actual formula joins

The same digits occur in both syntax functions
[$C_F,C_B$](CIRCUIT-INTERFACE-CONVERSION.md#1-parameters-and-statement).
Here we use their fully parenthesized prefix grammar
with a common closing token at each pending node,
unary universal binding and negation, and binary
implication. We construct grammatical fields and specify
the concatenation joins giving the requested $W$ labels.
These reductions to the tree functions imply no
lower bounds on shortest proofs or on $F$.

For free occurrence choose distinct names $x_i$ and put
$E_i=(x_i=0)$. Use the following one-hole contexts as
the letters, from the outside in.
\[
       a_i:\ (E_i\to\Box),\qquad
       b_i:\ \forall x_i\,\Box,\qquad
       -:\ \neg\Box .
\]
Here $\Box$ denotes a hole only. Each context leaves
one pending opening, since the left child, when present,
is complete. On the queried name $x_j$ the first context
sets the free bit to one if $i=j$, the second sets it
to zero if $i=j$, and otherwise both pass it unchanged.
Blanks pass it too. Thus the earliest $j$ controls the
answer. This uses the actual free occurrences in the
left children, without treating them as independent
inputs.

For Boolean evaluation use a separate grammar. Let
$E_*=(0=0)$, $T=(E_*\to E_*)$. In the common assignment
to propositional atoms give $E_i$ the bit $\neg z_i$,
and give $E_*$ any bit. Use
\[
  a_i:\ (E_i\to\neg\neg\Box),\qquad
  b_i:\ \neg(E_i\to\neg\Box),\qquad
  -:\ (T\to\neg\neg\Box).
\]
Each leaves three pending openings. The maps on the inner
bit $v$ are $z_i\lor v$, $\neg z_i\land v$ and $v$,
respectively. The first active letter therefore decides
the value with the specified payload. These are ordinary
propositional evaluations, including the arbitrary value
of the equality atom $E_*$. No arithmetic truth of an
equality is used.

Here is the packing detail ensuring that each target
is a whole new tree at a join. Set $d=1$ for free
occurrence and $d=3$ for Boolean evaluation, and put
$P=\sum_{s=1}^q A_s$. Write the opening parts of the
contexts for the word
\[
          (-)^{nP}\,U_n\,(-)^{nB_r}
\]
followed by the opening part of one extra negation
and a complete base formula, $E_*$ for free occurrence
and $T$ for Boolean evaluation. Join this left fragment
to exactly $dn(A_r+1)+1$ closing tokens. The extra
negation supplies a separate final node with the base
child. It gives a false inner value in the Boolean case.
The joined closings leave
\[
      dn\left((P-A_r)+(2^n-1)+B_r\right)
\]
pending openings. Equivalently they skip the initial
padding and exactly $n(2^n-1-y_r)$ original letter
contexts. The outermost newly matched tree $W_r$
therefore starts at the desired block boundary and
contains the whole remaining suffix. By the preceding
maps, its free bit gives the selected column on a
one-hot name, and in the other construction its ordinary
Boolean bit gives the priority column on every mask.

Append the remaining closes to finish the field. Their
counts have a shared **nonnegative** addition grammar.
Use prefix and suffix sums of the $A_s$ to obtain all
$P-A_r$, and construct $2^n-1$ by repeated doubling
and adding one. Interpret units as $dn$ closes.
Blank contexts for the left padding use the same sums
in a separate copy interpreted as words. All counts,
fields, and marked joins together use $O(m)$ ordinary
rules. The fixed context spellings and $O(n)$ distinct
short names fit $O(m\log(m+2))$ written symbols under
the stated spelling conventions. For a single field,
combine the completed formulas by implications into a
formula $H$, optionally bind the names outside it,
and use two copies of the result as antecedent and
consequent of a tautology. Keep the specified internal
joins. Selecting their outputs and assigning the atom
or name inputs requires at most $O(m)$ extra gates.
No claim is made that every spelling of that tautology
must retain these joins.

## 5. Finite checks

[The replay](verify_binary_column_suffixes.py) checks
the binary construction against literal scans and the
one-hot and priority outputs. It also evaluates the
context maps via their individual syntax operations,
checks the closure counts with jointly generated signed
rows and tests long words by recursive access.
Running `python -B verify_binary_column_suffixes.py`
passed all 87,380 literal suffix-mask comparisons for
widths one through eight, 21,844 signed digit checks
up to width 127 (including the carry method), 642
free-name outputs and 10,920 Boolean comparisons.
This is a combinatorial check. It does not emit
literal proof files or verify an asymptotic lower
bound by computation.
