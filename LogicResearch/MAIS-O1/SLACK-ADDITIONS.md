# O1 — nonnegative padding for a batch of differences

In a [literal word construction](LITERAL-PAIR-FORMULAS.md)
a signed offset can move a read, but a padding length
must be available by actual nonnegative additions.

**Lemma.** Suppose a DAG of $m$ binary additions from zero
and one supplies nonnegative integers. There are $q$
requests $A-B$ for pairs of outputs satisfying
\[
               A-B\ge\delta A,\qquad 0<\delta\le1 .
\]
All differences have a joint **nonnegative** addition
graph of size
\[
           O\left((m+q+1)\log_2((m+2)/\delta)\right).          \tag{1}
\]
Include in $m$ the additions constructing either side of
the differences. In particular sums over many pieces and
inverse-polynomial relative slack are allowed. Interpret
zero as an empty word, one as a blank letter and addition
as concatenation to obtain the actual ordinary padding
grammar. All choices of operands and roundings are external.

## 1. Two rounding recurrences

Take $H=\lceil\log_2(32(m+2)/\delta)\rceil$. At a leaf
of value $x$ put $b=c=x$. At a join $x=y+z$ take
\[
 b_x=\operatorname{down}_H(b_y+b_z),\qquad
 c_x=\operatorname{up}_H(c_y+c_z).
\]
Subscripts denote nodes even if their values coincide.
Round an integer of bit length $d$ to a multiple of
$2^{\max(0,d-H)}$, down or up as indicated. Treat zero
exactly. The relative error on a positive operand is
at most $\alpha=2^{1-H}$. Rounding up to the next power
of two is allowed. At depth at most $m$ the rounded
values satisfy
\[
   (1-\delta/4)x\le (1-\alpha)^m x\le b_x\le x
   \le c_x\le(1+\alpha)^m x\le (1+\delta/4)x .
\]
Use induction and $m\alpha\le\delta/16$.
In particular $b_A\ge c_B$ on all requests since
$(1+\delta/4)(1-\delta)\le1-\delta/4$.

Build the two nonnegative slacks $x-b_x,c_x-x$. At
leaves both vanish. At a join use the sums of the
two corresponding child slacks, plus respectively
\[
           b_y+b_z-b_x,\qquad c_x-c_y-c_z .                   \tag{2}
\]
Both corrections are nonnegative by the recurrence.
Rounding the original exact values independently would
not justify their signs. The final assembly is
\[
                   A-B=(A-b_A)+(b_A-c_B)+(c_B-B).
\]
This requires only the slacks and one more nonnegative
correction between two rounded numbers.

## 2. Constructing the corrections without subtraction

Each rounded number has all its nonzero bits in a
length-$H$ interval. The corrections are nonnegative
signed sums of at most three such numbers. Their binary
spellings can be long, for example a borrow can cross
a long gap. We supply each in $O(H+\log(m+2))$ additions.

All operands and answers use at most $m+5$ bits by
doubling from one and the rounding bounds. First generate
the powers of two in that range. Build a segment tree
on their indices, storing sums at parents, using zero
padding at unused positions. Thus all ones over any
interval of bit positions can be supplied by $O(\log(m+2))$
additions of stored node values. At each height only the
two boundary paths can supply new interior siblings.
The shared tree costs $O(m+1)$ additions.

Scan the signed binary coefficients externally from
low to high. Given carry $a$ and signed column sum
$s$, choose the output bit congruent to $a+s$ modulo
two and next carry $\lfloor(a+s)/2\rfloor$. All carries
have absolute value at most three. Within the union of
at most three length-$H$ intervals, supply each nonzero
output bit by its power of two. There are at most four
gaps. In each, after at most two zero-coefficient columns
the carry is zero or minus one and remains so, giving
only zeros or only ones for the rest of the gap. Use
the segment tree on a run of ones. At the end the carry
is zero by nonnegativity and the width bound. Summing
the selected disjoint parts proves the claimed cost.
There are at most $2m+q$ corrections, proving (1).

For example, if pieces of lengths $P_{v,1},\ldots,P_{v,r}$
are placed in a region of length $K|v|$, with a joint
addition graph for these lengths and their sums and
$\sum_i P_{v,i}\le K|v|/2$, (1) supplies the end
padding in every region together. A copy of a length
graph with unit replaced by a common $K$ can supply the
capacities. The lemma does not bound the spelling cost
of the contents of an arbitrary substring.

Run `python -B verify_slack_additions.py` for an
explicit construction and finite checks of its edges
and output lengths. It rebuilt 4,611 requests and
119,075 addition nodes, including 4,931 input nodes
whose two rounded endpoints differed.
