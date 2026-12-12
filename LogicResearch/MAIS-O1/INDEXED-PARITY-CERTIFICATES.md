# O1 — indexed parity in place of simultaneous cuts

The [sharp cut bound](TIGHT-JOINT-CUT-OBSTRUCTION.md) concerns
the size of explicit witnesses. Here we replace that witness
by an arithmetic question about individual letters. The
arithmetic question is also necessary for one particular
task, proving the **tautology predicate** of a typed spine.
We give linear-size certificates on a class that includes
the sharp examples. Hence the cut lower bound need not be
paid even on those same inputs.

Use the Enderton and PA templates of
[sparse first-event routing](SPARSE-FIRST-EVENT-ROUTING.md)
and the [implicit comparison convention](IMPLICIT-INSTANTIATION-WITNESSES.md).
All notation for words, evaluation, digit strings, lists and
powers refers to fixed finite PA graphs. We charge references,
definitions, tags and premise indices. A unit below is a binary
grammar node or a fixed proof template with boundedly many
references. A total of $m$ units costs $O((m+1)\log(m+2))$
written characters. All bounds below concern classical proof
templates under those conventions.

## 1. A joint letter test

Let $W$ be a binary word given by a concatenation grammar.
Give strictly increasing positions $0\le t_1<\cdots<t_q<|W|$
by the lengths of unselected runs
\[
             g_1=t_1,\qquad g_i=t_i-t_{i-1}-1\quad(i>1).
\]
The nonnegative lengths are outputs of one addition grammar
from zero and one. The last run can also be given. We use
this latter version below, so that
$|W|=q+\sum_{j=1}^{q+1}g_j$. The test asks PA to prove the
true values
\[
                         W[t_i]=b_i\qquad(1\le i\le q) .       \tag{1}
\]
Use leading-marker word codes and closed terms for the additive
counts. Each $t_i$ is obtained from the preceding position and
gap in constant additional units. The statements can equivalently
be packaged in a single graph on an explicit $q$-entry list of
labelled positions. To see this, use singleton records and
prefix joins. Each join has one fixed PA lemma for the predicate
that every listed pair agrees with $W$. Thus joining all the
claims or recovering them by walking back down the list costs
$O(q+1)$ units. The same convention applies to rank lists below.

**Equivalence at linear cost.** The following uniform statements
are equivalent. Here $m$ bounds the number of input rules and
explicit entries. The fixed syntax and side certificates of the
typed input are included in its cost.

* Every joint test (1) has an $O(m+1)$-unit PA proof.
* Every tautological single typed spine of the sparse routing
  note with the specified independent spelling, formation and
  side-evaluation certificates has an $O(m+1)$-unit PA proof
  of the arithmetized propositional tautology predicate.

Only a very special family of spines is needed for necessity.
The statement concerns this recognition predicate. A proof of
unbounded provability of the spine need not give such a proof.
We use no PA soundness principle for extracting truth from a box.

## 2. From letters to the decision list

Use the notation $U,V,N,R,L$ of the sparse routing note.
Mark first occurrences of $R$ labels on $U$ and deferred
labels on $V$ independently by its first-visit construction.
The correctness needed is that the first active label of
each side is marked. On $U$ run a two-state scan tracking the
parity of preceding $N,L$ tokens. Emit this bit at **every**
$L$, giving a binary grammar for $W$. At a marked $R$ keep
its label and preceding parity separately. The final parity
is a state of the scan. The fixed transducer laws and
concatenation proofs have linear total cost.

We detail how to extract lists without cutting $W$. On each
annotated grammar use a weight of one for an $L$ on $U$, one
for each position of $V$, and zero otherwise. At a marked
token record the weight immediately before it. A rule with
no marks stores just its total weight. For any rule store
the weights before its first and after its last mark, excluding
the marks, and its total. At a join inherit or add the outer
weights according as the child on that side has a mark or not.
These are addition circuits. Between the last mark on the left
and the first on the right, if present, the gap is the sum of
the left trailing and right leading weights. The arithmetic proofs also certify
the ordered payloads at the marks.

For clarity on cost, a marked nonterminal occurrence containing
a mark in the first-visit grammar cannot have two occurrences
in the final unfolding: a second visit to the original rule
uses an unmarked copy. Alternatively a maximal chain of joins
having just one marked child can pass on its interior gap list
by reference, and a binary split with two marked children is
used at most once in this first-visit construction. Thus the
whole list of internal gaps, even with explicit payloads,
takes $O(m+1)$ units. Formally each summary can use the sequence
of its alternating gap and marked items, retaining the two outer
gaps separately. A fixed graph identity at a binary split
inserts one gap and concatenates the interior sequences. Flatten
these sequences by one scan, using associativity once per
expanded binary split, bypassing the one-child aliases. All
identities follow by splitting the underlying word at the join.
This also works if there are no marks or just one.

On $V$ this gives exactly the gap input of §1. Use (1) to
supply each retained deferred parity. On $U$ it gives each
marked $R$ the number $j$ of preceding $L$ slots, in nondecreasing
order with repetitions. Merge the two explicit lists by placing
such an $R$ before the deferred item of rank $t$ just when
$j\le t$. Keep the original order at equal $R$ ranks.
Every selected comparison costs constant units by the
[successor-string argument](IMPLICIT-INSTANTIATION-WITNESSES.md#3-nonnegative-and-signed-counts).
There are at most as many comparisons as retained items.
A fixed merge lemma consumes one head from the two current
suffixes, taking the left head in a tie. Name each suffix once.
Induction on the combined length proves the lemma in PA since
the ranks are nondecreasing. This treatment allows arbitrarily
many unmarked positions between two retained items.

We now have the exact sparse trace of the routing note.
For every common valuation the first active item of the two
sides is retained, its preceding parity is correct, and the
empty case uses the recorded final parity. The decision-list
implication from the supplied side gate laws is consequently
an Enderton tautology whenever the spine is one. With the
proved trace and gate laws, this gives the arithmetic tautology
assertion at cost $O(m+1)$ units plus the cost of (1).
The prefix stream carries its own first $R$ marks. It never
needs the deferred $L$ marks.

## 3. From tautology recognition to letters

Assume (1) is true. For each $b=0,1$ use $Z=W\mathbin{\rm XOR}b$
pointwise and select just those $i$ with $b_i=b$. Use the
following literal family, with $C$ the atom $0=0$ and
$B_i$ the atom $0=S^i0$ for $i\ge1$. We treat these as
propositional letters. Their joint **syntax** costs $O(q+1)$
units by repeated successor contexts. They are distinct, with
one uniform PA proof of injectivity by syntactic lengths.

Start with $R(C)$, the operation $C\to\text{hole}$. At each
position $s$ append one of $N,R(C)$ and then one $L$.
Choose $N$ just when the current flip parity differs from
$Z[s]$. The $L$ operation is $\text{hole}\to B$ with
one deferred operand. Use $B_i$ at selected $t_i$ and
$\neg C$ at **all** other slots. Use $C$ as the center
if the final parity is zero and $\neg C$ otherwise.
The opening side is a fixed transducer of $Z$. Each slot
on the closing side has just the deferred operand and two
closes. For the gap lengths use the addition grammar to
repeat the filler spelling, then concatenate the individual
query slots and gaps in reverse order and add the outer close.
The closing marker and payload projections, lengths and
formation follow from the join laws. In particular the number
of closes per slot does not depend on the flip choice.
These give the typed certificate at cost $O(m+1)$.

If $C$ is false the outermost implication succeeds. If $C$
is true, only a selected $B_i$ can absorb. It then returns
one since $Z[t_i]=0$ at that first hit. With no hit the center
choice gives one. Thus both spines really are tautologies,
so we may invoke the second statement of §1.

Conversely PA proves by a fixed induction on the paired
streams that the prefix parity at every slot is its $Z$
bit, and the first-hit evaluation rule holds. This is a
uniform lemma about transducer outputs and a deferred stream
of matching length. It consumes no assertion (1). For each
selected $i$ choose the valuation true just on $C$ and $B_i$.
Its first hit among deferred slots is at $t_i$. There is
no charge for $q^2$ pairwise inequalities here. For example,
encode the deferred sequence first by a list of pairs
$(g_i,i)$ with a flag for the chosen class and a trailing
gap. Use the fixed list-to-word graph sending each gap to
the repeated filler and each flagged index to the appropriate
successor atom, using the filler for unflagged indices. By
induction on lists with consecutive indices starting at one,
PA proves simultaneously that in this valuation the chosen
atom occurs exactly at the partial sum of preceding gap and
slot lengths. The hypotheses of consecutiveness, flag values,
lengths and the spelling graph take one join or append lemma
per gap or index. The projection to a given position and the
matching bit use the prefix list of §1. Applying tautology
recognition to these valuations yields $Z[t_i]=0$ and hence
all the requested (1) in linear further cost. The empty input
has no tests. This proves the equivalence.

## 4. A linear family of arithmetic answers

Here is one useful case in which the letter assertions are
cheap even though the sharp cut lower bound can hold.
Let $H\ge3$ be odd, $r\ge1$,
$c=\lfloor 2^r/H\rfloor$ and $0\le i<H$. Put
\[
                    d_i=i c,\qquad t_i=d_i(2^r+1).           \tag{2}
\]
Consider a fixed deterministic finite automaton with bit
output, run from its initial state on the **padded** $2r$
binary digits of an address in most-significant-first order.
Let $W$ be the output table in address order, or a prefix of
it containing the queries. For any increasing sublist of
these $t_i$ the true letter assertions have a joint proof of
$O(r+H)$ units with the natural doubling and repeated-addition
description of the addresses and gaps. The constant may
depend on the automaton. No promise that the queried bits
are all equal is needed.

First, the full output table has a grammar with one word per
state and remaining length. The zero-length word is the
one-letter output for that state. The next word joins two
children after the zero and one transitions. The fixed PA
recurrence establishes the table predicate. One prefix cut
can be certified along one path in $O(r+1)$ units by keeping
both parts and their sum of lengths, using the additive
comparison or literal equality of unary strings to match
the specified length. A different supplied grammar for the
same prefix can use the joint positive
[word equality proof](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md#2-linear-proof-of-arithmetic-identities-for-a-whole-compressed-string-grammar),
charging its size too. It suffices to supply all the $r$-bit
words for $d_i$ and certify their arithmetic values. Read each
word twice to obtain the result. A fixed scan supplies the
exit state at every root for every incoming state.

### Simultaneous long division

Take $b=\lceil\log_2(2H)\rceil$, $B=2^b<4H$. For $r\le b$
the full dictionary of $r$-bit strings and their counts costs
$O(H)$ by extending prefixes. For $r>b$ put $s=r-b$. For
each $i$ obtain the $s$ high digits for division by $H$,
\[
         u_i=\lfloor 2^s i/H\rfloor,\qquad
                        e_i=2^s i-H u_i\in[0,H).
\]
The digit at state $j$ is $\lfloor 2j/H\rfloor$ and the next
state is $2j\bmod H$. These transitions permute the states.
Any block $X$ of edges from $j$ to $k$ is certified by
\[
                 2^{|X|}j=H\,\operatorname{val}(X)+k.        \tag{3}
\]
Each edge uses a unary count identity, and a join with
matching intermediate state uses one fixed PA calculation
with the concatenation and power laws. These certificates
are attached to actual edge paths, even if some digit words
happen to be equal.

On a cycle of length $p\ge s$ use two copies of the cycle,
blocked in lengths $s$ with a possible short last block.
All length-$s$ windows starting in the first copy are whole
blocks or suffix-prefix joins of two neighboring blocks.
Supply all block prefixes and suffixes by one scan each,
including their starting and ending states. This costs $O(p)$.
On a cycle $p<s$, first supply every prefix and suffix of
one cycle, and powers of the complete cycle from one fixed
origin by doubling. From any starting state use the suffix
to that origin, whole cycles and a final prefix. The number
of whole cycles after the initial suffix is one of at most
two consecutive values, so only two repeated words need to
be assembled, for $O(p+\log(s+2))$ total cost. All lengths
are addition outputs and each window length is certified
by literal successor equality.

There are $O(H/\log(H+2))$ cycles. Indeed states on cycles
of length $j$ solve $(2^j-1)x=0\bmod H$, with at most
$2^j-1$ solutions. For $j\le\lfloor(\log_2 H)/2\rfloor$
the sum is $O(\sqrt H)$ and longer cycles use at least
a constant times $\log(H+2)$ states each. Hence the total
cost is $O(H+r)$, using
$H\log(s+2)/\log(H+2)=O(H+s)$.
This proves (3) simultaneously at the required window roots.

### Restoring the low digits

Put $R=2^r-Hc$. Then $0\le R<H$, and
\[
                  H d_i=H B u_i+B e_i-iR .
\]
Since $B>H$, the correction $(B e_i-iR)/H$ is in
$(-B,B)$. Accordingly there are $j_i\in\{-1,0\}$ and
$0\le l_i<B$ such that
\[
            B e_i +(-j_i)HB = iR+H l_i,\qquad
                     d_i=B(u_i+j_i)+l_i.                     \tag{4}
\]
When $j_i=-1$, $u_i\ge1$ by nonnegativity of $d_i$.
Use the $s$ digits of $u_i$ or of $u_i-1$ followed by the
dictionary entry for $l_i$. Subtraction of one is a fixed
right-to-left transducer with a borrow bit. Its arithmetic
graph at a word $X$ with incoming borrow $a$, output $Y$
and outgoing borrow $a'$ satisfies
$\operatorname{val}(Y)+a=\operatorname{val}(X)+2^{|X|}a'$.
The graph has constant join cost. A zero final borrow is
checked at every used root.

Here are the charges for the numerical identities. Build unary
strings and their closed count terms for $0,\ldots,B$, for
$c$ by its binary doubling chain, and for the powers through
$2^{2r}$ by doubling. Use repeated addition to supply $i c$,
$iR$, $B e$ and $H l$ in their entire indicated ranges, and
the isolated $HB$. One PA calculation per step gives the
product identity by distributivity. In particular include
$Hc$ at the last step and check $2^r=Hc+R$ by literal unary
equality. Both sides of the first identity of (4) are now
addition outputs, so true equalities for all $i$ cost $O(H)$
units. The second follows by (3), distributivity and positive
cancellation of $H$. For $r\le b$ the direct dictionary's
counts are compared with the repeated-addition outputs for
$i c$ by the same unary equality. No binary expansion of a
general additive output is assumed available without charge.

Finally $P=c(2^r+1)$ has a doubling and addition derivation
from $c$, so $iP=d_i(2^r+1)$ follows by one recurrence per
index. For a sublist with $P>0$ one can use the common
$P-1$ gap and combine skipped slots by joins, charging the
binary doubling chain for $P-1$ once. If $P=0$ there is
only one distinct address. A prescribed final gap needs at
most $O(r+1)$ further units. Any other supplied addition
grammar of equal positions can be linked at linear cost in
its size by literal successor equalities.

In the [obstruction family, §5](TIGHT-JOINT-CUT-OBSTRUCTION.md#5-a-genuine-family-of-axiom-words)
take $H=2r+1$ and the two-state digit-parity automaton.
All $t_i$ return zero because the two address blocks agree.
The $L$ parity projection is exactly the supplied prefix of
this table. Its only first deferred occurrences are at
$t_0,\ldots,t_r$. By §2 the arithmetized tautology and
hence the unbounded derivability assertion have proofs of
$O(r\log(r+2))$ characters under the stated conventions.
The actual marked witness would take $\Omega(r^2)$.
In this application the two equal blocks also allow a direct
digit-parity lemma instead of the automaton calculation.
The general automaton result applies to other tables with
nonconstant answers.

This removes the explicit-cut obstruction for that family.
For general addition grammars we do not know the linear
proof bound for (1). Even such a bound on single typed
spines would leave the unrestricted compressed axiom and
proof-conversion problems.

## 5. Finite checks

One independent AI review checked the reduction in both
directions and the division argument. Run
`python -B verify_indexed_parity.py`. The replay tested 1,554
query lists, including false claims, by direct Boolean
evaluation. It reconstructed 33,792 addresses including 1,146
high-part borrows. On 13,824 of these queries it compared
the automaton result against the recursively constructed table.
It does not generate or check PA files.
