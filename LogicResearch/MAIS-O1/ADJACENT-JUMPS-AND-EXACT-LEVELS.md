# O1 — unconditional adjacent jumps and exact levels

This strengthens the normalized-value conclusion of
[the earlier staircase note](EXPONENTIAL-PRE-SATURATION-STAGES.md).
It uses neither a short finite-reflection proof nor a complexity
bound on arithmetizing a computation. The argument applies to the
original [MAIS-O1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O1.md)
grammar. The universal upper bound on the cost of eliminating Löb's
rule remains a separate question.

## Actual activations

Write $R(P)=(\Box P\to P)$, let $\ell$ measure shortest written proof
length, and use the original functions
\[
 F(k,n)=\max\{\ell(P): |P|\le n,\ \ell(R(P))\le k\},
 \qquad U(k)=\max_{\ell(R(P))\le k}\ell(P).
\]
Both functions are total computable by finite proof-file inspection
followed by shortest-proof searches, which terminate by Löb's theorem.
The eventual row value $M(n)$ is the maximum shortest proof length
among all theorems of sentence length at most $n$. Empty maxima are
zero. Each row has at most $A(n)=\sum_{i=0}^n a^i$ jumps for alphabet
size $a$, since each jump needs a new sentence.

If $L=\ell(P)$ is finite, retain the entire original proof and append
the axiom $P\to(\Box P\to P)$ and its modus ponens consequence.
Write the new formulas out in full. The formula-code numeral is
linear in $|P|+1$ and each of the constantly many new references
costs at most $O(1+\log(L+2))$ symbols even with explicit binary
indices. No prefix is renumbered or expanded. Thus for a fixed
integer $C$ and $b(x)=\lceil\log_2(x+2)\rceil$,
\[
 \ell(R(P))\le L+C(|P|+1+b(L)).
\]
If $F(q,n)>F(q-1,n)$, every maximizer at $q$ has reflection length
exactly $q$. Considering $L\ge q$ and $L<q$ gives
\[
 F(q,n)\ge q-C(n+1+b(q)).                                      \tag{1}
\]
This lower bound prices an actual jump. It requires no estimate for
the reflection cost of a predetermined diagonal witness.

## How many jumps follow exceptionally long pauses?

Choose any external total computable integer functions $g(n)\ge2$ and $H(n,p)$,
the latter nondecreasing in $p$, with
\[
 H(n,p)\ge [g(n)(n+2)(1+p+U(p))]^2.                           \tag{2}
\]
One can also majorize any given computable gap requirement by taking
a running maximum. Start at $s=g(n)$, list all strict jumps $q>s$
in order, and let $p$ be the previous **ordinary** jump or $s$ if
there is none. Retain $q$ precisely when $q>H(n,p)$. Denote the
number retained by $J(n)$.

**Theorem 1.** There is a system constant $\gamma>0$ such that for
every such choice and all $n\ge N(g,H)$,
\[
 2^{\lfloor\gamma n\rfloor}\le J(n)\le A(n).
\]
At every retained jump,
\[
 F(q-1,n)=F(p,n)\le U(p)<\frac{\sqrt q}{g(n)(n+2)},\qquad
 F(q,n)\ge q-C(n+1+b(q)).                                    \tag{3}
\]

**Proof.** We recall the short threshold construction to make its
logical cost explicit. Use one universal deterministic machine and
the parameterized diagonal lemma. There is a fixed formula $Q(e,x)$
saying that the machine on $(e,x)$ halts with output $y$ and that
there is no proof of the literal numeral instance $Q(\bar e,\bar x)$
of length at most $y$. Use arithmetic graphs for the computation and
syntactic substitution. For the finite test use a primitive-recursive
scan of all raw files up to the indicated length with the original
checker. This needs no PA proof of a uniform code bound for an
alternative presentation of the unbounded predicate. For any
particular halting pair, PA verifies
the computation, determinacy and substitution, so this instance is
provably equivalent to its own bounded unprovability at $y$.
A proof of length at most $y$ would certify the opposite finite test
and contradict consistency. Exhaustive checking of the finitely many
files now proves the negative test in PA and hence the sentence.
Thus the instance is a theorem of proof length greater than $y$
and sentence length at most $C_0(1+b(e)+b(x))$. No bound on the
length of the exhaustive verification is needed.

Consider the one partial program, depending on $g,H$, which on
input $(n,j)$ searches budgets in order until the $j$-th retained
jump $q_j$, taking $q_0=s$. It outputs
\[
 D(n,j)=U(H_n^{\,A(n)}(q_j)),\qquad H_n(p)=H(n,p),
\]
where the power means iteration. It halts at $j=J(n)$ even when
that count is zero. After this last retained jump there are at most
$A(n)$ ordinary jumps, each at most $H_n$ of its immediate predecessor.
By monotonicity and (2) all occur by the displayed iterated budget.
Therefore $M(n)\le D(n,J(n))$. The program never needs to detect
that a jump is the last.

Encoding this halting input by a binary pairing and using the threshold
construction gives a theorem of proof length greater than $M(n)$
and sentence length at most
\[
 C_1(b(n)+b(J(n)))+O_{g,H}(1).
\]
Here $C_1$ is independent of the chosen programs. For a sufficiently
small fixed $\gamma>0$, if $J(n)<2^{\gamma n}$ this length is at
most $n$ for large $n$, a contradiction. The upper bound is the
alphabet count. Equation (3) follows from (1), (2) and constancy
until $q-1$. This proves the theorem.

In fact the count encodes the saturation value given $n$. From the
count compute the above budget and evaluate $F$ there. Conversely,
given $M(n)$, run the jump scan until the row reaches it, returning
zero immediately if already saturated at $s$. These are partial
computations guaranteed to halt on the stated inputs. For any fixed
optimal binary plain or prefix-free machine the shortest description of $J(n)$
given $n$ has length $\Theta(n)$: a shorter description can replace
the literal $j$ in the same diagonal argument, while the binary
representation gives the upper bound.

## Exact values before saturation

**Theorem 2.** For each fixed $0<\alpha<1$, the number of distinct
integer budgets $k$ with $F(k,n)=\lfloor\alpha k\rfloor$ is
$2^{\Theta(n)}$. Exponentially many such budgets can be taken above
$g(n)$ with both $k$ and $F(k,n)$ below $M(n)/g(n)$. Uniformly for
$\alpha$ in any compact subinterval of $(0,1)$ the same exponentially
many disjoint budget intervals each contain such a solution for
**every** $\alpha$ in the subinterval.

Indeed $q_i>[g(n)(n+2)]^2$ and (3) imply that the normalized values
at $q_i$ are at least $1-o(1)$ uniformly, and those at $q_{i+1}-1$
are $o(1)$. Between them take the first $k$ with $F(k,n)\le\alpha k$.
Then
\[
 \alpha(k-1)<F(k-1,n)\le F(k,n)\le\alpha k.
\]
The interval has length less than one and both middle terms are
integers. Thus they coincide with $\lfloor\alpha k\rfloor$.
Each of at most $A(n)+1$ constant stretches contributes at most
$\lceil1/\alpha\rceil$ solutions, giving the upper bound.
At level one, either $F(q_i,n)\le q_i$ already or the first
downcrossing has $F(k,n)=k$. Hence in each interval there is also
a budget with
\[
 0\le k-F(k,n)\le C(n+1+b(k)).
\]

For the pre-saturation restriction take the first
$2^{\lfloor\gamma n/2\rfloor}$ intervals. A further retained jump
$q_{i+2}$ exists in every case. It satisfies
$q_{i+2}>[g(n)(n+2)(1+q_{i+1}+U(q_{i+1}))]^2$ by monotonicity,
and $M(n)\ge F(q_{i+2},n)\ge q_{i+2}/2$ for large $n$. Thus
the whole interval through $q_{i+1}$ lies in the stated range.
In particular these exact values do not follow merely from the
final constant stretch.

**Information in the number of solutions.** For fixed rational
$0<\alpha<1$, let $B_\alpha(n)$ count all the solutions. Given $n$,
this count and $M(n)$ determine each other by partial algorithms for
all sufficiently large $n$. Indeed $M(n)$ eventually dominates every
total computable function, by applying the threshold construction
with a fixed program and input $n$. The row saturates by
$M(n)+C(n+1+b(M(n)))$ by weakening. For large $n$ this is below
$\lceil M(n)/\alpha\rceil$, which is a solution since $\alpha<1$.
The last solution therefore gives the saturated value. With the count
one can scan until that last hit, and with the value one can scan all
$k<\lceil(M(n)+1)/\alpha\rceil$. Hence the conditional description
length of $B_\alpha(n)$ is also $\Theta(n)$, by the preceding result
on $J(n)$ and composition with these fixed algorithms.

## Simultaneous intersections with computable comparison functions

The above intervals can be chosen so a **single constant stretch**
in each of them meets an entire computably specified finite family.
For each $n$ let $h_{n,i}$, $1\le i\le d(n)$, be a nonempty uniformly
computable list of unbounded nondecreasing integer functions on the
budgets, with computable list size, increments at most one, and
$h_{n,i}(k)\le(1-\delta_n)k$ above a common computable cutoff,
where $\delta_n>0$ is computable rational. No upper bound on the
growth of the list size is required.

Enlarge $g(n)$ effectively so for $p\ge g(n)$ we have
$h_{n,i}(p)<p-C(n+1+b(p))$ for every $i$. This is possible by
the cutoff and $\delta_n p>C(n+1+b(p))$ eventually, with an
effective threshold by inspecting dyadic blocks. Enlarge $H(n,p)$
to dominate the first budget where every $h_{n,i}$ exceeds $U(p)$.
The latter is total computable and nondecreasing in $p$.

Between consecutive retained jumps take $q$ to be the second one,
$p$ its preceding ordinary jump, and $w=F(p,n)$. By (1),
$h_{n,i}(p)<w\le U(p)$, while $h_{n,i}(q-1)>U(p)$.
Every function therefore hits $w$ on the same constant stretch
$[p,q-1]$, possibly at different budgets. The number of such distinct
values is $2^{\Theta(n)}$ by Theorems 1 and 2 and the alphabet bound.
For instance the same plateaus meet both the half-budget line rounded
down and the integer logarithm. This bounds the number of intersected
stretches even when one function takes very long to leave each level.

## Genuine two-coordinate jumps

**Theorem 3.** There exist constants $\delta,\gamma'>0$ such that
for every choice in (2) and all sufficiently large $n$, some
$\lfloor\delta n\rfloor<r\le n$ has at least $2^{\lfloor\gamma'n\rfloor}$
different budgets $q>g(n)$ satisfying
\[
 \max\{F(q-1,r),F(q,r-1)\}<\frac{\sqrt q}{g(n)(n+2)},\qquad
 F(q,r)\ge q-C(n+1+b(q)).                                     \tag{4}
\]
The budgets and values in (4) can be taken below $M(n)/g(n)$.

Put $m=\lfloor\delta n\rfloor$ and raise the start to
\[
 s=\max\{g(n), M(m)+C(m+1+b(M(m)))\}.
\]
Then $F(s,m)=M(m)$. This start need not be computable uniformly.
Give the partial program one further input, the text of a theorem
attaining $M(m)$. For large $m$ such a theorem exists. Its shortest
proof length is recovered by search. Binary coding costs at most
$C_2(m+1)$ extra symbols in the resulting threshold sentence, for a
fixed constant $C_2$. Choose a fixed rational $\delta$ small enough
and then reduce $\gamma$ if necessary. The same contradiction gives
exponentially many retained jumps after this start. The nonuniform
input is used only for this existence result.

For each retained $q$, let $r$ be least with
$F(q,r)>F(q-1,n)$. Such $r$ exists and exceeds $m$ by saturation of
the smaller row. Both predecessors in (4) are at most $F(q-1,n)$
by minimality and monotonicity. Thus (1) applies at $(q,r)$ and
(3) bounds both predecessors. Restrict to an exponential initial
segment as above, then pigeonhole over at most $n$ possible $r$,
absorbing that factor into a smaller exponent. This proves (4).

## One common row for all the conclusions

There is a stronger simultaneous version of Theorem 3. In the same
range of sentence lengths one row has exponentially many disjoint
intervals, each starting with a jump as in (4), ending with a plateau
meeting all the chosen comparison functions, and with the preceding
row small throughout. Both budgets and values can be kept below
$M(r)/g(n)$, using the saturation value of the **selected row**.

Use the enlarged $g,H$ from the comparison argument, together with
the advised start of Theorem 3. This start saturates every row of
length at most $m$, since both $M$ and the weakening bound are
nondecreasing. Scan the union of ordinary jump budgets of all rows
through length $n$, counting a simultaneous jump only once. There
are still at most $A(n)$ such budgets. Each distinct budget is the
reflection length of a different sentence. Apply the retention rule
to this union. The proof of Theorem 1 still works: the count and the
advice give a budget after the last jump of every row, hence an
upper bound on $M(n)$. Thus there are exponentially many retained
union budgets $q_i$.

In $[q_i,q_{i+1}-1]$ take the least row $r$ with any jump at all
in that interval. Denote its first and last jumps there by $a,b$.
Let $p$ be the ordinary union predecessor of $q_i$ (or the start),
and $p'$ the ordinary union predecessor of $q_{i+1}$. Then $r>m$,
$p'\ge b$, and
\[
 \max\{F(a-1,r),F(k,r-1)\}
 \le U(p)<\frac{\sqrt {q_i}}{g(n)(n+2)}
 \qquad(q_i\le k<q_{i+1}).
\]
Indeed the lower row never changes in the interval, and row $r$
has not changed between $p$ and $a-1$. Equation (1) proves (4) at
$a$. On $[b,q_{i+1}-1]$ the selected row takes the constant value
$w=F(b,r)$ with $b-C(n+1+b_{\rm len}(b))\le w\le U(p')$,
where $b_{\rm len}(x)=\lceil\log_2(x+2)\rceil$ denotes the bit
charge to avoid confusion with the last jump. Thus every comparison
function starts below $w$ at $b$ and ends above it by (2) and the
enlarged choice of $H$ at $p'$. For every $\alpha$ in a fixed
compact subinterval of $(0,1)$, all integers in
$[w/\alpha,(w+1)/\alpha)$ also lie on this same plateau for large
$n$, by the lower bound on $w$ and (2).

Pigeonhole these intervals by $r$. Keep the most frequent row and
discard its final two selected intervals. For each remaining interval
there is a later jump of this same row at a budget at least $q_{i+2}$.
By (1) the row's saturation value is therefore at least $q_{i+2}/2$
for large $n$. The ordinary union predecessor of $q_{i+2}$ is at
least $q_{i+1}$, so (2) bounds both $q_{i+1}$ and $U(q_{i+1})$
by less than $M(r)/g(n)$. Trimming these two intervals costs only a
constant, leaving exponentially many.

The new bounds are unconditional under the stated PA conventions.
They do not give an upper bound of order $k$ at every activation
or a constant-factor estimate for arbitrary joint inputs. They use
a classical diagonal argument, with no claim of a Lean formalization
of the PA checker or a numerical experiment on its asymptotics.
