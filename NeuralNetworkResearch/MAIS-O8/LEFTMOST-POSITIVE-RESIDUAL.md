# O8 — an infinite residual sum at the leftmost positive example

Consider $L\ge4$, $0<\varepsilon\le1$ and a sufficiently small
fixed positive step. Suppose precisely one unit is unbounded
and it has eventual positive readout. All other unit parameters
are bounded, with no prescribed norm bound. Use the actual
residuals
\[
       \beta_i=\frac{\omega_i}{1+\exp(y_i f(x_i))}.
\]
Then for $P=(1,0,1)$,
\[
                         \sum_n \beta_P(n)=\infty .             \tag{1}
\]
This uses the time sum **without** a readout multiplier. It
does not require the direction of the unbounded unit to converge.

## 1. The two extreme positive inputs

For the unbounded unit write $a>0$, $u=(b,u_1,u_2)$,
$t=u_2-u_1$, $w=u_1+u_2$. Write $Q=(1,L-1,L)$ and $J=2L-1$.
Use the [cone and coverage estimates](QUIET-STRETCH-EXCLUSION.md#3-every-correct-gate-is-eventually-large)
with the bounded logit offsets from other units. On a tail
\[
 t\to\infty,\qquad t/2\le a\le M t,\quad M=3(2L+1)/2,
 \qquad u\cdot x_{pc}\ge t/(8L)\quad(c>p).
\]
For any training input
\[
 u\cdot x_{pc}=b+(p+c)w/2+(c-p)t/2,\qquad
             \Delta t=\eta a\sum_{\rm active}|c-p|\beta_{pc}.
\]
In particular $t$ is nondecreasing. The other units add bounded
logits, so for any two positive inputs $i,l$ on a sufficiently
late tail
\[
 \beta_i/\beta_l\le C\exp(-a\,u\cdot(x_i-x_l))
\]
with a finite path constant, since their full margins tend
to positive infinity.

Suppose $\sum\beta_P$ were finite. For any fixed $K>0$,
on steps with $a w\ge-K$ every positive input has
$a\,u\cdot(x_i-P)\ge-JK/2$, using $p+c\ge1$ and $c-p\ge1$.
Their residual sums on those steps are therefore finite.
On steps with $a w<-K$ every positive input other than $Q$
satisfies $a\,u\cdot(x_i-Q)\ge K/2$, since $Q$ alone attains
the maximum $p+c=J$ among positives. Thus
\[
 \sum_{k<n}\eta a_k\sum_{\substack{i\ {\rm positive}\\ i\ne Q}}
                              \beta_i(k)=o(t_n).               \tag{2}
\]
Indeed the first set of steps contributes $o(t_n)$ for fixed
$K$ by $a_k\le M t_n$ and summability, splitting off a fixed
prefix before making the remaining tail small. The other steps
contribute at most $C'e^{-K/2} t_n$ by the increment of $t$,
where $C'$ is independent of $K$. First take the upper limit
in $n$ and then send $K$ to infinity.

## 2. A slope constraint at every wrong activation

The increment of $w-Jb$ is
\[
          \eta a\sum_{\rm active} y_i\beta_i(p_i+c_i-J).
\]
All negatives contribute nonnegatively and $Q$ contributes
zero. By (2), $w\ge Jb-o(t)$ on the tail. If any negative
input is active then
\[
                 b+(p+c)w/2>t/2 .
\]
Substitute $b\le w/J+o(t)$ to get
$(1/J+(p+c)/2)w>t/2-o(t)$. Hence $w\ge k_L t$ at every
sufficiently late such step, where one may use
$k_L=1/(4(1/J+J/2))$.

This lower bound with a smaller constant persists. On a
step with a wrong activation, $|\Delta w|\le J\eta M t$
and $\Delta t\le L\eta M t$. For sufficiently small step
the next $w$ is at least $k_L t'/2$. On every step with
only positives active, $\Delta w\ge\Delta t\ge0$.
If no late wrong activation occurs, $t\to\infty$ gives
$w\ge t/2$ eventually anyway. We conclude $w>0$ on a tail.

Now $P$ has the smallest gate among all positives by the
displayed gate formula. Every positive residual sum is
finite by the comparison in §1. But then $\|u\|\le(2L+1)t$
and $t\le2a$ give
\[
          a'\le a\left(1+C\eta\sum_{i\ {\rm positive}}\beta_i\right).
\]
Iteration bounds $a$, contradicting $t\to\infty$. This
proves (1).

## 3. Excluding the extra positive contribution

Assume a bounded companion remains live and, on a tail, has
positive readout, positive probe gate and no active negative
training input. Give it hidden coordinates $(b',p',c')$
where primes in this paragraph identify the companion.
Put $h=\lceil L/2\rceil$. Its gate at the negative example
$(1,h,1)$ is nonpositive, hence $c'<0$ by the strict probe
condition. If $p'\ge0$ the wrong input $(1,L,1)$ maximizes
the gate, contradicting liveness. Thus $p'<0$ too. Consequently
$P$ maximizes its gate and stays active. On these steps the
companion readout is nondecreasing, bounded below by a strictly
positive constant. Its separator coordinate therefore gains
at least a fixed positive multiple of $\eta\beta_P$ on each
step, contradicting (1) and boundedness.

In particular when two units survive and at least one unbounded
unit has eventual strict sign, the total probe verdict is almost
surely eventually zero. Indeed [the forcing theorem](FORCED-REVERSAL-BUDGET.md)
rules out any other unbounded reverser. A negative unbounded
unit forces the probe to minus infinity and all unbounded units
of positive sign eventually have zero probe contribution.
With exactly one such positive unit, the bounded survivor sees
only positive labels eventually by the
[bounded companion argument](INTERACTING-BOUNDED-SURVIVORS.md#7-strict-verdict).
A positive contribution there would persist by monotonicity,
which was just ruled out. This conclusion concerns a width-two
network without prior frozen probe offsets.

## 4. The residual and strict verdict at arbitrary finite width

The proof extends to any nonempty collection $U$ of unbounded
units of eventual positive sign when all remaining units are
bounded. Coverage on the whole positive set holds for each
member separately by the same estimates as in §1. In the
residual ratio use the sum of the logits from $U$ in the
exponent. More explicitly the difference from $P$ of their
summed logit at a positive example is
\[
       (p+c-1)W/2+(c-p-1)T/2,\qquad
       W=\sum_{j\in U}a_jw_j,\quad T=\sum_{j\in U}a_jt_j>0 .
\]
In comparison with $Q$ replace $1$ in the first coefficient
by $J$. Split at $W=-K$. Under summability of $\beta_P$,
the two estimates of §1 give (2) for **each** $j$, with
$a_j$ and $t_{j,n}$ in that formula. In the second part use
$\eta a_j\beta_Q\le\Delta t_j$ by coverage. Section 2 then
applies to each unit separately, since its own increment of
$w_j-Jb_j$ has the stated signs regardless of the other units.
Thus every $w_j>0$ on a common tail. The contradiction from
summability of all positive residuals follows for every member.
This proves (1) at arbitrary width.

Under absolute continuity the bounded survivors eventually
see only positive labels and have stable readout signs by
[the bounded companion theorem](INTERACTING-BOUNDED-SURVIVORS.md).
The positive ones have zero probe contribution eventually by
§3. For a negative bounded survivor, all gates are nonincreasing
and its readout is nondecreasing on a tail. If the probe gate
remains positive, the same geometry as in §3 forces $P$ active.
The signed separator coordinate of this bounded unit has
increments at least $\eta |a|\beta_P$, so (1) implies
$|a|\to0$. Otherwise the probe gate eventually stays off.
Thus the total live probe contribution tends to zero and is
eventually nonpositive. **The eventual strict verdict is
exactly positivity of the frozen offset** on this event.
This includes equality at zero.

The proof of (1) and the companion comparison were reviewed
independently in an AI context. The multi-unit extension uses
no new limiting assumption on relative scales.
