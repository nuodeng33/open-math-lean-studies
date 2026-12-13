# O1 — a linear time lower bound at every sufficiently late budget of a row

Use the concrete charged $\mathsf{PA}_{\rm bin}$ of
[MAIS-O1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O1.md).
Write $D(P)=\Box P\to P$, $\rho(P)=\ell(D(P))$ and
\[
 R(k,n)=\max\{\rho(P):|P|\le n,\ \rho(P)\le k\},\qquad
                      B(k,n)=\min(F(k,n),R(k,n)).
\]
As usual the maximum runs over sentences and an empty
maximum is zero. For fixed $n$, all three functions are
bounded as $k$ varies. We price the time of a fixed
multitape Turing machine on binary integers. All outputs, including those of nondeterministic branches,
are nonnegative integers written explicitly in binary.

**Theorem.** Fix an algorithm $A(k,n,w)$, a total
computable nonnegative integer function $\Phi(n,a)$, and any total
computable cutoff $g(n)$. Denote the running time of
$A$ by $T(k,n,w)$, counting nontermination as infinite.
For suitable constants $c,\epsilon>0$ and every sufficiently
large $n$, the following holds simultaneously for all
advice strings $w$ of conditional description length
$K(w\mid n)\le cn$. If
\[
 B(k,n)\le\Phi(n,A(k,n,w))\quad\text{for every }k\ge g(n)     \tag{1}
\]
with defined outputs, then for every finite $a_0$,
\[
 \#\{k:A(k,n,w)\le a_0,\ T(k,n,w)\le\epsilon k\}<\infty .
                                                               \tag{2}
\]
Use any fixed optimal binary description machine. In
particular, when the estimates are bounded along the row,
\[
                         T(k,n,w)>\epsilon k                 \tag{3}
\]
for **all sufficiently large** $k$ in that row. The onset
in (3) can depend on $n,w$ and need not be computable.
The constant $\epsilon$ is independent of them.

This applies with either $F$ or $R$ on the left in (1).
In particular every uniform constant-factor joint estimate
of $F$ by nonnegative integers requires at least exponential
time in the bit length of $k$ at all sufficiently late
budgets of every sufficiently large short-advice row.
For estimates by binary fractions rounded up, the same
conclusion follows if the rounding takes linear time in
the output length. In the usual unsigned binary fixed-point
encoding one can scan for a nonzero fractional bit and
perform one increment. The theorem bounds the computation
of the joint profile. It does not assert that the ratio
$\ell(P)/\rho(P)$ is unbounded.

## 1. A short sentence testing all budgets

We use [linear written cost for accepting runs](LINEAR-RUN-INTERNALIZATION.md).
In addition to the consistency-based
[dyadic obstruction](DYADIC-ADVICE-LOWER.md), here we
use externally the soundness of *concrete PA* for existence
of a halting run. This follows from its standard natural
number model. PA axioms including induction hold in that
model, expanded Enderton proofs preserve truth, and the
chosen acceptance predicate checks an actual finite run.
We use no internal reflection axiom. Merely assuming
consistency of an arbitrary extension would not justify
this inference.

Fix one nondeterministic machine $M$ with the algorithm
$A$, the description machine, $g$ and $\Phi$ built into
its finite program. The input is a tuple $d,n,p,r$
of positive integers. Use the literal open text of the
machine's own acceptance formula as a template, encoded
by $d$ as in [the template construction](DYADIC-ADVICE-LOWER.md#2-explicit-acceptance-sentences).
Specifically $M$ knows how to substitute four numerals
in an arbitrary input template. After $M$ is fixed,
choose its template and then its code $d$. For a
description $\pi$ use $p$ with binary expansion $1\pi$.
Write
\[
                    Q=\operatorname{Acc}_M
                          (\bar d,\bar n,\bar p,\bar r).
\]
The integer $r$ will be fixed *after* the run-lemma
constant is fixed. It is data, not part of the program.

A branch guesses a finite canonical binary integer
$k$ with $j=\lfloor\log_2 k\rfloor\ge n+r$.
It requires $k\ge g(n)$ and simulates the description
$\pi$ at $n$ to produce $w$. It computes
$a=A(k,n,w)$ and then $y=\Phi(n,a)$. Using the input
template it constructs the literal $Q$ and its actual
reflection sentence $D(Q)$. It tests all written files
of length at most $y$ with the original checker and
literal conclusion rule. It accepts on absence of
a proof of either sentence. If it finds a proof of
either it rejects. There is no need to prove any
runtime bound for checking long proof files.

All operations after the guess are clocked. More
precisely, allow $2^{j-r}$ elementary steps for each of
the fixed number of phases, failing the branch on
timeout. The scan and postprocessing phase uses the
canonical value of $a$ and fixed $d,n,p,r$ and has no
need to read $k$. Use fresh tapes for it and place
the canonical output at its start as a separate phase.
For bounded $a$ the unclocked scan phase has a finite
bound for fixed $d,n,p,r$, independent of $k$. Guessing
and syntax for the clock itself may use polynomial
time in $j$ and the tuple length.

For clarity about the time model, a binary countdown
on its own tape with the low bit at a fixed head
position has total cost $O(2^{j-r}+j)$ when initialized
to $2^{j-r}$. Trailing zero runs summed over the
decrements cost at most $\sum_{i\ge1}2^{j-r-i}\le2^{j-r}$,
and returning over the changed bits costs the same
order. A fixed number of phases costs the same order.
The predictor is hardwired on its own tapes with
constant overhead per simulated step. Copying outputs,
returning heads and stripping padding take linear time
in the written work and input size. They can run outside
the countdown as deterministic cleanup of a completed
phase. There is no clearing of an entire unused tape.
Comparisons to the cutoff take at most polynomial time
in $j$ plus linear time in its clocked output length.

Thus on every **accepting** branch the total length of
the computation and its written PA proof is at most
\[
                         C 2^{j-r}+\operatorname{poly}(j+1) . \tag{4}
\]
This is uniform for $|\pi|\le n$ and $j\ge n+r$, with
$C$ independent of $r$. Indeed $M$ and its stack
simulation are fixed, and the inputs have bit length
$O_M(j+1)$. The polynomial absorbs all additive
preparation costs. The same estimate with a larger
fixed constant holds for the proof of $D(Q)$ obtained
by [weakening](ADJACENT-JUMPS-AND-EXACT-LEVELS.md#actual-activations).
It charges the literal quote of $Q$ and binary references.

Fix $r$ so that $C2^{-r}<1/4$. For all sufficiently
large $n$, both proof lengths in (4) are below $2^j\le k$.
Also $|Q|\le C_M(1+\log(n+2)+|\pi|+\log(r+2))\le n$
on choosing $c>0$ sufficiently small. None of these
estimates depends on the size of the decoded advice.

## 2. Why no fast bounded answers can recur

Fix a qualifying row and a short description printing
its advice. If an accepting branch exists, use its
**own guessed budget** $k$. The accepted scan proves
externally that $\ell(Q),\rho(Q)>\Phi(n,A(k,n,w))$.
But (4) gives $\rho(Q)\le k$, so $Q$ is eligible
and (1) fails. Consequently there is no accepting
branch on this input.

Nor can any branch finish its scan by finding a
witness. Such a witness gives a PA proof of $Q$
directly, or of $D(Q)$ and hence provability of $Q$
by ordinary Löb for the specified provability predicate.
Soundness for the run sentence now gives an accepting
branch. It need not use the original witness-finding
branch's budget. The exclusion just proved applies
to **every** accepting branch, so this too is impossible.

Suppose infinitely many $k$ violated (2)'s finiteness.
For all sufficiently large such $k$ the guess constraints
hold and the fixed cutoff and description computations
finish. Choose $\epsilon=2^{-r-2}$. Then
$T(k,n,w)\le\epsilon k<2^{j-r}$ and the predictor
finishes. All remaining computations finish for large
enough $j$ because there are only finitely many possible
$a\le a_0$. Thus there is a completed scan, which was
just excluded. This proves (2)–(3).

## 3. A stronger form for estimates with certificates

The same time obstruction holds for a nondeterministic
estimator provided **every** output branch satisfies
(1), with non-output branches ignored. In (2) count
budgets admitting **some** output branch with both
bounds. Just simulate one such branch within the
machine $M$. If the estimator never produces a wrong
upper estimate, fast bounded answers still cannot recur.
This includes a verifier given a guessed certificate
on a sequential tape, charging for the bits it uses.
It gives no bound for algorithms allowed a positive
error probability or for advice changing with $k$.

The linear advice construction for a row-bounded
majorant of $R$ in [the dyadic note](DYADIC-ADVICE-LOWER.md#4-tightness-of-the-advice-requirement)
shows why the short-description condition matters.
No matching algorithm for $F$ is inferred here.
