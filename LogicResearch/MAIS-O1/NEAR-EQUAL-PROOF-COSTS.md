# O1 — the time obstruction persists when direct and reflection lengths almost agree

Let $\rho(P)=\ell(\Box P\to P)$ in the original calculus
and $b(t)=\lceil\log_2(t+2)\rceil$. Fix any total computable
$h(n)\ge0$ and any nondecreasing unbounded positive
integer function $g(t)$ that is total computable. Consider
the restricted maximum
\[
 C(k,n)=
 \max_P\left\{\min(\ell(P),\rho(P)):
 \begin{array}{l}
  |P|\le n,\quad h(n)<\min(\ell(P),\rho(P)),\\
  \max(\ell(P),\rho(P))\le k,\\
  |\ell(P)-\rho(P)|\le b(\rho(P))g(\rho(P))
 \end{array}\right\},                                      \tag{1}
\]
with empty maximum zero and $P$ ranging over sentences.
One may take $g(t)=\lceil\log_2(b(t)+2)\rceil$ or any
slower unbounded computable monotone factor.

**Theorem.** The entire [budget-time lower bound](BUDGET-TIME-LOWER.md)
holds with $C$ in place of $B$, including the version
for uniformly valid output branches. In particular
$C\le\min(F,R,k)$, yet even a row-bounded upper estimate
for $C$ with short row advice and a fixed computable
postprocessing cannot run in $o(k)$ time. The qualifying
sentence must pass both length cutoffs at the same budget.
The lower cutoff $h$ can be arbitrarily large computably.

Thus the computational obstruction already occurs without
needing witnesses that save a large factor by supplying
a reflection proof. It alone gives no evidence for a
superlinear direct-to-reflection ratio.

## 1. Wrapping a machine by a reflection implication

Use the budget guesses and the [literal template
method](BUDGET-TIME-LOWER.md#1-a-short-sentence-testing-all-budgets)
with a modified open template. Write $\mathrm{Prov}(z)$
for the predicate used in the actual box. Use a fixed
deterministic procedure on $d,n,p,r$ to decode template
$d$, substitute the four literal numerals, and compute
the **actual** formula number of the result. It can
return a default for malformed syntax. Its graph
$J(d,n,p,r,z)$ is ordinary halting with output $z$.
PA proves functionality by determinacy and verifies
each particular completed computation. The choice of
$J$ does not depend on the acceptance machine.

The open template now has the form
\[
  \left[\forall z\,(J(d,n,p,r,z)\to\neg\mathrm{Prov}(z))\right]
                   \lor A(d,n,p,r).                          \tag{2}
\]
Use a fixed literal spelling including any expanded logical
connectives and bound-variable conventions. Take $d$
to code this **entire** open template. At the numeral
instance $Q$, write $A_0$ for its last disjunct. The
first disjunct is PA-equivalent to $\neg\Box Q$ by the
true ground computation and functionality of $J$.
Consequently there are PA proofs of
\[
           D(Q)\to Q,\qquad \Box Q\to(Q\to A_0),
                 \qquad D(Q)=(\Box Q\to Q).                 \tag{3}
\]
These are propositional consequences of the equivalence.
If there is any PA proof of $Q$ or $D(Q)$ then there
is a PA proof of $A_0$, using (3) and ordinary
necessitation after obtaining $Q$.

## 2. A uniform computable threshold

A bound for the auxiliary proof length can be chosen
**before** the algorithm for the final disjunct is chosen.
At parameter $n$, enumerate all $d,n,p,r$ with each
component of bit length at most $n$, the second component
equal to the parameter, for which $d$ decodes to a
template of form (2). Allow any final formula with just
the designated inputs free or a subset thereof. Keep
the literal instances with $|Q|\le n$. All these conditions
are effective syntactic tests independent of any halting
claim about $A$. For each retained tuple search for a
proof of $D(Q)\to Q$ without abbreviation definitions.
Such proofs exist by (3) and expansion. Take a common
upper bound $K(n)$ on these lengths, zero if none.
This is a total computable function even though there
is no useful runtime assertion for the searches.

For any such provable $Q$, append this auxiliary proof
to a shortest reflection proof and use modus ponens,
leaving the earlier records unchanged. The appended
proof uses no abbreviation names, and rebasing its
references and adding the conclusion gives
\[
              \ell(Q)\le \rho(Q)+C_0(K(n)+n+1)
                                \big(b(\rho(Q))+b(K(n))\big).
\]
In the other direction use ordinary weakening, which
when $\ell(Q)<\rho(Q)$ costs $O(n+1+b(\rho(Q)))$.
Thus for $\rho(Q)\ge K(n)$ the difference is at most
$C_1(K(n)+n+1)b(\rho(Q))$ with a fixed $C_1$.
Choose a computable $H(n)\ge\max(h(n),K(n))$ such
that $g(H(n))\ge (K(n)+n+1)^2$ by search. All these
algorithms are fixed independently of the final
acceptance predicate. For sufficiently large $n$ and
$\rho(Q)>H(n)$ the difference in (1) follows.

## 3. Activating a qualifying instance

Use the machine of the budget-time proof, with the scan
threshold replaced by
\[
                       y=\max\{H(n),\Phi(n,a)\}.
\]
It still tests both proof types, now for the wrapped
literal template $Q$. Its instructions use only the
input template and the uniform algorithms in §2.
After this machine is fixed take $A$ to be its actual
acceptance formula and $d$ the code of (2). The proof
of $A_0$ from an accepting run can be extended to $Q$
by one disjunction introduction with a literal axiom
and modus ponens, and then to $D(Q)$ by weakening.
This adds $O(n+\log(k+2))$ characters for short
descriptions and fixed $d,r$ at large $n$. More precisely
before $r$ is fixed the extra charge is linear in the
tuple bit length and the bit length of the number of
prior records. As in the budget-time proof first fix
the machine, then choose $r$ sufficiently large to make
the total cost of **both** proofs at most the guessed
$k$, and then take $n$ large. The clock for computing
and scanning $y$ still eventually suffices for fixed
tuple and bounded $a$. The advice constant can again
be chosen so every relevant instance is in the finite
list of §2.

If the branch accepts, no proof of either type has
length at most $y$. The two extensions just constructed
and §2 therefore put $Q$ in the class of (1), with
$\min(\ell(Q),\rho(Q))>\Phi(n,a)$, contradicting the
majorant. A completed scan finding a witness gives a
proof of $A_0$ by (3) and hence an actual accepting
branch by external PA soundness. This too is impossible.
The same time and output argument now proves the theorem.

With the [deterministic dyadic search](DYADIC-ADVICE-LOWER.md)
the same wrapper also permits a consistency-only
version of the polynomial-time advice obstruction.
Use four inputs with the fourth parameter
now the simulated program code, replacing the clock
parameter. The very same $J$ and enumeration work.
On rejection determinism gives a proof of $\neg A_0$,
contradicting (3) and necessitation. On acceptance the
polynomial proof charge fits the dyadic budget, now
for both proof types. This latter argument does not
use the soundness inference for nondeterministic runs.
