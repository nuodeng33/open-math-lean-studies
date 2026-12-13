# O1 — simultaneous failure on stretched-exponential intervals

Use the concrete Enderton group of all propositional
tautologies and the original charged proof conventions.
Take the [near-equal maximum](NEAR-EQUAL-PROOF-COSTS.md)
$C(k,n)$, with any fixed total computable lower threshold
$h(n)$ and any fixed unbounded, nondecreasing total
computable gap factor $g$. In particular,
\[
 C(k,n)\le\min(F(k,n),R(k,n),k).
\]
Each row of $C$ is computable by a bounded proof-file
scan for each given budget. Both proof lengths in an
eligible pair are required to be at most that budget.

**Theorem.** Let $A(k,n,w)$ be a fixed nonnegative
binary integer estimator computable in polynomial time
in the total bit length. Let $\Phi(n,a)$ be any fixed
total computable function into the nonnegative integers.
There are constants $c,\gamma>0$ and an integer $r>1$
such that for every sufficiently large $n$ and every
advice string $w$ with $K(w\mid n)\le cn$ on which
$A(\cdot,n,w)$ is bounded, the following holds.

There are at least $2^{\lfloor\gamma n\rfloor}$ disjoint
intervals of integer budgets
\[
       [K_j,H_j],\qquad K_j=2^j,\qquad
                   H_j=2^{\,2^{\lfloor j/r\rfloor}}           \tag{1}
\]
on **each** of which
\[
                  C(k,n)>\Phi(n,A(k,n,w))
                           \quad\text{for every }K_j\le k\le H_j.
                                                               \tag{2}
\]
One qualifying sentence already witnesses (2) on the
whole interval. The intervals can start above any
prescribed total computable cutoff in $n$, and each
next left endpoint can exceed any fixed total computable
function of $n$ and the previous right endpoint. As
usual the onset in $n$ may depend on these functions.
Moreover, for any prescribed positive total computable
$D_0(n)$ the intervals can be chosen to satisfy
\[
       D_0(n)\big(H_j+F(H_j,n)+1\big)< C_\infty(n),
       \qquad C_\infty(n)=\max_k C(k,n).                     \tag{3}
\]
Thus the budgets and actual overhead values can be
arbitrarily far below saturation in this computable
multiplicative sense. More generally, one may replace
the left side of (3) by **any fixed total computable
function** of $n,H_j,F(H_j,n)$. The witness need not
have proof length close to $K_j$.

**Weaker hypothesis.** For the same choice of $r$, it
suffices on the row that a fixed finite bound on $A$
holds over infinitely many entire candidate intervals
(1). The bound can depend on $n,w$. There is no
restriction on the estimates off those intervals.
Thus if an estimator majorizes the target on even one
budget of every candidate interval beyond a computable
cutoff, its maximum over (1) must tend to infinity in
$j$ on each sufficiently large short-advice row.

For example a single algorithm giving a joint
constant-factor estimate of $F$ would be bounded along
every sufficiently large row. With a fixed multiplier
as $\Phi$ it would fail on the intervals above. For a
row-bounded estimator as in the theorem, even a
guarantee of that comparison on a fixed positive
fraction of every sufficiently long initial budget
segment, uniformly past a computable cutoff, is
impossible. At each $H_j$ the fraction of possible
successes through $H_j$ is at most $K_j/H_j\to0$.
The statement concerns the joint limit. For a **fixed**
$n$ it does not assert infinitely many bad intervals.

## 1. Certifying a literal unsatisfiable clause list

We first give the arithmetic interface used for a
universal comparison. For an explicitly encoded list
$z$ of clauses with three literals each (duplicates
allowed), there is a fixed arithmetic sentence template
$U(z)$ expressing unsatisfiability, such that for every
unsatisfiable list its numeral instance has a PA proof
of written length polynomial in the bit length of $z$.

Use a standard decodable list with binary variable
numbers, literal signs and delimiters, represented by
an integer with a leading one. Define $L(z,i,\vec v,\vec s)$
as acceptance by a fixed machine testing whether the
$i$th clause has the indicated variable indices and
signs. Use the [acceptance formula](LINEAR-RUN-INTERNALIZATION.md)
for this test. Write $B(u,v)$ for a fixed arithmetic
predicate reading bit $v$ of $u$. Define $H(z,u)$
to say, universally in $i,\vec v,\vec s$, that
$L(z,i,\vec v,\vec s)$ implies the indicated clause
on the atoms $B(u,v_j)$, with negation determined
by $s_j$. Put $U(z)=\neg\exists u\,H(z,u)$.
In the standard model every assignment to finitely
many bit positions is realized by some integer $u$.
We use no arithmetic bound on the size of $u$.

For each listed clause, verify its **positive** ground
$L$ instance by scanning the list. Each such computation
takes time polynomial in the list length. Specialize
the universal statement, with $u$ free, and combine
the ground sign facts and this verification to obtain
\[
                H(\bar z,u)\ \longrightarrow\
                        C_i(B(u,\bar v_1),B(u,\bar v_2),B(u,\bar v_3)).
\]
Use literal identical atoms at every repetition of a
variable. Since these clauses are propositionally
inconsistent, the implication chain from the displayed
implications to $\neg H(\bar z,u)$ is itself an
Enderton propositional axiom. Modus ponens and
generalization give $U(\bar z)$. All literals, clauses,
indices and explicit intermediate suffixes of the
implication chain have polynomial total length.
One can use the polynomial uncompressed run construction
of [the dyadic proof](DYADIC-ADVICE-LOWER.md#2-explicit-acceptance-sentences)
for each ground verification. No uniform proof of
circuit compilation correctness is needed.

## 2. Testing the entire interval

Let $j\ge n+r$ and $b=2^{\lfloor j/r\rfloor}$. Require
$b>j$. Suppose $w$ and a proposed cap $a_0$ have bit
length at most $j$. Construct an explicit clause list
$z$ that is satisfiable exactly when
\[
             \exists k\in[2^j,2^b]\quad A(k,n,w)>a_0 .        \tag{4}
\]
Its length and construction time are polynomial in
$b+j+1$, with degree independent of $r$. Here is one
direct construction. Use $b+1$ input bits. Compare to
both integer endpoints, trim leading zeros on valid
inputs, and simulate the fixed estimator for its
polynomial bound on arguments of these lengths. Pad
halted configurations by identities. A circuit can track
each tape cell, head and control bit at every step
using a polynomial number of Boolean gates, since both
time and visited length are polynomial. Require the
range tests and the final output comparison. Replace
each bounded fan-in gate by the constant list of clauses
of its truth table on its output and inputs, using
fan-in two, and require the final bit by a unit clause.
Repeat literals for shorter clauses. This is a uniform
polynomial-time construction. Every satisfying assignment
follows the actual computation gate by gate. Conversely
a witness of (4) extends to an assignment. This
equivalence is used externally.

## 3. A branch and a universal verification

Use [the wrapper and uniform threshold](NEAR-EQUAL-PROOF-COSTS.md#1-wrapping-a-machine-by-a-reflection-implication)
with the same four arguments $d,n,p,r$. In particular
$H(n)$ there is a fixed computable scan threshold
guaranteeing both the lower cutoff and the desired
gap bound if both proof lengths exceed it. It is
independent of the formula inserted as last disjunct.
In this section use the last disjunct
\[
       A_0(d,n,p,r)=
          \exists z\big(\mathrm{Acc}_M(d,n,p,r,z)\land U(z)\big).
\]
Here $M$ is a fixed nondeterministic machine. Use its
literal run formula, with any necessary bound-variable
renamings fixed before assigning the code $d$ to the
whole wrapper. As before $p$ encodes a binary description
$\pi$. This time $\pi$ prints a pair $(w,t)$ given $n$,
where $t$ is an arbitrary lower cutoff for the left
endpoint. Neither output length nor printing time is
assumed uniformly bounded in $n$. The following steps
specify $M$.

1. Guess $j\ge n+r$ in unary, require $b>j$ and run
   the description for at most $j$ steps. Require
   completion, output lengths at most $j$, and $2^j>t$.
   Guess $a_0$ in at most $j$ bits.
2. Construct the list of §2 and require exact equality
   with the input word $z$. Compare the entire word,
   including an end test. Thus on a successful branch
   the length of $z$ is polynomial in $b+j+1$.
3. Independently clock the following deterministic
   computation for $j$ steps on canonical inputs
   $d,n,p,r,t,a_0$. Construct the literal instance $Q$
   of the entire wrapper and its actual reflection,
   compute
   \[
             y=\max\big(\{H(n),t\}\cup
                         \{\Phi(n,a):0\le a\le a_0\}\big)
   \]
   and scan all files through written length $y$ for
   either proof. Accept only on **completed absence**.
   Use a failing branch for a timeout or a witness.

Only the time limit in step 3 depends on $j$, not the
computation it limits. All stages on an accepting path
take time polynomial in $b+j+1$ when $|\pi|\le n$.
In particular $b$ can be formed by doubling and $r$
is a numerical input, not a parameter of the machine's
code. All preparation and bounded simulations use fixed
algorithms. The proof costs in §§1–2 and the costs of
proving an accepting run, combining the two statements
and weakening to the reflection sentence are bounded
by
\[
                            C_0(b+j+1)^D
\]
for a fixed $D$ independent of $r$. To spell out the
combination, at the guessed numeral $\bar z$ prove
both ground conjuncts. Apply the propositional and
existential introduction templates for $A_0$, then
the literal disjunction introduction and reflection
weakening. Even uncompressed polynomial proofs suffice
for this step. The computation of $d$ is outside the
machine. Its value is fixed once the program and formula
are specified.

Choose the integer $r>D+1$ after fixing the machine.
For all sufficiently large $j$, the displayed charge
is less than $2^j$. As in the budget-time proof, for
some constant $c_1>0$, every description of length at
most $c_1 n$ makes $|Q|\le n$ for all sufficiently
large $n$ and meets the template enumeration conditions
of the uniform threshold. These choices are independent
of the eventual description outputs.

Fix one such description printing $(w,t)$. Choose
$a_0$ to be a bound on the entire row or, in the
weaker version, a bound working on infinitely many
candidate intervals. Along the corresponding unbounded
sequence of $j$, all tests in step 1 eventually pass
for this choice. The constructed list is unsatisfiable
on this sequence. The deterministic scan in step 3
eventually fits its clock. If that scan finds no witness,
there is therefore a true instance of $A_0$. If it finds
a proof of either type, the reflection wrapper instead
gives a PA proof of $A_0$. In this latter case use
external truth in the standard natural numbers to infer
a true instance. We do not need the bounded scan to be
fast or formalized uniformly.

In either case there exists a **single** true instance
of the last disjunct, with an accepting computation and
an unsatisfiable literal $z$. Its own $j,a_0$ may differ
from the initial choices. The proof pricing above
applies to them. Step 3 and the wrapper threshold imply
the two proof lengths of $Q$ both exceed $y$ and their
gap meets the requirement. Both lengths are at most
$2^j$. By §2 every answer on the corresponding interval
is at most its $a_0$. Thus this same $Q$ proves (2)
for all budgets of that interval.

## 4. Repetition with advice for the preceding cutoff

Fix the spacing functions in the theorem. Starting
above the prescribed initial cutoff, choose the least
$j\ge n+r$ with $b>j$, with $K_j$ above that cutoff,
and satisfying the stronger finite test
\[
 C(K_j,n)>
    \max\big(\{t\}\cup\{\Phi(n,A(k,n,w)):K_j\le k\le H_j\}\big).
                                                               \tag{5}
\]
Here $t$ is the current cutoff. Section 3 gives (5)
because the scan charges $t$ as well. Each maximizer
on the left supplies one and the same qualifying sentence
at every budget on the interval. For the next cutoff
take the maximum of $H_j$, the prescribed spacing
function at $(n,H_j)$ and $D_0(n)(H_j+F(H_j,n)+1)$.
For the general version include the requested computable
function of $n,H_j,F(H_j,n)$ in this maximum as well.
Repeat. Test (5) is decidable by finite scans, since
$C$ itself is bounded-search computable. Computing
the next cutoff may also use the total algorithm for
$F$ (first enumerate the finitely many eligible
sentences, then search for their shortest proofs,
terminating by Löb). All fixed algorithms
and $r$ are known to this external search.

Given $n$, a program printing $w$ on input $n$, and the
index $i$ of the desired interval, one can print the pair
$(w,t)$ for its **starting cutoff** by carrying out
the preceding $i-1$ searches. This is a partial algorithm
which halts whenever the preceding searches terminate.
Using a shortest description of $w$ and a delimited
binary index, the description of this pair costs at most
\[
               K(w\mid n)+O(\log(n+2))+O(\log(i+2))
\]
when $K(w\mid n)\le n$. The fixed overhead may depend on
the search algorithms and the spacing functions. Choose
$c,\gamma$ small enough to fit $c_1 n$ for all the stated
indices and one extra index. Inductively §3 supplies (5)
past each new cutoff, so every required search terminates.
Apply (5) at the next interval to obtain (3) for the
preceding one. Discard the extra interval. This proves
the theorem without assuming computable advice generation
or knowledge of a final interval.

**Scope.** The argument uses ordinary standard-model
soundness of concrete PA, including for $A_0$, and the
all-tautologies group of the stipulated Enderton calculus.
There is no polynomial complexity claim for recognizing
that group. The [finite replay](verify_clause_intervals.py)
tests serialization, gate clauses, interval endpoints and
the exponent inequality. It does not verify a PA proof,
the diagonal argument or any infinite family of estimates.
