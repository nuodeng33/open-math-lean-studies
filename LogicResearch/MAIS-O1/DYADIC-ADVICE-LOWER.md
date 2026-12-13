# O1 — linear row advice for a bounded upper estimate

Write $\ell$ for shortest written proof length,
$D(P)=(\Box P\to P)$ and $\rho(P)=\ell(D(P))$.
Use the [original reflection cutoff](README.md#what-the-last-available-reflection-length-tells-us)
and put
\[
 \begin{split}
 \mathcal P(k,n)&=\{P:\ P\text{ a sentence},\ |P|\le n,\
                                                 \rho(P)\le k\},\\
 R(k,n)&=\max_{P\in\mathcal P(k,n)}\rho(P),\qquad
 F(k,n)=\max_{P\in\mathcal P(k,n)}\ell(P),\\
 B(k,n)&=\min(F(k,n),R(k,n)).
 \end{split}
\]
Empty maxima are zero. Each function is bounded along every
fixed row $n$ as the proof budget $k$ varies. We use the
charged finite-alphabet PA calculus, consistency, ordinary
Löb for the actual box, and the effective checker, quotation
and weakening conventions of
[the adjacent jump argument](ADJACENT-JUMPS-AND-EXACT-LEVELS.md#actual-activations).

The [saturation obstruction](COMPRESSION-AND-CONSERVATIVE-SPEEDUP.md#4-the-fixed-pa_bin-problem-has-a-noncomputable-saturation-profile)
concerns the final value on a row. Here an estimator sees
the finite budget and need not know when saturation occurs.
The new restriction is on the time for this estimate as a
function of the length of its **binary input**. We make the
cost of a particular computation small enough to activate
its own sentence at the budget it has just tested.

## 1. A pointwise obstruction on dyadic budgets

Let $A(k,n,w)$ be a fixed deterministic algorithm returning
a nonnegative integer in binary in polynomial time in the
combined bit length. The bit string $w$ is advice which can
depend on $n$ but is the same across the row. Use a fixed
optimal plain or prefix-free binary description machine
and write $K(w\mid n)$ for conditional description length.
Advice generation need not be computable. Take any fixed
total computable function $\Phi(n,a)$ with nonnegative
integer values, without a time bound.

**Theorem.** There is a system constant $c>0$ such that,
for all sufficiently large $n$ and every $w$ with
$K(w\mid n)\le cn$, the following holds. If the sequence
$A(2^j,n,w)$ is bounded on **any infinite subsequence** of
$j$, then some $j\ge n$ satisfies
\[
                 B(2^j,n)>\Phi(n,A(2^j,n,w)).                  \tag{1}
\]
In fact one qualifying sentence has **both** shortest lengths
strictly above the right side. The threshold in $n$ may
depend on the algorithms. The constant $c$ may be chosen
independently of them. One may also impose any fixed total
computable lower cutoff on $j$ as a function of $n$.

Thus a polynomial-time estimate dominating $B$ after the
stated computable correction at all $j\ge n$ for every
sufficiently large $n$ must go to infinity in $j$ on each
such row with short advice. The domain of the upper bound
matters. A bound promised only after an unknown cutoff
depending on $n$ need not hold at the selected budget.

## 2. Explicit acceptance sentences

Fix one deterministic universal machine $U$ using a fixed
finite number of binary stacks, with terminal states accept
and reject. It takes four positive integer inputs $d,e,n,p$.
On a valid program code $e$ it runs that program on
$(d,e,n,p)$, including $e$ itself as data. Use an interpreter
with polynomial overhead for each fixed program. For example
a tape uses two stacks and a head symbol. An interpreter
can store a simulated configuration as a delimited string,
scan the finite program table to find an instruction, and
recopy the configuration with the local change, in polynomial
time in program size, input length and simulated duration.

Use a fixed PA formula
\[
                      \operatorname{Acc}_U(d,e,n,p)
\]
asserting existence of a finite accepting computation
**of this very machine**. Represent a stack by the integer
with binary expansion a marker 1 followed by the stack
bits. The empty code is one. Append a bit by $z\mapsto2z+i$
and pop using the inverse equation on a nonempty stack.
The initial stacks can literally contain the four positive
integers, reading the leading one back as part of the input
convention. Use finite sequence coding and the finite
disjunction of the transitions for successive configurations.

PA proves that an accepting and a rejecting computation on
the same inputs cannot both exist. Induct over the common
prefix using the uniqueness of the stack top and tail,
deterministic control and absence of outgoing transitions
at terminal states. There are also fixed PA proofs of
initial reachability, of extending a reachable configuration
by any allowed transition and of inferring acceptance or
rejection from a reachable terminal configuration.

For a particular run of $t$ transitions with combined input
bit length $s$, these lemmas give a proof of acceptance, or
of rejection, of written size $\operatorname{poly}(1+t+s)$.
Each encountered stack has at most $O(1+t+s)$ bits. Use
explicit binary numerals for the contents. Each push or
pop equation is a binary-constructor identity on these
numerals, and positivity and the empty-stack tests follow
by the doubling and successor identities along the bits.
Apply the fixed reachability lemmas along the run.
Configurations have a fixed number of components. All
term substitutions, intermediate records and earlier-line
references have polynomial total cost, even with literal
repetition of the numerals. A rejecting run also proves
negation of acceptance by the disjointness theorem. Only
this polynomial charge is needed here.

Choose the acceptance formula with the four displayed
arguments as its only free variables. Let $d$ be the
code of its **open literal text** in an auxiliary effective
encoding of strings, including the identities of its four
free variables. This encoding can use a leading marker
and fixed-width character blocks, independently of the
system's formula numbering. Given $d,e,n,p$ the simulated
program can reconstruct the exact sentence
\[
          Q_{e,n,p}=\operatorname{Acc}_U
                    (\bar d,\bar e,\bar n,\bar p).              \tag{2}
\]
Decode the first input as a template and substitute the
canonical closed numerals for the four designated variables.
Use the same literal substitutions in the reachability proof.
No equivalence between two different realizations of acceptance
is needed. Using a different graph in (2) would require a
suitable PA proof of translation. Standard-model agreement
alone would not justify that step.

For a binary description $\pi$ let $p$ be the integer with
binary string $1\pi$. The fixed number of argument positions
and the binary numeral convention give a constant $C$
independent of $e$ with
\[
 |Q_{e,n,p}|\le
      C\big(1+\log_2(n+2)+|\pi|+\log_2(e+2)\big).             \tag{3}
\]
The eventual string printed by $\pi$ need not be included.
When testing reflection proofs use the original box and its
original formula quotation of (2).

## 3. The budget search

Fix $e$ as a program implementing the following procedure,
with $A,\Phi$ and the description machine built into its
code. It receives $(d,e,n,p)$ from $U$. Thus the template
code and the program code do not have to be inserted into
the source by a complexity-preserving recursion theorem.

At trial $j=n,n+1,\ldots$ do the following.

1. Try to recover $w$ from the description $\pi$ on auxiliary
   input $n$ by a simulation of at most $j$ steps. Skip
   unfinished trials. A completed output has length $O(j+1)$
   using an ordinary output tape.
2. Compute $a=A(2^j,n,w)$. The budget input is an explicit
   one followed by $j$ zeros.
3. Simulate the following separate computation for at most
   $j$ steps. Its inputs are $d,e,n,p,a$, **without** $j$.
   Compute $y=\Phi(n,a)$, reconstruct the literal $Q=Q_{e,n,p}$
   by §2, and form the actual reflection sentence $D(Q)$.
   Inspect every raw proof file through written length $y$,
   using the actual validity test, expansion and literal
   conclusion. Report a witness if a valid file proves
   either $Q$ or $D(Q)$, and otherwise report absence after
   exhausting the files. The scan may stop on its first
   witness.
4. If this simulation has not finished, continue to the
   next trial. Otherwise halt, **accepting on absence and
   rejecting on a witness**.

For an additional lower cutoff $j\ge g(n)$, use another
$j$-step simulation for $g(n)$ and skip any trial where
it has not finished or the cutoff is not met. Use canonical
binary strings for simulated integer inputs so even a
padded output denoting a fixed $a$ gives the same input
to step 3.

Fix $n,w$ as in the theorem and one description $\pi$
of length at most $cn$ printing $w$ given $n$. This run
halts. Indeed the description eventually finishes, as
does a prescribed cutoff computation. An infinite subsequence
of bounded outputs contains a single integer $a$ infinitely
often. For that $a$, step 3 is one fixed terminating
computation, since the checker and string constructions
are effective and $\Phi$ is total. Its time may be
arbitrarily large but is eventually below the trial clock
on this subsequence. The argument is external.

Let $j$ be the actual stopping trial. The entire run
through this trial takes time polynomial in $j+1$ for
the fixed program. There are at most $j+1$ trials, all
bounded simulations have polynomial overhead and the
calls to $A$ have input length $O(j+1)$ since $|\pi|\le cn$
and $n\le j$. Even if the original numbering or checker
is expensive, only the executed transitions of the bounded
simulations enter this count. No efficient recognition
hypothesis is needed.

A rejection would give an actual proof of $Q$, or a proof
of $D(Q)$ and hence provability of $Q$ by ordinary Löb.
But §2 would then also give a PA proof of $\neg Q$.
Consistency excludes rejection. The run therefore accepts.
With $a=A(2^j,n,w)$ the completed negative scan implies
\[
                        \ell(Q),\ \rho(Q)>\Phi(n,a).           \tag{4}
\]
The proof of $Q$ from §2 has length polynomial in $j+1$.
Append the weakening axiom $Q\to(\Box Q\to Q)$ and modus
ponens, spelling out the literal quotation. The quotation
has length $O(|Q|+1)$ by the original bit-length assumption.
The resulting proof of $D(Q)$ still has length polynomial
in $j+1$. For all sufficiently large $n$ this is at most
$2^j$, uniformly in $j\ge n$ and the chosen short description.
Choose $c$ with $Cc<1/2$ in (3). For all sufficiently large
$n$ we then have $|Q|\le n$, so (4) proves (1) at the very
budget tested in step 2.

The argument uses no PA proof that the outer program is
total or that the simulated checker decides all files
correctly. The acceptance formula expresses reachability.
No polynomial upper bound on $F$, aligned numeral
conversion or bounded finite-reflection certificate
was invoked.

## 4. Tightness of the advice requirement

Suppose the selected advice $w_n$ makes the estimate
$A(k,n,w_n)$ bounded in $k$ on each row and
\[
                        B(k,n)\le\Phi(n,A(k,n,w_n))
\]
throughout the joint large-input region. Then
$K(w_n\mid n)>cn$ for every sufficiently large $n$.
This also forces $|w_n|=\Omega(n)$, by printing a literal
string with at most logarithmic additional cost. The
same lower bound follows with $R$ or $F$ on the left.
In particular neither function admits a uniform joint
constant-factor estimate by a polynomial-time algorithm
on the binary budgets with sublinear row advice. To see
this, round any nonnegative rational estimate up and use
a fixed integer multiplier as the correction. The upper
comparison with the target makes the rounded estimate
bounded on each sufficiently large row, and the other
comparison supplies the required majorant. The argument
also excludes any proposed row-bounded expression providing
an upper bound only **after** a fixed total computable
postprocessing of $n$ and its output.

For a row-bounded majorant of $R$, and hence of $B$, the
linear advice order is attainable. Define
\[
 R_\infty(n)=\max_{|P|\le n,\ \rho(P)<\infty}\rho(P)
\]
with the usual empty convention. Advise a literal sentence
$P_n$ attaining this maximum, encoded with fixed-width
alphabet blocks, or an empty-row flag. This uses $O(n+1)$
bits. On the flag return zero. Otherwise simulate, for
at most the binary length of $k$ many steps, the algorithm
which forms $D(P_n)$ and searches in order of increasing
written length for its first valid proof. Include sentence
parsing, quotation, checker time and writing the answer
in the simulated computation. If it has not finished,
return $k$. If it has returned $q$, output $\min(k,q)$.
Use a default on malformed advice. The clocked algorithm
has polynomial time in its input bits. On the intended
advice the search eventually returns $R_\infty(n)$.

Both possible outputs bound $R(k,n)$, since
$R(k,n)\le\min(k,R_\infty(n))$. For fixed $n$ there are
only finitely many budgets before the simulation always
finishes. Hence the outputs are bounded along that row
and eventually equal its saturated cutoff. This proves
the matching $O(n)$ upper advice bound for **majorization**.
It does not give a constant-factor estimate on unsaturated
rows.

If a fixed total computable correction is permitted, the same
advice suffices unconditionally for $F$. Apply the correction
$\Phi(n,a)=F(a,n)$ to the estimate for $R$. Indeed
$F(k,n)=F(R(k,n),n)$ by the defining eligible set, and
$F$ is nondecreasing in its first argument and total computable.
In this observation the correction is outside the timed
algorithm. For an **uncorrected** row-bounded majorant of
$F$, analogous sufficiency follows if a polynomial bound in $k$ is available
under a chosen implementation. Advise a theorem of length
at most $n$ attaining the maximum shortest direct proof
length, and search for its shortest direct proof on the
same clock. While unfinished use the polynomial upper
bound, with fixed constants enlarged to cover small inputs.
After completion the returned maximum suffices. This last
upper construction for $F$ is conditional. The lower
obstruction (1) and tight majorization result for $R,B$
are independent of it.

The advice is fixed across **all** budgets in a row.
Allowing a different string at each $(k,n)$ is outside
the theorem. The result restricts efficient descriptions
of possible profiles and leaves open how large the ratio
of direct to reflection length can be.
