# O1 — a joint comparison using families of Boolean valuations

For [the charged Enderton problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O1.md),
the possible excess over the reflection spectrum can be expressed
as a minimum over dictionaries of strings. This works at arbitrary
quantifier depth and compression. The growth of that minimum
remains a separate problem.

## 1. The constraints

Use the literal acyclic abbreviations, tagged records, finite-state
delimiters and logarithmic reference prices of
[the syntax conventions](NEAR-QUADRATIC-CONVERSION.md#1-statement-and-implementation).
We use Enderton's all-tautologies group and unrestricted Gen on
proved lines, allowing open intermediate formulas. The argument is
external and needs no PA formalization of the checker.
Write $D=(\Box P\to P)$ and $\rho(P)=\ell(D)$. The following test
can be applied even if $D$ is unprovable.

A dictionary consists of $m\ge0$ nodes, each a literal character
or the concatenation of two earlier nodes. Use **all** node
expansions that are entire well-formed formulas. Other nodes may
split any token. The price is
\[
                  W(m)=(m+1)\lceil\log_2(m+2)\rceil.
\]
There are no inference tags, designated premises or proposed
order of deductions in the dictionary.

Use Boolean valuations on the exposed atoms of $D,P$, all formula
nodes and the bodies obtained by stripping one leading binder from
each universal formula node. Whole universal formulas are atoms,
identified by literal spelling. Call a family of valuations **bad**
if it meets all three conditions.

1. Every member satisfies $D$ and every formula node which is an
   ordinary axiom, including allowed generalization prefixes.
2. For every formula node $\forall x\,Y$, if every member
   satisfies $Y$, then every member satisfies $\forall x\,Y$.
3. At least one member falsifies $P$.

The body in condition 2 need not be a node. Unanimity is
essential. For example take two schematic rules from $p$ to
$U=\forall x\,p$ and from $\neg p$ to $V=\forall y\,\neg p$.
Two valuations disagreeing on $p$ and both falsifying $U,V$
satisfy the rules and refute $U\lor V$. Every singleton obeying
the rules makes the disjunction true. This example concerns
the Boolean rule semantics.

Write $H(P)$ for the least price of a dictionary admitting no bad
family, or infinity if there is none. Put
\[
 R(k,n)=\max_{\rho(P)\le k,\ |P|\le n}\rho(P),\qquad
 J(k,n)=\max_{\rho(P)\le k,\ |P|\le n} H(P)
\]
with empty maxima zero. Both use the original budget $k$.

**Theorem.** Jointly for large $k,n$,
\[
              F(k,n)=\Theta(R(k,n)+J(k,n)).                 \tag{1}
\]
For every $P$ with finite $\rho(P)$ the pointwise estimates are
\[
 H(P)\le C(\ell(P)+1),\qquad
 \ell(P)\le C(\rho(P)+H(P)+1).                               \tag{2}
\]
This includes nonaligned formula and numeral radices. In particular
a sequence with $\ell(P)/\rho(P)\to\infty$ exists exactly when
there is a sequence of qualifying sentences such that, for every
fixed $d$, eventually every dictionary priced at most $d\rho(P)$
admits a bad family. For each dictionary only $m+1$ valuations
need be considered together.

## 2. The finite obstruction

Start with the set $V$ of all valuations satisfying condition 1.
When every remaining valuation satisfies $Y$ for a rule in condition
2, remove every valuation falsifying its quantified conclusion.
Continue to a fixed point. Each strict change forces at least one
new quantified node forever, so there are at most $m$ strict changes.
No bad family can lose any member. If contained in $V$, unanimity
on $V$ implies unanimity in that family. At termination $V$ itself
satisfies conditions 1 and 2. Thus a bad family exists exactly when
the final $V$ has a counterexample to $P$.

Retain one such counterexample and, for each quantified node whose
body is false somewhere in the final set, one valuation falsifying
that body. These at most $m+1$ members still satisfy condition 2.
If all retained members satisfy a body then no witness against it
was available, so the entire final set satisfied it and hence its
quantified conclusion.

## 3. From a proof to a dictionary

For $L=\ell(P)$ pack a shortest direct proof via the
[paid dictionary lemma](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md#1-packing-the-charged-string-grammar).
There are $O((L+1)/\log(L+2))$ binary nodes with **every** distinct
expanded formula field at a node. Empty intermediates can be omitted.
The bound uses the block dictionary on raw fields and the finite
alphabet count for distinct fields and names. Its price is $O(L+1)$.

Any family meeting 1–2 satisfies all direct proof lines unanimously.
For axioms use condition 1, for MP use Boolean implication for each
member, and for Gen the conclusion is a node and condition 2
applies. Accidental extra formula nodes only add constraints.
This contradicts condition 3 and proves the first half of (2).

## 4. From a dictionary to a proof

Keep a shortest proof of $D$ as prefix of length $k_0=\rho(P)$.
Use a dictionary with no bad family. Assign a fresh abbreviation
to each node. For all universal nodes produce their binder names
and literal bodies **jointly** with $O(m+1)$ additional nodes.
Run a fixed sequential finite-state string transducer on all nodes
with one output description and exit state per node and incoming
state. At a join start the second child in the exit state of the
first and concatenate the two outputs. At a root append any final
output. To remove the outer binder in the stated prefix notation,
skip its opening punctuation and delimited name, copy the rest and
withhold the final fixed closing punctuation by a constant-size
delay buffer. To obtain a name copy only the delimited name.
Ignore results on unrelated nodes. Empty pieces need no reference.

Use $D$ and all actual axiom nodes as proved lines. Form their
cumulative conjunction $C$ by a fixed propositional template at
each insertion with a fresh macro per prefix. Its satisfying
valuations are the current $V$. Follow the strict changes of §2.
In each one $C\to Y$ is a propositional tautology, even when $Y$
contains quantifiers or free variables. Print it by references,
apply MP, generalize and add the universal formula to $C$. The
lines are proved without assumptions. At termination $C\to P$
is a tautology since there is no bad family. Apply MP again.
Name the target and reflection line by copying the last field
and [one literal substring](SHORT-SENTENCE-LOWER-BOUNDS.md#1-linear-substring-extraction-with-paid-identifiers)
in $O(k_0+1)$ symbols, however long the target expands.

There are $O(m+1)$ further records with boundedly many references
each. Existing names retain their spelling. There are enough fresh
names of length $O(\log(k_0+m+2))$ since at most $k_0$ earlier
names are taken. This length also bounds the premise indices.
The cost satisfies
\[
 (m+1)\log(k_0+m+2)=O(k_0+W(m))
\]
by $\log(1+t)\le t$ for natural logarithms. This proves (2).
Requiring both the body and output to occur as nodes changes the
minimum by at most a constant factor. Adjoining the transducer
outputs makes all earlier rules available in this version and
can only add constraints.

Take maxima in (2). The lower comparison
$F(k,n)\ge c R(k,n)$ follows from
[weakening and counting](README.md#what-the-last-available-reflection-length-tells-us).
The same counting bound absorbs the constant term in the remaining
lower estimate. This proves (1). The superlinear criterion follows
pointwise from (2) since finite reflection budgets admit only
finitely many targets.

## 5. Sharpness of the family size

Even for theorem targets the number of members required in a bad
family for a **given** dictionary can grow linearly in $m$.
Take distinct closed, PA-refutable atoms $q_i=(0=S^{i+1}0)$,
$0\le i\le r$, where $S$ denotes successor. Put
\[
 X_i=q_i\to\bigvee_{0\le j<i}q_j,\qquad
 Y_i=\forall v\,X_i\quad (1\le i\le r),\qquad
 P=\bigvee_{i=1}^r Y_i .
\]
Use left-associated disjunction with spelling $\neg A\to B$.
PA proves each $X_i$ since it refutes $q_i$, so proves $P$.

Take a dictionary of $O(r)$ nodes for the $Y_i$ and their bodies,
sharing successive terms and disjunction prefixes. Form constructors
left to right from their opening punctuation, with the final close
last. Only the desired subformulas need occur as complete formulas.
Neither $X_i$ nor $Y_i$ is logically valid. Interpret successor
as a cycle of length $i+1$ starting at zero. Then $q_i$ is true
and all earlier $q_j$ are false. This rules out every logical group.
The equality antecedent and the consequent of earlier equalities
have neither the induction pattern nor any of the ordinary
nonlogical PA axiom patterns. The other whole formula nodes
are built from refutable equalities, partial disjunctions and their
negations. They can be kept free of additional axiom constraints:
construct a disjunction by appending the negation punctuation and
its argument to the **already opened implication** before closing
the negation, without introducing separate negated atom nodes.
Neither a refutable equality nor a disjunction of them is provable.
All universal nodes are the $Y_i$.

A valuation falsifying $P$ makes every $Y_i$ false. Thus condition
2 forces a member falsifying $X_i$ for each $i$. Such a member makes
$q_i$ true and every earlier $q_j$ false. The $r$ requirements
are pairwise incompatible in a single member. Conversely take $r$
members, each with just its own $q_i$ true among the $q_j$, and
all $Y_i$ false. Set the Boolean atom underlying $\Box P$ so that
$\Box P$ is false, as permitted for the usual fresh provability
atom under the marked positional coding. Every member satisfies
$D$ and the family meets all rules. This shows sharp order in $m$.
It is not a lower bound on the cost of a best dictionary for $P$.

## 6. Feasibility differs from proving the target

For arbitrary closed $P$, even without assuming $\rho(P)<\infty$,
\[
 H(P)<\infty\quad\Longleftrightarrow\quad
 \mathrm{PA}\vdash D\to P
 \quad\Longleftrightarrow\quad
 \mathrm{PA}\vdash \Box P\lor P .
\]
In §4 replace the initial proof of $D$ by a closed assumption and
use the deduction theorem. Since $D$ is closed it imposes no Gen
restriction. Conversely pack a proof of $D\to P$ as in §3 and use
condition 1 on $D$. The second equivalence is propositional logic.

For instance take $P=\neg\Box\bot$. PA proves
$\Box\bot\to\Box P$ by formalized implication, hence
$\Box P\lor P$. For consistent PA the second incompleteness theorem
precludes a direct proof of $P$. Thus $H$ can be finite outside the
original reflection spectrum, which is why the qualifying test in
(1) matters.

## 7. Scope and replay

One can test any proposed bound on $J$ at the original budgets by
scanning the raw files through $k$ for targets and then dictionaries
through the proposed price. No shortest direct proof search is
required for that comparison. Estimating the minimum uniformly,
including its worst case over the actual spectrum, remains open.
Equation (1) alone is not a determination of the asymptotic growth.

A separate AI context reviewed the closure and charge and proposed
the order-sharp example. Run `python -B verify_valuation_families.py`
for the abstract truth-table replay, including brute force over
all subfamilies and reversed rule orders. The checks do not test
a PA lexer, an arithmetic proof generator or unbounded asymptotics.
