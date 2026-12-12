# O1 — removing propositional axioms from the support charge

This note concerns the [original joint problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O1.md).
The proof length still counts every character of the raw Enderton file.
The reduction in §§1–2 uses only the underlying rules. The charged
conversion in §§3–5 uses the natural implementation hypotheses of
[the earlier certificate](NEAR-QUADRATIC-CONVERSION.md#1-statement-and-implementation),
including the all-tautologies group, logarithmically priced references,
and PA-provable equivalence with ordinary unbounded proof existence on
sentences. The arithmetic template argument is classical.

## 1. A smaller support parameter

For a literal formula $D$ put
\[
 b(D)=|D|+1+\min_B\sum_{E\in B}(|E|+1).
\]
Here $B$ is a finite set of ordinary axiom instances from groups
other than the propositional group, including allowed generalization
prefixes. The minimum is over sets deriving $D$ with **unlimited**
propositional tautologies, modus ponens and generalization. Treat $B$
as proved lines, with no undischarged assumptions and no restriction
on generalizing a free variable. The minimum for the empty family of
possible supports is infinity. A tautology with a universal prefix
is available by generalizing its body. A formula in two groups need
never be charged if its propositional derivation suffices.

For $D=R(P)=(\Box P\to P)$ and $\rho(P)=\ell(D)$ the resulting
candidate estimate is
\[
                 \ell(P)\le \rho(P)+O(b(D)+N(|P|)),          \tag{1}
\]
where $N(p)=0$ for aligned character codes. For general direct
positional codes take $N(p)=(p+2)h(p)h(h(p))$ with
$h(p)=\lceil\log_2(p+2)\rceil$. The estimate permits arbitrary
quantifier depth and arbitrary expanded sizes of propositional
axioms and intermediate lines. In the notation of
[the earlier support theorem](AXIOM-SUPPORT-CONVERSION.md),
$b(D)\le 2a(D)+1$ for an implicational theorem since $|D|\le a(D)$.
Deleting huge tautologies from one file need not give a strict
improvement over the best *other* all-axiom support.

## 2. Exact finite closure

A Boolean atom here is an atomic relation or a whole universal
formula. Boolean skeletons stop at these roots, and identity is
literal syntax including variable names. Write $C\models_{\rm prop} E$
for entailment on independent bits of the distinct Boolean atoms.
This relation includes formulas with free variables.

**Lemma.** Start with $B$. On the finite set of universal subformulas
of $B$ and $D$, repeatedly adjoin $\forall x\,E$ whenever the current
set propositionally entails $E$. Derivability from $B$ as in §1 is
equivalent to propositional entailment of $D$ at the fixed point.

In the forward proof, split every generalized tautology into a
tautology and its individual generalizations. At any line obtained
without a new generalization, that line follows propositionally from
$B$ and all earlier generalization outputs. This is induction using
MP. In particular the input to a generalization follows from those
sources. A generalization output outside the subformula set is just
a Boolean atom absent from every formula used by the test. Extend a
valuation by making all such earlier atoms true. Thus every retained
generalization passes its test in chronological order, and the same
projection works at $D$. Conversely a propositional consequence of
a finite proved set is obtained by a single tautological implication
from its conjunction and MP. Generalize the body in each successful
test. Use a fixed tautology as the conjunction of an empty set.

It follows that $b(D)\le t$ is decidable by a finite support scan
and truth tables. The criterion has no bound on the length of the
propositional proofs which it replaces. The argument also gives a
polynomial upper bound on $\ell(D)$ in $b(D)$ using literal formulas:
there are $O(b(D))$ generalization steps, the accumulated conjunction
has length $O(b(D)^2)$, and spelling each new implication and MP
literally costs $O(b(D)^2)$ per step.

### Only the outer generalized atoms need separate records

Let $\mathcal O$ be the Boolean atoms exposed at the top of the
skeletons of the formulas in $B\cup\{D\}$. Pick a witnessing
derivation as above. Retain in chronological order the **first**
generalization producing each distinct member of $\mathcal O$ so
obtained, say $G_1,\ldots,G_s$. Set $C_j$ equal to the conjunction
of $B$ and $G_1,\ldots,G_j$, using a fixed tautology seed throughout.
The seed can be chosen as a fixed closed atomic equality implying
itself. Include that atom in $\mathcal O$. Then
\[
 \sum_{j=1}^s (1+|G_j|)=O(A),\qquad
 s=O(A/\log(A+2)),\qquad A=|D|+1+\sum_{E\in B}(1+|E|).
\]
Indeed select one disjoint top-skeleton occurrence per distinct atom
and count distinct spellings over a fixed alphabet. The same count
applies to the distinct members of $B$.

Mark the binder of $G_j$. In the body of each marked binder visit the
exposed Boolean atoms. Mark and descend into a universal atom exactly
when it is outside $\mathcal O$ and was produced by generalization
strictly **before the generalization at this binder**. Use its first
such production as its time. Stop at every other atom, even if it
contains further subformulas which appeared as lines. This colors
an existing tree, without copying any subtree.

At each marked binder replace the immediately encountered marked
children in the Boolean skeleton of its body by truth. The resulting
Boolean formula follows from $C_{j-1}$. Indeed take a valuation
satisfying $C_{j-1}$ and set all earlier nonouter generalization
outputs true. This preserves $C_{j-1}$, since its visible atoms are
outer. Earlier outer outputs are present as conjuncts. Propositional
collapse now forces the actual body. Among its visible atoms the
changes affect exactly the selected children, with identical
occurrences treated consistently. This proves the assertion at
every marked binder with the **same** antecedent $C_{j-1}$. Finally
$C_s\models_{\rm prop}D$ by the same extension argument.

Individual marked bodies may be huge and deeply nested. The next
step avoids writing a separate proof record for every such body.

## 3. A single arithmetic theorem for colored trees

Use the fixed primitive recursive syntax predicates of
[the tree certificate](LINEAR-MICROCONTEXT-AXIOM-CERTIFICATES.md).
Use valuations $v$ coded by finite maps on literal atom codes with a
fixed default. Every assignment to a finite list of distinct atoms
extends to such a map. Write $E(X,v)$ for propositional evaluation
of the formula of code $X$, including when the leaf is arithmetic.

For a colored tree $J$ write $X_J$ for its erasure. Compute two
Boolean values $r_J,t_J$ at $v$ by
\[
\begin{array}{c|c|c}
J&r_J&t_J\\ \hline
\text{opaque leaf }X&E(X,v)&1\\
\neg K&\neg r_K&t_K\\
K\to L&r_K\to r_L&t_K\land t_L\\
\text{marked }\forall x\,K&1&r_K\land t_K
\end{array}
\]
Only marked binders are traversed. Here $r$ gives the local value
and $t$ the conjunction of all required body tests. The erasure of a
marked binder is a literal universal formula.

**Uniform lemma.** PA proves for well-formed colored trees, under
$\operatorname{Deriv}(C)$ and $\forall v(E(C,v)\to t_J(v))$,
\[
 \exists U\ \left(\operatorname{Deriv}(U)\land
   \forall v\left(E(U,v)\to(E(X_J,v)\leftrightarrow r_J(v))\right)
              \right).                                       \tag{2}
\]
At a marked root one can also conclude $\operatorname{Deriv}(X_J)$.

Use coded finite-tree induction. Take a tautology as witness at
leaves. Reuse the witness at negation and conjoin witnesses at
implication. The hypotheses on the child tests follow by projection.
At a marked binder use the witness $U$ of its child $K$. Since
$E(C,v)$ forces $r_K(v)$, the actual formula with code
$(C\land U)\to X_K$ in syntactic notation is a tautology.
The propositional axiom constructor, conjunction and MP prove
$\operatorname{Deriv}(X_K)$. Generalization proves derivability
of the binder, which itself serves as the next witness. This uses
ordinary open theorem lines without assumptions. All operations
including finite proof concatenation are covered by the fixed
syntax lemmas. The induction inside PA has no parameter for a
concrete proof length. It uses no semantic reflection principle.

## 4. Charging the tests once

For each $G_j$ choose its colored tree $J_j$ from §2. For a fixed $j$
the valuation extensions in §2 may be different for different
binders. Nevertheless each test is implied by the same $C_{j-1}$,
so the conjunction of all tests at the original valuation is implied.
Use a fixed propositional tautology for $1$, a one-use Boolean
spelling of conjunction such as $\neg(A\to\neg B)$, and the same
free arithmetic variable $v$ for the valuation everywhere. At an
opaque leaf of spelling $u$ use $E(H_u,v)$, with $H_u$ the canonical
Horner term for its code. Identical words give literally identical
terms after expansion by [the code lemma](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md).
Write $r_J^*,t_J^*$ for the resulting formulas and $C^*$ for the
ordinary translation of the Boolean skeleton of $C$. Thus
\[
                C_{j-1}^*(v)\to t_{J_j}^*(v)                 \tag{3}
\]
is itself a propositional tautology by substitution. When a proved
$G_i$ is included in $C_{j-1}$ use its actual opaque translation
$E(H_{G_i},v)$, never the constant $1$ from the marking rule.

Here are the size details for connecting the arithmetic evaluations
to these literal translations. The proof uses paid definitions.

* Use a prefix serialization with a tag for each constructor,
  delimited variable labels and exact opaque leaf spelling. Its
  mass, the ordinary erasure and total opaque spelling are each
  $O(A)$ over all roots. Syntax codes for these words have fixed
  concatenation graphs. Prove formation and erasure together,
  using ordinary formation on opaque spellings and the verified
  name and child erasure at a marked binder.
* A one-hole colored tree yields a pair of Boolean expressions with
  two designated slots, the incoming $r$ and $t$. Each slot occurs
  **once across the pair** by the four rows of the table. Both may
  occur in the second expression. Store the order and locations of
  the two slots and the intervening literal string fragments as
  macros. Composition uses a bounded number of concatenations.
  The syntax and erasure words separately use one prefix and suffix
  each.
* The uniform law of a context takes a valid colored input code,
  its ordinary erasure and an arithmetic valuation. It asserts
  formation and erasure of the filled code and the two evaluation
  equivalences with the translated contexts filled by the input
  evaluation predicates. At composition use the inner law, the
  outer law and fixed concatenation and erasure identities.
  For either Boolean output context $M$ the implication from
  $p\leftrightarrow p'$ and $q\leftrightarrow q'$ to
  $M[p,q]\leftrightarrow M[p',q']$ is an allowed propositional
  tautology. The sites are Boolean, so substitutions cannot
  undergo capture. Intermediate codes in the graph laws are handled
  by the fixed interface-variable templates of
  [the one-hole argument](LINEAR-MICROCONTEXT-AXIOM-CERTIFICATES.md).
  This costs a bounded number of records and references per join.
* Apply the weighted small-piece construction of §3 of that note
  with threshold $\lfloor c\log(A+2)\rfloor$ for small fixed $c$.
  Heavy names and opaque leaves are individual labels, with their
  spellings certified by the joint syntax and Horner construction.
  Heavy labels, branch points of heavy subtrees, heavy terminals,
  chain groups of threshold mass and chain ends contribute
  $O(A/\log(A+2))$ records since the root count satisfies this
  bound. Each small piece has at most one hole and spelling of
  length $O(c\log(A+2))$ over a fixed decorated alphabet. The
  dictionary therefore has at most $A^{1/4}$ pieces for sufficiently
  small $c$. Proving their template laws directly costs a polynomial
  in the threshold and identifier width per piece, in total $o(A)$.

This supplies formation, erasure, and root evaluation identities
for all $J_j$ in $O(A)$ characters. The ordinary skeletons of $B,D$
and the additional opaque roots $G_i$ cost $O(A)$ as well. Build
the $C_j$ and translations by a joint series of conjunction
macros. There is one further reference group per conjunct.
Printing (3), applying the identities, generalizing over $v$ and
invoking §3 cost $O(\log(A+2))$ per root. No cumulative conjunction
is separately printed inside a marked subtree.

## 5. From the support to the original reflection line

Verify the nonpropositional instances of $B$ jointly by
[the name, substitution and induction tests](AXIOM-SUPPORT-CONVERSION.md#3-one-propositional-constraint-for-all-name-coincidences).
They have total explicit mass at most $A$. Starting with their
conjunction, apply (3) and the uniform lemma successively, deriving
the ordinary provability assertion for each next conjunction.
The final tautology $C_s^*\to D^*$ and ordinary evaluation identity
give $\operatorname{Deriv}(H_D)$ by the same propositional
constructor and MP. Formula formation and the closedness test for
$P$ use the explicit target.

Choose $B$ attaining the minimum. By §2, the actual shortest proof
of $D$ has length polynomial in $A$, so all additional references
in the combined proof have length $O(\log(A+2))$. Fresh identifiers
of this price exist even if the prefix used some very large names.
Append the above certificate to that unchanged prefix. Apply
[the numeral bridge](AXIOM-SUPPORT-CONVERSION.md#6-charging-the-literal-numeral)
to the actual term in $D$ at cost $O(A+N(|P|))$. The fixed
formalized Löb theorem and literal term equality give $\Box P$.
MP with the original reflection line proves $P$, establishing (1).

As a result the [matched restricted spectrum](AXIOM-SUPPORT-CONVERSION.md#7-a-bounded-scan-criterion-for-a-matched-spectrum)
works with $b(R(P))$ in place of $a(R(P))$, with the same
direct-tautology alternative. Only the upper estimate changes in
that proof. The lower comparison still uses weakening and the
short tautology counting family. In particular any sequence with
$\ell(P)/\rho(P)\to\infty$ must satisfy
\[
            (b(R(P))+N(|P|))/\rho(P)\longrightarrow\infty .
\]
This necessary condition puts no restriction on the size of
intermediate propositional reasoning. A very long compressed
nonpropositional axiom or target can still make the estimate too
large.

## 6. A complementary test directly on compressed reflection files

Suppose a raw file of length $k$ proves $D=R(P)$. From its actual
expanded lines take a conjunction $C$ of the distinct
nonpropositional axiom lines and actual Gen outputs. For this test
also include all generalized tautology axioms that start with a
quantifier as single conjuncts. Drop plain tautologies. Use a
fixed tautology seed. Propositional collapse gives $C\models_{\rm prop}D$.

**Direct test.** If $C\models_{\rm prop}P$, then $\ell(P)=O(k+1)$,
without the arithmetic templates or any expanded support bound.
Keep the given proof, append the conjunction of those lines and
then the tautological implication $C\to P$ and MP. Only
$O((k+1)/\log(k+2))$ distinct raw fields are used since their
total spelling is at most $k$ and the alphabet is finite. Each is
copied once to a fresh literal abbreviation, referring to the
earlier globally scoped definitions. The conjunction can be
assembled one conjunct at a time by a fixed propositional template,
each step charged a bounded number of indices and names of length
$O(\log(k+2))$. The literal spelling of the target $P$ comes from
[one substring extraction](SHORT-SENTENCE-LOWER-BOUNDS.md#1-linear-substring-extraction-with-paid-identifiers)
in $O(k+1)$ additional symbols. A fixed number of copies suffices.

In particular take the usual $\Box P=\neg A_P$ with
$A_P=\forall m\,\neg\operatorname{Bew}(m,\ulcorner P\urcorner)$.
Assume the actual $A_P$ is longer than $P$, as for the indicated
leading-marker positional codes and binary constructors. This atom
is absent from $P$. Suppose the direct test fails. A valuation
satisfying $C$ and falsifying $P$ must assign true to $A_P$.
Changing just this atom to false would violate $D$, so it must
falsify some conjunct of $C$. A positive Boolean occurrence of
$A_P$ in that conjunct is necessary, by Boolean polarity induction
(negation and the antecedent of implication reverse polarity).
A quantified line used as a whole atom cannot do this. Otherwise
the line would literally be $A_P$, impossible in consistent PA
since Löb and necessitation give $\Box P$. Thus an unprefixed
nonpropositional axiom must expose $A_P$ positively. In fact
the failure requires such a conjunct to change truth at the
countervaluation. Merely locating a positive occurrence does
not prove that the test fails.

Hence for any putative superlinear sequence and any fixed $d$,
eventually **every** reflection file of length at most $d\rho(P)$
fails the direct test and, under this spelling, has the stated
sensitive occurrence. Both the file test and the minimized support
test are bounded checks. Neither proves that all compressed
reflection instances admit linear conversion.

## 7. Verification scope

Separate AI contexts checked the outer-atom projection, the
per-binder cutoff, the witness induction and the two-slot charge.
Run `python -B verify_outer_support.py` for the schematic comparison
of the full closure and a projected marking procedure. The latter
tests private binders from the bottom up at each public stage,
marking when justified. This is sound by the same witness argument.
It includes all marks needed for completeness because a newly
justified private binder only restricts valuations by fixing an
additional private atom to true in a body test, consistently at
all its visible occurrences. The replay checks finite Boolean and
Gen structure. It does not generate PA proofs or certify the
asymptotic charge. The unrestricted joint question is open.
