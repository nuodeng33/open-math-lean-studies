# O1 — what fixed-template agreement with the proof checker guarantees

Use the same written Enderton files, charged abbreviations,
binary constructors, formula codes and external proof
length $\ell$ throughout. Let $C(p,y)$ be the natural
primitive-recursive expand-and-check predicate, with
its usual PA representation, and write
$B_0(y)=\exists p\, C(p,y)$. This note distinguishes
agreement on each fixed template from one PA proof
uniform over *all* syntax codes. It concerns which
assumptions suffice for a theorem about O1.

**Theorem.** For any nondecreasing primitive-recursive
function $f$ there is a $\Delta_1$ predicate $C_f$ such
that the following hold.

* It has exactly the same standard extension as $C$,
  even on individual pairs $(p,y)$. There is no change
  in the accepted files, in their price, or in which
  sentence any standard file proves.
* For each fixed arithmetic formula $\varphi$ there is
  a PA proof uniform in the proof code and in **all**
  numeral substitutions into $\varphi$ that $C_f$ and
  $C$ agree there. Thus the resulting boxes agree on
  each such family, also with any fixed common raw
  length test and a variable budget.
* The new provability formula $B_f(y)=\exists p\,C_f(p,y)$
  satisfies the ordinary derivability conditions, even
  with uniform unbounded modus ponens on sentence codes.
* For a standard fixed-width formula encoding there
  are sentences $P_i$ with $|P_i|=O(i+1)$ and, for
  all sufficiently large $i$,
  \[
      \ell(P_i)>f(i),\qquad
      \ell(B_f(\overline{\#P_i})\to P_i)=O(i+1) .        \tag{1}
  \]
  In particular $f$ can dominate any prescribed polynomial of the latter
  price and sentence length.

This is a separation of hypotheses. We do **not**
replace the intended natural proof predicate in the
main research line by $C_f$. A proof using syntactic
correctness uniformly in arbitrary formula codes has
an additional premise. In fact fast choices of $f$ violate the
standing fixed-height expansion bound of A1, as shown in §3.

## 1. A logical count and a finite diagonal

Choose the fixed arithmetic formula $G(v)$ of the
[finite diagonal construction](ADJACENT-JUMPS-AND-EXACT-LEVELS.md#how-many-jumps-follow-exceptionally-long-pauses)
for the primitive-recursive threshold
\[
                      L_i=(i+2)^2(f(i)+1).
\]
Use **only $C$** for the finite scan, which enumerates
all written files through $L_i$. In detail, let $J(e,i)$
compute the code of the formula obtained from the
two-input template with code $e$ by putting the
numerals of $e,i$ in its two free positions. Use
a formula $T(e,v)$ for the Boolean test that there
is no valid proof through $L_v$ with target $J(e,v)$,
and put $G(v)=T(\overline{\#T},v)$. Here the literal
open-template convention and the substitution function
are chosen consistently, with defaults on malformed
strings. There is no reference to $C_f$ in these
algorithms. The test is primitive recursive and can
use a $\Delta_1$ representation with PA-provable
functionality and totality. Thus for each standard
$i$ the sentence $G_i=G(\bar i)$ checks its own
bounded unprovability.

If it had a proof of length at most $L_i$, PA could
verify that particular successful witness for the
opposite test. Consistency precludes this. The resulting
finite negative scan is true and can itself be verified
in PA, with no price assumption here. Therefore
\[
                         L_i<\ell(G_i)<\infty .              \tag{2}
\]

Let $d(y)$ count occurrences of the literal implication
constructor in the formula coded by $y$. Use a fixed-width marked
character encoding, with a distinct constructor tag.
On arbitrary strings count this tag in the aligned
blocks, ignoring a trailing incomplete block. There is
no need to establish a full syntax test in order to
count. This defines a primitive-recursive function. Define
\[
      J_f(y)=\forall i\le d(y)\ G(i),\qquad
                       C_f(p,y)=C(p,y)\land J_f(y).
\]
Bounded quantification of the finite Boolean test can
again be represented by a $\Delta_1$ formula. One may
use the displayed spelling with an explicit graph
for $d$ and the fixed proof of the bounded test's
equivalence. The construction uses no assertion of
uniform PA truth of all $G_i$. Every standard $J_f(y)$
is true by (2).

## 2. What can be proved uniformly

For a fixed $\varphi(\vec v)$, substituting numerals
changes no implication count. This syntactic identity
has a PA proof uniform in the arguments by the
fixed constructor laws and the fact that canonical
numerals are terms. Prove $G_0,\ldots,G_{d(\#\varphi)}$
individually, then the guard on every such substitution.
This gives the stated template equivalences.
The lengths of those finitely many proofs can depend
on the whole template. For each fixed primitive-recursive guard, a primitive-recursive
length bound is available by generating the finite calculations
and maximizing over the bounded template list. A polynomial
bound for fast guards, or a prescribed primitive-recursive
bound independent of the choice of guard, does not follow.
The tautologies below already witness this distinction.

Ordinary necessitation for the new box follows by
noticing the given concrete file and supplying its
fixed guard. In the unbounded modus ponens theorem
the guard for the conclusion follows from that for
the implication, since
$d(\#(P\to Q))\ge d(\#Q)$ uniformly on well-formed
codes. Use ordinary unbounded proof combination for $C$.
For positive introspection notice the fixed
$\Sigma_1$ presentation of $B_f$ by formalized
$\Sigma_1$ completeness for $B_0$, translating back
to the actual spelling by the fixed equivalence if
needed. The target is a numeral instance of the fixed
formula $B_f$, so its guard is covered by the first
paragraph. This proves $B_f(\#P)\to B_f(\#\Box_f P)$
with the usual arithmetic code substitutions.
In particular ordinary Löb applies. Alternatively,
for any one fixed sentence the two literal boxes are
provably equivalent, so the ordinary rule transfers
directly.

## 3. Linear cost of the alternative reflection proof

Let $E$ be $0=0$. Form $P_i$ by placing $i$ copies of
$E\to$ before $G_i$, with the correct full parentheses.
The implication count of $P_i$ is at least $i$.
Since $E$ is true, both $P_i\to G_i$ and $G_i\to P_i$
have proofs of length $O(i+1)$ by using $E$ once
and ordinary propositional tautologies. More precisely
the first uses $E\to(P_i\to G_i)$ and the second is
itself tautological. Appending the first direction
to a proof of $P_i$ and applying modus ponens costs
at most $C(i+1+\log(\ell(P_i)+2))$ including references.
If $\ell(P_i)\le f(i)$ this contradicts (2) at
sufficiently large $i$. In fact the same comparison
excludes $\ell(P_i)\le L_i/2$ for large $i$.

For the new reflection sentence PA has the fixed
implication
\[
              B_f(y)\land i\le d(y)\ \longrightarrow\ G(i).
\]
Use the numeral instances $y=\overline{\#P_i}$ and
$\bar i$. The inequality for these concrete numerals
has a proof of linear length in $i+1$. A fixed
multitape machine scans the marked formula code and
tallies implication tags in unary. Compare the tally
to the requested binary input using a binary countdown
on a separate tape, returning to the low bit on each
decrement. The total work on the stated true inputs
is $O(i+1)$ by the geometric sum of trailing zero
runs. Use its acceptance formula for $i\le d(y)$
or append the fixed correctness theorem, proved by
induction on scanned blocks and the countdown.
The [charged run lemma](LINEAR-RUN-INTERNALIZATION.md)
therefore supplies the bound. Use it before the
constant number of final inference records. Thus only
$O(1)$ new references are charged for the latter.
No value of $L_i$ is computed on this path. Apply the
displayed implication and $G_i\to P_i$, proving (1).
In particular the alternative reflection prices tend
to infinity, since their literal conclusions are
distinct and the alphabet is finite.

In terms of the two-parameter function this gives
\[
       F_f(k,n)\ge f(\lfloor c\min(k,n)\rfloor)
\]
for some fixed $c>0$ and all sufficiently large $k,n$.
Indeed choose the index on the right. Both its sentence
length and its new reflection price fit.

### Why the expansion requirement matters

Let $T_i$ be $i$ nested implications with antecedent
$E$ and final consequent $E$, so $T_i$ is a propositional
tautology for $i\ge1$. Its one-line proof costs $O(i)$.
Use $m$ with $i=\lfloor c' m\rfloor$ for small fixed
$c'>0$, so the proof fits. Any proof of
$\Box_m^f T_i$ gives $G_i$ by dropping the length
test and applying the guard and the same concrete
tag-count proof. The linear scan proof uses $O(i/\log(i+2))$ records
for the run by the block construction, plus $o(i/\log(i+2))$
dictionary records at small enough block coefficient.
Even charging $O(\log(i+\ell+2))$ per reference after
a prefix of length $\ell$, with fresh names from an
interval beyond the prefix's number of distinct names
(skipping used names), costs at most
$O((i+1)\log(i+\ell+2))$ extra symbols. In particular
for $\ell\le f(i)$ the resulting cost including the
prefix is below $L_i$ for large $i$. This contradicts
(2). Hence every pointwise expansion function for the
guarded presentation exceeds $f(\lfloor c'm\rfloor)$
eventually. Choosing $f$ beyond all fixed-height
exponential towers, for instance iteration of doubling
exponentiation $x\mapsto2^x$ for $i$ rounds starting
at two, precludes the fixed-height budget bound of A1.

Uniform agreement on the canonical axiom files also
fails directly. A uniform proof of guarded acceptance
for the primitive-recursively generated one-line proofs
of $T_i$ would yield $\forall i\,G(i)$ by the uniform
count. Its numeral instances would have proofs of cost
$O(\log(i+2))$ from a fixed proof by instantiation,
contrary to (2). Thus neither template agreement nor
unbounded modus ponens silently supplies that uniform
axiom statement.

## 4. Comparison with the natural predicate

For the natural checker there is a primitive-recursive
bound $U_0(k)$ for converting arbitrary proofs of
$B_0(\overline{\#P})\to P$ of length at most $k$ into
proofs of $P$. Only existence of a very coarse bound
is needed. Use the standard syntactic diagonal proof
of Löb on the supplied file, expanding all macros if
necessary. For a given formula the template, substitutions
and proof-combination instances are primitive recursive.
To notice a particular file one may generate its complete
ground primitive-recursive verification by recursion on
the fixed definition of the checker. For primitive recursion
concatenate the base calculation and the specified
finite number of step calculations by primitive recursion,
using the fixed defining-equation proofs. This gives a
primitive-recursive generator, with no efficiency assertion.
All internalizations in the ordinary proof use only this
generator and the fixed syntactic derivability templates
of the natural box. Take the maximum over the bounded
file list, with invalid inputs skipped. Equivalently see
[the code-level construction](POLYNOMIAL-COMPRESSED-CERTIFICATES.md#73-apply-uniform-formalized-löb-to-sentence-codes).
Use a nondecreasing bound.

For example choose $f(i)=2^i(1+U_0(2^i))$.
At budgets $k_i$ above the linear reflection charge
in (1) and of order $i$, and
$n_i\ge |P_i|$ of order $i$, the **same** raw proof
files give
\[
 F_f(k_i,n_i)>2^i(1+F_0(\lfloor C(k_i+1)\rfloor,n_i))
\]
eventually for each fixed $C>0$. Indeed $C(k_i+1)<2^i$
eventually. The proof predicate changes only in the
antecedent of the tested reflection. In particular
there cannot be a single PA proof of
$B_0(y)\to B_f(y)$ uniformly on sentence codes in this
example. Specializing such a proof to $\#P_i$ and
certifying sentencehood by a separate polynomial scan
would transfer the short reflection to $B_0$ at
polynomial cost, a contradiction.

The [uniform-predicate transfer](SHORT-SENTENCE-LOWER-BOUNDS.md#2-robustness-under-a-change-of-provably-equivalent-proof-predicates)
therefore concerns a strictly stronger requirement
than agreement on every fixed substitution family.
No upper or lower gap for the intended $F_0$ follows
from changing this requirement. In particular this
example does not refute the polynomial conjecture for
the natural checker.
