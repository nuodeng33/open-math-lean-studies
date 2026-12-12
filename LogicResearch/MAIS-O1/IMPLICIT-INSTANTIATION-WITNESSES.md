# O1 — implicit witnesses in universal instantiation

A universal-instantiation axiom can certify a true comparison of
two enormous counts even when the grammar has no root for their
difference. The witness occurs inside the expanded result of
substitution. The same argument works for prefixes and suffixes of
compressed words, including many pairs with a common remainder.

This is a classical proof-length lemma for one implementation of
[MAIS-O1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O1.md).
It gives linear charged proofs of bracket-depth extrema as one
application. It leaves the full axiom-noticing criterion open.

## 1. The record convention and the bound

Use the finite-alphabet Hilbert system with literal acyclic string
abbreviations of [the syntax note](NEAR-QUADRATIC-CONVERSION.md#1-statement-and-implementation).
An axiom record may have a fixed group tag. For this result the
following detail of the record grammar matters.

* The checker accepts the formula
  \(\forall x\,\varphi(x)\to\varphi[t/x]\) when its two parts,
  **after expansion**, are literally related by ordinary free
  substitution and \(t\) is free for \(x\). A separate instantiating
  term field is either absent or optional and can be omitted. A fixed
  variable name can be supplied if the record calls for one.
* A literal macro may end inside a term, and a use may join two
  fragments inside the term which witnesses the substitution.
  There is no requirement that the witness have its own abbreviation
  or that a boundary pointing to it be printed. All proof and
  definition characters, tags, names and premise references are
  charged. Small indices have logarithmic cost.
* We use zero, successor, addition, multiplication, equality,
  negation, implication, universal quantification, MP and Gen.
  Closed terms are free for the chosen variable. The proof uses
  classical propositional logic and the usual fixed PA proofs for
  arithmetic and primitive-recursive finite word graphs.

[The A1 description](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A1/MAIS-A1.tex#L104)
specifies tagged axiom records and expanded Enderton checking. It
does not list all record fields. Section 6 below distinguishes a
checker that requires a separate term.

Let \(m\) count the nodes in a joint binary grammar of literal words
and any supplied integer circuits below. A word rule is a fixed
letter, the empty word or a concatenation of two earlier words.
Let \(r\) count the requested comparisons or pairs, counting each
member of a shared group once. Put
\[
                 M=m+r+1,\qquad K=M\lceil\log_2(M+2)\rceil .
\]

**Theorem.** In this convention the following true assertions have
a joint PA proof of written length \(O(K)\).

1. Weak, strict and equality comparisons of outputs of acyclic
   addition circuits with constants zero and one. This extends to
   signed values computed by addition, subtraction, minimum and
   maximum, with their selected branches certified.
2. Prefix and suffix relations between designated grammar words,
   including properness when requested. For a group of prefix
   requests one can certify a common right remainder. For a group
   of suffix requests one can certify a common left remainder.
3. The exact minimum and maximum prefix weights and total weights
   of every grammar word for fixed integer letter weights. In
   particular one can certify one-type Dyck balance and strict
   positive interior depth.

The assertions use closed arithmetic terms for word codes and
counts, with signed values represented by pairs. We do not print
the binary numerals for their values. A joint proof may retain
individual results as lines or conjoin them using shared prefixes.
The \(O(K)\) bound includes the grammar-dependent definitions.
For \(m=O((k+1)/\log(k+2))\) and \(r=O(m+1)\) the bound is
\(O(k+1)\), even when appended to a \(k\)-symbol file. This is
the scale given by the [packing lemma](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md#1-packing-the-charged-string-grammar).

### One-hole contexts and proof charges

A context here is just its two literal strings to the left and
right of one hole. If \(C\) has halves \(p,q\) and \(D\) has
halves \(u,v\), then \(C[D]\) has halves \(pu,vq\). Print a
filled context by the two names around its argument. In particular
the right halves carry every required closing parenthesis. This
uses ordinary string definitions only. A reference to an empty
fragment can be omitted.

A fixed PA theorem on numbers or strings stands for a fixed finite
derivation with its graphs expanded in the arithmetic language.
Specializing it at a bounded number of named closed terms costs
a bounded number of records and references. Use fixed fresh
variables for graph witnesses. Occurrences of the contexts
below obey the same bound because their outer halves are already
named. There are \(O(M)\) definitions and proof steps in the
construction. With a previous file of length \(k\), fresh small
identifiers and new indices have width \(O(\log(k+M+2))\).
The total is \(O(k+K)\), using
\(M\log(1+k/M)=O(k)\). No upper bound on the time for the
checker to expand the records is required.

## 2. The implicit instantiation step

Let \(\Psi(x)\) be a conjunction of equations \(E_i(x)=F_i\),
where each \(F_i\) is closed. For a single equation omit the
conjunction. Suppose there is one closed term \(t\) for which
every expanded \(E_i(t)\) is **the same term string** as \(F_i\).
Let \(\Theta\) be the conjunction, in the same order and with
the same bracketing, of \(F_i=F_i\). Write
\[
           (\forall x\,\neg\Psi(x))\ \to\ \neg\Theta .       \tag{1}
\]
This is precisely the instantiation axiom with body
\(\neg\Psi(x)\). In the situations below there are no other
quantifiers inside \(\Psi\). The right member is written entirely
from the \(F_i\), with no separate text for \(t\). Conversely,
semantic equality of arithmetic values alone would not make (1)
an instance.

Reflexivity for each \(F_i\), conjunction and propositional logic
give \(\neg\forall x\,\neg\Psi(x)\), our spelling of
\(\exists x\,\Psi(x)\). Reflexivity uses the fixed equality theorem
instantiated at the **available** \(F_i\). With a bounded number
of references per equation and shared conjunction prefixes this
takes \(O(1+\#\{i\})\) records and references. For example conjoin
by \(\neg(A\to\neg B)\), which uses each operand once. Every
occurrence of \(x\) in the body must be replaced by the very
same term, including its closing punctuation.

## 3. Nonnegative and signed counts

To each additive node of value \(a\) associate
\(C_a(x)=S^a(x)\). Use the identity hole for zero, successor
for one, and literal composition for a sum. Write
\(\widehat a=C_a(0)\). The identities
\[
               \forall x\ C_a(x)=x+\widehat a              \tag{2}
\]
are obtained jointly by the fixed successor and associativity
laws. More explicitly, at a join for \(a+b\) instantiate the
outer identity at \(C_b(x)\), use the inner identity at \(x\)
and the outer identity at \(\widehat b\). Associativity gives
(2) since \(C_a(\widehat b)\) is literally
\(\widehat{a+b}\). Commutativity also gives the ordinary sum
equation between the three closed terms. This uses a bounded
number of references per join. Repeated occurrences of the same
value give identical expanded successor strings even for different
circuits.

For any requested true \(a\le b\), take
\[
 \Psi(x)=(C_a(x)=\widehat b),\qquad
 \Theta=(\widehat b=\widehat b).
\]
The witness in (1) is \(S^{b-a}0\). It exists as a literal term
even if no node represents it. For example in the notation with
successor spelled as an opening, its argument and a close, the
result has \(a+(b-a)=b\) opens and exactly \(b\) closes. Thus the
full term, including every trailing delimiter, is \(\widehat b\).
The existential from §2 and (2) imply
\(\exists x\,(x+\widehat a=\widehat b)\), hence
\(\widehat a\le\widehat b\). For strict inequality compare
\(a+1\) with \(b\). Equalities also follow directly by literal
reflexivity. Empty differences and zero inputs are allowed.

For signed outputs use \((a^+,a^-)\) to represent \(a^+-a^-\).
Addition is componentwise and subtraction interchanges the two
components of the subtrahend before addition. A comparison reduces
to the nonnegative one
\[
              a^+ + b^-\ \le\ b^+ + a^- .
\]
For a minimum or maximum choose a correct branch externally, certify
the corresponding comparison and use its two components as the
output. Equality of the two values permits either branch. Fixed PA
lemmas on pairs justify these operations without computing any
canonical difference. Formally the output relation accepts any
pair representing the value, with pair equality defined by equal
cross-sums. Thus every original node introduces only a
bounded number of additional unsigned nodes and fixed proof steps.
An earlier branch is settled before its value is used again.
This proves part 1.

## 4. Prefixes, suffixes and common remainders

The word code used as the argument of the arithmetic predicates
can be the usual leading-marker positional code in any fixed
base admitting the alphabet. Denote its closed term for \(u\)
by \(L_u\). The [word-code lemmas](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md#2-linear-proof-of-arithmetic-identities-for-a-whole-compressed-string-grammar)
give the concatenation graph, lengths and word-code validity at
the stated price.

Choose a separate constant radix \(B>|\Sigma|\), \(B\ge2\), with
distinct digits \(1\le d_c<B\). Use a fixed literal numeral for the
constant \(d_c-1\) in the following constructor:
\[
             T_c(x)=S\big((B\cdot x)+(d_c-1)\big).
\]
In particular every nonempty composition starts with a successor.
Let \(T_\epsilon(x)=x,\ T_{uv}(x)=T_u(T_v(x))\) and use \(1=S0\)
literally. Take the **first** letter as least significant. For
\(u=c_0\cdots c_{n-1}\) put
\[
  p_u=B^n,\quad f_u=\sum_{i<n}d_{c_i}B^i,\qquad
  T_u(x)=p_u x+f_u,\quad 0\le f_u<p_u .                     \tag{3}
\]
At a join use \(p_{uv}=p_u p_v\) and
\(f_{uv}=f_u+p_u f_v\). Closed term macros give both coefficients.
A fixed number of PA instances of distributivity, order and the
composition identity prove the uniform identity in (3) per rule.
The arithmetic graphs taking \(L_u\) to its power and reversed
digit value use the same concatenation laws by finite word induction.
This connects (3) to the actual words without a base-conversion
algorithm or any assumption that the formula code radix equals
the numeral radix.

For each true prefix relation \(v=uw\), use
\[
              \Psi(x)=(T_u(Sx)=T_v(1)).
\]
There is a closed \(t\) with \(T_w(1)\) literally \(S(t)\).
For \(w=\epsilon\) take \(t=0\). Otherwise delete just the
outer successor wrapper of the first letter's constructor,
including its own final close. By composition \(T_u(S(t))\)
is exactly \(T_v(1)\), so (1) gives
\[
                     \exists x\ T_u(Sx)=T_v(1).              \tag{4}
\]

**Decoding in PA.** Put \(E(w)=p_w+f_w\) on words. PA proves
the following fixed implication for arbitrary word codes \(u,v\)
and natural \(x\), using word notation for their decoded values:
\[
 p_u(x+1)+f_u=E(v)
 \ \Longrightarrow\
 \exists w\,\big(v=uw\ \land\ E(w)=x+1\big).                 \tag{5}
\]
Indeed \(p_u\le E(v)<2p_v\le Bp_v\), so \(|u|\le|v|\).
Take the first \(|u|\) letters of \(v\) and the rest by the
ordinary finite word splitting graph. Reduction modulo \(p_u\)
identifies the reversed digit value of that first part with
\(f_u\). The lengths agree, so uniqueness of the fixed-length
digit expansion and injectivity of the digit map give precisely
\(u\). Cancel \(p_u>0\) in the concatenation equation to obtain
\(E(w)=x+1\). All these arguments are finite inductions or
elementary arithmetic in PA. The marker also makes \(E\) injective
since \(B^n\le E(w)<B^{n+1}\) for a word of length \(n\).
The use of \(Sx\) in (4) enforces the required positive marker.

Substituting (3) into (4) and applying (5) proves the ordinary
arithmetic prefix predicate on \(L_u,L_v\). A proper prefix
additionally uses the strict length comparison of §3. For suffixes
reverse every word by exchanging the two children at each grammar
join. One fixed PA reversal law per join identifies the new word
codes, and the same argument applies.

**A shared remainder.** For a nonempty group
\(v_i=u_iw\) with the same \(w\), keep all the equations
\(T_{u_i}(Sx)=T_{v_i}(1)\) together in (1). The result has the
same witness at every occurrence, so one obtains their existential
conjunction. After (3)–(5) each pair has a remainder with code
value \(E(w_i)=x+1\), hence all remainders agree by injectivity.

Here are the proof charges for that last inference. With the
common hypothesis \(\Psi(x)\), extract every conjunct by a
backward pass through the named prefixes. From the first pair
obtain existence of a word with value \(x+1\). For a fresh
variable \(y\), under the additional fixed condition that \(y\)
is a word of that value, infer the literal concatenation graph
for each pair with remainder \(y\), by (5) and uniqueness. Use
one such implication per pair and conjoin under the same
hypotheses. Generalize and eliminate the two existential witnesses
by first-order logic, retaining the single existential for the
common word. The growing conjunctions use only the same fixed
variables \(x,y\), so the proof can name their prefixes once.
The elimination steps use fixed logical templates with the
conjunctions referenced as whole formulas. There is no repeated
substitution of a large term into their interiors. Reversal
gives the common left-remainder assertion for suffixes, using the
same reversal graph on the shared word.

**Two boundaries.** For an individual true decomposition
\(v=pws\), with \(p,v,s\) given, the prefix and suffix tests plus
\(|p|+|s|\le|v|\) suffice to prove existence of the middle word.
PA splits at the two nonoverlapping boundaries. This includes
the empty middle. It does not identify the middle with an arbitrary
other supplied substring without an additional test.

## 5. Exact extrema and bracket depth

Fix any bounded integer letter weights. For a grammar word \(X\)
let \(b_X\) be its total weight, and \(l_X,h_X\) the minimum and
maximum prefix weights, including the empty prefix. The terminal
values are constant. At \(X=YZ\) use
\[
 \begin{split}
 b_X&=b_Y+b_Z,\\
 l_X&=\min(l_Y,b_Y+l_Z),\\
 h_X&=\max(h_Y,b_Y+h_Z).
 \end{split}                                                \tag{6}
\]
The primitive-recursive graph for these three quantities obeys
(6) by splitting a prefix according to its endpoint. This is
one fixed PA lemma. With signed pairs, every comparison and
branch choice in (6) has the proof of §3. Thus the graph
instances for **all** nodes have joint cost \(O(K)\), even
when individual values have exponentially large magnitude.
Reverse the grammar to obtain suffix extrema as well.

Assign weights \(+1,-1,0\) to open parenthesis, close parenthesis
and neutral characters. The one-type Dyck test is \(b_X=0\)
and \(l_X\ge0\). For a single enclosing pair also require an
opening first and a close last. Strip those two characters and
test the interior by (6). This is equivalent to total balance
and strictly positive depth at every nonempty proper prefix
when the two boundary characters are present. The height is
given by \(h_X\). The strip is simultaneous at all designated
roots. Use a finite-state pass which skips the first letter,
delays the most recent letter and at the end omits that last
letter, checking the two boundary tags. For every rule and
incoming state keep one output and exit state. The fixed
concatenation law and positive spelling equality certify the
pass in PA with a constant number of templates per rule.
Roots shorter than two fail the boundary test.

On a stream of preorder constructor labels the weights
\(\operatorname{arity}-1\) also give the ranked single-sort tree
test. The total is \(-1\), and every proper prefix has
nonnegative weight, as seen by counting pending slots starting
at one. A last-letter strip gives the proper-prefix test.

These tests **do not** by themselves verify the arities of
a fully parenthesized expression. For example, let \(A,B\) be
atomic formulas and use the prefix tags \(\mathtt{>}\) and
\(\mathtt{!}\) for implication and negation. The raw word
\(\mathtt{(>(!}AB\mathtt{))}\) has the correct bracket depth,
and its constructor preorder is the valid preorder for
\((\neg A)\to B\). Its closing punctuation instead puts both
children inside the negation. The prescribed grammar rejects
it. Typed matching, binder scope and the recognition of arbitrary
axiom instances remain separate obligations for the
[axiom-noticing criterion](AXIOM-NOTICING-CRITERION.md).

## 6. What a mandatory witness field would change

When a checker accepts (1) by formula matching, the proof never
has to name its hidden term separately. If a record requires a **separate** field
for the instantiating term, the same proof must charge that field.
With literal abbreviations permitted there too, a sufficient
additional resource is a joint binary grammar with \(h\) extra
nodes supplying all the hidden terms as designated roots. The
bound becomes \(O((M+h)\log(M+h+2))\), including one field
reference per use. This counts also the ordinary visible terms
in fixed template instantiations by their existing macros.
One can always extract a single witness from an expanded instance
using a [substring cut](SHORT-SENTENCE-LOWER-BOUNDS.md#1-linear-substring-extraction-with-paid-identifiers).
That does not give \(h=O(M)\) for many unrelated cuts.
A mandatory uncompressed spelling or a charged pointer into the
expanded output would need its own price analysis. No lower bound
against other proof methods is claimed for these variants.

## 7. Finite checks

Run `python -B verify_implicit_instantiation.py` with assertions enabled.
The toy parser matches (1) from its expanded formula alone and checks
that repeated occurrences give a single closed term. It rejects a
deliberately altered occurrence of equal arithmetic value but
different syntax. The test also covers a witness whose spelling
has no standalone grammar root.

The replay tested 2,048 unary comparisons and two shared differences,
1,922 prefix and suffix pairs, 1,200 groups of shared or mismatched
remainders and the prefix extrema of all 1,093 words of lengths
zero through six over three bracket/neutral letters. An unexpanded
stress example used 889 rules for a formula and a term whose lengths
had 148 and 133 bits. These are structural checks. They do not
generate or verify PA proof files or settle the full O1 bound.
