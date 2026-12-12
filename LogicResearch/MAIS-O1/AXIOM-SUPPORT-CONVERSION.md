# O1. Conversion from a finite support of axioms

Research note, 12 December 2026. This gives a linear conversion criterion minimized over **all** ordinary derivations, a matched joint spectrum on a subclass and a necessary condition for superlinear speedup. It depends on the natural PA templates described below. No generated PA proof files or formalization are claimed.

## 1. Bounds

Use the Enderton realization of [the syntax note, §1](NEAR-QUADRATIC-CONVERSION.md) with literal macros, all propositional tautologies, generalized logical axioms, MP and the single-formula generalization rule. For unbounded derivability use ordinary **expanded** proofs allowing open intermediate formulas but no open assumptions. Assume PA-provable uniform equivalence of unbounded provability on closed sentences with this presentation. Use direct positional formula codes. Write $R(P)=(\Box P\to P)$ and $\rho(P)=\ell(R(P))$.

For a theorem $D$ starting with implication put
\[
 a(D)=\min_{\mathcal A}\sum_{B\in\mathcal A}(|B|+1),
 \qquad \mathcal A\vdash_{\rm MP,Gen} D .
\]
Here $\mathcal A$ is a finite set of actual ordinary axiom instances, including any generalization prefixes. Count distinct literal formulas, with no restriction on inference count. This is an auxiliary parameter and leaves the proofs and charges in $\ell$ unchanged.

**Support theorem.** Under the natural code and fixed arithmetic template conventions of [Linear code certificates](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md) and [Linear microcontexts](LINEAR-MICROCONTEXT-AXIOM-CERTIFICATES.md), put $A=a(R(P))$ and $p=|P|$. For aligned fixed-width formula-character codes,
\[
                 \ell(P)\le \rho(P)+O(A).                    \tag{1}
\]
For general direct positional codes,
\[
 \ell(P)\le \rho(P)+O\big(A+
 (p+2)\log(p+2)\log(2+\log(p+2))\big).                        \tag{2}
\]
The certificate uses the support and target independently of the contents of the shortest reflection file. The latter is used only as an unchanged prefix and for final MP.

In the aligned case this gives linear conversion in the length of **any supplied proof** whose distinct expanded axioms have total spelling linear in that length. In particular it covers all plain reflection proofs with arbitrarily many different substitution parameters. The output uses charged abbreviations. The same linear conclusion holds for general positional codes when the last term in (2) also fits the budget.

If the supplied length is $k$ and its own support weighs $A'\le Ck$,
one may retain that proof as the prefix. The additional number of
references on the aligned route is $O(1+A'/\log(A'+2))$, each now
charged at $O(\log(k+2))$ characters. Their product is $O_C(k+1)$
by monotonicity of $x/\log(x+2)$. Thus the preceding assertion does
not assume that the supplied file is shortest.

## 2. A bounded support test and a short list of endpoints

Call the implication in MP its major premise and the antecedent its minor premise. Every proved implication is reached from an axiom along successive right children. Indeed follow its major premises backwards as long as it is obtained by MP. They all start with implication, so none came by generalization. Thus every minor premise is a left child along an axiom's right spine. These left-child occurrences are disjoint within each axiom. For the set $L$ of distinct minor premises in a proof from a support of weight $A$,
\[
                \sum_{C\in L}(|C|+1)\le 2A.                 \tag{3}
\]
Choose just one occurrence for each distinct minor. The target $D$ is a right-spine subformula of an axiom and $|D|\le A$.

Keep the lines used for $D$. Any generalization output starts with a quantifier, so its first use other than further generalization is as a minor premise. Such a use exists along a dependency path to $D$ because $D$ starts with implication. Each generalization output and input is therefore a subformula of a minor premise. Every MP output is a right-spine subformula. Consequently the entire needed derivation can be restricted to subformulas of the support. Conversely, forward closure in this finite set uses only permitted rules.

Thus $a(D)\le t$ is decidable by bounded enumeration of supports, literal axiomhood tests and finite closure. No unbounded proof search is required. The closure also supplies a proof with $O(A)$ distinct lines of length $O(A)$, so $\ell(D)=O(A^2)$ even with charged references.

Remove duplicate lines by redirecting to first occurrences and prune unused lines. For each line in $L$ obtained by generalization, retain the starting input of its whole consecutive generalization chain as well. The sum of the lengths of these extra inputs, with one added per formula, is at most (3), since each is a subformula of its terminal line. Retain all used axioms, all minor premises and $D$. This gives a chronological list $D_1,\ldots,D_s=D$ of total spelling $O(A)$ and $s=O(A/\log(A+2))$ by distinct strings over a fixed finite alphabet. Each endpoint is one of the following.

1. An actual axiom.
2. A universal prefix on an earlier endpoint. The required prefixes have total length $O(A)$.
3. A propositional consequence of preceding endpoints. Follow the major path back to its axiom. Every minor used on that path is an earlier endpoint, so repeated propositional MP suffices even with intermediate consequents omitted.

### 2.1. Derivability of the endpoints

Put $C_1=D_1$ and $C_j=C_{j-1}\land D_j$ with a fixed Boolean spelling of conjunction. Use the canonical Horner term $H_u$ for the code of a literal word $u$ as in [Linear code certificates, §§1–2](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md). Prove ordinary unbounded $\operatorname{Deriv}(H_{D_j})$ and $\operatorname{Deriv}(H_{C_j})$. For the latter use a fixed syntactic conjunction constructor. In case 2 use the fixed arithmetized constructor for a finite sequence of generalizations. The explicit prefixes have the linear syntax certificate of [Linear microcontexts, §3](LINEAR-MICROCONTEXT-AXIOM-CERTIFICATES.md).

For case 3, $C_{j-1}\to D_j$ is a genuine propositional tautology. Build the full Boolean skeleton of each $D_i$ once using its maximal non-Boolean subtrees as opaque leaves. Across the $D_i$ the mass is $O(A)$. The weighted forest construction and uniform context law in [Linear microcontexts, §§2–3](LINEAR-MICROCONTEXT-AXIOM-CERTIFICATES.md) use $O(A/\log(A+2))$ grammar joins plus a shared small-piece dictionary. Adjoin the $C_j$ and the required implication roots by $O(s)$ further Boolean joins. The canonical $H_u$ ensures that repeated identical leaf strings give identical expanded evaluation predicates across the $D_i$. The translated implication roots are therefore permitted tautology axioms. Their evaluation identities prove the arithmetic tautology predicates and then derivability. One fixed arithmetized MP with the previous conjunction gives the endpoint. Treating every $D_i$ as an unrelated propositional letter would be invalid.

The cumulative conjunction is written through shared literal macros. No intermediate proof sequence has to be copied into the certificate. After dictionary construction the large requests cost $O(\log(A+2))$ each. Case 1 and the closure of $P$ require the following uniform treatment of names.

## 3. One propositional constraint for all name coincidences

Take the explicit fields in the argument, including the endpoint forest, the target and a fixed number of syntactic subfields per axiom. Their total length is $O(A)$. A substitution term can be taken from an actual substituted occurrence in the target, or be a fixed small closed term if there is no free occurrence. Include these terms too. Let $v_1<\cdots<v_d$ be the distinct variable names in literal lexicographic order, with total spelling $O(A)$ and $d=O(A/\log(A+2))$.

Use the same free arithmetic variable $z$ in the following formulas:
\[
 Q_i(z)=(z=H_{v_i}),\qquad
 B_i(z)=\operatorname{Word}(z)\land\operatorname{LexLe}(z,H_{v_i}).
\]
Here $\operatorname{LexLe}$ is the fixed arithmetic relation on decoded strings. Prove jointly
\[
 {\cal O}(z)=
 \bigwedge_i(Q_i(z)\to B_i(z))\land
 \bigwedge_{i<d}\big((B_i(z)\to B_{i+1}(z))\land
                         (Q_{i+1}(z)\to\neg B_i(z))\big).       \tag{4}
\]
For the empty case use a tautology. Each adjacent strict comparison has a common prefix and a first differing letter or is a proper-prefix comparison. Supply these components. Their total length is $O(A)$ since each name participates in at most two adjacent comparisons. Pack them together by [Linear code certificates, Lemmas 1–3](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md). Fixed PA concatenation and order lemmas prove each comparison in a bounded number of additional records, including empty-prefix and proper-prefix cases. Transitivity gives the clauses of (4). Use shared prefixes to conjoin them. The cost is $O(A)$ once.

Every propositional valuation satisfying (4) sets at most one $Q_i$ to true. Indeed $Q_i$ forces $B_i$ and then every later $B_j$, whereas $Q_j$ for $j>i$ forces $\neg B_{j-1}$. No valuation needs to select a name. If $S(z),T(z)$ are disjunctions of name tests with disjoint sets of names, then
\[
             {\cal O}(z)\to\neg(S(z)\land T(z))
\]
is literally a propositional tautology. Either disjunction can be a single name test. A disjunction all of whose labels are the particular $x$ implies $z=H_x$ by propositional logic alone. Every use of (4) costs one macro reference. There is no list of all pairwise inequalities and no name-by-parameter table.

## 4. Explicit syntax and the common query variable

For a term $t$ let $V_t(z)$ be the disjunction of its variable-occurrence tests $Q_i(z)$, using a fixed contradiction for the empty disjunction. For a formula or term $u$ build the Boolean expression $F_u(z)$ by using $Q_i(z)$ at a variable, false at a constant, $\neg Q_i(z)\land F_{\rm body}(z)$ at a binder $\forall v_i$ and the disjunction of the child expressions at other constructors. In particular $F_t=V_t$ for terms. The fixed syntax recursion gives
\[
       \operatorname{Free}(H_u,z)\ \longleftrightarrow\ F_u(z).
                                                                    \tag{5}
\]
At selected name occurrences, including binder labels, one may similarly form disjunctions of their $Q_i$ without binder suppression. Use a fixed finite set of colors with one disjunction per color.

These words and proofs have joint linear cost. Treat a name as part of the label weight at its leaf or binder, with its actual character mass. For $h=\lfloor c\log(A+2)\rfloor$ and $A$ sufficiently large, apply the heavy-subtree proof of [Linear microcontexts, Lemma 3](LINEAR-MICROCONTEXT-AXIOM-CERTIFICATES.md). A label of weight at least $h$ is its own constructor. A terminal heavy subtree with light label and light children is a closed small piece. Two-heavy-child branch points are individual joins. On a one-heavy-child chain keep heavy labels separate and greedily group the remaining nodes together with their light side subtrees until their combined mass reaches $h$. There are $O(A/h)$ heavy labels, terminal heavy subtrees, two-heavy branches and chain remainders, using the bound on root requests. Each small group has weight $O(h)$ and has at most one hole. This also handles names of unbounded length on internal binder nodes.

A small piece is a literal string on a fixed enriched alphabet including colors and any typed hole. There are at most $A^{1/4}$ different small pieces for sufficiently small fixed $c$. For each one, the formation, code and composition proofs by direct traversal have polynomial cost in $h+1$. Each local operation of (5) uses the child placeholder once. The uniform context law has a variable subtree code at the hole with its fixed arithmetic free-variable predicate. Composition uses the propositional congruence tautology for a Boolean context. For the extra color disjunctions take unions by OR of the component tests. At individual long names use the syntax witness and canonical code of the packed name forest. The dictionary costs $o(A)$ including index overhead. The $O(A/h)$ occurrences and joins cost $O(A)$.

The variable $z$ is an arithmetic argument. The syntax binders represented by $u$ do not bind $z$ in these expressions. A closed $P$ makes $\neg F_P(z)$ tautological, because every positive occurrence is blocked by a binder with the identical test on its path. If $x$ does not occur free in $u$, then $\mathcal O(z)\land(z=H_x)\to\neg F_u(z)$ is tautological. Use (4), (5), and generalize or specialize at the closed code of $x$. Formation and the first of these tests prove $\operatorname{Sent}(H_P)$. This step does not infer closedness from ordinary derivability of an open formula.

## 5. Simultaneous substitution for arbitrary changing parameters

The fixed-parameter transducer of [Linear microcontexts, §4](LINEAR-MICROCONTEXT-AXIOM-CERTIFICATES.md) alone would not bound the total cost over many substitutions. Here each request consists of an explicitly supplied source $\alpha$, target $\beta=\alpha[t/x]$, name $x$ and term $t$. Take all the true requests occurring in the selected axiom bodies. The total spelling of sources, targets and parameters is $O(A)$. Only genuine free-for instances are used.

### 5.1. Local states and their arithmetic meaning

Use two bits $b,c$ as incoming state. The bit $b$ records protection by an $x$-binder. The bit $c$ records a possible capture by some binder of a name in $t$. Define a fixed syntactic relation $J_{bc}(u,v;X,T)$ on source and target codes and the name and term codes. Include all sort conditions. For $b=1$ require literal equality $v=u$. For $b=0$ require the free-for condition, literal free substitution with result $v$, and, if $c=1$, no free $X$ in $u$.

Color every variable leaf and binder in the source as equal to $x$ or different from $x$. For a binder also choose safe or risky, choosing safe exactly when its name does not occur in $t$. The local transition rules are as follows.

* At a variable leaf replace it by the whole term $t$ precisely for an equal mark with $b=0$. This case requires $c=0$. All other leaves are unchanged.
* At a binder keep its spelling. Pass $b\lor[\text{equal}]$ and $c\lor[\text{risky}]$ to its child. A safe mark requires that its name be absent from $t$.
* All other constructors pass the unchanged state to the corresponding children.

By fixed PA syntax recursion these are sufficient local laws for $J$. At a binder different from $x$, a risky mark forces absence of free $x$ in the child when unprotected. A safe mark permits replacement without capture. An equal binder protects the body and prevents any free $x$ from escaping. The required states exist on every genuine request by the original free-for condition.

### 5.2. Aggregating all name conditions

For a piece $C$ of a request, let $E_C,N_C,S_C$ be the disjunctions of $Q_i(z)$ at its equal marks, different marks and safe binders respectively. Exclude any child hole. Compute the three expressions by the colored forest construction of §4. The entire name obligation is
\[
 \begin{split}
 O_C(X,T)=\forall z\ [\,
 &(E_C(z)\to z=X)\ \land\
   (N_C(z)\to z\ne X)\\
 &{}\land(S_C(z)\to\neg\operatorname{Free}(T,z))\,].
 \end{split}                                                   \tag{6}
\]
Only the outer fixed template contains the parameter positions $X,T$. A large $t$ is never inserted separately into the text of each safe-binder clause.

For the whole request, (4) gives the two disjointness implications with $N_C(z),z=H_x$ and with $S_C(z),V_t(z)$. The equal marks have only the name $x$. All are actual tautology consequences because the colors were chosen on the literal strings. Using (5) for $t$ and generalizing $z$ gives (6) for the root with $X=H_x,T=H_t$. This costs a bounded number of references per request after the shared dictionaries.

At a join, each parent disjunction is assembled as the OR of the component disjunctions. From (6) for the parent infer (6) for each component in a bounded number of steps. Instantiate at $z$, use the three propositional inclusions into the parent tests, then generalize back, with the parent condition closed in $z$. The formulas $E_C(z),N_C(z),S_C(z)$ at this fixed variable already have literal macros. Propositional inclusions may use the actual expanded tests. No case split over all names or all variable parameters occurs.

### 5.3. Pairing the source and the output

Decompose the request on the source tree with each replaced leaf paired with the **entire inserted term** at that leaf in the target. At every node charge both its source and target label spellings, counting all of the replacement at a replaced leaf. Sum of the masses is $O(A)$, even with repeated terms, since their occurrences are disjoint in the explicit targets. Incoming states and marks cost only finitely many extra characters per source node. A context hole is a whole source subtree paired with the corresponding whole target subtree. It is never cut inside an insertion.

Apply §4 to these weighted decorated trees. A small piece now contains both local spellings. A dictionary proof for a closed piece proves $J_{bc}$ under (6) and the parameter sorts. For a one-hole pair $(C,D)$ the statement, in code notation with the usual prefix and suffix concatenation graphs implicit, is
\[
  O_C(X,T)\ \land J_{b'c'}(u,v;X,T)
      \ \longrightarrow\ J_{bc}(C[u],D[v];X,T).               \tag{7}
\]
Include parameter sorts and the fixed incoming and hole states. If the piece contains an inserted term $t_*$, include the extra hypothesis $T=H_{t_*}$. All local insertions in one piece are identical and are written in its paired spelling. If it has none, no such hypothesis is used. This last convention matters for arbitrarily many different large terms.

To prove (7), walk the small paired tree. At a marked label $y$ specialize (6) to $H_y$. The appropriate disjunction is true by the occurrence of the reflexive equality $H_y=H_y$. All formulas of this local derivation, including the tests with the substituted argument, have polynomial size in $h+1$. This is done only inside the small dictionary. The local laws of §5.1 then build (7), including both free-for and no-free-variable conclusions. The variables $X,T$ occur a bounded number of times in the final interface outside the disjunctions. Instantiating that interface with the actual closed parameter terms therefore costs a bounded number of references. If present, the extra insertion equality is reflexivity on identical expanded Horner terms. It is discharged at the piece, not propagated as a growing conjunction.

For an individual heavy constructor use the same one-node laws with its actual name and any inserted term via their macros. Name formation and term formation have already been certified in §4. The tests at such a constructor have only a bounded number of occurrences, so specialization at its own name remains a bounded-reference operation. First propagate the whole name obligations from the roots to the pieces using §5.2. Then compose the paired syntax graphs and (7) from the pieces upwards, using the fixed concatenation graph laws for both sides and instantiating the inner and outer hole statements. At a closed root the state is $00$. The result is the desired literal capture-free substitution predicate. In particular this proof never substitutes into the interiors of the aggregate tests of a large composite piece.

The paired alphabet has fixed size. Decreasing $c$ in §4 keeps the dictionary below $A^{1/4}$ types with polynomial cost in $h$ per type. The other operations involve $O(A/\log(A+2))$ pieces, joins and requests with a bounded number of formula records and identifiers each. The total is $O(A)$ written symbols for all the different $x,t$ pairs together.

### 5.4. Other axiom groups

For atomic equality replacement pair the two actual atomic trees, marking the changed leaves. The unmarked parts agree literally. At the marked source and target leaves require the respective names $x$ and $y$ from the equality antecedent. These are just two positive aggregate tests of the first kind in (6). The local law is now the syntactic predicate of allowed selected replacement, closed under the identical term constructors. It is proved and composed by the same paired-piece argument. This avoids materializing a flattened intermediate formula in which a very long replacement name might occur many times.

Use the explicit tautology result of [Linear microcontexts, Theorem 4](LINEAR-MICROCONTEXT-AXIOM-CERTIFICATES.md) for the generalized propositional axioms. Universal instantiation and induction need only a fixed number of the substitution requests per instance. Vacuous generalization uses (5). Fixed logical and arithmetic patterns, equality reflexivity and quantifier distribution require just the template constructor and positive literal comparisons. Prefixes for generalized axioms use the verified binder-list syntax and the fixed derivability constructor. Thus all axiom endpoints in §2 have the claimed joint cost.

## 6. Charging the literal numeral

We have a joint $O(A)$-symbol proof of $\operatorname{Deriv}(H_D)$ and of sentence formation for $P$. Also $p\le |D|\le A$. Assemble the exact reflection-template code from $P$ and the actual canonical binary term $t$ occurring in $D$. The term has length $O(p+1)$. In the aligned case use the bit-block map and [Linear code certificates, §4](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md). The ordinary formula and bit grammars and their composed contexts cost $O(A)$ in total.

For the general case pack the two **literal** words for $P$ and the bit string of $t$ separately from the rest of the proof. This uses $r=O((p+2)/\log(p+2))$ binary rules. The modular comparison of [Near-quadratic conversion, §7](NEAR-QUADRATIC-CONVERSION.md#7-the-literal-numeral-including-unlike-bases) needs only $w=O(1+\log(p+2))$ bits per residue. Its syntax inputs are already available by the Horner and formation proofs. In particular each length, power and concatenation identity comes from the explicit packed data. The concrete length bounds can also be paid by successor macros for the $O(p+1)$ possible lengths and the identity $S^i(x)=x+U_i$ of the finite-slot ledger. No general compressed parser or two-dimensional event table is required for this comparison.

Use the published multiplier input and the one-time schoolbook comparison of [Quadratic multiplier reuse](QUADRATIC-MULTIPLIER-REUSE.md). There are $O(w^2+r(w\log(w+2)+1)+p+1)$ record and reference units. In the combined proof each costs $O(\log(A+2))$ symbols, since the original shortest file has length at most $O(A^2)$ by §2 and the new file has polynomially many names. This gives (2). If $p+2\ge\sqrt{A+2}$, then $\log(A+2)\le2\log(p+2)$. Otherwise $(p+2)\log(A+2)\log(2+\log(p+2))=O(A)$, proving the stated sharpening.

In either case the proof contains the actual code equality $t=H_P$ and the syntax relation $\operatorname{Ref}(H_P,H_D)$. The fixed formalized Löb theorem on sentence codes gives $\operatorname{Prov}(H_P)$ from $\operatorname{Prov}(H_D)$, hence literally $\Box P$ by the term equality. Keep the original shortest proof first, choose new names disjoint from that prefix, and append the certificate and MP yielding $P$. Literal $P$ itself costs at most $A$. This proves (1) and (2).

## 7. A bounded-scan criterion for a matched spectrum

Let $b(p)=\lceil\log_2(p+2)\rceil$. In the aligned case put $N(p)=0$. For general direct codes put $N(p)=(p+2)b(p)b(b(p))$. For a fixed integer $d\ge1$, call a qualifying reflection sentence **eligible** here if
\[
 a(R(P))+N(|P|)\le d\,\rho(P)                                \tag{8}
\]
or if $P$ is itself a propositional tautology with $|P|+1\le d\,\rho(P)$. The second, directly checkable class just provides the counting lower bound uniformly in the formula radix. It uses the ordinary one-axiom direct proof. The other class uses the support theorem.

Let $F_d$ be the original joint maximum restricted to these sentences and $R_d$ the analogous maximum of $\rho(P)$, both zero for the empty set. One can compute $R_d(k,n)$ by enumerating files only through $k$ to obtain the first reflection lengths, then checking (8) by the bounded support test of §2 and the alternative by a truth table. One does not need a single direct proof search for $P$.

For every sufficiently large fixed $d$,
\[
                    F_d(k,n)=\Theta_d(R_d(k,n))
\]
jointly for large $k,n$. The upper bound follows from (1) or (2) and the direct tautology alternative. For the lower bound let $h$ be a small constant times $\min(k,n)$, rounded down. The $2^h$ distinct tautologies with $h$ bits of numeral data in [the counting argument](COMPRESSION-AND-CONSERVATIVE-SPEEDUP.md#4-the-fixed-pa_bin-problem-has-a-noncomputable-saturation-profile) have both sentence length and one-axiom reflection cost $O(h+1)$. The number of proof files of length below $\epsilon h$ over the fixed alphabet is less than $2^{h-1}$ for sufficiently small $\epsilon>0$ and large $h$. Apply this count separately to their distinct direct and reflection conclusions. Some member has **both** lengths at least $\epsilon h$ and is thus eligible by the tautology alternative for large fixed $d$. This proves $F_d\ge c\min(k,n)$.

For a sentence attaining $r=R_d(k,n)$, ordinary weakening gives either $\ell(P)\ge r$ or
\[
             \ell(P)\ge r-C(n+1+\log(r+2)).
\]
When $r$ is large and $n\le r/(4C)$ this is at least $r/2$ up to increasing the fixed starting threshold. For larger $n$ the counting lower bound suffices since $r\le k$. Bounded $r$ is absorbed as well.

In particular any sequence with $\ell(P)/\rho(P)\to\infty$ must satisfy
\[
            \frac{a(R(P))+N(|P|)}{\rho(P)}\ \longrightarrow\ \infty .
\]
For aligned codes, or whenever the numeral term stays $O(\rho(P))$ in this estimate, **every** finite axiom support for the reflection instances must have superlinear spelling, even supports realized only by much longer proofs. This condition is stronger than having evident blowup in the expansion of a chosen shortest file.

## 8. Limits

This is a support-sensitive proof transformation. The subformula closure and endpoint extraction are ordinary Hilbert calculus facts. The charged upper bound additionally uses the fixed arithmetic graph conventions, the weighted context dictionary, the all-tautologies group and the literal numeral bridge. In particular §5 uses only fixed-arity syntactic templates and the typed hole construction. The corresponding PA files have not been generated or independently audited. There is no assertion that the supports of all shortest reflection instances are small. Indeed a very long compressed target forces $a(R(P))\ge |R(P)|$ irrespective of the raw file length. Large support alone does not imply a speedup. Neither (8) nor the restricted matched spectrum is a characterization of all of $F$.

A separate AI context checked the classical support and charging
argument under the stated conventions. Run `python -B verify_axiom_support.py`
for the finite structural checks. The replay tested 87,381
propositional assignments to the order atoms, 400 subformula closures
on arbitrary premises, 40,000 substitutions with 5,026 capture
rejections, and 200,000 free-name queries. The generators use
schematic trees and untyped leaves to test these recurrences in
isolation. They do not check PA axiomhood or proof-file lengths.
