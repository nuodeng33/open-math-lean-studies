# O1. A near-quadratic conversion candidate

Research note, 12 December 2026. This is a classical proof and cost audit for the natural implementation specified below. The PA templates have not been compiled into proof files or verified in Lean. In particular the finite-slot cost argument in §2 and its interface with the fragment computations in §§4–6 warrant independent review. There is no claim of a linear conversion or a solution of the full joint asymptotic problem.

## 1. Statement and implementation

Write $\ell$ for shortest **written** proof length, $R(P)=(\Box P\to P)$ and
\[
 F(k,n)=\max\{\ell(P): |P|\le n,\ \ell(R(P))\le k\}
\]
with empty maximum zero. The target is [MAIS-O1](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O1.md) in the [A1](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A1/MAIS-A1.tex) Enderton file model. Use the natural choices of [Polynomial compressed certificates, §0](POLYNOMIAL-COMPRESSED-CERTIFICATES.md). A1 does not print an arithmetic implementation of Bew or an exhaustive character lexer. The following details matter.

* Records have formula fields. Fresh, delimited, acyclic, globally scoped string definitions may split any subexpression or identifier. They do not generate inference records. Every character of a name or index is charged, with logarithmic length available for small indices.
* Use a canonical fully parenthesized prefix syntax with fixed punctuation, bounded arity (at most two here), primitive Boolean operations negation and implication, and universal binding. The fixed lexical tokens and identifier boundaries admit a finite-state scan. A variable name may have arbitrarily many expanded digits. The name is part of a binder label, not another formula child. We use a rank-zero node for a constant or a term variable. The literal serialization is recovered from the labeled tree. The extension to an explicitly bounded larger arity only changes constants in the forest manipulations. Additional primitive Boolean truth tables would require their own check of §5.
* Use Enderton's all-propositional-tautologies axiom group, its universal generalizations and the other five logical axiom groups, the usual PA schemata including induction and the ordinary tagged inference rules. The actual symbol cost of the all-tautologies axiom is essential.
* Unbounded provability for the concrete Bew agrees **provably in PA**, uniformly on sentence codes, with existence of an ordinary expanded proof. In the natural checker this follows by primitive-recursive expansion and by using literal records for an ordinary proof. PA proves the usual uniform syntactic derivability and diagonalization theorems for these predicates. Mere agreement of two predicates on standard inputs is insufficient.
* Formula codes are direct positional codes in a fixed base, with a fixed leading convention, e.g. $B^{|u|}+\operatorname{val}_B(u)$. Canonical binary numerals are composed from two fixed one-hole contexts. Use the usual syntax in which the opening part of that chain determines the bits by a fixed finite-state scan, with a separate fixed base term and canonical leading-bit rule. Section 7 prices the bridge even when the two radices are not aligned.

For each fixed $\varepsilon>0$, the candidate result under these conventions is
\[
 F(k,n)=O_\varepsilon\!\left((k+2)^2+
   (k+2)\left[1+\min\left\{\frac{k+2}{\log(k+2)},\log(n+2)\right\}\right]^{1+\varepsilon}\right).       \tag{1}
\]
This gives $O_\varepsilon((k+2)^{2+\varepsilon})$ independently of $n$. For fixed $0<c<1$ and $n\le 2^{k^c}$ choose $\varepsilon>0$ with $c(1+\varepsilon)\le1$ to obtain $O_c((k+2)^2)$. With fixed-width bit blocks for formula characters the bound is $O((k+2)^2)$ throughout. The latter uses a separate, cheaper numeral bridge.

After the initial packing, $m$ denotes an upper bound on the number of grammar rules, distinct required output fields and essential records, including a constant factor for the extra grammars below. Take $m\ge2$ and
\[
 m=\Theta((k+2)/\log(k+2)).
\]
The main new claim is a joint $O(m^2\log^2(m+2))$ charged certificate for the **expanded proof sequence**. Substitution is checked by universal position queries with the binder and the replacement as inputs. The Boolean part uses two strings of unmatched delimiters with only prefix truncations. We never build the fully paired context sequence or a monadic grammar for the parse tree. The distinction is important in view of the [two-stream counterexample, §§1–3](TWO-STREAM-TAUTOLOGY-CERTIFICATES.md).

## 2. Charging finite slots and universally indexed tests

The parameter $m$ is a padded bound, with unused slots if necessary.
In particular $\log(m+2)=\Theta(\log(k+2))$, including in the
charges for references appended to the original proof.

Here and below a fixed PA proof means a proof of a single assertion about arbitrary finite strings, arrays or integers. Its conclusions about syntax are primitive-recursive facts. No assertion that a formula with a PA proof is true occurs in these assertions. The growing proofs are obtained by specializing a fixed list of such assertions and by using actual Enderton tautologies.

### 2.1. Scope of the cost argument

We use the finite-bit argument of [Polynomial compressed certificates, §1](POLYNOMIAL-COMPRESSED-CERTIFICATES.md) with a more restrictive accounting. We need only the following computations.

1. A fixed number of topological passes over an explicit array of rules with a bounded number of statically known children per rule. At each rule compute a bounded number of words by addition, subtraction, comparison, bit operations and selection. In the descending pass maintain a single current node key and a bounded number of words, or a fixed number of copies of such a pass. The iteration count is the **number of rules**, not the expanded word length.
2. A fixed number of sequential scans through explicit data tables, including lookups at variable indices. A table of $a$ rows with $b$ bits per row costs $O(a(b+1+\log(a+2)))$ gates for one lookup. A fixed number of indices in one row can be compared separately. In particular do not perform an arbitrary lookup into a large table at each step of a descent.
3. Fixed postprocessing of the above words, and explicitly wired constant-fan-in Boolean gates. Section 7 adds recursively verified product equations.

All arrays have fixed arithmetic definitions by finite sequence recursion. With $D$ data bits and $B$ elementary Boolean operations, the charged upper bound used here is
\[
 O((D+B+T+1)\log(D+B+T+2)),                                  \tag{2}
\]
where $T$ counts the slots including rule and row projections, small index comparisons and static wiring. A wide word used in bit operations contributes its processed bits to $B$. We give the details because polynomial time alone would not imply (2).

### 2.2. Ground tables and indices

Use a fixed injective polynomial pairing term on natural numbers, for instance $(a+b)^2+a$, with its fixed PA projection laws. The empty list and cons can be distinguished by adding one to a cons code. A concrete list uses one closed term macro per suffix or per growing reversed prefix. At each cons the literal term uses constantly many previous references. PA proves the length and the one-step projection by a fixed template. A second pass, stripping the head of the whole list, records the suffix at each index using the preceding suffix identity. From this and the cons equations every named slot of the original list has its own projection in a bounded number of records. A table of rows uses the same construction for each row, with one outer list of row codes. This works with the actual pairing terms, without computing their potentially enormous values as binary numerals.

For consecutive indices use closed macros $U_0=0$, $U_{i+1}=S(U_i)$. One-hole prefix and suffix strings for $S^i[-]$ cost a bounded number of references per $i$. The identities $S^i(x)=x+U_i$ have a fixed successor proof step. Consequently $U_j<U_i$ for a specified $j<i$ costs a bounded number of records using $i-j$, since $S^{i-j}(U_j)$ and $U_i$ expand identically. Distinctness and static predecessor comparisons use this construction. When bits of small indices are needed, derive $U_{2a+b}=2U_a+b$ for $b\in\{0,1\}$ by the same identities, then use the PA bit laws for doubling. A table of the low $O(\log(T+D+B+2))$ bits of small indices costs one record group per bit. For the passes below the small indices that need all their bits are grammar rule, label and annotation row numbers. A bit address inside an unrolled gate list needs only its index macro unless it is itself compared in binary. Data constants of width $w$ can instead use $w$ explicit binary slots and the fixed decoding theorem. The projection of each slot and the theorem identifying the bit at that index take a bounded number of records. This avoids re-evaluating a long numeral for every bit query.

Static data contain orders and pointers. Their well-formedness, e.g. a child index being earlier than its parent, is proved by the displayed index comparisons and a list induction step for each record. To pass from instances to all slots one may record successively $\forall i<U_j\,D(i)$ for the fixed slot predicate $D$, using the preceding line and $D(U_j)$. This takes one fixed template per slot. In particular the argument does not replace a conjunction of ground assertions by a quantified assertion for free.

### 2.3. From bit gates to PA proofs

For a particular fixed test let $x$ be the tuple of query words and $s$ a coded sequence of the intermediate arrays. Use the fixed arithmetic graph $\operatorname{Run}(G,x,s)$ of the recurrences on data $G$. PA proves existence by sequence induction. A fixed finite number of passes, including searches outside the meaningful range, can be made total by default values. Use bounded words with carries or explicit overflow bits and make all access guards part of the test. Bounds below follow by addition of lengths or products of at most a fixed number of lengths. Taking a sufficiently large fixed multiple of $m+1$ bits covers them. If checking a proposed annotation, include the required range, endpoint and overflow conditions. The semantic argument uses exact recurrences on successful inputs.

Use fixed arithmetic formulas such as the bit of a particular projected word of $s$ for the propositional letters. Under the common hypothesis that $x$ is in range and $s$ is the run, project the appropriate arithmetic recurrence at each concrete slot. The array index and the child slots use §2.2. For a sum, a carry into bit $i$ is the predicate that the two low $i$-bit portions sum to at least $2^i$. Its update and the output bit are fixed PA theorems with the two word arguments and $i$ as parameters. Subtraction uses borrow, comparison uses a running equality and strict-order bit, and a multiplexer uses the fixed selection law at the bit in question. The initial and final laws and the relation between the output predicate and the last word or flag are also fixed. Thus each $w$-bit operation uses $O(w+1)$ gate laws and arithmetic proof steps. Auxiliary gate letters may be predicates on the same trace, such as the carry predicate, with no new function symbols. For a table scan keep the match flag and selected output prefix as ordinary trace entries. For a descent the test of the current key against a static rule, and the choice of its next key, are ordinary word operations. These templates concern actual bits in a run, so an unrelated circuit-generation computation does not have to be verified gate by gate as a second machine.

In the Boolean formula let $E$ conjoin the bit laws, including constant bits and any guard tests, and let $o$ be the acceptance bit. For a true all-input test the actual formula $E\to o$ is an Enderton tautology. Indeed arbitrary assignments satisfying $E$ have the outputs forced by the free input bits through the acyclic gates. Inputs not satisfying a guard must be accepted or excluded by guard gates. In particular two letters intended to be identical use the same arithmetic formula after expansion, or have their equivalence explicitly included and proved. A numerical fact about two syntactically different bit predicates is never assumed by the propositional checker.

Conjoin the proved conditional gate laws incrementally using one prefix macro per conjunction. Apply the tautology under the common hypothesis, then use run existence and generalize over the inputs. The cost is a bounded number of records and referenced literal contexts per gate or projected slot, and $O(\log(D+B+T+2))$ charged characters per name or premise. All fixed proof templates can use separate fixed pools of bound and free variables. A long table or index replaces a parameter by a **closed** term macro. Substitution into fixed predicates uses their fixed equality proofs. The total number of proof lines and distinct macros is linear in the counted steps. This proves (2) for these passes. It would not justify applying (2) to a general random-access algorithm at its unit-time cost.

In our main application $D+B+T=O(m^2\log(m+2))$. Tables of $O(m)$ long words cost $O(m^2)$ bits. Tables of $O(m^2)$ entries each use $O(\log(m+2))$ bits, with no $m$-bit index stored in each such entry. This last restriction drives §5.

## 3. Preparing and checking the syntax

Retain the proof through the first occurrence of its required conclusion. Keep just the first occurrence of each expanded formula and redirect dependencies. In an ordinary Hilbert proof with no discharged open hypotheses the redirected occurrences are earlier and have the required literal formulas. Fresh names with permanent scope ensure that identical raw fields expand identically. Use [Linear code certificates, Lemma 1](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md) for the packing bound on the retained fields and definitions. Extraction of the consequent $P$ and of its literal code term $t$ from the last reflection field uses only a fixed number of cuts, by [Short sentence lower bounds, §1](SHORT-SENTENCE-LOWER-BOUNDS.md). Equivalently use the two boundary descents on the packed grammar for each such substring. This adds $O(m)$ binary rules. We will verify the final field against its exact template.

A finite-state scan of a grammar uses one output and exit state per pair of rule and starting state. For delimited, potentially long name strings, retain the incomplete left and right pieces of a digit run, or a single whole-run piece if they coincide. A join completes at most one run crossing it. Concatenate the relevant digit pieces and create one name label for that completed run. The ordered sequence of already completed tokens in the interior is combined by the same bounded number of concatenations. The construction is induction on the two children, with an end marker at each complete field boundary. No cut through the interior token list is required. A binder plus its name can be combined by the same boundary treatment of a fixed adjacent pattern. In a presentation with separated tokens one may equivalently make a second pass treating pairs as length-two disjoint blocks. The resulting grammar and the name-piece grammar have $O(m)$ rules. An occurrence of a name label points to a digit-string root. At each rule the literal concatenations, flags and elementary homogeneous-run checks have fixed PA composition laws, using the term codes of [Linear code certificates, Lemmas 2–3](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md) or the sequential slot method of §2. These certify the link to the original characters. A general context-free lexer is outside the argument.

Give the names their true equivalence classes and put representatives in lexicographic order. Check every identified pair against its representative by length and universally queried digit. For adjacent distinct representatives annotate the first differing index, or the proper-prefix case, and check the equal earlier digits and strict comparison. There are $O(m)$ such $O(m)$-bit witnesses. Transitivity proves that different classes really differ. Replace a complete identifier by its class for the remaining syntax tests. The fixed serialization and lemma on the classes allow literal character equality to be read back from equality of the typed token sequences.

Now use an opening label and a closing mark for **each** node, including leaves. A rank-zero token produces its opening and close. Fixed punctuation and operator spelling are checked in the lexer or by the local child tests below. For each grammar rule compute length, bracket sum and least prefix sum. At a join the sums add and the minimum is the lesser of the left minimum and left sum plus right minimum. Compute prefix or interval summaries with a fixed number of boundary descents. An interval spanning both children uses a suffix and a prefix, each obtained by a single descent and accumulated whole siblings in their proper order. This works for a noncommutative summary as well. In descending passes visit the rules in decreasing topological order. At each step the key either skips the rule or selects the next child, whose index is strictly smaller. Thus the scan uses $O(m)$ word operations.

A matched pair is recognized by zero total balance and strictly positive interior prefix balances after the opening. One can also find its endpoint by the first return to level zero. For this search first summarize the portion from the starting index to its fragment end. Alternatively compute the prefix depth at the start and descend the full root looking for the first eligible return after that index. On the initial boundary path remember the earliest eligible whole right sibling as a fallback, testing its minimum against the target using its absolute starting depth. If the path supplies no earlier hit, descend this one sibling by the same minimum test. This is a bounded number of scans. The same argument works with ranks of specified labels by nonnegative counts. At every opening test the required bounded number of children by these endpoints, their sorts, and the exact following close. Check whole-root spans and sorts. Induction on the matched intervals proves well-formedness. The local checks range over the input field and node position as query variables. They are not replicated for every expanded position.

For later uses a fixed template has $O(1)$ pieces per record. Annotate its few subfield endpoints, its axiom kind or its earlier premises. Verify the pieces by matching, constant punctuation, sort tests, equal length and a universally queried character or token. A generalized axiom's leading universal chain can be certified by the annotated body and the condition that every strict ancestor is universal with one child. The verification of a single query uses a fixed number of scans and table accesses. This covers modus ponens, generalization, quantifier distribution, reflexivity and fixed arithmetic patterns. It also covers atomic selected equality replacement by the aligned preorder test that the only allowed change is a variable leaf $x$ becoming $y$. Each of the other variable-dependent and Boolean conditions follows below.

## 4. Substitution with the variable as a query input

For any bracket fragment $X$, let $\ell_X,r_X$ count unmatched closes and opens. If $X=YZ$ and $j=\min(r_Y,\ell_Z)$ then
\[
 \ell_X=\ell_Y+\ell_Z-j,\qquad r_X=r_Y+r_Z-j.
\]
The unmatched opens, outermost first, are the first $r_Y-j$ unmatched opens of $Y$ followed by all unmatched opens of $Z$. For a query variable label $x$ also keep the **one-based** position $d_X$ of the first unmatched binder for $x$, or infinity, with an absence bit. Then
\[
 d_X=\begin{cases}
 d_Y& d_Y\le r_Y-j,\\
 r_Y-j+d_Z&\text{otherwise}.
 \end{cases}
\]
These equations are word identities by stack cancellation. On the prefix from the start of a formula $\alpha$ to the opening of one of its atomic relations, $d<\infty$ means precisely that the atom is protected by a binder for $x$ **inside $\alpha$**. The surrounding instantiating binder is excluded. All variables in the terms of that atom share the same binder path. The computation for an arbitrary input $x$ takes $O(m)$ word operations, including a fixed number of boundary descents. This same test certifies the absence of free occurrences and the closure of the final sentence.

To check $\beta=\alpha[t/x]$, project the two preorder words onto all formula nodes, keeping the full binder and relation labels and omitting the terms. The projections must agree. Test their lengths and every corresponding symbol by prefix counts and rank selection. The ranks of atomic relations and their bounded argument slots now give corresponding pairs of maximal terms $u,v$. This correspondence follows from the unique parse of the ranked formula projection with atomic relations treated as leaves.

For a protected atom compare $u,v$ literally. For an unprotected atom give each term opening in $u$ weight one, except the variable $x$ which has weight equal to the number of preorder nodes in $t$. All closes have weight zero. These weights use the **query** name $x$ and a single queried length. Rule sums are ordinary additions. For each queried source opening and offset below its weight, compare the symbol at the resulting weighted prefix rank of $v$ with the original symbol or, for $x$, the symbol of $t$ at the offset. Require the total weight to equal the length of $v$. The intervals partition the target and so the test establishes the exact substituted word. No precomputed table of counts for all binders is used.

To rule out capture, query any unprotected occurrence of $x$ and any term-variable occurrence of $y$ in $t$. Apply the preceding unmatched-binder test for $y$ at the source atom. It must report absence. Terms have no internal binders. These tests are equivalent to the recursive free-for condition. If $t$ is not given, choose the actual substituted occurrence in the consequent as its interval witness, or a fixed constant when there is no free $x$. Check that the chosen interval is a term. Induction-schema instances require only a fixed number of these checks with the indicated zero and successor terms. Universal closure and repeated components are handled as in §3.

All ordinal, coordinate and slot comparisons here use a fixed number of parameters. One may give the corresponding positions as **universal** coordinates guarded by equality of the prefix ranks whenever existence follows from the verified lengths and the parse. This does not substitute a universal guard for a required existential witness. The actual term and template intervals are in the static annotation. Segment sums are at most a product of two expanded lengths, hence still have $O(m)$ bits. The passes use $O(m^2)$ gates in addition to the table projections.

## 5. Arbitrary branching Boolean formulas

### 5.1. Fragment invariant and both boundary updates

Process all used Euler grammar rules together. Each represents a contiguous interval of at least one well-formed tree. Unused rules can be discarded. A fragment has unique factorization
\[
 A_0\,)\, A_1\,)\ \cdots\ A_{\ell-1}\,)\, A_\ell\,
   (x_1\,B_1\ (x_2\,B_2\ \cdots\ (x_r\,B_r,                    \tag{3}
\]
where $(x_i$ is a single opening token carrying label $x_i$. Parentheses shown alone are unmatched. Each intervening balanced portion is a forest of successive complete children of one parent, or the whole root or the empty forest. It thus contains at most two trees. To see this, start at the first unpaired delimiter boundary of the portion and follow the depth until the next unpaired delimiter. The portion returns to the starting depth and never falls below it. All its depth-zero constituents have the same pending parent in the containing tree. This argument also covers fragments starting between two siblings. Name each complete constituent by the rule that first produced it across a join. The content of a label includes its actual tree, not just a bit. Even a leaf has two Euler tokens, so a complete new leaf is produced by a join.

Store the middle $A_\ell$ separately. In outer-to-inner order put
\[
 U_X=((x_1,B_1),\ldots,(x_r,B_r)),\qquad
 V_X=(A_{\ell-1},\ldots,A_0).
\]
Here $V$ is in **reverse closing order**. For a join $X=YZ$ put $r=r_Y$, $l=\ell_Z$, $j=\min(r,l)$, $u=r-j$, $v=l-j$. The suffixes of length $j$ of $U_Y,V_Z$ meet in that order. With zero-based path index $i=0,\ldots,j-1$, the matched node has label $x^Y_{u+1+i}$ and forests
\[
 B^Y_{u+1+i}\quad\hbox{and}\quad A^Z_{j-1-i}.
\]
At $i=j-1$ concatenate the two forests as the entire child list. At every earlier $i$ insert the next inner matched tree between the two forests. Every new complete tree crossing the join contains that join, hence all are nested and the tree at $i=0$ is the only maximal one. Give it label $W_X$. Write $[W_X]$ for its singleton forest when $j>0$ and for the empty forest when $j=0$. In the following put $B^Y_0=A^Y_{\ell_Y}$ **only** for the boundary formula
\[
 D=B^Y_u\ [W_X]\ A^Z_j
\]
where juxtaposition concatenates forests. The complete update, with $S[:h]$ denoting a prefix of length $h$, is

| Case | $U_X$ | $V_X$ | middle forest of $X$ |
|---|---|---|---|
| $u>0$ | $U_Y[:u-1]\,[(x^Y_u,D)]\,U_Z$ | $V_Y$ | $A^Y_{\ell_Y}$ |
| $v>0$ | $U_Z$ | $V_Z[:v-1]\,[D]\,V_Y$ | $A^Z_{\ell_Z}$ |
| $u=v=0$ | $U_Z$ | $V_Y$ | $D$ |

The cases are disjoint. For $u>0$, $j=l$ and the right forest in $D$ is the middle of $Z$. For $v>0$, $j=r$ and its left forest is the middle of $Y$. The update replaces the **last retained** entry, not the first deleted entry. The same formulas apply at $j=0$. Terminals have one unmatched delimiter and empty forests. Every balanced full field has its one label in the middle forest. This proves by induction that all forest references used to build $W_X$ come from strictly earlier rules. In particular there are at most $m$ new tree labels even when a path is exponentially long.

Each stream has rules of form
\[
 S_i=S_a[:L_i]\,[d_i]\,S_b,                                 \tag{4}
\]
with optional singleton and empty streams. For $V$ the dependency order uses the right child before the left in the word, but both have smaller rule numbers. Store the boundary forests, singleton, cut length, whole length, match count and any retained boundary entries needed in a row. Forests have constant capacity and each label is a small index. All long scalar fields total $O(m^2)$ bits. A universally selected rule is checked against the table above, looking up the required stream entries in earlier rules. Require legal cut ranges, arities, label ranges and earlier dependencies. The established syntax and induction on rules justify the forest update and its arities. One may additionally test the matched child counts and sorts at a universal path index $i$. Every such test uses only a fixed number of stream accesses.

### 5.2. Queries on the truncated streams

For a property $\tau$ of one entry, including a comparison with a queried label, compute the first matching index in every stream by a forward pass. Reuse the answer for $S_a$ if smaller than $L_i$. Otherwise try the singleton and then the first answer of $S_b$, shifted by $L_i$ and the singleton length. An absence bit handles an empty interval. Each local property below concerns a fixed operation label and at most a fixed number of forest entries.

To find the first match at or after an index $p$ and before $h$, descend only the component containing $p$. Keep an absolute offset and an upper cutoff imposed by all enclosing prefixes. At a node where $p$ lies in the left prefix, the optional singleton and the right stream are later candidates. Their first eligible positions are obtained from the singleton and the forward pass, rejecting positions above the current cutoff. Save the earliest such candidate and any earlier fallback already held. Restrict the descent to the left prefix, clipping its upper endpoint. If $p$ lies in the singleton, check it and the right stream. If it lies in the right stream, continue there. Empty intervals contribute nothing. By induction, discarded complete components are represented by their first candidates and the unfinished component contains the left boundary. Thus one downward path and its fallback suffice. An entry lookup is the same path without fallbacks.

For a fixed XOR weight on entries, store one bit per rule for the parity of its retained left prefix. A prefix query descending into the right stream uses that bit and the weight of the singleton, then descends in the right stream. In the left prefix it simply descends left. Check each stored bit by a universally selected rule and a prefix query in its earlier child. Induction in rule order proves all these bits correct. Two prefix queries give the parity of any interval. All these algorithms use $O(m)$ operations on $O(m)$-bit words by the scans of §2. There is no expansion of (4) to an ordinary grammar.

### 5.3. Identifying the opaque atoms

For a matched path rooted at a formula, normal evaluation starts at index zero. It stops at the first non-Boolean formula opening. This is a quantified formula or an atomic relation. Until this stop the path descends through Boolean children, so it cannot have entered a term. Treat the whole stopped subtree as one propositional atom. The position is the first matching entry in the appropriate suffix of $U_Y$, with the end of the matched range as a cutoff. For evaluating after the maximal initial universal prefix, first skip the initial universal entries by a first-non-universal query. From there use the same stopping test. If the entire matched path consists of universal nodes, the deepest node has exactly one previously completed formula child. Use that child's **stripped** value. If a Boolean path reaches side or bottom children, use their ordinary values, even if those children start with a universal quantifier. No value is needed for a term-rooted $W_X$.

There are at most two stopped-atom requests per join. A request may concern a proper internal matched subtree which never acquired a separate $W$ label. Supply its opening and closing coordinates in the original Euler word of $X$ and an atom class. To check the opening in $Y$, the suffix strictly after it in $Y$ must have no unmatched close, and the number of unmatched opens in the prefix strictly before it must equal $u+i$. To check the close in $Z$, the prefix strictly before it in $Z$ must have no unmatched open, and the suffix strictly after it has $v+i$ unmatched closes. These conditions select precisely the corresponding members of $U_Y,V_Z$. The rank on the closing side is counted **from the right**. The paired endpoints are therefore actual matched delimiters of a subtree. These facts also follow by testing the matched interval directly as in §3.

Check equality with the representative of every proposed class by interval length and a universally selected token position in the original Euler words. Typed equality recovers literal equality by §3. Only positive equalities are needed here. If identical atoms are assigned several labels, every genuine valuation still induces an assignment to the labels. To ensure that the final propositional implication is indeed tautological when constructing the certificate, choose the **actual** equality partition externally. No truth predicate for arithmetic is used. For a prescribed valuation of syntactic atoms all leaves consulted at all joins receive their literal atom values, including occurrences hidden below a previously skipped universal prefix.

### 5.4. Decision tables and the cost of ordering

Use the unary-map calculation of [Polynomial compressed certificates, §4](POLYNOMIAL-COMPRESSED-CERTIFICATES.md) and [Sparse first-event routing, §§2–3](SPARSE-FIRST-EVENT-ROUTING.md). For either mode of a formula-rooted join, let $s$ be the first index after skipped universals (zero for ordinary evaluation). Handle the all-skipped case as above. Let $b$ be the first non-Boolean index from $s$ if present, and $j-1$ otherwise. Process only $[s,b)$ as unary contexts. The bottom bit at $b$ is the opaque atom from §5.3 if there is one. Otherwise evaluate the deepest Boolean node directly on the one or two children in its two completed forests.

At every processed node, exactly one child continues down the path.

| Opening and side | Absorbing condition | Result on absorption | Action otherwise |
|---|---|---|---|
| negation | never | — | flip |
| implication with left forest $[h]$ | bit of $h$ is zero | 1 | identity |
| implication with right forest $[h]$ | bit of $h$ is one | 1 | flip |

The left-forest event is detected entirely in $U_Y$ by the opening and its attached label. A nonempty right forest on this interval is precisely the right-forest event, detected entirely in $V_Z$. This follows from the verified arities and the fact that the interval contains only Boolean unary contexts. The XOR weight for preceding flips is one at a negation or at an implication with empty left forest, zero otherwise. It is read solely from $U_Y$.

For each possible pair (side, earlier label), only its **first** occurrence matters. The absorbing condition is the same at every occurrence of that pair. For every join and mode, give an ordered list of the present pairs with a parity bit for each. Give an inverse table from possible pairs to list slots or absence. Each slot stores small indices only. The list has at most $2m$ entries, and across all rules these two tables have $O(m^2\log(m+2))$ bits.

Use universal queries of a join, mode and possible pair to check absence or agreement with its inverse and actual first occurrence in the proper shifted stream interval. Use queries of a list slot to require a legal inverse, presence, parity of the interval preceding its first occurrence and, for the next slot when present, strictly increasing actual path indices. Subtract the two suffix origins $u,v$ before comparing indices from opposite streams. Check the total parity before the bottom in the same way. Each query recomputes only a bounded number of first occurrences and parities. The resulting order is complete and has no duplicates. In particular there is **no stored long position for every pair** and no need to intersect two arbitrary compressed masks.

Given the ordered pairs, return $1$ XOR the preceding parity at the first active pair, or the bottom XOR the total parity when none is active. This follows by the four unary Boolean maps, composing from the root until the first constant. The decision chain can be built backwards with one fixed gate group per listed entry. Strip and ordinary outputs of each new label use only prior labels and current opaque input bits. Across all joins these are $O(m^2)$ gates, with $O(\log(m+2))$-bit operands. A fixed PA induction on the path and then on grammar rules proves that the list evaluator with the certified data agrees with the syntactic Boolean evaluator under every valuation. The proof may quantify over an expanded path as a finite coded sequence. The written certificate contains only the stated data and universal checks.

The end of every designated generalized tautology field is the stripped output of its full root. Take the actual propositional implication from all decision-gate laws to the conjunction of these outputs. It is a tautology for the actual partition by correctness under arbitrary assignments and the validity of the given original axioms. Use §2 on this gate list too. The PA trace in this case is the evaluation of the explicit ordered lists under the queried input bits. Its fixed arithmetic projection laws use the identities of **specified** earlier slots, with the concrete table entries proved once. A generic lookup for every gate would be too expensive. This proves the arithmetized tautology check for the designated roots, including arbitrary nesting of branching and spine pieces.

## 6. Assembling unbounded derivability

The verifier implications just used can be arranged in dependency order. The lexer and local syntax tests imply the expansion and parse statements. The name, projected-template and binder tests imply the specified non-Boolean axiom and inference instances. The forest update tests imply (3) by grammar induction, the stream and stopping tests identify its truth inputs, and the order and parity tests prove the decision computation. Finally the all-input implication for the decision gates proves the remaining axioms. All of these are fixed arithmetic assertions about finite words, labeled trees and finite arrays, with the induction invariants given above. In particular no invocation of an external deterministic compressed-word equality algorithm or its PA formalization is needed.

The number of different universal test **templates** is constant. The record, rule, label, event, character, bit and path positions are inputs to those templates. A test needs a fixed number of whole-grammar passes and large-table lookups. The words processed at a rule have $O(m)$ bits and there are $O(m)$ rules. Static row and query projections account for at most $O(m^2\log(m+2))$ gate, data and slot units. The decision implication has $O(m^2)$ statically wired gates. The total from (2) is
\[
 O(m^2\log^2(m+2)).
\]
In the final PA reasoning the grammar data supply actual expanded strings via the primitive-recursive expansion graph. Existence and uniqueness follow by rule induction. The checked ordinary proof sequence proves $\operatorname{Deriv}(z)$ for its final expanded code $z$. There is no demand to notice the code of the original raw proof, or to prove a bounded inner necessitation statement. These distinctions avoid charges for counting repeated records and for arithmetizing a standalone raw file verifier.

## 7. The literal numeral, including unlike bases

Write $y$ for the direct positional code of $P$ and $t$ for the **actual numeral term** already occurring in the reflection field. This is the place where a general $k$-only argument must treat the two numeric representations separately. It is not necessary to convert an arbitrary string grammar to its binary digit grammar.

### 7.1. Obtaining the two expressions

Verify the equality of the last field to the literal fixed provability template with argument $t$, implying $P$, including all occurrences of the argument. Use a constant number of string comparisons. Extract the bit grammar from the opening part of $t$ by the fixed scan of §1, reverse if necessary, check the leading convention, and reassemble the prescribed prefix and suffix and the central base term. Their equality with $t$ is another string check. These grammars have $O(m)$ rules. Apply the affine one-hole term proof of [Linear code certificates, §§2 and 4](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md) or [Polynomial compressed certificates, §§7.2–7.3](POLYNOMIAL-COMPRESSED-CERTIFICATES.md). At a bit-context leaf the map is $x\mapsto2x+b$. For composition the new coefficients are $a_1a_2$ and $a_1b_2+b_1$, with the order chosen to match the literal composition. Two string macros per node suffice to print the prefix and suffix around any argument. Fixed distributivity, composition and equality proofs per rule give the literal term's value, and the syntax concatenation graph gives its actual numeral spelling for that value. This costs $O(m\log(m+2))$ in addition to §6. No evaluation into a long printed numeral occurs.

For fixed-width bit codes, homomorphically expand the character grammar into bit blocks, respecting the initial marker. The resulting word and the actual bit word agree by the positive comparison in [Linear code certificates, Lemma 3](LINEAR-CODE-CERTIFICATES-AND-STAIRCASES.md). Their arithmetic value and the positional-code value agree by the fixed block recurrence. This completes the bridge in the aligned case.

### 7.2. A product verifier for the modular bridge

For the other case choose a power of two $L$ bounding the bit lengths of both represented integers, for instance the next power of two above a fixed multiple of the two relevant expanded word lengths plus one. The numeral in the reflection premise is canonical for the code of $P$, so its bit word has length $O(n+1)$. Grammar lengths are at most $2^{O(m)}$. Thus one can choose
\[
 w=O(1+\min\{m,\log(n+2)\})
\]
bits to hold moduli through $2(L+1)$, their residues and the small multiples of a modulus below. The particular width can use the **actual** lengths. There is no need to print $n$ if the cap is much larger. Check the concrete lengths and the upper bounds using §2 on the $O(m)$-bit length sums. The power of two has a one followed by zeros and its arithmetic graph is obtained by successive doubling.

For each modulus $2\le z\le 2(L+1)$ evaluate the two expressions using residues of the length power and the word value. At a concatenation with child pairs $(p,a),(q,b)$ the unreduced pair is $(pq,aq+b)$. Verify a reduction to a residue $e$ using an equation
\[
 X Y+Z=d z+e,\qquad 0\le e<z,
\]
with the supplied quotient $d$. Inputs are bounded residues, so $d$ is bounded by a fixed small multiple of $z$. Include the terminal and marker rules in the same way. PA proves by division with remainder and induction that bounded traces exist and compute the correct residues. Use the propositional formula saying **all** input assignments satisfying the modulus, slot bounds and reduction equations have equal final residues. This is an implication with the entire trace as input. No division algorithm or search for the trace is needed in the circuit. In PA the implication is applied to an existing legal trace. In particular the universal quantifier over moduli is outside the implication about valid traces.

Here is the charge for checking products. Choose a fixed integer $r\ge2$ so that $\log_r(2r-1)<1+\varepsilon$. Split $w$-bit factors into $r$ blocks of $a=\lceil w/r\rceil$ bits, padding with zeros. Regard them as polynomials $X(t),Y(t)$ of degree below $r$ evaluated at $t=2^a$. Use the fixed points $0,1,\ldots,2r-2$. Their evaluation values have at most $a+C_r$ bits. By interpolation with a fixed positive common denominator $D_r$, there are fixed signed integers $c_{hi}$ with
\[
 D_r X(2^a)Y(2^a)=
 \sum_{h=0}^{2r-2}2^{ah}\sum_{i=0}^{2r-2}c_{hi} X(i)Y(i).
\]
Check a claimed product by this equality, moving all negative terms across it. The identity is a fixed PA polynomial identity in the block coefficients and the radix. Splits, zero padding, shifts, multiplication by each fixed constant and the bounded number of additions use $O_r(w+1)$ gates. The start and end laws for splits and recombinations are the bit laws for quotient and remainder by powers of two, with the named block offsets computed using §2.2. Choose enough extra carry width, at most $O_r(1)$ beyond the padded product width, for all intermediate nonnegative sums. For the recursive calls supply the child products as additional trace bits and require every child verification. Below a fixed threshold use ordinary fixed-size multiplication. The subproduct inputs and outputs are determined uniquely when the checks hold, by induction and cancellation of $D_r$. Conversely the actual products give a satisfying trace in PA. These two directions permit witness bits for subproducts without assuming that arbitrary guesses are correct.

The recurrence for the full verification including child trace bits is
\[
 T(w)\le(2r-1)T(\lceil w/r\rceil+C_r)+O_r(w+1).
\]
Taking the base threshold above the fixed additive shift, or subtracting a sufficiently large constant from the size parameter, yields $T(w)=O_\varepsilon((w+1)^{1+\varepsilon})$. Each node of this explicit recursive verification uses one specialization of the fixed interpolation identity and the local bit operations. In particular no polynomial-cost interpolation theorem is re-proved for a growing number of points. Section 2 applies to the statically wired verification and the fixed arithmetic identities. There are $O(m)$ reduction equations. The charged cost is
\[
 O_\varepsilon\bigl(m(w+1)^{1+\varepsilon}\log(m+2)\bigr).
\]
This is the only place where the displayed result needs the extra exponent. The syntax cost includes the ground width checks.

Finally PA proves $\operatorname{lcm}(1,\ldots,2h)\ge {2h\choose h}\ge2^h$. The valuation of a prime in the central binomial coefficient is a sum of zeros and ones, at most the largest exponent of that prime allowed in the lcm. The product formula for the binomial coefficient gives the second inequality. These fixed arithmetic facts and universal modular agreement force equality of two integers below $2^L$, as in [Polynomial compressed certificates, §7.1](POLYNOMIAL-COMPRESSED-CERTIFICATES.md). Hence the actual term $t$ has value $y$ and its literal code is the canonical numeral code for $y$.

## 8. Conclusion and review boundaries

Sections 6–7 give $\operatorname{Prov}(z)$, $\operatorname{Sent}(y)$ and the exact syntactic graph $\operatorname{Ref}(y,z)$, with $t=y$ in the arithmetic of the proof. Apply the fixed uniform formalized Löb theorem
\[
 \forall y,z\bigl(\operatorname{Sent}(y)\land\operatorname{Ref}(y,z)
              \land\operatorname{Prov}(z)\ \longrightarrow\
              \operatorname{Prov}(y)\bigr).
\]
This is the ordinary uniform syntactic proof transformation of [Polynomial compressed certificates, §7.3](POLYNOMIAL-COMPRESSED-CERTIFICATES.md). It asserts existence of another proof. It does not assert the truth of every proved sentence. Replace $y$ by the actual term $t$ in the fixed predicate, discharging any expansion graph witnesses by their totality and uniqueness. This gives literally $\Box P$. Keep the input proof as initial block, append the new certificate and apply MP to the old reflection conclusion. Names of the polynomially many new macros can avoid the at most $k$ original names using a polynomial-size pool. Their references and all appended premise indices still cost $O_\varepsilon(\log(k+2))$. The final consequent uses its extracted substring spelling. The original file needs no renumbering. Combining the costs gives
\[
 O_\varepsilon\!\left(k+m^2\log^2(m+2)
                +m(w+1)^{1+\varepsilon}\log(m+2)\right),
\]
hence (1).

The argument concerns shortest **unbounded** proofs in the stated natural implementation. It supplies neither a bound on bounded inner necessitation nor a PA-verified compiler for it. It does not establish a lower bound on the cost of other conversion methods. In this construction the dominant syntax charges are the two-dimensional event table and the bit-level cost of a whole grammar descent. The earlier [adjacent-jump bound](ADJACENT-JUMPS-AND-EXACT-LEVELS.md) remains a separate lower-bound result. Even a linear upper bound would leave the joint spectrum between activations to characterize.

Important review checks are the following.

* The slot argument uses only the passes and table access counts of §2. It needs checking against a concrete PA implementation including the run projections and bit hypotheses. No runtime-only theorem about polynomial verification is being invoked.
* The lexer must preserve the true literal serialization, especially names, binder positions and the numeral constructors. The ordinary expanded calculus must admit the stated all-tautologies records.
* The boundary update in §5.1 carries the intervening **forest**, including at zero matches. The two possible opaque atoms at a join are indexed by actual Euler intervals, even when their subtrees have no complete tree label. Labels of earlier side forests and opaque input classes play different roles.
* The approximate exponent in §7 relies on trace constraints checked with all guessed internal products as additional Boolean inputs. Dropping the recursive checks or using modular samples in place of universal agreement would invalidate that step.

For a finite check of §5, an in-memory randomized comparison against direct Euler parsing tested 82,500 splits of binary formula and term fragments, including 35,279 with zero matching delimiters. It checked 120,980 matched subtree coordinate pairs and 59,486 ordinary or stripped Boolean outputs against direct evaluation. A separate comparison tested 100,000 interval-first and prefix-parity queries on small grammars of form (4) against expanded words. No differences appeared. These are exploratory structural checks. They do not test the PA templates, universal syntax theorems, proof lengths or optimality. Those preliminary runs were in memory.

An independent replay is included in `verify_near_quadratic.py`.
Run `python -B verify_near_quadratic.py`. The seeded checks passed
48,000 joins against direct parsing with both binder queries per
join. There were 9,444 with excess closing tokens, 29,240 with
equal counts, and 9,316 with excess openings at the join. Interval
lookup and prefix parity matched 109,800 directly expanded queries
and one symbolic last-position query at length $2^{160}$.
These checks cover the fragment and stream recurrences, not
the entire charged proof translation. An independent AI review
also identified the concrete PA proof templates and the projection
costs as remaining verification work.
