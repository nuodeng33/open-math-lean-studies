# O1: short-sentence lower bounds, linear substring extraction, and the remaining numeral bottleneck

Continuation, 2026-12-11, parent c19c3e83300f3277495a586efcc469c904778f36. Independent AI-assisted classical research. [O1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O1.md), [O12](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O12.md), [A1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A1/MAIS-A1.tex). See the two preceding notes in this branch. We retain the exact scope distinctions: the raw proof grammar has charged self-delimiting binary macro identifiers, expansion is acyclic literal string replacement within formula/term fields, and Bew is the natural arithmetization of the expand-and-check Enderton system (or a uniformly PA-provably equivalent predicate). A1 does not print an actual arithmetic implementation of Bew or a complete lexer. We do not change the calculus to claim a bound on its shortest proofs.

Main new results:

1. A strengthened joint lower bound on O1, using finite self-reference and bounded partial satisfaction independently of the previous polynomial compressed-circuit upper-bound candidate:
   F(k,n) >= c max{min(k,n), min(log k log log k, 2^(c' n))}
   for sufficiently large k,n, with system constants c,c'>0.
2. Linear extraction of literal substrings of arbitrary compressed formula strings. Consequently uniformly PA-provably equivalent provability templates give O1 functions equivalent under a LINEAR rescaling of the premise budget, with no rescaling of n.
3. A precise characterization of the remaining numeral-representation issue for O12's pointwise expansion function, conditional on the earlier compressed certificate theorem. In a natural fixed-bit-block formula encoding this obstruction disappears; in an arbitrary non-power-of-two base it cannot be dismissed. We distinguish pointwise outer/inner statements from a uniform bounded-inner proof constructor.
4. A quantitative family of finite self-reference witnesses with arbitrarily fast prescribed computable hardness as a function of their short description length, but controlled upper proof budgets relative to their chosen finite threshold.

The bounds do NOT establish matching asymptotics for O1. The lower-bound route in Section 3 does not require the polynomial compressed-circuit theorem. The new O12 upper comparison does require it and the previous numeral-connection lemmas. No end-to-end Lean, actual full PA proof generator or external referee acceptance is claimed.

## 1. Linear substring extraction with paid identifiers

Use a raw acyclic macro grammar: each RHS and each output field is a concatenation of literal characters and references to earlier defined strings. A reference is an atomic lexically delimited occurrence in the RAW field; expansion is the corresponding string straight-line program, not re-tokenization of newly formed macro references. This is exactly the literal-string interpretation used in the preceding notes. Charge every literal character, identifier, delimiter and definition record.

**Lemma 1.** Let G be a written file or an acyclic description of total charged size k. Any one contiguous interval in the expansion of one output field can be expressed as a concatenation of literal characters and references to the SAME existing definitions, of written size O(k). A fixed number of intervals costs O(k) altogether. If desired, the interval can be assigned a fresh name. No new expansion of the whole field is necessary.

Proof. View the expansion as the ordered occurrence tree of references (the same definition may occur many times as different nodes). Start at the root field. Copy a raw reference unchanged if its entire expansion is included in the desired interval. Discard any disjoint item. Descend into a partially included reference; a partially included literal block is sliced directly. Only occurrences containing an interval endpoint in their interior need descent. The two endpoints determine at most two downward paths through the occurrence tree; if both occur in one child these paths coincide until they separate. Along each path the definition index strictly decreases. At a partially visited occurrence, the copied items are distinct positions of that occurrence's raw RHS. Charge their literal and reference costs to that RHS; the entire RHS costs at most its charged written size. Each RHS is visited at most once on each of the two paths, even if the definition is used astronomically many times elsewhere. Thus the total charge is at most twice the sum of RHS and root-field costs. The number of copied items is bounded by the same charge. Adding a bounded amount of lexical separation per item, if required by the grammar, changes only the constant. Empty intervals need an empty description. This proves the claim for arbitrary cuts, including cuts inside a formula token or variable identifier (at literal-character granularity).

The same proof describes a primitive-recursive extractor with a PA-provable correctness and length estimate, by induction on the rule indices and interval endpoints. Bounds on expanded lengths are computed by addition of lengths of earlier rules. To retain literal fragments of a token as distinct pieces, use the grammar's unambiguous raw reference notation; the expanded characters themselves are unchanged.

This is stronger in charged length than constructing and pricing a separate binary SLP for every slice. The existing definitions are kept, so a slice does not pay for their expansion. For an independent description, copy the existing definition block once (cost <=k), followed by the sliced field. The lemma does not say that all subformulas of a compressed formula can be simultaneously listed in O(k).

For the usual self-delimiting binary integer identifiers (length comparable to log(i+2)), a constant number of copies of a grammar can be given disjoint fresh namespaces at linear cost: send index i in copy j to a fixed injective affine encoding of (i,j). The bit length increases by at most a system-dependent constant factor; no uncharged reference is introduced. Alternatively, when appending a fixed proof and constantly many new definitions, select unused short indices; no renaming of the original file is needed. The comparisons below use the latter simple append construction.

## 2. Robustness under a change of provably equivalent proof predicates

Let V_1(y), V_2(y) be two arithmetic unbounded provability templates for the same fixed calculus and the same sentence-code convention. Suppose there is a fixed PA proof of
    forall y (V_1(y) <-> V_2(y)).
It suffices to have this uniformly on sentence codes; in that version supply the sentencehood guard by the preceding compressed certificate method, so the linear conclusion below uses the displayed unguarded equivalence (or a guard with a linear-cost proof). Do not assume that mere extensional equality of two Delta_1 predicates implies this condition.

Write F_i(k,n) for the O1 function with reflection premise R_i(P)=(V_i(numeral #P) -> P); direct proof lengths of P are measured by the same calculus.

**Theorem 2.** There exists C such that
    F_1(k,n) <= F_2(C(k+1), n),
    F_2(k,n) <= F_1(C(k+1), n).
These inequalities hold jointly, even if the expanded conclusion length is exponential in k.

Proof. Given a k-symbol proof of R_1(P), retain its definitions. Extract its literal consequent P and the canonical numeral term t for #P from the last expanded formula, by Lemma 1. Introduce fresh macros for these two slices at O(k) additional cost. Append the fixed proof of the uniform equivalence and its instance at the CLOSED term t. The term can be enormous but is written with the new macro. All substitution instances of the fixed proof templates have only constantly many occurrences of this macro. In a Hilbert derivation, one universal instantiation followed by the fixed propositional implication-composition steps gives
    (V_1(t) -> P) -> (V_2(t) -> P).
The cost of all new formula fields is O(k+1); a fixed number of line references uses O(log(k+2)) symbols. Apply modus ponens to the actual earlier conclusion. This produces a proof of R_2(P) of at most C(k+1) written characters. Reverse roles for the other bound. Neither P nor its Gödel code has been expanded or changed. Taking maxima proves the theorem.

In particular the previous upper bound for a natural checker transfers at linear change of k to a uniformly provably equivalent unbounded predicate, rather than depending sensitively on its syntactic spelling. If changing the sentence-code convention as well, a separate compressed-numeral translation is needed; Section 5 records why. The theorem is not a license to use arbitrary standard-model-equivalent arithmetizations: for example, a predicate that adds a finite no-contradiction check to every proof witness may agree extensionally under consistency while proving its own unbounded consistency. Such a predicate need not satisfy the ordinary derivability conditions of A1. We do not use it as a substitute for Bew.

## 3. Finite partial satisfaction yields a stronger O1 lower bound

The following uses the standard partial satisfaction theorem in Pudlak, The Lengths of Proofs (1998), [Theorem 3.3.1, pp. 561-562](https://users.math.cas.cz/~pudlak/length.pdf#page=16), and the finite consistency argument of Section 6.3, p. 582. The theorem supplies partial satisfaction formulas for formulas of externally fixed logical depth D, of polynomial size in D, with polynomial-size proofs of their uniform compositional clauses and appropriate disquotation instances. The p. 561 proof obtains coherence of successive depth levels by fixed proof templates. We adapt the local soundness argument to this particular Enderton all-tautologies and induction-schema calculus; we do NOT apply a lower-bound theorem requiring an NP axiom set to its coNP tautology axiom group. See also the original Pudlak 1986 paper. This is a new application to the joint O1 lower-bound question, not a claim of discovering partial truth or the finite Gödel sentence.

### 3.1. A concrete, PA-formalizable bound on expanded depth

Let a be the fixed alphabet size. In the paid-name expansion lemma of the first note, for any integer t>=2 and any integer j>=1, split names into binary part of length <=j and all longer names. The total number of long reference positions is <=floor(t/j), and a reference path visits each definition at most once. At most 2^(j+1) distinct short names exist. A reference path is encoded injectively by the subset of its visited long reference positions, the at most 2^(j+1) visited short reference positions, and its terminal literal position (including the output record as part of the root). Thus a uniform integer bound for the sum of expanded output lengths is, after harmless fixed grammar constants,
    L(t,j)=(t+1) * 2^(floor(t/j)) * (t+1)^(2^(j+1)+1).
The same argument bounds every individual formula's depth and length. One can include all definition RHSs as outputs with another polynomial factor. This is a finite counting theorem provable in PA: the encoding and its injectivity are proved by induction on the acyclic reference order, and the count is bounded by finite subset counts and multiplication. There is no use of an external asymptotic statement as an internal axiom.

For each standard t choose j=max(1,floor((log_2 t)/2)). Put D_t equal to L(t,j) with a sufficiently large fixed polynomial grammar factor. Then
    D_t <= 2^(C t/log_2(t+2))
for sufficiently large t. PA has a proof of the assertion "a valid raw proof of length <=t has every expanded formula of logical depth <=D_t" of length polynomial in t+D_t: instantiate the fixed integer counting theorem and verify its concrete numeral computations. Even computing powers by repeated multiplication would cost polynomial in this very generous bound D_t. We do not need a polynomial-in-t proof of this estimate. Expansion validity and parsing are exactly those of the natural checker. The depth measure may count term syntax as well; it is still bounded by length, and ordinary term evaluation is arithmetically definable.

### 3.2. Uniform local reflection at a fixed finite depth

For a standard D choose a partial satisfaction formula Sat_D(y,a) as in Pudlak's theorem. Here a is a code for a variable assignment, using the usual finite sequence or finite map convention. For arbitrary finite formulas the assignment domain can be extended to all variable indices that occur; PA proves existence of such finite coded extensions by elementary sequence induction. Use a fixed primitive-recursive renaming/coding bridge if the partial truth theorem uses a different ordinary syntax coding. The bridge is uniform and PA-provably correct; the logical depth of a formula does not increase except by a fixed factor for fixed connective conventions. The resulting proof lengths remain polynomial in D.

For this externally fixed D there are polynomial-in-D PA proofs that every valid expanded Enderton line of depth <=D is true under all assignments, assuming its earlier premises are true under all assignments and also of depth <=D. Here are the additional checks for the actual axiom groups, including the two not covered by an arbitrary finite axiom list:

* For a propositional tautology, enumerate its distinct maximal non-Boolean atoms syntactically and, for a given assignment a, give each atom the bit specified by Sat_D(atom,a). PA proves existence of the finite bitset by induction, since Sat_D is an ordinary arithmetic formula at this fixed D. Its Boolean evaluation agrees with Sat_D of the entire formula, by syntax induction and the compositional clauses. The truth-table tautology condition of the checker implies evaluation is true for this valuation. The proof does not enumerate a particular tautology's truth table; it is uniform for all formula codes within depth D.
* For quantifier and equality axioms, the assignment update, free-for condition and capture-avoiding substitution lemma follow by induction on the syntax using the same compositional clauses. Atomic term evaluation is the usual primitive-recursive arithmetic evaluation. For any tested substitution the source and result both lie within the allowed depth (or take a fixed larger depth), and the ordinary substitution lemma relates their satisfaction at updated assignments. Equality reflexivity and atomic replacement use elementary arithmetic equality. Universal prefixes preserve truth under all assignments by induction on their length.
* The finite noninduction PA axioms are handled by fixed disquotation and the corresponding arithmetic axioms. For an induction-schema instance with arbitrary formula code y and variable x, apply the actual PA induction schema to the single arithmetic predicate of the integer i
      Sat_D(y, update(a,x,i)).
  The formula Sat_D is fixed here, though y, a and x are arithmetic parameters. Compositional satisfaction and the substitution lemma give truth of the induction instance uniformly for every permitted formula and assignment. This is a genuine use of full PA induction, not an assumption that PA proves its own unbounded truth.
* Modus ponens and generalization preserve truth under all assignments by the compositional clauses. Induct on the finite sequence of expanded lines of a valid raw proof. Again the induction formula contains the fixed Sat_D, with the proof code as a free parameter.

For each displayed bullet the uniform syntactic induction is a fixed proof template with the arithmetic formula Sat_D substituted into it and the fixed compositional clauses supplied. The code/assignment operations are fixed arithmetic definitions. Consequently its written length is polynomial in D (as in the explicit proof-template reasoning of Pudlak, pp. 561 and 582). The substitution lemma can be proved by induction on formula depth with both source and substituted formula of allowed depth, and the term-evaluation substitution lemma by ordinary term syntax induction. No unrolling of all formulas of bounded depth, and no bound on the NUMBERS serving as formula codes or assignments, is needed. This explains why the all-tautologies logical axiom set does not require a finite-basis simulation by long truth-table proofs for this upper-bound argument.

For each fixed sentence Q with |Q|<=D, ordinary disquotation of Sat_D at its explicit code #Q has proof length polynomial in D+|Q|+1. One can prove it by induction along Q's explicit syntax with the uniform Tarski clauses; the case of a closed sentence uses independence of the assignment. Combining with Section 3.1 yields, for a concrete t and a sentence Q with |Q|<=D_t,

    ell_S(Box_t Q -> Q) <= poly(t+D_t+|Q|+1).             (1)

Here Box_t uses RAW written proof length in the compressed system. This is finite, externally indexed reflection; no uniform PA formula asserting (1)'s truth for all Q with unrestricted depth is being proved. The same local reflection argument at Q=bottom yields
    ell_S(Con_S(t)) <= 2^(O(t/log(t+2))).
The displayed upper bound and (1) are independent of the earlier polynomial compressed-checker certificate. They use standard partial satisfaction plus the proven expansion bound, natural syntax arithmetization, and the explicit bounded-depth soundness argument above.

### 3.3. Finite self-reference and the joint lower bound

Apply the parameterized diagonal lemma to the finite raw-proof predicate. Obtain a fixed one-parameter formula G(x) with PA proof of
    G(x) <-> not (exists p (Bew(p,Instance(code(G),x)) and Len(p)<=x)).
Instance is the canonical binary-numeral substitution function. Let G_t=G(numeral t). There exist A,B with |G_t|<=A log_2(t+2)+B. For each standard t, instantiate the uniform diagonal equivalence and verify the explicit instance-code computation. This gives the literal equivalence
    G_t <-> not Box_t G_t
with proof length polynomial in log(t+2) by ordinary polynomial numeration of explicit substitution, or certainly polynomial in D_t. The finite Gödel construction itself is standard.

If there were a proof of G_t of length <=t, PA could verify this particular finite witness and prove Box_t G_t. Combined with G_t and its fixed-point equivalence this contradicts consistency. Thus
    ell_S(G_t)>t.                                          (2)

On the other hand, since |G_t|=O(log(t+2)), (1) supplies a proof of Box_t G_t -> G_t with length polynomial in D_t. Combined with G_t <-> not Box_t G_t, elementary propositional logic yields G_t. (If Box_t G_t then G_t and not Box_t G_t; hence not Box_t G_t, hence G_t.) The proof has length polynomial in D_t. Finally append propositional weakening to give an UNBOUNDED reflection premise Box G_t -> G_t, which adds O(|G_t|+1) symbols in the explicit binary code convention. Concatenating and renaming the existing files costs at most polynomial in their written lengths. Therefore there is a system-dependent C with
    ell_S(Box G_t -> G_t) <= 2^(C(t+1)/log_2(t+2)).          (3)
This use of finite reflection is not a change of O1 to a bounded premise: the conclusion (3) is exactly the original unbounded reflection instance.

For sufficiently large k,n choose integer t of order
    min{log_2 k * log_2 log_2 k, 2^(c' n)}
with a sufficiently small system-dependent prefactor and c'>0. Then |G_t|<=n and (3)<=k. To check the budget explicitly, the function (t+1)/log_2(t+2) is increasing for t>=2. At t=floor(c0 log_2 k log_2 log_2 k), its ratio is at most 2c0 log_2 k for large k; choose c0<=1/(4C). Reducing t to satisfy the formula-length constraint preserves the bound. The lower bound (2) proves
    F(k,n) >= c min{log_2 k log_2 log_2 k, 2^(c' n)}.        (4)

The preceding note's counting lower bound c min(k,n) holds independently. Combining and adjusting constants gives the stated max bound. In particular, for n>=C0 log log k (with C0 sufficiently large), the extra lower bound is Omega(log k log log k), whereas the counting bound at n~log log k is only of order log log k. This is a real improvement in the short-sentence sector of the JOINT problem. It is not a matching lower bound against the previous candidate polynomial upper bound. The result does not assert that the reflection proof is genuinely faster than a shortest direct proof; it supplies lower bounds on the overhead function, not a solution of O11 for the fixed calculus.

### 3.4. Arbitrarily hard short-sentence families with controlled budgets

For any specified total computable f:N->N, let a fixed deterministic program compute f(i) and let T(i) be an integer at least max{2,i,f(i), running time of that computation}. Choose the program for T to simulate f, count steps, and return this maximum (or a larger simple integer). Its runtime is polynomial in T(i); the overhead of simulation and output can be included. Its graph C(i,t) has PA-provable determinacy and finite computation verification, not necessarily PA-provable totality. Use the usual parameterized fixed point
    H(i) <-> exists t (C(i,t) and not Box_t H(numeral i)).
At standard i, t=T(i), PA verifies the terminating computation and uniqueness, giving H_i <-> not Box_t H_i. A ground computation history proof has length polynomial in t, by ordinary explicit polynomial-time computation verification (or an explicit step-by-step trace, whose size is polynomial in t). The short sentence H_i has length O_f(log(i+2)). As before no proof of H_i of length <=t can exist under consistency. The bounded reflection estimate (1) for the fixed sentence H_i, followed by the fixed-point equivalence and weakening, gives
    ell(H_i) > T(i) >= f(i),
    ell(Box H_i -> H_i) <= 2^(C_f (T(i)+1)/log_2(T(i)+2)).
The polynomial computation proof length is absorbed in this bound. This quantitatively strengthens the earlier non-effective saturation observation along explicitly constructed threshold families; the budgets may be extremely sparse as i varies. It does not give a single family dominating every computable function, or a uniform closed-form joint asymptotic. The construction is related to the fast-function encoding technique in Pudlak 1998 Section 7.2 and is not claimed as a new finite incompleteness phenomenon.

## 4. A useful audit: bounded inner necessitation is not a free corollary of the previous upper bound

The previous note obtains a short proof, from an actual short valid raw proof pi, of a coded existence assertion about its expanded conclusion. O1 can use this graph-variable assertion and the actual numeral already present in the reflection premise. O12 asks for the LITERAL bounded provability conclusion Box_k P for every provable P. Its canonical numeral for #P might be exponentially long, and a short description of the expanded formula string need not supply a short description of the base-2 digits of its numerical code. In particular an efficient numerical modular equality proof does not by itself CONSTRUCT a short canonical binary numeral. Do not infer a uniform expansion certificate or a polynomial E_S from the previous k-only F upper bound alone.

There is, however, an exact pointwise characterization reducing this additional issue to a string-compression quantity.

## 5. The numeral bottleneck and aligned-code expansion

Let s(w) be the minimum total charged size of an acyclic literal-string abbreviation block and one output field expanding to word w. Define
    J(k) = max{ s(numeral #P) : P a sentence, ell_S(P)<=k },
with empty maximum zero. This is a measure of the canonical numeral's string, not of the bit length of #P and not the length of an arbitrary term equal to #P.

For the literal definition of E_S in A1, one has exactly
    E_S(k) = max{ ell_S(Box_k P) : ell_S(P)<=k }.            (5)
The outer condition gives one inequality. For the reverse, let e equal the maximum. Each P with a <=k proof has a <=e proof of Box_k P; the latter particular proof can be verified in PA, so PA proves Box_e Box_k P and hence the bounded-inner implication for that fixed P,k. If P has no <=k proof, the finite exhaustive check establishes not Box_k P and the implication follows vacuously. This uses the pointwise schema as printed in the definition, not a single free-variable implication with a uniform length budget. The maximum is finite.

**Theorem 3 (pointwise comparison).** For the natural direct base-alphabet formula coding and canonical one-hole binary numeral convention of the previous note,
    c J(k) <= E_S(k) <= C (k+J(k)+1)^C,                      (6)
where the upper inequality is conditional on the compressed certificate and compressed-numeral connection theorems of POLYNOMIAL-COMPRESSED-CERTIFICATES.md. The lower inequality is unconditional for the stated raw grammar.

Proof of lower bound. Given a shortest proof of Box_k P, the literal numeral #P occurs in its expanded conclusion as a contiguous substring. By Lemma 1 the numeral has an independent abbreviation description of size at most a constant times the written proof length (copy the original definition block once and extract the slice). Take maxima and use (5).

Proof of upper bound. For each P with a <=k proof pi, take a description of its actual canonical numeral of size <=J(k). Retain pi's compressed conclusion description G. The previous compressed certificate theorem gives a proof of
    forall y (Expand(G,y) -> Bew(code(pi),y))
of length polynomial in k. Include the raw length check <=k. By the previous Section 7.1 modular equality lemma, the base-alphabet value of the compressed formula string is equal to the base-2 value of the supplied numeral description: all polynomial-bit modulus checks are true, and the finite lcm bound makes them an exact equality test. Section 7.2 connects the graph value of that bit sequence with the actual numeral term in the object language, using affine context composition. All certificates are polynomial in k+J(k). They give the literal sentence Box_k P by existential introduction with proof witness code(pi), and discharge the small graph descriptions by provable totality/uniqueness. Its conclusion can be written with the supplied numeral macros. This argument does NOT require converting an arbitrary base-b compressed word to binary; the numeral descriptor is the extra supplied data. Taking (5) gives (6).

Thus, conditional on the previous certificate theorem, polynomial E_S is equivalent to polynomial boundedness of J(k) for the precise chosen coding. This isolates an additional obstruction to O12 rather than assuming it away.

**Corollary for aligned coding.** Suppose each formula character has a fixed-width binary block code, with a fixed leading nonzero marker; equivalently the direct alphabet base is a power of two. Then J(k)=O(k) with the usual logarithmic-cost identifiers. In particular (6) gives polynomial E_S(k) in this realization, conditional on the compressed certificate theorem.

Proof. The compressed formula word is already described by the raw proof's macro block and output field. Map each literal character to its fixed bit block; map references to corresponding definitions. This is a homomorphic transformation of the string grammar. Each RHS is copied once, at a constant-factor increase in literal and identifier cost; insert the leading marker. The binary numeral's one-hole contexts for each bit have fixed prefix/suffix strings. Produce two copies of the grammar: in the prefix copy reverse the order of the concatenations/bit blocks so that the outermost context corresponds to the least significant bit, and in the suffix copy use the opposite order. At a terminal, use the fixed constructor prefixes/suffixes for that block's bits. At a concatenation, compose prefixes in context order and suffixes in reverse context order. Use distinct namespaces with the linear-cost reindexing of Section 1. The output is the composed prefix, the base-zero term, and the composed suffix. It is literally the canonical binary numeral. Any required trimming of leading zeros can be performed by Lemma 1 before this transformation. Its total cost is O(k). This proves the asserted J bound without requiring a large explicit numeric evaluation.

The assumption here is about FORMULA codes; proof-file codes themselves may use another base because the raw input proof of k characters has only O(k) code bits and can be printed explicitly. For a direct non-power-of-two formula base, a polynomial bound on binary numeral grammar complexity is a separate question not answered by the modular equality method. No superpolynomial base-conversion lower bound is claimed.

The same aligned-code construction gives a converse to the counting envelope at linearly rescaled budget: for every P with ell(P)<=k, append a propositional weakening to a shortest proof of P, using the linear-size compressed canonical numeral and a macro for the old conclusion. The reflection instance then has a proof of length O(k+1), irrespective of |P|. Hence
    max{ell(P): |P|<=n, ell(P)<=k} <= F(C(k+1),n).
This is a useful improvement over charging O(|P|) for the expanded consequent, but does not show density of the shortest-proof-length spectrum.

### Uniform certificate obligation

The pointwise conclusion (6) is not yet the standing certificate in A1. A precise sufficient missing statement is a primitive-recursive proof compiler Comp such that PA proves, with the literal syntactic instance constructor Bnd(k,y),
    Bew(p,y) and Len(p)<=k and Sent(y)
      -> Bew(Comp(p,k), Bnd(k,y)) and Len(Comp(p,k))<=Q(k)
for a fixed polynomial Q. Bnd constructs the code of Box_k P when y=#P. This yields the uniform bounded-inner implication immediately by existential introduction; choose Q itself as the certified nondecreasing expansion bound. No assumption about the shortest-proof search being efficient is needed.

For aligned coding there is a clear formalization route. The annotations of the previous note can be selected by primitive-recursive finite scans of expanded strings, even when their search is costly. PA needs proofs of their polynomial WRITTEN size, correctness and existence conditional on Bew. The all-tautologies finite-bit compiler then generates a short proof of the true annotation checks: given a polynomial-bit arithmetic circuit with verified behavior on every input satisfying the guard, construct the propositional gate-implication formula. Under the verified-check hypothesis, PA can prove its truth-table tautology property by syntactic Boolean evaluation, and hence prove the generated axiom record is accepted. This is not PA proving its own unbounded truth. The remaining proof records are generated by fixed syntactic proof templates and verified by induction on the bounded circuit/grammar data; the bit-block transformation is uniform by elementary string recursion. To complete the uniform statement one must supply these PA proofs of the actual compiler's correctness and length, rather than merely argue externally that every instance has some short certificate. This note identifies that exact obligation and does not mark it closed.

Finally a counting argument also gives d_S(n)>=c n for O12's "any fixed point" variant. Choose 2^h distinct formulas Phi_s(x)=(A_s -> A_s) and x=x, where A_s is a distinct binary numeral equality of size O(h). For every candidate fixed point Psi, the right side of Psi <-> Phi_s(numeral #Psi) has a syntactically identifiable subformula A_s->A_s. Thus the designated conclusions belonging to different s are distinct regardless of the choice of Psi. At most exponentially many proof files have length <=d over a fixed finite alphabet; h proportional to n forces at least one such equivalence to require Omega(n) symbols. Together with the earlier polynomial diagonalization upper bound this supplies nontrivial bounds, not a matching degree.

## 6. Ledger

* O1: new independent lower bound (4) and linear slice/invariance theorem. Previous polynomial upper candidate under natural compressed-checker assumptions remains the best candidate upper bound. No matching asymptotic or optimal exponent.
* O12: exact pointwise comparison (6) identifies the numeral complexity issue. The upper implication and aligned-code polynomial consequence depend on the prior compressed certificate argument; the lower implication and linear bit-block compression are combinatorial. The uniform bounded-inner compiler is still an explicit obligation. The diagonalization lower bound is linear.
* The standard finite-self-reference and partial-truth techniques are credited to the established proof-complexity literature. The novelty claim here is their quantitative application to the charged string-compressed O1 budget and the compression comparison; no exhaustive priority check.
* No changes to O8, O4 or other lanes; no public issue or paper submission. Finite replay of the substring lemma and bit-block context conversion is separate from the metamathematical proof.
