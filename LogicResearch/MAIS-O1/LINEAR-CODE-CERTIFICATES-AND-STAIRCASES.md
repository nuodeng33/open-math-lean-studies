# O1: linear positive code certification, inference amortization, and the joint staircase obstruction

Independent AI-assisted continuation, 2026-12-11. Previous head before this continuation: 0fc0ebcbf4d87d992ab43b79e0773ae05b8601ce. [O1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O1.md), [A1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A1/MAIS-A1.tex). See the preceding polynomial compressed-certificate and linear finite-reflection notes. We use the same natural literal-string grammar with globally fresh delimited macro references, paid finite-alphabet identifiers of logarithmic length for small indices, and raw formula fields that expand without reinterpretation or rebinding. As before, the exact arithmetic Bew implementation is not printed in A1.

This continuation attacks the missing LINEAR upper bound, rather than merely increasing a finite-test count. It establishes a linear-length positive string-code certification module, including amortized syntactic modus ponens checks, and a conditional linear Löb conversion whose remaining costs are explicit. Separately, it proves an unconditional obstruction to the tempting joint asymptotic min(k,M(n)), where M(n) is the saturation value. The latter obstruction persists even if the desired linear upper bound is eventually proved.

**Status:** no proof of a universal linear upper bound. The previous candidate polynomial upper and linear short-sentence lower remain in the ledger, with their stated assumptions. The new code-level module removes repeated positive string comparisons from the linear-bound budget; full axiom-certification cost, arbitrary substring transforms, and nonaligned numeral conversion remain serious obligations. No end-to-end PA proof generator, Lean, or external referee validation.

## 1. Packing the charged string grammar

The classical block dictionary argument for O(L/log L) binary grammar size of explicit strings is well known (see Ganardi, Hucke, Jez, Lohrey, Noeth, *Constructing small tree grammars and small circuits for formulas*, JCSS 86 (2017), 136–158, https://arxiv.org/abs/1407.4286). We apply a dictionary to the RAW spelling of already compressed fields, including charged references, rather than to the exponentially expanded string. This distinction matters.

**Lemma 1.** Given a raw acyclic macro file of charged length k, all its definitions and all DISTINCT raw output fields have a joint binary SLP with O(k/log(k+2)) rules, using a fixed terminal alphabet and empty-string rules if needed. Encoding these rules and the distinct-field root table with logarithmic identifiers costs O(k). Identical raw fields can share a root. We do not assert that a separate explicit root index for every repeated field costs O(k) when those repetitions originally used a short spelling.

Proof. Let a be a fixed upper bound on the size of the raw alphabet, including reference delimiters. By the distinct-field argument of LINEAR-BUDGET-FINITE-REFLECTION.md, there are O(k/log(k+2)) distinct raw output fields. The number of definitions obeys the same bound, by applying the counting argument to their distinct charged identifiers: among names of length <j there are at most a^j; at most k/j long names can occur in their definition positions. Retain every RHS, and just one occurrence of each distinct output field. Their total raw length is <=k. The references in a repeated raw field always refer to the same earlier definitions because names are fresh and expansion is literal.

For sufficiently large k choose h=floor(log_a(k)/8), at least one. Parse each retained row into raw literal characters and atomic reference tokens. Isolate any indivisible reference whose raw length exceeds h. On the remaining tokens, greedily form a block as soon as its raw length reaches h, flushing a shorter remainder at a long reference or the row end. Every nonisolated block has raw length <=2h. The number of blocks and isolated items is O(k/h + number of retained rows): full blocks pay at least h, long references pay >h, and a short flush can be charged to a long reference or a row end.

There are at most sum_(j<=2h) a^j = O(k^(1/4)) distinct short raw block spellings. When a block is first encountered, combine its at most 2h items by binary concatenation; a reference item points to the already constructed root of the earlier definition. A later identical raw block reuses this root. Processing definitions in original dependency order preserves acyclicity. Output fields can be processed after all definitions. Since raw spelling identifies a block's parsed items and referenced definitions, this sharing preserves its expansion. Literal terminals and empty blocks require only constantly many base rules.

Each retained row is now obtained by concatenating its block roots and long-reference roots, requiring at most the number of its blocks/items in new binary rules. The total rule count is
    O(k/h + number of retained rows + h k^(1/4))
      = O(k/log(k+2)).
With each new index written in a standard logarithmic-cost self-delimiting notation, its charged rule and root-table description costs O(k). QED.

The same proof works for a union of several raw grammar blocks by assigning disjoint fresh names at linear cost. The dictionary is shared over all retained rows. It also works if several auxiliary fields have been supplied with total additional charged length L: replace k by k+L. This is a combinatorial bound, not a claim that a shortest SLP is computable efficiently.

## 2. Linear proof of arithmetic identities for a whole compressed string grammar

Fix a finite terminal alphabet, a base B>=2, and a digit d_c in {0,...,B-1} for each character c, with distinct digits for distinct characters when an injective encoding is required. Write word value in left-to-right Horner order. For example the leading-marker code of w is
    code(w)=B^|w| + val_B(w).
Other fixed leading-marker conventions have the same construction. This section initially concerns actual closed PA arithmetic TERMS that represent these values. No claim about a concrete numeral for a raw proof-file code is made.

For each binary rule X introduce literal prefix and suffix macros for a one-hole arithmetic term C_X(z), and closed term macros L_X,A_X,V_X. For a terminal c:
    C_c(z)=B*z+d_c, L_c=1, A_c=B, V_c=d_c.
For an empty word use z,0,1,0. For a rule X=YZ set
    C_X(z)=C_Z(C_Y(z)),
    L_X=L_Y+L_Z,
    A_X=A_Z*A_Y,
    V_X=A_Z*V_Y+V_Z.
The prefix of C_X is prefix_Z prefix_Y, and the suffix is suffix_Y suffix_Z. Thus the actual term C_X(z) is printed with two macro references around its single argument; no parameterized function definition is added to PA. All other term macros are fixed-size concatenation templates.

**Lemma 2.** For a binary grammar with m rules, ordinary PA with the specified paid literal abbreviations has a single proof, of written length O((m+1)log(m+2)), containing for every rule X the following identities and bounds:
    forall z ( C_X(z)=A_X*z+V_X ),
    A_X=B^(L_X),   0<=V_X<A_X.
The power notation here means the usual fixed PA arithmetic graph, not a new exponentiation symbol. We also have a closed term K_X=A_X+V_X for the leading-marker code of the expanded string.

Proof. Use a fixed arithmetic proof of the terminal identities. At a concatenation, instantiate the previous identity for Z at C_Y(z), use the previous identity for Y, and apply associativity/distributivity to get
    C_Z(C_Y(z))=A_Z*(A_Y*z+V_Y)+V_Z
              =(A_Z*A_Y)*z+(A_Z*V_Y+V_Z).
Universal generalization gives the first assertion. The other two follow by the fixed power-addition identity and the elementary bound, for positive a,b and 0<=x<a,0<=y<b,
    0<=b*x+y<b*a.
Each step is a fixed finite arithmetic derivation, with the closed coefficient terms and one-hole contexts substituted. Enderton's atomic equality axioms give the required substitution into these fixed arithmetic expressions by instantiating their variable versions. The universal instantiation into C_Y(z) is capture-free because the contexts are arithmetic terms with only the displayed hole. All temporary formulas use a bounded number of references to earlier term or context macros. The raw formulas may expand to enormous terms, but none needs to be written explicitly. Fixed arithmetic theorem templates are appended once or instantiated as needed. There are O(m) steps, definitions and line references, with O(log(m+2)) characters per reference. This proves the bound. QED.

The ordinary arithmetic graph for concatenating two positive leading-marker string codes has a useful direct identity. If X=YZ, then
    K_X + A_Z = K_Y*A_Z + K_Z.
The length/power and range assertions identify A_Z as the power corresponding to the length of code K_Z. This verifies the concatenation graph by a fixed arithmetic lemma in PA: expand the leading-marker definition and use uniqueness of positional notation. The same applies to a concatenation of a constant number of existing roots and fixed literal punctuation. Each added binary node costs O(log(m+q+2)) if there are q additional nodes.

**Lemma 3 (positive comparisons for free, apart from writing their references).** Suppose expanded words of roots X,Y are literally identical. From Lemma 2 one can derive V_X=V_Y, A_X=A_Y, L_X=L_Y and K_X=K_Y with only O(log(m+2)) further written symbols per specified pair. This does not require a run of a compressed equality algorithm in PA.

Proof. The line C_X(0)=C_Y(0) is a genuine instance of reflexivity: its expanded left and right terms are literally the SAME term. To derive it in Enderton use the fixed universal reflexivity axiom and one universal instantiation, writing the term via the prefix/suffix macros. Combining with the earlier affine identities at 0 gives V_X=V_Y. The same argument at 1 gives A_X+V_X=A_Y+V_Y, hence A_X=A_Y by arithmetic cancellation. The power graph and injectivity of x->B^x for B>=2 give L_X=L_Y. The identity for K follows. All implications and equality combinations are fixed arithmetic proof templates. Their variable arguments and the instantiated terms are charged through a constant number of macro references. QED.

For q designated true equality pairs, including comparisons to concatenations of a fixed number of existing roots, the total cost of the shared proof is
    O((m+q+1) log(m+q+2)).
By Lemma 1 the m-part is O(k). If q=O(k/log(k+2)), the total is O(k). This proves a linear bound on an entire family of positive code-term identities, not just on a single comparison. The actual proof can use its own trusted syntactic equality check (reflexivity) even when an external polynomial compressed equality algorithm is nontrivial.

**Limit of the lemma.** These are arithmetic identities between closed TERMS built by a particular grammar. They are not yet literal instances of arbitrary encoded SLP-equality predicates with specified binary input numerals. Nor do they certify inequality, arbitrary substring-position constraints, or cross-base numerical equality. Those require additional arithmetic connections. We exploit the freedom to use term-valued witnesses for UNBOUNDED provability in Section 3 rather than assert those missing statements.

## 3. Removing the repeated syntactic cost from unbounded inference

For the natural direct string formula encoding, use the fixed arithmetic predicate Deriv(y) for existence of an ordinary expanded PA proof with designated formula code y, including formulas with free variables. On closed sentences this is PA-provably equivalent to the original unbounded proof predicate: expand the raw macro file in one direction, and use ordinary files without macro definitions in the other. This is an unbounded equivalence; no statement about preserving the raw symbol length is used. The direct formula code convention must be the same. We use leading-marker base codes for the displayed construction.

The usual PA-arithmetized proof constructors give fixed theorems for modus ponens and generalization. For MP the theorem can be written with a total string-concatenation graph ImpCode(x,y,z) for the exact prefix spelling of x->y:
    Deriv(x) and Deriv(z) and ImpCode(x,y,z) -> Deriv(y).
This is a fixed syntactic theorem, proved by ordinary proof combination and the syntax parser, and remains valid if ImpCode is defined on arbitrary string codes: the well-formedness of the proved formulas ensures the parsed pieces are formulas. Generalization similarly uses the literal quantifier constructor and a valid variable identifier. These statements do not assert that the proved formula is true.

Truncate a valid original proof at the first occurrence of its designated conclusion and delete duplicate expanded formula lines, redirecting premises to their first occurrences, as in the previous note. Its number of essential records q is O(k/log(k+2)). Keep the original charged grammar and apply Lemma 1 to all distinct used formula fields. Use Lemma 2 for their shared code terms. For each modus ponens record, construct the root for the expected implication string using the antecedent and consequent field roots and the fixed syntax punctuation. Only constantly many binary nodes are added per record. Its expansion agrees literally with the actual implication field because the original record was valid. Lemma 3 supplies the code equality, and the concatenation identity verifies ImpCode for the actual code terms. This gives ALL the MP syntactic comparison proofs together in O(k) written length. If generalization records have a variable-name field supplied in the original raw file (or auxiliary variable-name fields of total O(k) length), their constructor equalities are obtained in the same manner. Variable-name formation conditions can be supplied separately. No assumption that all implicit binder substrings can be simultaneously extracted at linear cost is made.

Now suppose we are given short proofs of Deriv(K_X) for the axiom roots X and the needed variable-name formation assertions. Process the deduplicated sequence in order using the fixed inference theorems, each time substituting the closed code TERM, not a huge explicitly evaluated numeral. The resulting proof of Deriv(K_R) for the final reflection sentence R costs O(k) plus the total cost of those supplied axiom/variable certificates (with a common compatible macro namespace). Thus the inference ledger itself no longer forces superlinear overhead.

One substantial axiom family also admits a shared certificate of size linear in a supplied Boolean construction DAG. Suppose the propositional logical axioms in a file are represented by a joint DAG of Boolean constructors, with opaque leaves standing for actual arithmetic formulas. Suppose all the leaf strings have compressed descriptions and proofs of formula formation, and all the constructor code identities are supplied by Lemmas 2–3. Different occurrences of the same syntactic atom must have a common root or certified code equality. The leaf need not be arithmetically atomic: substituting arbitrary formulas into a propositional tautology is sound syntactically.

Use the fixed arithmetic Boolean evaluation predicate Ev(c,v) for the propositional skeleton of the formula coded by c at a coded valuation v (equal formula atoms use equal valuation bits). PA proves its compositional laws on well-formed formula codes by syntax recursion. For each Boolean node derive its gate law, e.g.
    Ev(K_X,v) <-> (Ev(K_Y,v) -> Ev(K_Z,v))
for an implication node. Formation and code identity ensure the correct constructor. For each syntactically repeated leaf represented by a different code term, include the equivalence of its Ev formula and that of the chosen representative among the gate hypotheses. Derive this equivalence using the certified arithmetic code equality and ordinary substitutivity of equals in the FIXED arithmetic predicate Ev. One representative comparison per leaf suffices. This is one fixed proof per node/comparison, with bounded references. The propositional implication from the conjunction of ALL gate laws AND these leaf-identification equivalences to the conjunction of the designated tautology-root outputs is itself a tautology. Indeed the graph is acyclic; every satisfying assignment of the hypotheses evaluates the indicated Boolean expressions from a consistent assignment to their syntactic leaf types, and every designated expression is a tautology on those leaf types. Treat the literal Ev(K_X,v) formulas as propositional letters; we do not silently identify two syntactically different letters merely because their arithmetic codes are equal. Use the actual Enderton tautology axiom. Construct the conjunction of the already-proved gate laws and leaf-identification equivalences through shared conjunction macros and fixed propositional steps; infer the outputs and generalize in v. Projection to each root and the fixed arithmetic equivalence with the truth-table check give its Taut predicate and hence Deriv. Universal-generalization prefixes, when separately supplied and certified as a string construction, are handled by the ordinary universal-generalization-of-tautology axiom rule or the appropriate proof constructor.

With M supplied constructor/identity nodes in this joint certificate, and a total charged leaf description length L, the shared Boolean proof costs O(k+L+(M+1)log(k+L+M+2)) plus the leaf formation costs. It does not pay separately to evaluate each expanded tautology. This is a bound in the joint annotation size, not a theorem that every arbitrary string-macro proof has M=O(k/log k). Arbitrary partial-subtree cuts and quantifier substitution may require large annotation DAGs; the previous polynomial construction remains the general candidate. We also do not assert a uniform linear cost for induction-instance or arbitrary atomic-substitution verification.

## 4. The linear conversion target, now with an explicit missing certificate

For a fully valid proof of R=(Box P -> P), the previous section reduces unbounded noticing to the following items:
(a) total written size of the joint axiom and variable-formation proofs under the actual term code representation;
(b) linking the term-valued proofhood of R to the EXACT literal provability premise for P, including its canonical Gödel numeral.
Item (b) has a linear construction in the aligned fixed-bit-block formula encoding, as follows. The general nonaligned-base situation remains separate.

For a fixed-width bit block for each character, transform the packed string grammar homomorphically into its bit word. The bit-word rule count changes by only a constant factor. For a bit sequence w of specified length, a standard numeral is constructed by composing the one-hole binary contexts D_0(x)=2x and D_1(x)=2x+1 in Horner order. Its opening prefix is the concatenation of the fixed constructor prefixes in reverse bit order; its suffix is in forward bit order. At the leading marker choose the exact canonical initial numeral for 1 (a fixed adjustment from D_1(0) is harmless).

There is a linear **arithmetic** connection, not merely an external string construction. Alongside the affine value and length terms for each bit rule, retain the string-code terms of its context prefix and suffix. The relation
    BinContext(value,bitlength,prefixcode,suffixcode)
is the fixed primitive-recursive graph of the spelling of that many binary constructor contexts, including leading zeros of a segment. PA proves its concatenation law by induction on finite binary words: the value and length obey the affine recurrence of Lemma 2, and prefixes/suffixes concatenate in opposite orders. At a terminal the graph is a fixed ground instance; at a binary rule the two previously proved graph instances and the fixed concatenation law, together with the code-term concatenation identities, prove the new instance. This is a fixed proof template per rule, with the closed terms represented by the macros of Lemma 2. Thus one obtains both the numerical code value and the literal numeral's CODE in O(k) written symbols, for the bit-block case. At the root the leading-bit convention and fixed base term give the graph NumCode(K_P,K_t) for the actual canonical numeral t; the arithmetic identity C_bits(1)=K_P from the affine construction gives t=K_P as actual terms. These agree with the literal numeral already occurring in R by the positive string equality method: extract the P and t fields from the reflection line once using the previous linear substring lemma, and compare the canonical context spelling. Only a fixed number of slices is needed. This avoids an assertion that the binary digits of a base-3 or other non-power-of-two SLP integer have a linear SLP.

The fixed provability-formula template, NumCode and positive constructor equalities give the arithmetic relation Ref(K_P,K_R), where Ref is the literal syntactic constructor of Box P -> P. Here proofhood is unbounded and the fixed formula template has only a constant number of occurrences of the code term. Formulahood, if needed, follows from the actual derivability of R and the unique prefix parser, since its consequent is P. The uniform formalized Löb theorem gives Prov(K_P) from Prov(K_R) and Ref(K_P,K_R). By t=K_P we obtain the actual literal Box P. Append the original proof of R and apply MP to obtain P. Namespace and final-consequent copying costs are linear by the earlier slice lemma.

Consequently in this aligned natural realization:
    ell(P) <= O(k + A_pi),
where A_pi is the total additional charged size of a joint proof of the axiom-root Deriv assertions and required variable formation assertions, in the compatible term-code namespace of Section 3. Include the descriptions of any implicit variable-name fields in A_pi. All inference and literal-code costs are O(k). This statement assumes the ordinary fixed arithmetic positional-code, NumCode and unbounded-provability lemmas described above; it does not assume that the raw proof checker itself runs in linear time. A full proof generator for these fixed arithmetic templates has not been produced.

This is a sufficient linear-conversion criterion: it applies in particular when the supplied axiom certification fits O(k), and the Boolean DAG result supplies such certificates whenever the joint DAG, leaf descriptions and formation proofs fit the linear charged budget. It is not a general proof of F(k,n)=O(k), since that would require the linear A_pi bound for all valid files in the actual calculus (and the nonaligned code bridge when relevant). The main new unconditional combinatorial result is Lemma 1, and the actual object-language proof-length result is the term-valued positive-equality module of Lemmas 2–3. These should be audited independently of the earlier polynomial checker.

## 5. An unconditional joint-asymptotic obstruction: arbitrarily wide pre-saturation plateaux

Return to the exact O1 definition, with the original unbounded reflection predicate and actual shortest proofs. This section applies to any fixed finite-alphabet effective arithmetic calculus satisfying ordinary Löb and numeralwise verification of finite proof checks, including the specified PA system. It does NOT assume the candidate linear finite-reflection theorem, the polynomial noticing theorem, aligned codes, or the new code module.

Let
    M(n)=max{ell(P): P is provable, |P|<=n}
and let F(k,n) be the O1 function. The first note proved that M(n) eventually exceeds every total computable function of n, by finite self-reference: for any fixed total computable g form a parameterized diagonal sentence H(i) asserting that a deterministic computation outputs g(i) and there is no proof of its own numeral instance of length <=g(i). At each standard i the computation and its uniqueness are verifiable in PA, as is every concrete finite proof witness. Consistency excludes a proof within the threshold. The true finite no-proof check is verifiable in PA, so H_i is provable. Its literal length is O_g(log(i+2)), and ell(H_i)>g(i). This proves the eventual domination. It requires no uniform assertion of the program's totality inside PA.

There is a total computable nondecreasing upper envelope U(k) valid for every n. Enumerate all raw proof files of length <=k and keep those whose conclusions are literally reflection instances V(numeral #P)->P, with the code and syntax checked by the concrete finite algorithms. By Löb each corresponding P has a proof. Search for its shortest proof by finite-alphabet enumeration in increasing length, and take the maximum (empty maximum zero). This computation terminates for every k, however slowly. Thus U(k)=sup_n F(k,n) is itself total computable. This argument uses no conjectured polynomial bound.

The number of distinct provable sentences of length <=n is at most
    A(n)=sum_(j=0)^n a^j
for a fixed alphabet size a. For fixed n, F(k,n) is a nondecreasing integer step function with at most A(n) strict increases: each new maximum can first appear only at the least reflection-proof length of a new sentence. Its plateau is M(n) by Löb and weakening. These are elementary facts, but the combination with domination gives the following strong restriction.

**Theorem 4.** For every total computable integer function g(n)>=2, for all sufficiently large n there exist integers a_n<b_n with
    a_n>=g(n),   b_n>=g(n)*a_n,
    F(a_n,n)=F(b_n,n)>=g(n),
    F(b_n,n)<=b_n/g(n),
    b_n<=M(n)/g(n),   F(b_n,n)<=M(n)/g(n).
In particular the entire interval [a_n,b_n] is flat, far below the final saturation budget and with a value far below the final plateau, despite that value itself being arbitrarily large. The ratio of the flat interval's endpoints can exceed any prescribed computable function of n. We may also start the interval after any prescribed computable budget by replacing g with a larger function.

Proof. Use the preceding finite diagonal sentence H_n for g(n). Its unbounded reflection sentence is provable by weakening. For each n compute a_0(n) as the maximum of g(n), 1 and the length of the first proof of that reflection sentence found by exhaustive search. This is a total computable function for every n, since H_n is provable. For sufficiently large n the literal formula length of H_n is <=n, so F(a_0(n),n)>g(n). Now define A(n)+1 successive intervals with endpoints recursively
    a_(j+1)=g(n)*(a_j+U(a_j)+1).
All these endpoints are total computable functions of n (the number of iterations is a computable finite integer). The disjoint half-open intervals (a_j,a_(j+1)] can contain at most A(n) strict jumps in total. At least one has no jump. Put a_n=a_j,b_n=a_(j+1) for such an interval. Monotonicity gives equality and F>=g(n); the recurrence gives b_n>=g(n)*a_n and b_n>=g(n)*U(a_n)>=g(n)*F(a_n,n). Finally the last endpoint K(n)=a_(A(n)+1) is computable, so eventual domination implies M(n)>g(n)*(K(n)+U(K(n))+1). All endpoints are <=K(n), and all corresponding F values are <=U(K(n)). This proves the two final inequalities. QED.

**Corollary 1.** There is NO joint constant-factor estimate
    F(k,n)=Theta(min(k,M(n)))
valid for all sufficiently large k,n. Indeed choose g(n) tending to infinity. At the b_n of Theorem 4 the minimum equals b_n and F(b_n,n)/b_n<=1/g(n). This failure is not an artifact of the trivial zero or eventual-constant region at fixed n. Both parameters and the values tend to infinity, and the ratio b_n/M(n) tends to zero. Even if the global upper bound F<=C k were proved, this simple joint formula would still be false.

**Corollary 2 (length needed for a continuous linear window).** Fix constants 0<c<=C. Suppose a whole integer budget interval k0<=k<=K, k0>=1, satisfies
    c k <= F(k,n) <= C k.
Partition this interval into its at most A(n)+1 constant-value runs. For a run [u,v] with value d, the assumptions imply c v<=d<=C u, hence v/u<=C/c. Consecutive runs start at v+1<=2v. Multiplying these ratios gives
    log(K/k0) <= (A(n)+1) log(2C/c).
Thus a continuous linear window starting at a fixed positive k0 cannot extend beyond exp(O(a^n)), which is double-exponential in n. Equivalently n must be Omega(log log(K/k0+2)) to support such an entire window. This is a counting upper bound on the LENGTH OF THE LINEAR WINDOW, not a lower bound on F itself.

Combined conditionally with the candidate lower bound of LINEAR-BUDGET-FINITE-REFLECTION.md and a future linear upper bound, this would identify the double-exponential scale of the initial continuous linear window, up to constants in its iterated logarithm. Beyond that scale a finer proof-length spectrum is unavoidable. It would be mathematically wrong to declare the full original joint O1 solved merely by matching linear bounds in the regime n>=C0 log log k.

## 6. Ledger and finite replay

- The charged raw grammar can be repacked to O(k/log k) binary rules without expanding its strings. A single PA arithmetic proof of all affine-context identities and specified positive code comparisons has linear charged size when the number of comparisons fits this rule bound. This is a direct attack on linear noticing.
- The syntactic modus ponens overhead and, with supplied binder fields, generalization constructor overhead are linear. The remaining axiom certificate cost is isolated; sharing Boolean DAG certificates can help, but no global linear annotation theorem is established for arbitrary substring macros and all PA axiom groups. The nonaligned canonical numeral issue is not removed by positive equality reflexivity.
- The exact joint staircase obstruction is independent of all previous candidate quantitative upper bounds. It rules out the tempting min(k,M(n)) formula and explains the scale limit of a continuous linear sector.
- The accompanying script was actually executed in a JavaScript runtime before serialization: 400 finite raw grammars, 5,600 field comparisons, 23,261 affine-rule checks, 455 positive equality pairs, and one huge periodic equality of length 2^101 using exact periodic phase/length summaries, with 200 supplemental modular comparisons. It also checks the abstract plateau pigeonhole construction on 1,000 toy step functions. Small cases expand strings for independent comparison. These are NOT generated PA proof files, a full proof checker, a shortest-proof search, or a validation of the metamathematical asymptotic theorems.
- No changes to other research branches or public submissions. No Lean or independent referee validation. The original O1 remains open in our ledger.
