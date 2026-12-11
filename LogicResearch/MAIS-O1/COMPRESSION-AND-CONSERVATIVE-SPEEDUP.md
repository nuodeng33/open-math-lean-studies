# O1: paid abbreviation expansion, tautology certification, and a conservative-system speedup

Independent AI-assisted classical candidate, 2026-12-11. Base 387abbc8306c2996452233ff7a32cdc3cb5bc237. [O1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O1.md), [A1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A1/MAIS-A1.tex), [O11](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O11.md), [O12](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O12.md).

**Scope.** O1 asks for matching joint asymptotics in the SPECIFIC PA_bin calculus. This note does not claim those asymptotics. It establishes a sharp combinatorial expansion bound for the printed paid-name grammar, a subexponential upper bound on the resulting Löb conversion using a natural arithmetization of the checker, a linear counting lower bound, and exact computability-theoretic facts about saturation. Independently, it gives a positive answer to O11(1) when an efficient system may be chosen: a deliberately engineered presentation of PA has arbitrarily prescribed primitive-recursive Löb speedup. The latter theorem is not a lower bound for the specified PA_bin. All proofs here are classical candidates; no Lean or independent referee verification is claimed.

**Prior work.** The [IRSI note, October 11, updated October 22, 2026](https://irsi.ai/notes/bounded-lob/index.html), proves polynomial Löb overhead from polynomial derivability costs for plain systems. Its Section 7 explicitly excludes both the abbreviation grammar and Enderton's all-tautologies axiom group, and suggests the tautology-certification bridge developed below. We credit that suggested bridge rather than claiming priority for the idea. It also points to Montagna, *Polynomially and superexponentially shorter proofs in fragments of arithmetic*, JSL 57 (1992), 844–863, as likely prior art for polynomial elimination of Löb's rule in natural systems. We have not inspected the full paywalled Montagna paper, so no priority claim is made. See also Pudlák, *The lengths of proofs* (1998), Section 6.1.4 on polynomial numeration and the standard finite self-reference arguments. This work is not a reproof of the IRSI bounded-cooperation results.

## 1. The actual length cost of the paid-name abbreviation grammar

A1 uses a finite alphabet, with abbreviation names the letter u followed by a self-delimiting binary integer, every character charged; definitions are acyclic and may contain arbitrary fixed strings, including earlier names. Expansion is literal replacement of names, not the application of a parameterized term-level computation. The checker verifies the expanded Hilbert proof.

**Theorem 1 (sharp worst-case expansion).** For a written proof file of k characters, let L be the total number of characters of its expanded proof lines (excluding definition records). Then
    L <= exp(C k/log(k+2)).
For the usual self-delimiting binary identifiers of length O(log(i+2)), there are VALID proof files of length at most k with expanded proof length at least exp(c k/log(k+2)), for all sufficiently large k. Constants depend on the fixed grammar. These are bounds on expanded TEXT SIZE, not on shortest proof lengths of the same theorem.

Proof. Treat every written literal character and every written occurrence of a reference as a distinguished position. Join all output records in an artificial root, and give each earlier definition its written RHS. An expanded literal character corresponds to a unique path from the root through reference occurrences to a terminal literal occurrence. All such paths go strictly backward in the definition ordering. Thus the subset of written reference positions visited and the final literal position determine the path: their order is determined by the order of the parent definitions (root first); no path uses two references from the same parent.

For k large, let t=floor(log_2(k)/2). There are at most 2^(t+1) different binary identifier strings with length at most t (adding the fixed u prefix only changes constants). Call these short names. All other references cost at least t characters each. Across the WHOLE written file, including RHSs and output lines, there are at most k/t long-name reference positions. The subset of them used on a path has at most 2^(k/t) possibilities. A path visits each definition at most once, hence selects at most 2^(t+1) short-name references. Their positions may be specified by a sorted subset of at most that many of the at most k written reference positions, with at most (k+1)^(2^(t+1)+1) possibilities. Finally there are at most k terminal literal positions. Consequently
    L <= k 2^(k/t) (k+1)^(2^(t+1)+1).
Taking logs gives O(k/log k + sqrt(k) log k)=O(k/log k). This proof uses the actual paid finite-alphabet identifier convention; it does not assume whole-subtree macros or polynomial-time compressed parsing.

For the lower bound choose an ordinary fixed sentence A_0 and definitions A_j := (A_(j-1) -> A_(j-1)), with fresh names of index j. The last line is an axiom record for A_h, a propositional tautology. Expanded length is at least 2^h, and the written file costs O(h log(h+2)) symbols including all RHS references and definition names. Take h a sufficiently small constant times k/log k. This shows sharpness even on valid Enderton proof files. It does NOT show that internalization or F_PA_bin has a matching lower bound, since the same sentence might have another representation or a different proof.

## 2. A polynomial certificate for an expanded tautology, without enumerating valuations

There is a precise arithmetization issue here. A1 names a Delta_1 proof predicate but does not print its arithmetic formula. In Sections 2–4 we use the natural expand-and-check predicate: the arithmetization of acyclic literal expansion, syntactic Enderton axiom/rule tests, and propositional tautology testing. The following arguments apply also to any predicate PA-provably equivalent, uniformly on proof codes and conclusion codes, to this compositional checker. They do not assume that every extensionally correct Delta_1 representation has that property. The proof length bound includes translating every certificate back into the stated first-order PA language, with binary numerals.

For ordinary explicit string syntax, polynomial-time ground syntactic computations have PA proofs of polynomial size using binary numerals: one can arithmetize the polynomial computation history and verify its elementary bit checks (Pudlák 1998, Sec. 6.1.4). We use this only for such computations, not for deciding tautologies. Choose the usual computation-graph definitions of those operations, or a PA-provably equivalent implementation. The auxiliary syntax and evaluation lemmas below are fixed PA theorems; instantiation and checking of explicit code operations costs polynomial in the bit lengths of the codes. Neither polynomial-time expansion in the COMPRESSED length nor polynomial-time tautology decision is asserted.

Let A be an expanded formula of length l which is a propositional tautology in Enderton's axiom group. Its Boolean skeleton treats each maximal non-Boolean subformula as an atomic propositional letter, with identical strings identified. Use the following natural arithmetic evaluation:
- Val(v,a) is the bit at position a in the finite bitset encoded by v; here a is the code of the atomic formula string. This maps syntactically equal atoms to the same bit.
- Eval(c,v) recursively evaluates the Boolean skeleton of the formula with code c, using Val at its atomic leaves. PA proves the fixed recursion laws for Eval by syntax recursion. Negation and implication (or other fixed primitive Boolean connectives) use the corresponding Boolean functions.

For a fixed expanded formula A construct A^*(v) by replacing each propositional atom B by the arithmetic formula Val(v,#B)=1, without changing the Boolean skeleton. This is a literal propositional substitution, and because A is a tautology, A^*(v) itself is a legitimate Enderton tautology axiom (with a free variable v, or its universal closure). Its length is O((l+1)^2): each code numeral has O(l) characters, and there are at most l occurrences. If necessary choose a fresh v and rename the fixed bound variables in the Val formula; this costs at most a polynomial factor.

For each subformula of the Boolean skeleton, construct a proof that its translated formula agrees with Eval at that node's explicit code. At atoms this is the evaluation definition. At a connective, instantiate the fixed evaluation law, verify the code construction and subformula identifiers by polynomial-size ground syntax certificates, and combine the already obtained equivalences of its children using a fixed propositional inference. Each translated subformula has polynomial length, each code has O(l) bits, and there are at most l nodes. The total written proof length is polynomial in l, even WITHOUT abbreviation sharing. This constructs
    PA |- forall v ( A^*(v) <-> Eval(#A,v)=1 )
and from the tautology axiom A^*(v) derives forall v Eval(#A,v)=1.

This is an internal statement about a finite Boolean syntax object, not a truth predicate for arbitrary PA formulas. PA proves uniformly that this universal Boolean-evaluation property is equivalent to the truth-table tautology test on the distinct syntactic atoms of a formula: every bitset induces a valuation of the atom list, and any valuation of that finite list is realized by a bitset, by finite bit setting/exponentiation. PA proves the correctness of the truth-table loop by induction on the finite assignment enumeration. None of these fixed proofs needs to perform the truth-table loop for the specific A. If the axiom is a universal generalization of a tautology, verify the outer quantifiers by syntax and apply the same certificate to the inner formula.

**Certificate lemma.** For every explicit tautology A of length l there is a PA_bin proof of the arithmetized statement Taut(#A) of length polynomial in l, for the natural truth-table check just described. This closes the expanded-formula version of the bridge suggested in IRSI Section 7. It does not yet give a polynomial bound in an arbitrary string-compressed description of A.

## 3. Noticing a written proof, and eliminating Löb's rule

Given an actual written PA_bin proof pi of k symbols, let L be its expanded line size as in Theorem 1. We can certify the actual proof file in PA_bin with length polynomial in k+L+1:

1. Supply the explicit expansions of its definitions and lines (including unused definitions, whose total expanded size is also bounded by exp(O(k/log(k+2))) by the same path argument with all definitions as output roots). Certify the expansions by polynomial-size ground computations in the total explicit expansion size; this verifies the correspondence to the RAW proof-file code. No proof-size credit is taken for an uncharged external expansion.
2. For each expanded line choose its actual axiom family or actual earlier premise indices. Checking the standard nonpropositional logical axioms, PA axioms including induction, substitution/capture side conditions, modus ponens and generalization on EXPLICIT strings consists of polynomial-time syntactic checks with appropriate witnesses (the actual schema substitutions or premise indices). Fixed PA proofs justify those checks. For a tautology axiom use Section 2 instead of a computation history of exponential truth-table size.
3. Assemble the polynomially many line checks using the fixed checker correctness definition, then introduce the existential proof witness. The bounded version also checks the RAW written length. The total code lengths and number of checks are polynomial in the explicit expansion size. For clarity one may replace L in the estimate by L_all, the total expansion of all written records including definition RHSs; Theorem 1's upper bound holds for L_all too. If there are no abbreviations L_all=O(k).

Thus for this natural proof predicate the pointwise outer necessitation bound is
    N_bin(k) <= exp(C k/log(k+2)).
For witnesses whose total expansion has polynomial size in k, the same construction is polynomial in k. This includes ordinary explicit Enderton proofs even though their tautology axiom family is not a polynomial-time decidable set of axioms. The certificate length is measured in the actual PA_bin system; we do not replace its provability predicate by one for a neighboring calculus.

Here and below the fixed checker equivalences and the PA arithmetic coding lemmas are mathematical arguments, not implemented Lean definitions. In particular, a pathological extensional arithmetization of the checker would require a separate audit.

The unbounded provability predicate of this natural PA_bin is PA-provably equivalent to that of ordinary PA with a finite propositional axiom basis. Indeed expand every definition; translate each propositional tautology axiom to a standard propositional derivation by the usual finite truth-table proof construction, with correctness proved by syntax/valuation induction in PA. Conversely ordinary proofs can be written without definitions in PA_bin. Both transformations are primitive recursive, PA-provably total and correct, with no claim of polynomial *compressed* length simulation. Hence the uniform unbounded K and 4 derivability implications hold in PA for Prov_bin. K can alternatively be proved by expanding and concatenating proofs; 4 follows from formalized Sigma_1 completeness for the fixed Sigma_1 provability formula. Instantiating these fixed arithmetic implications for explicit sentence codes of length O(l), with explicit code-function computations, has polynomial length in l.

For a sentence P of length n, the ordinary diagonal construction supplies Psi with |Psi|=O(n+1) and a proof of
    Psi <-> (Box Psi -> P)
of polynomial length in n+1. Here the substitution function on explicit strings is polynomial time and the ground substitution instance has a polynomial certificate. The construction uses only explicit formulas; the next paragraph gives an explicit size argument for arbitrary diagonal targets.

There is consequently a PA_bin proof of
    Box(Box P -> P) -> Box P
of polynomial length in n+1, independent of the size of any proof of the premise. To make the proof ledger explicit:
- Internalize the fixed-point equivalence and use K to obtain Box Psi -> Box(Box Psi -> P).
- Use K and 4 to obtain Box Psi -> Box P.
- Combine with the fixed-point equivalence to obtain (Box P -> P) -> Psi.
- Internalize that last theorem, use K, and compose with Box Psi -> Box P.
These are a fixed number of derivability and propositional steps on formulas of polynomial size in n. All auxiliary proofs can be written explicitly, so the polynomial expanded-proof certificate lemma applies to the two internalizations, preserving polynomiality. This is the standard formalized Löb axiom construction, not a novel logical axiom.

Now let pi be the supplied k-symbol proof of R=(Box P -> P). Certify pi by the preceding noticing construction, producing Box R. Apply the polynomial-in-n instance of the formalized Löb axiom to get Box P; combine with the original proof pi to get P. Proof concatenation/renaming or literal reprinting of the relevant conclusions incurs at most polynomial cost in k plus explicit expansion lengths. The final result is
    ell_bin(P) <= poly(k + L_all + |P| + 1).
Since P is a subformula of the final expanded reflection sentence, |P|<=L_all. Applying Theorem 1 proves the upper bound

    F_PA_bin(k,n) <= exp(C' k/log(k+2))                 (A)

for sufficiently large k, uniformly in n, for the natural arithmetization specified above. In particular polynomial Löb overhead follows for any reflection premise having an explicitly polynomially expanding witness (no abbreviation restriction on the eventual proof of P). Bound (A) is stronger than the naive exponential-in-k expansion bound and avoids a second exponential from brute-force tautology certification. It is not a polynomial bound in general; it does not solve O10 for arbitrary compressed proof files.

For the arbitrary one-free-variable diagonal target Phi(x) of A1, avoid repeated substitution of a long numeral by taking a template eta(y)=exists x(DiagCode(y,x) and Phi(x)). Choose the finitely many new variables fresh; retain the original free variable x inside Phi. DiagCode is the graph of substituting the binary numeral of the template code into its distinguished free variable. The fixed graph formula has only constantly many new occurrences, so the template length is O(n+1), and the numeral of its code also has O(n+1) characters. Put Psi=eta(#eta). Only constantly many free occurrences of y are replaced, giving |Psi|=O(n+1). The numerical substitution check is polynomial in n; PA proves functionality of the graph by a fixed proof. These yield Psi <-> Phi(#Psi) by elementary quantifier rules in polynomial length. The right-hand formula can have O(n^2) length; this is charged. Thus for a sufficiently large fixed C_0 in A1, d_bin(n) has a polynomial upper bound, with least degree not determined.

There is also a pointwise upper bound E_bin(k)<=exp(C''k/log(k+2)) for the expansion function as literally defined in A1. The bounded noticing statement follows by including the raw proof-length check. For each FIXED k and formula with no <=k proof, PA proves the negated bounded provability instance by the finite exhaustive check. For a formula with such a proof, the bounded noticing result supplies a proof within the stated bound, and PA proves the existence of that particular proof. Hence the per-instance bounded-inner implication holds for every formula, as in A1's existence argument. This does not supply the stronger UNIFORM free-variable expansion certificate required for bounded cooperation, nor a polynomial E_bin. Do not confuse pointwise bounds with a certified uniform resource statement.

## 4. The fixed PA_bin problem has a noncomputable saturation profile

Two unconditional observations concern the actual joint question rather than a new proof calculus.

**Linear counting lower bound.** For a binary word s of length h, form a distinct short tautology P_s=(A_s -> A_s), where A_s is the equality of the canonical binary numeral for the integer with binary expansion 1s to itself. Then |P_s|=O(h+1). The reflection sentence Box P_s -> P_s is itself a propositional tautology, so has a one-axiom written proof of length O(h+1). There are 2^h distinct conclusions P_s. Over a fixed finite alphabet of size a, the number of proof files of length <=t is at most a^(t+1) times a constant; each has only one designated conclusion, even with abbreviation expansion. Therefore at least one P_s needs Omega(h) written proof symbols. Choose h a sufficiently small constant times min(k,n), proving for large k,n
    F_PA_bin(k,n) >= c min(k,n).                      (B)
This does not assume that the written proof contains its expanded conclusion verbatim. The same argument applied to the distinct bounded provability conclusions for the P_s gives E_bin(k)>=c k.

Define
    M(n)=max{ell(P): P provable, |P|<=n},
    T_alpha(n)=min{k: F(k,n)>=alpha M(n)}, 0<alpha<=1 rational,
with the empty maximum zero. The plateau M(n) equals lim_(k->infty) F(k,n), by ordinary Löb and the cheap weakening direction. F(k,n) itself is total computable: check all proof files of length <=k against the finitely many candidate reflection sentences, then search for proofs of the finitely many selected P (Löb guarantees termination).

**Theorem 2 (non-effective saturation, even up to constants).** For the consistent standard PA theory with the printed primitive-recursive proof checker, M(n) and EVERY T_alpha(n) eventually exceed every total computable function of n. For standard PA (sound in the standard model), M and T_alpha have exactly the Turing degree of the halting problem.

Proof. Given any total computable function g, choose a deterministic machine graph C_g(n,b) with PA-provable determinacy and the usual finite-computation certificates. No uniform proof of totality is needed. By the parameterized diagonal lemma construct chi(x) saying
    exists b ( C_g(x,b) and there is NO written proof of chi(numeral x)
                                   of length <=b in the fixed system ).
More precisely use the primitive-recursive instance-code function in the formula, with the code of chi provided by the fixed point. At each standard n, PA verifies the terminating computation with value g(n) and its uniqueness. Thus chi(numeral n) is PA-equivalent to the finite no-proof test at that value. If there were a proof at most g(n), PA would verify that finite witness and prove the negation of chi, contradicting consistency. Since no such proof exists, the finite exhaustive check of the primitive-recursive proof relation is itself verifiable in PA; hence PA proves chi(numeral n). Its shortest proof exceeds g(n). The formula length is O_g(log(n+2)), eventually at most n. Therefore M(n)>g(n) eventually.

Now fix any total computable h. The function ceil(F(h(n),n)/alpha) is total computable. Apply the previous conclusion to this function. Eventually F(h(n),n)<alpha M(n), hence T_alpha(n)>h(n) by monotonicity. This proves the stronger constant-factor saturation claim.

A halting oracle decides which of the finitely many sentences of length <=n are PA theorems (run proof enumeration), and then ordinary search finds their shortest proofs; it computes M and T_alpha. Conversely a value of M(|P|) decides PA theoremhood by a finite proof search. A value of T_alpha(|P|) also gives a finite bound for the same search, namely ceil(F(T_alpha(|P|),|P|)/alpha). PA theoremhood computes the halting problem because the sentence asserting a specified machine halts is provable for each actual halting computation and, by soundness, is not provable for a nonhalting one. These reductions prove the degree assertions.

This is a quantitative sharpening of A1's observation that each row saturates. The technique is the classical finite Gödel/Parikh self-reference, not a new incompleteness theorem. It shows why a joint formula with an effectively bounded n-only saturation ceiling cannot work, even up to constant factors. It does not preclude computable joint bounds, since F is computable in BOTH inputs; the independent input k matters.

## 5. Arbitrary prescribed speedup for a conservative efficient presentation of PA

The next theorem addresses the explicit allowance in O11(1) to choose any efficient system. It also explains why one must distinguish short numerals/abbreviations from efficient certification of proofs. We use the three printed efficiency conditions (PA extension, binary numerals, abbreviations) and the primitive-recursive checking requirement of A1; we do not claim polynomial-time checking or the stronger standing uniform expansion certificate. We assume the usual metatheory in which PA+Con(PA) is consistent, as it is if PA is sound.

**Theorem 3.** For any prescribed primitive-recursive f:N->N, there exists a finite-alphabet primitive-recursively checkable efficient system S_f in the language of PA with the following properties.

- Its theorem set is exactly PA. In PA, its unbounded provability predicate is provably equivalent to the usual unbounded PA predicate (uniformly on sentence codes).
- There are distinct sentences P_i of length O_f(log(i+2)), and reflection proofs of written length k_i, with ell_S(Box_S P_i -> P_i) tending to infinity.
- For all sufficiently large i, ell_S(P_i)>f(k_i+|P_i|). In the same system this sequence beats every fixed polynomial in k_i+|P_i|.
- Consequently, taking f for example exponential, O11(1)'s fixed-factor-plus-linear-toll speedup holds in an allowed efficient system, and polynomial Löb overhead cannot follow merely from A1's three efficiency clauses. There is no assertion that a SINGLE S beats every computable function, which would be impossible for total computable F_S.

We give the full guard and self-reference construction, since simply adding the desired reflection axioms would be circular.

### 5.1. Syntax and budgets

Start with a standard PA calculus B, binary numerals and acyclic abbreviation records. For ease of combining proofs, allow an ordinary proof block as a leaf and binary modus-ponens wrappers and unary generalization/specialization wrappers with their ordinary syntactic side conditions. A wrapper combines complete proof blocks with local abbreviation scopes, so proof gluing can use constant additional delimiter symbols. This is a conservative syntactic presentation; its primitive-recursive checker and uniform syntactic translations to standard PA are PA-provably correct. It is NOT the fixed PA_bin calculus of O1.

Add a special leaf record ref(j) with a mandatory literal unary padding string of length at least L_(j-1)+1. It may additionally contain the literal reflection conclusion (cost O(log j) below). The padding and proof-record tags are NOT abbreviable; abbreviations apply only to formula/term strings in ordinary proof blocks. Fix L_0=2, and recursively
    H_i=(L_(i-1)+i+2)^2,
    L_i=2^H_i+1+max_{0<=r<=H_i} f(r).
This is a strictly increasing primitive-recursive sequence. Every special record of index >i costs more than L_i, regardless of surrounding wrappers.

Let inst(u,v,j) denote the code of the sentence obtained by instantiating the two-parameter formula with code u at the binary numerals for v,j. Let ref(v,p) denote the code of the formula (exists z V(z,#P))->P, where v is the code of the two-free-variable proof predicate template V(z,y), and p codes the sentence P. In the displayed notation #P stands for its canonical binary numeral; all substitutions and fresh-variable conventions are fixed primitive-recursive syntax operations. On malformed template codes return harmless fixed default syntax so that the algorithms are total.

For parameters u,v,i define a HYPOTHETICAL finite-axiom presentation T(u,v,i): it has the ordinary PA proof blocks and wrappers plus ALL special leaves of indices 1<=j<=i, with the prescribed literal padding and designated conclusion ref(v,inst(u,v,j)). There is NO guard in T. Checking a proof in T is primitive recursive, uniformly in u,v,i, because its special axioms are computed purely syntactically from the templates. In particular this checker never calls the as-yet undefined S checker.

Define the primitive-recursive Boolean test
    A(u,v,i)=1 iff NO T(u,v,i) proof of inst(u,v,i)
                          has written length <=L_i.
It enumerates the finitely many strings of bounded length and uses the T checker. Its enormous running time is intentionally not charged as proof length, in accordance with the A1 metric. The test is PR: proof-string enumeration, each syntax check and the budget L_i are PR, and the search is bounded. Its graph can be represented by a Delta_1 formula with PA-provable totality and determinacy.

### 5.2. Two parameterized fixed points, with no circular computation

First apply the diagonal lemma with parameters v,i to obtain a formula P(v,i) with a PA proof of the uniform equivalence
    P(v,i) <-> A(#P,v,i)=1.
Here #P is the constant numeral for the code of the two-parameter formula P itself, and A uses the instance function above. Include a harmless syntactic conjunct i=i in the fixed-point target if needed to ensure that its distinct standard instances are syntactically distinct. Put u_* = code(P).

For any template parameter v define the checker Chk(v,p,y) for an S proof file p: ordinary PA leaves and wrappers as before, and a special leaf j is accepted only if its literal padding is present, its designated conclusion is ref(v,inst(u_*,v,j)), AND A(u_*,v,j)=1. This is a primitive-recursive checker. It calls A, which checks unconditional hypothetical presentations T and has no call back to Chk. Its recursion through proof-tree wrappers is structural and primitive recursive.

Apply the parameterized diagonal lemma a SECOND time to the fixed PR predicate Chk to get an actual two-free-variable arithmetic formula Bew(p,y), with a PA proof of
    Bew(p,y) <-> Chk(#Bew,p,y).
The diagonal lemma can be carried out with the standard PR substitution graph, using its provable totality and functionality; thus Bew is provably equivalent in PA to a Delta_1 checker relation and may be taken as the Delta_1 proof predicate. Put v_*=code(Bew), fix the actual S checker to Chk(v_*,p,y), and write
    P_i=P(numeral v_*, numeral i),
    R_i=(Box_S P_i -> P_i),
    a_i=A(u_*,v_*,i).
By construction R_i is literally the special leaf conclusion ref(v_*,inst(u_*,v_*,i)). The fixed-point equivalence in PA is
    P_i <-> (a_i=1),
with the same uniform formula behind it. The parameter v_* is a fixed constant of this system, so |P_i|=O_f(log(i+2)) and |R_i|=O_f(log(i+2)). These are genuine arithmetic sentences, not new predicate symbols. Note especially that the code passed to T is the code of the actual Bew used in Box_S.

### 5.3. PA-provable conservativity BEFORE showing all guards accept

Inside PA, from the uniform fixed-point equivalence and formalized Sigma_1 completeness for the FIXED computation-graph formula A(u_*,v_*,i)=1, we have
    forall i ( A(u_*,v_*,i)=1 -> Prov_B(inst(u_*,v_*,i)) ).
To see the syntactic step, formalized Sigma_1 completeness yields a B-proof of the numeral instance of the accepted computation; instantiate the fixed PA proof of the implication from that instance to P_i, and use closure under modus ponens. The substitution and proof-instantiation functions are PA-provably total and correct. This is an assertion of PROVABILITY, not a proof of the uniform truth of the guards. It does not use consistency of S.

From a B-proof of P_i, propositional weakening produces a B-proof of R_i, no matter what formula Bew is. Thus PA proves uniformly that every ACCEPTED special leaf has a B-provable conclusion. Ordinary leaves and wrappers preserve B-provability by their uniform syntactic proof constructors. PA induction on the finite proof tree therefore proves
    forall y (Prov_S(y) -> Prov_B(y)).
For open intermediate formulas use ordinary derivability of formulas or their universal closures; the generalization wrapper is the standard rule. Conversely every B-proof is allowed as an ordinary leaf, so PA proves Prov_B(y)->Prov_S(y). This establishes the desired internal equivalence and equality of theorem sets without assuming any a_i=1. In particular S is consistent whenever PA is. Because S proves exactly PA, the usual unbounded derivability conditions and Löb's theorem apply to this very predicate.

### 5.4. Every guard accepts

Induct externally on i>=1. If the preceding guards accepted, their P_j are PA-provable by verifying the actual PR computations and using the fixed-point equivalence; hence their R_j are PA-provable.

Suppose a_i=0. The actual terminating guard computation has a PA proof, so PA proves NOT P_i. But rejection means that T(u_*,v_*,i), with the first i reflection leaves all allowed without guards, has a proof of P_i of length <=L_i. The stronger theory PA+Con(PA) proves R_i as follows: the fixed PA proof of NOT P_i gives Prov_B(#not P_i), and Con(PA) plus formalized proof combination gives NOT Prov_B(#P_i). The internal equivalence from 5.3 then gives NOT Box_S P_i. Hence R_i follows by propositional logic. All previous R_j and ordinary axioms are already PA-provable. Therefore every axiom and inference in the hypothetical proof of P_i is sound as a derivation in PA+Con(PA) (replace each special leaf by its proof in that theory). The theory would prove both P_i and NOT P_i, contradicting the stated consistency assumption. Thus a_i=1. This is also the base case, where there are no previous special axioms.

It follows that all the special leaves are accepted, each P_i is PA-provable, and no proof of P_i of length <=L_i exists in the hypothetical T(u_*,v_*,i). Any actual S proof of length <=L_i could use only special leaves of index <=i because of the mandatory raw padding. It would also be a valid hypothetical T proof of the same length. Consequently
    ell_S(P_i)>L_i.
On the other hand the actual special leaf ref(i) proves R_i with length
    k_i<=L_(i-1)+O_f(log(i+2)+1).
This proves the claimed inequalities: k_i+|P_i|<=H_i for large i, so L_i>f(k_i+|P_i|), and the term 2^H_i dominates every fixed polynomial of k_i+|P_i|. Since the P_i (and thus R_i) are syntactically distinct, there can be only finitely many of their shortest reflection proofs below any fixed symbol length. This gives ell_S(R_i)->infinity.

For any fixed linear toll C_1, and for example delta=1, sufficiently large i satisfy
    ell_S(P_i) >= (1+delta) ell_S(R_i) + C_1(|P_i|+1).
The ordinary weakening proof, using the constant wrapper overhead and the explicit tautology P->(Box_S P->P), gives the cheap toll lemma in this presentation. Thus this is an affirmative solution candidate to the exact "any efficient system of your choice" option of O11(1).

### 5.5. Why this is not a disguised resolution of the fixed PA_bin question

The S presentation charges the short special leaves but the checker performs immense finite searches. No time or certificate-size limit is in the three printed efficiency clauses. Its theory and internal UNBOUNDED provability agree with PA, so the speedup is a property of proof-length presentation, not an evasion of Löb's theorem or a nonstandard provability predicate violating its derivability conditions. The construction does not show a corresponding speedup in the original Enderton grammar, nor does it satisfy polynomial-time proof recognition as a known fact. Indeed if one separately proved polynomial noticing and polynomial diagonalization for S, the usual proof ledger would contradict the theorem, so those extra hypotheses cannot all hold here. No numerical search over actual PA proofs of the enormous budgets L_i is claimed or needed.

## 6. Current O1 ledger and genuine remaining gap

- For the exact paid-identifier grammar: Theorem 1 gives a matching text-expansion law. For the natural checker arithmetization, the expanded-tautology certification fills the explicit IRSI Section 7 bridge, and (A) yields a subexponential upper bound for O1, plus partial O12 bounds. The actual implementation of Bew must be aligned with the compositional checker; a full Lean development of these syntax lemmas is not supplied.
- For the fixed PA_bin: (B) gives a linear lower bound in min(k,n), and Theorem 2 characterizes the non-effective saturation even up to any fixed constant factor. The upper and lower bounds do NOT match. A subexponential upper bound is not a solution to O10's polynomial question.
- For the efficient-system option of O11(1): Theorem 3 supplies a conservative, PA-provably equivalent presentation with superpolynomial and prescribed primitive-recursive speedup. This is a separate theorem, not a transfer to PA_bin.
- To close the fixed-system problem, the next mathematical bottleneck is certifying arbitrary compressed-string Enderton proofs in polynomial or near-linear length, or finding a genuine lower bound for their Löb conversion. Whole-subtree DAG compression is insufficient as a blanket model of the permitted strings: Ganardi, Hucke, Lohrey, Noeth, *Tree Compression Using String Grammars* (LATIN 2016, arXiv:1504.05535) show preorder SLP descriptions can be exponentially smaller than tree straight-line grammars. Hardness of deciding a compressed check, on its own, does not imply a proof-length lower bound because the checker can be certified by mathematical arguments rather than run. The actual all-tautologies axiom makes that distinction essential.

No changes to O8, O4 or the other research lanes. No public issue or paper submission. No complete resolution of O1 is claimed.
