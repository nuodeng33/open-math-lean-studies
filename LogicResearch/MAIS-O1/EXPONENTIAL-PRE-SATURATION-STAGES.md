# O1: exponentially many pre-saturation growth stages and conditional linear spikes

Independent AI-assisted continuation, 2026-12-11. Parent research head: ae1c518149e39c30f95c34e5a3720de6d8894b11. [Original O1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O1.md), [canonical A1 statement](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A1/MAIS-A1.tex).

## Scope

This note returns to the exact JOINT overhead function of O1, rather than adding another compressed-syntax certification subproblem. It establishes an unconditional matching exponential order for the number of strict increases of F(k,n) as k varies, and proves that exponentially many increases separated by large flat intervals can occur beyond ANY computable starting-budget curve, far below saturation. Under the earlier candidate linear finite-reflection bound, the same construction yields exponentially many alternating at-least-linear values and arbitrarily sublinear values of F(k,n), with a fixed uniform lower-bound constant for the peaks. No matching linear upper bound at those peaks is asserted.

The unconditional results use only the original finite-alphabet proof measure, an effective standard PA checker with numeralwise verification of concrete finite proof tests, consistency, the ordinary diagonal lemma, and Löb's theorem. They do not use aligned formula encoding, the polynomial compressed noticing candidate, the sparse routing lemmas, or the candidate linear finite-reflection estimate. The latter estimate is explicitly isolated as an additional hypothesis in Section 6. This is a result about the ORIGINAL shortest proof lengths, not about proofs in an altered calculus.

No global matching asymptotic for the VALUE of F(k,n), or universal linear Löb conversion, is claimed. No full PA proof generator, Lean formalization, independent referee verification, or priority claim. This is a classical proof; finite random tests would not establish its metamathematical conclusions.

The related literature includes Montagna's question about the number of Hilbert inference steps, discussed by Santos and Kahle, *Variants of Kreisel's Conjecture on a New Notion of Provability*, BSL 27 (2021), section 4, DOI https://doi.org/10.1017/bsl.2021.68. That step-count problem and its variants must not be identified with the charged-symbol O1. The finite Gödel/Parikh witness and recursion theorem used here are standard. The specific quantitative contribution is the joint pre-saturation staircase construction.

## 1. The actual function and its computable envelope

Let S be the fixed natural PA_bin system, let ell denote shortest WRITTEN proof length, and put
    R(P) = (Box_S P -> P),
    F(k,n) = max{ell(P): |P|<=n, ell(R(P))<=k},
with empty maximum zero. Define
    U(k) = max{ell(P): ell(R(P))<=k},
    M(n) = max{ell(P): |P|<=n, S proves P}.
The maximum in U is finite: enumerate all raw proof files of length <=k; check validity and whether their expanded conclusions are literally R(P), with the correct canonical numeral for the code of P. For each retained P, search for its shortest proof in increasing written length. Ordinary Löb guarantees termination. Thus U and F are total computable, and both are nondecreasing in k. This does not assert efficient computability.

For each n there are at most
    A(n) = sum_{i=0}^n a^i
candidate sentence strings, where a>=2 is the fixed alphabet size. Each candidate P can cause a strict increase of F only when k first reaches ell(R(P)). Consequently the number J(n) of strict increases in the whole row F(.,n) satisfies J(n)<=A(n). Also the eventual value of that row is M(n), because every provable sentence has a provable reflection instance by ordinary weakening. No length-efficient weakening is needed for this fact.

## 2. A uniform short threshold sentence

Fix a universal deterministic machine with binary program/input encoding. Write Run(e,x,y,r) for its arithmetic graph: program e on input x halts with output y after r steps. Use the usual computation graph with PA-provable determinacy of y and r, and PA verification of every particular terminating computation.

Let
    t(e,x,y,r) = 2^(r+y+x+e+2).
The particular fast padding is only to dominate the cost of certifying concrete computations; no uniform totality assertion about the program e is made. Use the parameterized diagonal lemma to construct ONE fixed arithmetic formula H(e,x) with a PA proof of the equivalence
    H(e,x) <->
       exists y,r,t [
          Run(e,x,y,r) and t=2^(r+y+x+e+2)
          and no S proof of the literal numeral instance H(e,x)
                     has written length <=t ].
In the right-hand side the code of the literal instance is obtained by the fixed primitive-recursive instance-code operation applied to the code of H and the two standard numerals. All graph operations are written as arithmetic formulas, not new function symbols.

For any standard e,x for which the computation halts, let y,r be its actual output/time, let t have the displayed value, and abbreviate the literal sentence H(numeral e,numeral x) by Q. PA verifies that computation and its unique result, and verifies the instance-code substitution, giving
    S proves Q <-> not Box_t Q.                          (1)
Its literal formula length obeys
    |Q| <= C_H (log_2(e+2)+log_2(x+2)+1).                (2)
The constant C_H belongs to the single fixed diagonal formula.

If Q had a proof of length <=t, PA could verify that concrete witness and prove Box_t Q. Together with Q and (1), this would contradict consistency. Hence ell(Q)>t. Since every raw proof candidate of length <=t fails to prove Q, the true finite negative proof test can be proved by exhaustive verification in PA. Together with (1), this proves Q. In particular R(Q) is provable. This argument is external for each halting input, not a uniform reflection principle.

The proof of (1) can in fact be chosen of length poly(log(t+2)), with uniform constants: r steps of the fixed universal machine have a polynomial-size explicit computation trace in r+bitlength(e)+bitlength(x)+bitlength(y)+1; the syntactic instance operation is on explicit strings of size polynomial in the input numeral lengths; and the output numeral for 2^(r+y+x+e+2) has O(log t) symbols. The corresponding explicit ground computation proofs have polynomial length in these quantities under the usual binary arithmetic coding. This last length estimate is only needed for the conditional result in Section 6. The preceding existence and lower bound need no such polynomial estimate.

A useful immediate consequence is that M(n) eventually exceeds EVERY total computable function d(n). Choose e to compute d(x) and take x=n. For sufficiently large n, (2) is <=n and ell(Q)>t>d(n). This uses just one fixed e for the chosen d, not an oracle for deciding PA theoremhood.

## 3. A computable wide-flat-interval selector

Fix ANY total computable integer function g(n)>=2; g can also dominate a desired starting-budget curve. For a starting budget a0>=1 set
    z_0=a0,
    z_(i+1)=g(n)*(z_i+U(z_i)+1),
for i=0,...,A(n). At least one of the A(n)+1 disjoint intervals (z_i,z_(i+1)] contains no strict increase of F(.,n), by the upper bound in Section 1. Because F is computable, select the first such interval by checking its endpoint values. Write its endpoints as c,b, and denote the resulting b by Low_g(n,a0). It is a total computable function for EVERY n,a0. We have
    a0<=c<b,  b>=g(n)c,
    F(c,n)=F(b,n),
    F(b,n)<=U(c)<=b/g(n).                              (3)
Moreover F(c,n)>=F(a0,n) by monotonicity. This is the flat-interval construction of the earlier staircase note, now used as a building block in an iterated construction. No conjecture about a global linear upper bound is required.

## 4. A single program produces exponentially many successive witnesses

Fix g as above. Let pair(n,j) be the ordinary Cantor pairing of nonnegative integers, with
    log_2(pair(n,j)+2) <= C_pair (log_2(n+2)+log_2(j+2)).
We construct a single deterministic program e, depending on g but NOT on n or j separately. On input x=pair(n,j), its task is to output a number y. It does the following:

- At j=0, output g(n).
- At j>0, simulate program e on x'=pair(n,j-1), obtaining its actual halting output y' and time r'.
  Compute t'=2^(r'+y'+x'+e+2), and Q'=H(numeral e,numeral x').
  Enumerate raw S proofs in increasing written length until a proof of R(Q') is found. Its length is rho'=ell(R(Q')).
  Put a'=max(t',rho'), and compute b'=Low_g(n,a').
  Output y=b'+U(b')+g(n)+1.

Such a program is obtained by the ordinary Kleene recursion theorem with parameters, or the usual self-code specialization construction for a universal programming system. In particular the e used in the displayed procedure is the actual code of the chosen program, the same one occurring in H and in the simulated run. The time r' refers to the actual canonical machine run, not just to some equivalent algorithm with an untracked time overhead. The construction involves no assertion that PA proves this program total.

**Totality proof, externally.** For any n, induct on j. The j=0 computation halts. If the previous computation halts, Section 2 proves (externally) that its corresponding Q' is a theorem of S, so R(Q') is a theorem. The proof search terminates. U and Low_g are total computable by Sections 1 and 3. Every remaining integer operation terminates. Thus the current computation halts. This proves totality for all standard n,j. In particular there is no circular search for a proof of the CURRENT Q_j: only the previous halting input's witness is used.

For fixed n let x_j=pair(n,j), let y_j,r_j be the actual halting data of e(x_j), and set
    t_j = 2^(r_j+y_j+x_j+e+2),
    Q_j = H(numeral e,numeral x_j),
    rho_j = ell(R(Q_j)),
    a_j = max(t_j,rho_j).
Let [c_j,b_j] be the flat interval selected by Low_g(n,a_j). All these sequences are computable in n,j. By construction and Section 2,
    ell(Q_j)>t_j,   ell(R(Q_j))=rho_j<=a_j.
For j>0, the program output and definition of t_j give
    t_j>b_(j-1)+U(b_(j-1)).
In particular a_j>b_(j-1), so the budgets are strictly ordered. Whenever |Q_j|<=n, the actual O1 function obeys
    F(a_j,n)>t_j,
    F(a_j,n)>U(b_(j-1))>=F(b_(j-1),n)  (j>0).          (4)
Thus each such stage forces a new strict rise after the preceding flat interval. The flat intervals obey (3), and their values are at least F(a_j,n). In fact rho_j>b_(j-1) for j>0: otherwise the witness Q_j itself would contradict the definition of U(b_(j-1)). This observation is independent of n.

### Why the number of stages is exponential in n

By (2) and the pairing bound there is a fixed C_* such that
    |Q_j| <= C_* [log_2(e+2)+log_2(n+2)+log_2(j+2)+1].
Choose a small positive rational eta depending ONLY on this fixed formula/pairing constant, and take
    N(n)=2^floor(eta n).
For the fixed e and all sufficiently large n, every j=0,...,N(n)-1 satisfies |Q_j|<=n. For example choose eta<1/(4C_*); the fixed program-size term and log(n+2) use less than half the length budget eventually. The same eta works for every g; the threshold on n may depend on its program code.

Consequently (4) holds for N(n) stages. The number of strict increases satisfies
    2^floor(eta n)-1 <= J(n) <= A(n)
for all sufficiently large n. In particular
    J(n) = 2^Theta(n).                                 (5)
This is a matching exponential order for a structural invariant of the ORIGINAL overhead function, not an assertion that F(k,n) itself is exponential in n at every budget.

## 5. All stages can lie far below saturation and after any computable cutoff

Fix the same g. The function
    B_g(n)=b_(N(n)-1)
is total computable: there are only finitely many stages for each standard n, and each of their computations terminates by the external totality proof. This remains true for small n when the witness formula lengths may exceed n; the algorithm still uses computable F and U, and the proof searches are unaffected by the length cap.

By the eventual domination of M from Section 2, for all sufficiently large n,
    M(n)>g(n)*(B_g(n)+U(B_g(n))+1).
Every selected budget a_j,c_j,b_j is <=B_g(n), and its F value is <=U(B_g(n)). Hence simultaneously for ALL N(n) stages,
    a_j>=g(n),  b_j>=g(n)c_j,
    b_j<M(n)/g(n),   F(b_j,n)<M(n)/g(n),
    F(c_j,n)=F(b_j,n)<=b_j/g(n),
    F(a_j,n)>t_j, and for j>0 F(a_j,n)>F(b_(j-1),n).
The same upper bounds relative to M hold throughout the interval [a_0,B_g(n)]. Thus the exponentially many strict-rise/flat stages are not merely the late trivial saturation plateau. By replacing g with the maximum of itself and ANY prescribed total computable budget curve, they can all be placed after that curve, while remaining far below saturation.

All statements in Sections 1-5 use the unconditional classical reasoning specified above. In particular they do not require one to choose the witnesses by a halting oracle or by an assumed polynomial O1 bound. Their budgets can grow extremely fast with n, which is consistent with the computable joint function F and the noncomputable saturation envelope M.

## 6. Conditional strengthening: exponentially many linear peaks and deep dips

Now assume ONLY the candidate finite-reflection estimate established in LINEAR-BUDGET-FINITE-REFLECTION.md:
    ell(Box_t Q -> Q) <= A (t+(|Q|+1)^d)               (FR)
for all explicit closed Q and sufficiently large t, with system constants A,d. This estimate is not the missing linear O1 upper bound. It is a separate earlier classical candidate, relying on the Buss quantifier-block normalization and charged partial-satisfaction proof ledger; full arithmetic proof-template audit is pending. We make no claim to complete it here.

For each Q_j of Section 4, its fixed-point equivalence (1) has a proof of size poly(log(t_j+2)), as detailed in Section 2. Also |Q_j|=O(log(t_j+2)). Given a proof of Box_t Q_j -> Q_j from (FR), append the fixed-point equivalence and the elementary propositional inference:
    (Box_t Q_j -> Q_j) and (Q_j <-> not Box_t Q_j)
      imply not Box_t Q_j, hence Q_j.
Then append ordinary propositional weakening to the literal UNBOUNDED R(Q_j). The extra formulas have polynomial size in log(t_j+2), including the explicit bound numeral and the formula-code numeral. To avoid an uncharged proof-gluing assumption, retain the large finite-reflection proof unchanged as the initial block; rename the macros and offset the indices of the additional poly(log t_j)-length blocks. Their extra reference cost is polynomial in log t_j, so o(t_j). The fixed number of new inference records uses actual earlier lines. Thus, for a SYSTEM constant C_0 independent of e,x,g,n,j, and all sufficiently large t_j,
    rho_j <= C_0 t_j.
Because a_j=max(t_j,rho_j), we have a_j<=max(1,C_0)t_j. Combining with the unconditional lower ell(Q_j)>t_j yields
    F(a_j,n)/a_j >= c_0>0,                              (6)
with an absolute system-dependent c_0. In contrast (3) gives
    F(b_j,n)/b_j <= 1/g(n).                              (7)
Choose g(n) tending to infinity (or merely greater than 2/c_0 for sufficiently large n), and the intervals of Section 5 exhibit N(n)=2^floor(eta n) successive ordered pairs of normalized values with a fixed positive lower bound at a_j and a vanishing upper bound at b_j. They occur arbitrarily late in the above computable-curve sense, all far before final saturation. The constant c_0 does not deteriorate with the chosen computable curve: the fixed universal computation graph and diagonal formula make the proof-cost estimate uniform.

The upper bound on such full high-low-high alternations is O(A(n)) when the low threshold is strictly smaller than the high threshold. Indeed between a low point b and a subsequent high point a'>b, monotonicity of the budget and the strict ratio gap force F(a',n)>F(b,n); hence there is a strict jump. Therefore, conditional on (FR), the largest possible number of such alternations has exponential order 2^Theta(n), with the lower bound achieved even in the deeply pre-saturation sector just described.

This rules out a joint asymptotic approximation with an eventually monotone or bounded-number-of-turning-points normalized growth curve after any computable cutoff, even if one also conjectures a universal linear upper bound. The conclusion is about the number and ordering of alternating regimes; it does not compute F(k,n) up to constant factors at all k,n. It is NOT a superlinear lower bound on O1.

## 7. O1 ledger and next required result

The original value problem remains open in our ledger. In the earlier natural realization we have:
- candidate polynomial k-only upper bound;
- candidate linear lower bound for n >= C log log k, conditional on the linear finite-reflection proof ledger;
- unconditional exponential order for the number of strict rises, including exponentially many wide flat intervals separated by strict rises after any computable cutoff and far below saturation;
- conditional exponential order for the number of normalized at-least-linear/deep-dip alternations.

The current direct target is still a genuinely general upper bound for F(k,n), ideally O(k), followed by a joint characterization which can account for these stages. The new staircase theorem explains why a result such as Theta(min(k,M(n))) or just a single matching polynomial exponent would not discharge all of O1. We have deliberately not added more special-case synchronization modules or numerical tests in this continuation. Only this independent O1 branch was changed. No public issue submission, Lean proof or independent human review.
