# Joint degree 44 and degree 24 with unrestricted leakage

[Exact verification log](joint44-replay.txt) · [Capped comparison](JOINT-44-24.md)

The two readouts are taken from the **same** seven-product program and compared as elements of $\Pi_{128}$. All high coefficients are included. No intermediate or output degree bounds below 128 are imposed on the approximating programs.

**Theorem.** On each of the weak and the one-mark families in [JOINT-44-24 §4](JOINT-44-24.md), a general pair $(Y,S)$ has strictly positive distance to all such simultaneous readouts. This remains true over the complex numbers, so a polynomial on the full two-output space vanishes on all seven-product pairs but is generically nonzero on the one-mark family. In particular at any true history-39 inverse of a general target, a punctured small interval on the one-mark fiber through that inverse has positive unrestricted pair loss. The argument gives positivity there. The first-order rate stated for the degree-capped comparison in JOINT-44-24 does not follow from this alone.

We use the lower-pair separation of [MARKED-PAIR-TANGENT](MARKED-PAIR-TANGENT.md), including its weak-pair version. There is no enumeration of limiting gate histories. The normal-space computation in §2 is an exact generic rank test on a polynomial family, without searching for inverses at any target.

## 1. Families and a dimension budget

Write
$$
 E=\langle1,X,X^2,X^4\rangle,\quad
 V=E+\langle H,T\rangle,\quad T=HL,\qquad W=V+\langle F,G\rangle .
$$
The prefix has the eight centered parameters of [PAIR-TANGENT §1](PAIR-TANGENT.md) with $h\ne0$. The weak pair $F,G\in V^2$ is monic centered of degrees $24,20$, with 39 parameters. For the marked variant take the 38-parameter source of MARKED-PAIR-TANGENT §1. In either case set
$$
             Y=FG+w,\quad w\in V,\quad Y_0=0,\qquad
             S=F+\eta G+v,\quad v\in V .                             \tag{1}
$$
This adds $5+1+6=12$ parameters. Denote the respective source dimensions by $m=51,50$. Both maps have generic rank $m$. Their projection ranks to $Y,S$ separately are 42 and 23, respectively, by §2.

For simultaneous approximation pass to flags of readout spaces approximated by actual successive doublings, as in PAIR-TANGENT §3. Write $U_4,U_5,U_6,U_7$ for the limiting spaces, of dimensions $6,7,8,9$. They need not be the displayed spaces of (1). All flags come from the closure of the actual doubling flags, over the ground field in use. The dimension of actual flag data through gates five, six, seven is bounded by $18,28,40$. A limiting $U_5$ containing a degree-24 polynomial has top degree 24, since $U_4$ has cap 16. This is a boundary condition lowering 18 to at most 17. Thus such spaces supply a set of monic centered degree-24 readouts of dimension at most $17+6-1=22$, using translation to remove the next coefficient. Hence $S\notin U_5$ generically. Similarly $Y\notin U_6$ by the bound $28+8<42$ even with arbitrary readouts. We may henceforth impose these exclusions.

Then $U_7=U_6+\langle Y\rangle$. In $U_6$ there is either $P=S$ or $P=Y+\lambda S$ for some $\lambda$. In both cases $U_6=U_5+\langle P\rangle$ and its cap is at most 44, so the flag dimension drops to at most 39 from 40 by the boundary property at the sixth gate.

In each case use enlarged sets of outputs as follows. Keep **all** flags in the closure with sixth cap at most 44. Only impose the indicated linear normalizations on their readouts.

* For $P=S$, take $P\in U_6$ with $P_{24}=1,P_{23}=0$, and $B\in U_7$ with $B_{44}=1,B_0=0$. Output $(B,P)$.
* For $P=Y+\lambda S$, take $P\in U_6$ with $P_{44}=1,P_{43}=0$, arbitrary $\lambda$, and $B\in U_7$ with $B_{44}=0,B_{24}=1$. Impose $(P-\lambda B)_0=0$ and output $(P-\lambda B,B)$.

Both enlarged images have dimension at most 52. In the first case there are seven parameters each on $P,B$ before the centering condition on $P$. This condition costs one even with high leakage. At $P_{24}=1,P_{23}=0$, translation has derivative 24 on row 23, and monic rescaling preserves this derivative. One may center before adding $B$, whose two constraints are independent when feasible. In the second case $P$ has actual cap 44. Its centering again costs one. The two imposed entries of $B$ are independent since $P_{44}=1$ and $B$ is feasible. The free constant of $P$ can be removed last. This gives $39+6+1+7-1=52$.

We will argue by contradiction on an open set of approximable source data. At a general such point, any joint family of admissible output changes from these limiting flags can supply at most $52-m$ independent directions modulo the source tangent. We call these normal directions. Here is the precise justification used throughout. All vectors, limiting flags, scalar parameters and polynomial surface formulas below may be selected semialgebraically on a smaller open subset of the source. Equivalently require the resulting surface belong to the enlarged image on a small disk by quantifying over that disk. Select witnesses, shrink to a full-dimensional smooth cell, and use a common smaller disk locally. At the zero perturbation the map on the source is exactly (1), hence has rank $m$. More than $52-m$ additional independent normal directions gives too large a rank for the enlarged image. For complex coefficients the argument uses the real semialgebraic dimensions doubled, with complex source and perturbation variables. Wherever a real half disk occurs it suffices to use persistence of rank at nearby interior points. This reasoning applies to changes that can be used **together** on the same limiting flag, a condition checked in §§3–5.

## 2. Tangent tests for changes of the old readouts

For polynomials $v$ of degree at most 22 let $A(v),B(v)$ be the normal classes of changing $Y$ by $v-v(0)$ and of changing $S$ by $v$, respectively. We also use $A(v)$ for $v$ of degree at most 42. Both classes kill all old directions of $W$ where defined. For $Y$ this follows by changing the constants of $F,G$ and the old readout $w$, keeping $S$ fixed by its free readout. The marked condition is preserved by these constant shifts. For $S$ this follows by its readout and $\eta$. When applying the notation to a member of $W$ with a 24 entry, normalize the $S$-change by subtracting that entry times $S$. Thus the normal classes depend only on the residue modulo $W$.

Here are the exact general tests we need.

1. In both families, for every nonzero $(a,b)$ even over $\mathbb C$, the map $aA+bB$ is injective on $\Pi_{16}/V$. In particular $A(v),B(v)$ are independent for every $v\in\Pi_{16}\setminus V$.
2. In the marked family, $A$ is injective on $\Pi_{17}/V$, and $A(\Pi_{12})$ and $B(\Pi_{12})$ are disjoint except at zero.
3. In the marked family, $A(v)=B(v)=0$ on $\Pi_{22}$ implies $v\in W$.

For a precise integer verification, [joint44_tangent.py](joint44_tangent.py) differentiates (1) in the first 38 coordinates ordered as in MARKED-PAIR-TANGENT, followed by the coefficients of $w$ on $(T,H,X^4,X^2,X)$, $\eta$, and those of $v$ on $(T,H,X^4,X^2,X,1)$. Use coordinate $i^2\bmod41-10$ for $1\le i\le50$, interpreted as $(i^2\bmod41)-10$. In the weak test add the derivative from changing $F$ by $X^5\in V^2$ alone. This is a weak tangent and extends the marked derivatives to a full weak basis by the computed rank. Work modulo 1009. The output rows are $Y_1,\ldots,Y_{42}$ followed by $S_0,\ldots,S_{22}$. Both total ranks and individual ranks are checked at this point.

Take a left null basis of these derivatives using increasing free entries. Apply it to the two readout changes in the nonpivot degrees
$$
            3,5,6,7,9,10,11,13,14,15,16,17,18,19,21,22 .
$$
For the first eleven columns of $A+zB$, use the first eleven rows and then the first ten rows with row twelve. Both determinants have degree eleven, and the Sylvester determinants with the script's ordering are 725 and 649 for the marked and weak tests. Thus neither pencil has a projective rank loss. For the marked test the ranks on $A$ through 17, the horizontal concatenation through 12, and the vertical concatenation through 22 are $12,14,16$. These modular nonvanishings prove general conditions in characteristic zero by using the same invertible pivot minor to form the null basis rationally and clearing denominators. [joint44_cross.py](joint44_cross.py) independently checks all 51 differential columns by fourth-order exact finite differences in each parameter and interpolation at 45 points over the same prime. Each single-variable dependence has degree at most four. The normal-space computations on the indicated output rows suffice for the assertions. Directions outside these rows are treated separately by their leading degrees.

## 3. Changes of the terminal operands

Write $B_{\rm out}$ for the terminal readout, initially $Y$ or $S$. At the finite stages write
$$
         B_i=M_i f_i g_i+w_i\to B_{\rm out},\qquad f_i,g_i,w_i\in U_{6,i},
$$
with unit zero-constant operands. Their limits $f,g$ on a subsequence are nonconstant. The scalars satisfy $1/M_i\to\rho$ after a subsequence because $B_{\rm out}\notin U_6$. In particular $fg\in U_7$, and if $\rho=0$ then $fg\in U_6$. By perturbing the other operand, **all** changes of $B_{\rm out}$ in $fU_6$ are possible at once. Indeed add $q_i/M_i$ to $g_i$ with $q_i\to q$ in the old spaces. One can also add arbitrary old readouts, independent in both output coordinates, and use the required normalizations as long as the perturbations remain small. The last flag is replaced by the span of the unchanged sixth space and the new terminal readout, still a flag in the full closure by this construction and density of doubling programs.

In the case $P=Y+\lambda S$ we also need two independent terminal changes with distinct high parts modulo $\Pi_{44}$. Use [MARKED-PAIR-TANGENT §2](MARKED-PAIR-TANGENT.md), perturbing both operands along $P-P(0)$ instead of just one. This gives two directions of the form $(P-P(0))q_j$ with independent zero-constant $q_1,q_2\in U_6$. Their high parts above 44 are independent. The hypothesis used there when $f,g$ are proportional is automatic, because $f^2\in U_7$ of cap 44 excludes $f$ proportional to $P-P(0)$. Neither normalizing $B$ in rows 44 and 24 nor restoring the constant of $Y$ changes these high parts.

These two directions can be used together with one more change of $B_{\rm out}$ by $fv$ for a fixed $v\in U_6$, whenever its normal class is independent of the first two. To see the only subtlety, use the perturbations in (3) of MARKED-PAIR-TANGENT and also change $g_i$ by $w v_i/M_i$. Their cross term is $w a_i (P_i-P_i(0))v_i/M_i$. When $\rho=0$, $a_i/M_i\to0$ in that construction. For independent limiting operands the cross term vanishes to first order in the parameters. When $\rho\ne0$ and the operands coincide, take $a=u,b=t-u$. The old two changes have coefficients $t,\rho u(t-u)$ on the two independent directions. At $t=w=0$ and small nonzero $u$ these two derivatives span that same plane. The $w$ derivative tends to $fv$ as $u\to0$, and the original source derivatives tend to their unperturbed values. Thus the rank contradiction still applies at nearby interior points. All the foregoing uses arbitrary simultaneous changes of available old readouts as well.

## 4. The first direction has degree 44

Suppose $P=Y+\lambda S$ is in $U_6$. The two high directions of §3 already contradict the bound of one in the weak family. In the marked family they use up the bound of two. Therefore all further old readout changes supported through degree 44 must be tangent to the marked family. Here it suffices that their second components be supported through 44, since no nontrivial combination of the two high directions has this property in the second component.

In particular $U_5\subset W$. To verify this, vary $B_{\rm out}=S$ by a member of $U_5$ and normalize the 24 entry. Restore the constant by the first readout. Since $U_5$ has cap 32, tangency forces every such member to have cap 24 and zero row 23. Independently change $P$ by a member of $U_5$ with its constant removed. This is a pure first-output change. Subtracting off the 24 multiple of $S$ in the first variation and using the pure first changes, we find $A(v)=B(v)=0$ for the residual $v$ of each member after removing its 24 entry by $S$. This uses tangency of the pure first change by $S$ itself, by the constant shifts in §2. Apply test 3 of §2.

Now $U_5$ is a hyperplane of $W$ and cannot contain $S$. Its top degree cannot be 20. Otherwise $U_5=V+\langle G\rangle$, whose square has full rank 23 at general data. Indeed over $V^2$ the columns $G^2,GT,GH,GX,GX^2$ have new distinct pivots. The remaining $GL$ is independent, because $T^2-GL$ has cap 20 and is not in $V^2$ for general $G$: after removing row 20, row 18 can be changed by the free $G_{14}$. The other new columns cannot enter in this test by their pivots. The full rank would force convergence of the finite-stage squares, giving cap 40 in $U_6$, impossible. Thus $U_5$ contains a 24.

The normalized terminal limit $f$ belongs to $U_5$. Otherwise it would have degree 44 and its product with the nonconstant $g$ would exceed the cap of $U_7$. Thus its degree is one of $1,2,4,8,12,20,24$. Choose $v\in U_5$ with $25\le\deg(fv)\le43$. For degree at most 12 take the 24. For 20 or 24 take an eight or a twelve, one of which is present since the space is a hyperplane of $W$. This gives the third normal direction of §3, because the new second readout has a nonzero entry between 25 and 43. This contradiction excludes the first case.

## 5. The first direction is S

Here variations of $Y$ by old readouts are independent of variations of $S$. If a vector of $U_6$ belongs to $\Pi_{16}$ but not to $V$, test 1 of §2 gives two independent normal directions by using this vector in both readouts. This is impossible in the weak family. We prove it impossible in the marked family too.

Denote the two-dimensional normal span by $N$. Every other admissible first-order change available simultaneously with these two must have normal class in $N$. In particular, for every $v\in U_4$ its classes $A(v),B(v)$ belong to $N$. The image of $U_4$ modulo $V$ has dimension at most one. Otherwise take a complex two-dimensional subspace of this image, complexifying the tangent tests if necessary. Both $A,B$ would map it isomorphically onto the complexification of $N$ by test 1. An eigenvector of $A^{-1}B$ would contradict that test. Thus $\dim(U_4\cap V)\ge5$.

The space $U_6$ now has cap 24 with zero row 23 throughout. In fact vary $S$ toward any member of $U_6$, translating the entire flag to keep its row 23 zero and restoring both readout normalizations as in §1. If this member has a coefficient above 24 then the resulting direction in the second output has such a coefficient as well, since the derivative of the translation of $S$ has degree 23. If instead its row 23 is nonzero, the compensating translation produces a nonzero row 43 in $Y$. Neither is possible in $N$. These variations remain simultaneous with the two old changes defining $N$.

Both terminal limiting operands have degree at most 20, since perturbation by $S$ would otherwise give a first readout variation of degree above 44. Their product belongs to $U_7=U_6+\langle Y\rangle$ and has cap 40, hence belongs to $U_6$ with cap 24. At least one operand, say $f$, has degree $d\le12$. All first changes by $f U_6$ are allowed as in §3, with classes lying in $N$. Constants can be removed freely.

We spell out the low-degree contradiction. Let $v_*$ be the vector of degree at most 16 giving $N$.

* For $3\le d\le12$ the three polynomials $f,X f,X^2 f$ have at least two different nonpivot degrees modulo $V$, by the pivots $0,1,2,4,8,12$. Test 2 implies their $A$ classes have rank at least two, and thus span $N$. If $d\le10$, this puts $N\subset A(\Pi_{12})$. The same test forces $v_*\in\Pi_{12}$ because $A(v_*)\in N$ and the kernel through 17 is $V$. But $B(v_*)\ne0$ is in $N$, contradicting disjointness.
* If $d=11,12$, use a quartic in $U_4$ if present. Multiplication of $f$ by it adds a third nonpivot degree at 15 or 16. If no quartic is present, $U_4$ nevertheless contains a cubic by the second gate and its cap four. The corresponding first readout change gives the nonpivot degree three, independent of the two nonpivot degrees already selected in $d,d+1,d+2$.
* For $d=1,2$ the space $A(f\Pi_2)$ contains $A(X^3)$, since $V$ contains $1,X,X^2,X^4$. Here $\Pi_2\subset U_4$ by the first gate. Also $U_4\cap V$ contains an element of degree four or eight by its dimension at least five. Multiplying $f$ by that element gives a second nonpivot degree, in $5,6,9,10$. Again $N\subset A(\Pi_{12})$ is impossible as above.

We conclude in either family that $U_4=V$. Therefore $U_5\subset V^2$ by full square rank 17, and $U_6=U_5+\langle S\rangle\subset V^2$ since $S\notin U_5$. Each vector of $U_6$ reduces modulo $S,G$ to degree at most 16. If any such residual $v_*$ is outside $V$ the two classes $A(v_*),B(v_*)$ are available by varying the original vector in both readouts, since the terms in $S,G$ are tangent and their 24 entries can be normalized. The proof just given uses only these two independent classes and $\deg v_*\le16$, not membership of the residual itself in the flag. Thus this too is impossible.

Finally $U_6=W$. But $U_6$ is a limit of actual six-product readout spaces, so this would simultaneously approximate $F,G$, excluded at general points by [MARKED-PAIR-TANGENT](MARKED-PAIR-TANGENT.md). This concludes the proof.

## 6. Consequences for the upper weak source

The complex version follows by doubling the dimension counts in the smooth selection step and using the complex variations of MARKED-PAIR-TANGENT §5. The complex approximation locus is the Zariski closure of the polynomial two-readout program image, by constructibility. Pulling back to the marked source gives a proper algebraic subset of dimension at most 49. One can take a defining obstruction polynomial with real coefficients by conjugation. As in that note the result supplies a polynomial lower bound in the joint norm, without a claim of effective degree.

Adjoin the six upper controls of JOINT-44-24 §1. The exceptional subset in the one-mark source with these controls has dimension at most 55. Over a general 55-dimensional centered monic upper target it has finite fiber. The nonconstant real analytic one-mark curve of JOINT-44-24 §5 through any true ordinary inverse therefore avoids that subset on a sufficiently small punctured interval. In particular the unrestricted joint loss is positive there. This does not compare its vanishing order at the true inverse with that of the degree-capped loss, and does not assert a gap for the full eight-product problem.
