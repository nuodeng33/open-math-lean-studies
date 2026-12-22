# Two free changes of the last operands exclude generic marked pairs as well

The [two independent checks](marked-tangent-replay.txt) of the integer minor below are for the tangent calculation only. The limiting flag argument is classical.

Use the limiting flag sets of [PAIR-TANGENT §§3–4](PAIR-TANGENT.md). They are enlarged by retaining arbitrary high entries of the terminal readout, with the normalized rows of §3 there. Their union $\mathcal Y$ has dimension at most 39.

**Theorem.** A general **marked** weak pair is also separated from all simultaneous six-product approximations, including leakage in every high row through 64. In particular at a general monic centered degree-44 target, along the actual analytic one-direction arc, all sufficiently negative quartic parameters have this separation. This assertion uses the marked parameter space, not just a nearby two-dimensional patch of unmarked data.

## 1. A tangent rank on the marked locus

Take
$$
 \begin{aligned}
 H&=X^8+uX^6+vX^5+jX^4+wX^3+kX^2+lX,\quad
 L=X^4+dX^2+eX,\quad T=HL,\quad U=(H,X^4,X^2,X),\\
 G&=H^2(L+c)+HC+D,\quad C,D\in\Pi_6,\\
 F&=(T+A)(T+B)+bG+F_0,\qquad A,B\in\langle U\rangle,\quad
                          F_0\in\langle T,U,1\rangle .
 \end{aligned}
$$
This is a polynomial source of dimension $8+8+15+1+6=38$. It includes the true marked pairs of [ONE-DIRECTION](ONE-DIRECTION.md) with variable quartic. Generically its differential has rank 38 and the three additional columns
$$
        (X^4G-F,0),\qquad(X^2G,0),\qquad(XG,0)                    \tag{1}
$$
increase the rank to 41. This is a polynomial nonidentity, verified by one exact integer determinant. Use centered rows of $F$ from zero through 22, followed by rows of $G$ from zero through 17. In the order
$$
        d,e,u,v,j,w,k,l,\ A,\ B,\ c,\ C,\ D,\ b,\ F_0
$$
use the indicated bases, ascending ordinary powers for $C,D$ and the first 38 entries of the repeated list $(1,2,3,4,1,5,3,1)$. The determinant with (1) appended is $-3464239104$. [marked_tangent.py](marked_tangent.py) computes the exact determinant by integer arithmetic. [marked_crosscheck.py](marked_crosscheck.py) independently recomputes all 41 columns by value interpolation and symmetric exact finite differences in each coordinate. The dependence in a single source variable is at most quadratic, so the differentiation formula is exact. This calculation is independent of any inverse search or tolerance at a special target.

At a full-rank point this provides an immersed local marked image of dimension 38. In particular **every** nonzero vector of the form
$$
        (q G-[X^{24}]\,(q G) F,0),\qquad
              q\in X\mathbb R[X],\quad\deg q\le20,                \tag{2}
$$
is outside its tangent space. If $\deg q>4$ the leading degree alone gives this. For $\deg q\le4$ a nonzero cubic coefficient gives row 23, which is absent from all marked tangents. The remaining three directions are (1).

## 2. Two independent variations, even for coincident limiting operands

Suppose by contradiction that simultaneous approximation holds on an open subset of this source. The approximation condition is semialgebraic by taking the closure of the two-readout image. We can restrict to the full-rank locus, and further to one of the two fifth-pivot types on an open subset. Use the notation of PAIR-TANGENT: $P=G,\ B_{\rm out}=F$ in the first type and $P=F+\lambda G,\ B_{\rm out}=G$ in the second. Choose a pencil representative $P^\circ=P-P(0)$ with zero constant. In approximating full flags take $P_i^\circ\to P^\circ$ in the fifth spaces $W_i$, with zero constant.

Take unit zero-constant factors $f_i,g_i$ of the last product and write
$$
        B_i=M_i f_i g_i+w_i\longrightarrow B_{\rm out},
                           \qquad w_i\in W_i .
$$
The scalars $M_i$ have absolute value bounded below since the product is bounded and the limiting readout is outside $W=\lim W_i$. Put $\rho_i=1/M_i$. After subsequences use limits $f,g,\rho$. A perturbation of the two operands by $a_i\rho_i P_i^\circ$ and $b_i\rho_i P_i^\circ$ adds exactly
$$
          P_i^\circ\big(a_i g_i+b_i f_i+\rho_i a_i b_i P_i^\circ\big)
                                                                    \tag{3}
$$
to the terminal readout. Every limit of (3) small enough gives a new limiting flag with the same fifth space as in PAIR-TANGENT §4. Only the readout change must converge. The scalar coefficients of the operands themselves may be arbitrarily large.

We show that (3) supplies a smooth surface through the initial readout with two independent first derivatives $P^\circ q_1,P^\circ q_2$, where $q_1,q_2$ are independent zero-constant elements of $W$. It suffices that the surface be attainable on a half-neighborhood with the initial readout on its boundary. For using (2), note that $P^\circ q=P q-P(0)q$ and the old term may be restored by a free fifth-space readout. In the following, we always add back $P(0)$ times the entire factor multiplying $P^\circ$ in the limit. This is legitimate because the factor lies in $W$ and is approximable by elements of $W_i$.

If $f,g$ are independent, take $a_i=a,\ b_i=b$ constant. The limiting inner factor in (3) is $a g+b f+\rho ab P^\circ$. Otherwise choose signs so $g=f$. In that case $f$ cannot be proportional to $P^\circ$. Indeed for $\rho\ne0$ the polynomial $f^2$ belongs to $\langle W,B_{\rm out}\rangle$ by the original readout equation. For $\rho=0$ multiply that equation by $\rho_i$ to see $f^2\in W$. Either excludes degree $2\deg P$.

If $\rho\ne0$, take $a_i,b_i$ with $a_i+b_i=v$, $a_i b_i=-u$ for $u\ge0$. These are real and the inner factor becomes $v f-\rho u P^\circ$. If $\rho=0$ put
$$
       s_i=\max(\|g_i-f_i\|,\sqrt{|\rho_i|}),\qquad
       z=\lim(g_i-f_i)/s_i,\quad \sigma=\lim\rho_i/s_i^2
$$
on a subsequence. The limits satisfy $z\perp f$ by the unit normalizations and $\max(\|z\|,\sqrt{|\sigma|})=1$. Take $a_i=u/s_i,\ b_i=v-u/s_i$. The limiting inner factor in (3) is
$$
                        v f+u z-\sigma u^2 P^\circ .
$$
For $z\ne0$ its first derivatives suffice. For $z=0$ use $u^2$ as a nonnegative coordinate and use independence of $f,P^\circ$. This proves the surface assertion, including all escape cases.

## 3. Consequence for dimension

Take the restored terminal surfaces with perturbations $Pq$, where $q$ is the inner factor just specified. Normalize the terminal readout as in PAIR-TANGENT §4. In the first type the two tangent directions add two independent classes modulo the marked tangent by (2). In the second type we subtract the top prescribed multiple of $P$ and normalize row 20 of the second readout. Modulo rows of degree at most 24 its two derivatives are exactly the classes of $Pq_1,Pq_2$. These classes are independent since every nonzero linear combination of $q_1,q_2$ has positive degree. All marked tangents have cap 24.

For clarity these surfaces can be used together on an open subset of the source assumed approximable. For each type and surface formula the property that suitable limiting vectors exist and give all the corresponding normalized pairs in $\mathcal Y$ for a small parameter disk or half disk is semialgebraic. One can express it directly by quantifying the coefficients, a positive radius, and all parameters in that disk, with the derivative independence just proved. No definable choice of arbitrary sequences is necessary. The finite alternatives cover the supposed open subset. On a smaller open set of one type choose the coefficients and radius semialgebraically, and shrink further to a $C^1$ cell of full dimension with a uniform positive radius locally. At the zero parameters the map is the initial marked map identically. Its derivative therefore has rank $38+2=40$. If a half disk was used, the formulas extend smoothly and this rank persists at interior points. This forces $\dim\mathcal Y\ge40$, contrary to the flag bound.

Thus the exceptional subset has dimension at most 37 in the marked source. Adding six old readout coordinates for $Y=FG+w$ gives dimension at most 43. Over general centered monic $Y$ the exceptional parameter set is finite, since zero-dimensional semialgebraic sets are finite. The actual regular arc from ONE-DIRECTION therefore avoids it for all sufficiently negative values of the quartic coefficient. This proves the strengthened claim.

## 4. A shorter route for the full weak family

The same three-column determinant test also replaces the line calculation of PAIR-TANGENT §2 if an integer rank witness is preferred. The weak differential contains the marked differential at the marked test point, since the marked family factors through the weak one. It has rank 39 by (4)–(6) of PAIR-TANGENT. Consequently adjoining the three columns (1) to the full weak differential gives rank at least 41 generically. The intersection of their span with the weak tangent has dimension at most one. In the two-operand argument at least one of the two surface directions is therefore transverse to the weak tangent. Omit the other parameter (or take a suitable linear combination in the interior of the half-plane of available parameter directions). The rank is again at least 40 and the dimension contradiction applies. The proof of PAIR-TANGENT independent of the determinant remains valid.

## 5. Complex closure and a universal polynomial obstruction

The separation can be made algebraic. Let $\mathcal P$ be the polynomial image of all complex six-product programs with two arbitrary final linear readouts in $(\Pi_{64}^{\mathbb C})^2$. Then **the Zariski closure of $\mathcal P$ contains neither the marked pair locus nor the weak pair locus**. In particular a single real polynomial $D(F,G)$ on the full two-output coefficient space vanishes on every such program but is generically nonzero even on the marked weak family.

Here are details to address the use of limits in this strengthening. The complex image is constructible by elimination, so its Euclidean closure is its Zariski closure. Indeed a dense constructible subset contains a Zariski open dense subset on each irreducible component, which is Euclidean dense by the complex dimension theorem on the smooth locus and density of that locus. Use exactly the limiting flag count of PAIR-TANGENT over $\mathbb C$, giving complex dimension at most 39 for the enlarged incidence. One can take the complex algebraic closure of the graph of the actual flags, restricting it to the closed lower fifth-degree locus. The dimension of that proper closed subset of the irreducible flag closure is at most 27, since the original flags from successive doublings have dimension at most 28 and fifth pivot 32. The rest of the centering and readout count is unchanged. As real semialgebraic sets these enlarged complex pairs have dimension at most 78.

If a complex open set of the marked source were contained in the complex closure, repeat §§2–3 using Hermitian norms and real semialgebraic choices of the limiting coefficients. In the dependent limit case change the phase of $g_i$ so that the two limits agree and $\langle g_i,f_i\rangle$ is real nonnegative, compensating the scalar in $M_i$. The vector $z$ in §2 still satisfies $\langle z,f\rangle=0$ as a complex equation. The two variations are now arbitrary in a complex bidisk. In the nonzero-$\rho$ case the prescribed sum and product have two complex roots, and in the $z=0$ case every small complex number is a square. Thus their four real derivative directions are independent modulo the real tangent of the marked source, by complex rank 41 in §1 and the same high-row argument as before. Selection on a smaller open set of the marked source gives real rank at least $76+4=80$, impossible. Consequently the pullback of the complex closure to the marked source is a proper algebraic subset. It is proper on the weak source as well by inclusion. Choose any polynomial of the closure nonzero on the marked source and take a real or imaginary part of its coefficients that remains nonzero, using invariance under conjugation. The pair image is conical, so a homogeneous part of degree $d>0$ may be chosen.

In the real coefficient norm, on each nonzero marked or weak pair this gives the lower bound
$$
        \inf_{\mathscr S}\max\{\operatorname{dist}(F,\mathscr S),
                                 \operatorname{dist}(G,\mathscr S)\}
        \ \ge\ c_D\frac{|D(F,G)|}{\|(F,G)\|^{d-1}} .
$$
For a fixed real space use the orthogonal projections of both outputs onto it. Their joint norm does not exceed the norm of the pair. The derivative bound of $D$ on this ball scales by the indicated power, and the larger of the two errors is at least their joint norm divided by $\sqrt2$. The expression is useful where $D$ is nonzero. No degree or effective coefficients for the obstruction polynomial are asserted.
