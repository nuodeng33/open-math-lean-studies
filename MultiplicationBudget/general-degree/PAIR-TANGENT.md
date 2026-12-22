# A generic weak pair is separated from every six-product readout space

Use ordinary coefficient norm in $\Pi_{64}$, without truncation. Take **all** six-product programs over the reals starting with $1,X$ and with arbitrary readouts after the last product. For the same program let $\mathscr S$ be its full space of linear readouts.

**Theorem.** For a general centered monic weak pair $F,G$ of degrees 24 and 20 respectively,
$$
      \inf_{\mathscr S}\max\{\operatorname{dist}(F,\mathscr S),
                             \operatorname{dist}(G,\mathscr S)\}>0 .       \tag{1}
$$
Here general is in the full 39-dimensional weak pair family of §1. In particular the approximation allows all coefficients above 24 and 20 to be small and nonzero. No other member of the four-product prefix is tested. For every $F,G$ in the weak family, each prescribed linear combination can be evaluated individually using at most six products, and the pair can be evaluated with one common seven-product program. For a general degree-44 target we can choose such a separated weak pair with the whole direction-selection property of [PENCIL-SELECTION](PENCIL-SELECTION.md).

The key dimension count will deliberately keep the final readout unrestricted in high degree. At any limiting flag one can vary a last operand along the first high readout, including when the operands have unbounded coefficients. This gives a line through the pair. A saturation argument forces the whole line locally into the weak locus if approximation is possible generically. We exclude all these lines directly.

## 1. Independent weak coordinates

Write $E=\langle1,X,X^2,X^4\rangle$, $V=E+\langle H,HL\rangle$ where
$$
           L=X^4+dX^2+eX,\qquad
           H=X^8+uX^6+vX^5+jX^4+wX^3+kX^2+lX,\qquad
           h=w-ue-vd+2de\ne0.
$$
By [PENCIL-44 §1](PENCIL-44.md), the centered monic weak pairs $F,G\in V^2$ are exactly
$$
        F=H^2(L^2+sL+t)+HR+S,\qquad
        G=H^2(L+c)+HR'+S',\qquad R,S,R',S'\in\Pi_6 .                      \tag{2}
$$
Their total parameter count is $8+16+15=39$. Denote the image by $\mathcal X$. For any monic centered degree-$n$ polynomial let $[P]=(P_{n-2},P_{n-3},P_{n-5}-P_{n-2}P_{n-3})$. We have
$$
   [L]=[F]-[G],\qquad [H]=[G]-[F]/2,\qquad
                   F/G=L+s-c+O(X^{-2}) .                                  \tag{3}
$$
These identities recover $d,e,u,v,w$. Fixing $F_{20}$ gives $s=s_0-2j$, where $s_0$ uses only that coefficient and the recovered heads. Then $F_{18},F_{17},F_{15}$ are affine in $(j,k,l)$ with matrix
$$
        2\begin{pmatrix}
               d-u&1&0\\
               e-v&0&1\\
               -w+2de-2uv&v+2e&u+2d
          \end{pmatrix}.                                             \tag{4}
$$
Indeed the first column comes from $2X^4H(L^2+sL+t)-2H^2L$, and the other columns from varying the octic at degrees two and one. Its determinant is $-8h$. In particular these three rows are independent after the heads and $F_{20}$ are prescribed.

A convenient full set of independent coordinates is
$$
 \begin{gathered}
        d,e,u,v,w,\quad F_{20}, F_{18},F_{17},F_{15},\\
        F_{16},G_{16},\quad
        F_i,G_i\ \ (8\le i\le14\text{ or }0\le i\le6).
 \end{gathered}                                                      \tag{5}
$$
Indeed the remaining high entries are given by the heads and the centered monic conditions, and the two missing lower rows are determined by
$$
                 \operatorname{res}(F/H)=\operatorname{res}(G/H)=0.       \tag{6}
$$
Subtract the high terms of (2), fixing $t,c$ by the rows at 16, and divide the remaining numerators of degree at most 14 by $H$. The remainders have degree at most six precisely under (6). This proves (5) and $\dim\mathcal X=39$.

## 2. No pivot-preserving line in a general weak pair

We claim that for a general pair of $\mathcal X$ there is no nonzero $q\in\langle X^4,X^2,X\rangle$ for which all sufficiently small $\epsilon$ satisfy
$$
          (F_\epsilon,G)\in\mathcal X,\qquad
          F_\epsilon=(1-r\epsilon)F+\epsilon qG,\qquad r=q_4 .             \tag{7}
$$
Since rescaling $q$ rescales the line parameter, use projective coordinates $[r:a:b]$ determined by $q=rL+aX^2+bX$. Keep all data in (5) fixed except the six entries $F_9,\ldots,F_{14}$, which we call the free lower block. In particular $G$ is held fixed. The dependent $F_7$ varies as specified by (6).

By applying (3) along the proposed line, the reconstructed prefix must satisfy
$$
 \begin{aligned}
      d_\epsilon&=d+a\epsilon,\quad e_\epsilon=e+b\epsilon,\\
      u_\epsilon&=u-a\epsilon/2,\quad v_\epsilon=v-b\epsilon/2,\\
      w_\epsilon&=u_\epsilon v_\epsilon+
                   \big([G]_5+d_\epsilon e_\epsilon\big)/2,\\
      h_\epsilon&=w_\epsilon-u_\epsilon e_\epsilon-v_\epsilon d_\epsilon+
                          2d_\epsilon e_\epsilon .
 \end{aligned}                                                       \tag{8}
$$
All entries of the candidate octic $H_\epsilon$ are rational in $\epsilon$ by (4). They are independent of the free lower block since all reconstructed rows use $F_i$ only for $i\ge15$. The denominator $h_\epsilon$ is nonzero near zero.

Let $\gamma_i(\epsilon)$ be the coefficient at $X^{-8-i}$ in $1/H_\epsilon$. Then
$$
 \gamma_2=-u_\epsilon,\quad \gamma_3=-v_\epsilon,\quad
 \gamma_4=u_\epsilon^2-j_\epsilon,\quad
 \gamma_5=2u_\epsilon v_\epsilon-w_\epsilon .
$$
The first equation (6) along the whole line is an affine linear system in the free lower block. The coefficient functions of its six variables, after using (6) at zero, are exactly
$$
        (1-r\epsilon)\big(\gamma_i(\epsilon)-\gamma_i(0)\big),
                              \qquad 2\le i\le7 .                   \tag{9}
$$
Indeed the contribution of $qG$ is fixed, and the elimination of $F_7$ subtracts the constant values. Thus the rank of this affine system is at least the dimension of the span of the differences of $\gamma_2,\ldots,\gamma_5$. Rational-function identities here are finite polynomial tests after clearing denominators and equating coefficients.

We will show that on each stratum the rank is greater than the dimension of the possible projective directions. For genericity in the parameters outside the lower block, one may vary $F_{15}$ independently in (5). In all such variations the entries of $G$ used in $[qG]_{15}$ or higher are fixed: the first possible one is $G_{11}$. Although $G_7$ also varies, it is irrelevant for the following identity. From (4),
$$
              \frac{\partial\gamma_4(\epsilon)}{\partial F_{15}}
                         =\frac{1-r\epsilon}{2h_\epsilon}.                  \tag{10}
$$
For a fixed direction this variation of $\gamma_4$ is exactly affine in $F_{15}$.

* If $ab\ne0$, the two independent differences supplied by $\gamma_2,\gamma_5$ span $\epsilon,\epsilon^2$. The quadratic coefficient of $\gamma_5$ is $-ab/4$. The rank is at least three unless $\gamma_4$ is a polynomial of degree at most two. But $h_\epsilon$ has quadratic coefficient $15ab/4$, so (10) is not a polynomial. For each direction and each choice of the other high data, at most one $F_{15}$ can give this rank exception. By semialgebraic fiber dimension, for general fixed data outside the lower block the exceptional directions have dimension at most one. The rank is still at least two there, and elsewhere at least three for a two-dimensional family.
* If exactly one of $a,b$ is nonzero, each such projective family has dimension one. One of $\gamma_2,\gamma_3$ supplies the linear difference. The rank is at least two unless $\gamma_4$ is affine. Here $h_\epsilon$ is affine of slope $-3a(v-2e)/2$ or $-3b(u-2d)/2$, nonzero for general high data. The quotient in (10) is nonpolynomial except at a single projective direction where numerator and denominator are proportional. For each other direction there is again at most one exceptional $F_{15}$. Consequently the possible rank-one directions form a set of dimension at most zero for general fixed data.
* At the one remaining direction $a=b=0$, the difference of $\gamma_4$ is generically nonzero by (10), whose difference from its value at zero is $-r\epsilon/(2h)$.

These estimates make the incidence of the lower block with an admissible direction have dimension at most five for general other data. Exceptional other data themselves give a proper lower-dimensional subset in (5). This proves the claim. Only one of the two residue equations along the line was needed.

## 3. Limiting flags and two enlarged incidence sets

Assume simultaneous approximation. Pass to Grassmann limits $V,W,S$ of the fourth, fifth and sixth readout spaces. Their degree caps are 16,32,64. For dimension upper bounds we can always take full flags, with dimensions $6,7,8$. Indeed each finite program arises from a polynomial list of coefficients in the earlier registers and hence can be approximated arbitrarily closely, including its two final readouts, by programs with **six successive degree doublings**. At each stage the coefficient of the maximal degree in each operand can be made nonzero. This is a nonempty Zariski open condition in the unrestricted program parameters, as seen by repeated squaring. This step uses exactly the permission for arbitrarily small high coefficients in the approximating polynomials. A diagonal sequence gives full flags as claimed, even for initially redundant programs.

The set of such flags before passing to limits has dimension at most 28. The first space is $\Pi_2$. The second adds a monic quartic reduced modulo $\Pi_2$, requiring one cubic entry. The third adds an octic with seventh entry twice that cubic entry, so at most three new entries after eliminating the old pivots. In gates four, five and six normalize each input to be monic and remove its constant by an old readout. The two inputs add at most six, eight and ten parameters. This gives
$$
                              1+3+6+8+10=28 .
$$
Every actual fifth space in this family has a pivot 32. But the limiting $S$ contains $F,G$ independently modulo $V\subset\Pi_{16}$, and therefore $S=V+\langle F,G\rangle$ has cap 24. In particular $W$ has cap 24. All flags in the closure with fifth space of cap at most 24 belong to the semialgebraic boundary, so have dimension at most 27. We retain **all** such flags, without a degree constraint on $S$. This is essential below.

The remaining line $W/V$ contains a monic centered representative $P$ of one of two types:
$$
                         P=G,\qquad P=F+\lambda G .
$$
Here we can take the exact indicated polynomials in $W$ because $V\subset W$. The top degree of $W$ is respectively 20 or 24. In each type, among the limiting flags just counted, requiring that the coefficient below the top of monic representatives in $W$ be zero reduces the bound to 26. Indeed this entry is independent of representative because $V$ has cap 16. Input translation acts on the full flag closure, and shifts this entry by 20 or 24 times the translation parameter. The two flag types with these specified top degrees are translation invariant before this centering.

Define two enlarged sets of pairs in $\Pi_{64}^2$, over all these centered limiting flags:
* At top 20 take monic $P\in W$ of degree 20, and arbitrary $B\in S$ with $B_{24}=1$. Record $(B,P)$.
* At top 24 take monic $P\in W$ of degree 24, arbitrary $B\in S$ with $B_{24}=0$, $B_{20}=1$, and any real $\lambda$. Record $(P-\lambda B,B)$.

Use only flags for which the respective readout constraints are feasible. In the second case the two coefficient constraints on $B$ are independent since $P_{24}=1$ and the prescribed $B$ exists. Both sets are semialgebraic of dimension at most 39: respectively $26+6+7$ and $26+6+6+1$. Call their union $\mathcal Y$. It contains every simultaneously approximable pair under consideration, but also allows the last chosen polynomial $B$ to have nonzero coefficients all the way up to 64.

There is a lower-dimensional subset of $\mathcal X$ outside of which every point of $\mathcal X\cap\mathcal Y$ has a neighborhood where $\mathcal Y$ is contained in $\mathcal X$. In fact remove the intersection with the closure of $\mathcal Y\setminus\mathcal X$. This intersection is contained in the frontier of that difference and has dimension strictly less than 39 by semialgebraicity. This observation does not assume that either image is closed.

## 4. Perturb the last product, including at infinity

Fix a simultaneously approximable pair outside the lower-dimensional exclusions of §§2–3. Choose its limiting flag as above. Use $B=F$ in the first case, $B=G$ in the second. Choose $P_i$ in the actual fifth spaces tending to $P$, and $B_i$ in the final spaces tending to $B$. The latter have a nonzero coefficient on the sixth product eventually, because $B\notin W$.

In the representation of $B_i$ subtract a constant from one final operand, normalize its ordinary vector norm to one, and absorb all factors and the coefficient of the last product into the other operand. This only changes the old readout in the fifth space. Write
$$
                  B_i=f_i g_i+w_i,\qquad f_i,g_i,w_i\in W_i,\quad
                  (f_i)_0=0,\quad\|f_i\|=1 .
$$
Pass to a limit $f_i\to f\in W$. It is nonconstant. Neither $g_i$ nor $w_i$ needs to be bounded. For any fixed small real $v$ change the second operand by $vP_i$. The resulting readout tends to
$$
                                B+v fP .                           \tag{11}
$$
The changed fifth flag is unchanged, and this limit together with $W$ spans an eight-dimensional final space since $B\notin W$ and $v$ is small. This is again a limiting flag of the kind used for $\mathcal Y$. If necessary perturb again to actual successive doublings, or note that $P_i$ may be chosen to leave the last degree strict after an arbitrarily small further perturbation. The calculation has imposed no continuity requirement on a selected inverse circuit.

In the second case of §3, subtract the degree-24 coefficient of (11) times $P$ and divide by the resulting degree-20 coefficient, which tends to one as $v\to0$. Denote the result by $B(v)$. Then $(P-\lambda B(v),B(v))\in\mathcal Y$ and tends to $(F,G)$. For $v\ne0$, $B(v)$ has degree strictly above 24 because $\deg f\ge1$. This contradicts the local containment in $\mathcal X$.

In the first case, divide (11) by its degree-24 coefficient to produce $(B(v),G)\in\mathcal Y$ near $(F,G)$. Local containment in $\mathcal X$ forces $\deg f\le4$ and $f_3=0$, by the degree and centering of $G$. Since $f$ is nonconstant and has zero constant, $f$ is a nonzero combination of $X^4,X^2,X$. Writing $r=f_4$, we obtain
$$
           B(v)=\frac{F+v fG}{1+v r}
                 =(1-r\epsilon)F+\epsilon fG,\qquad
                   \epsilon=\frac{v}{1+vr} .
$$
This is exactly the forbidden line of §2. The contradiction proves (1). More precisely the simultaneously approximable subset of the weak pair space has dimension at most 38.

## 5. Consequences for a general degree-44 target

The six-product evaluation of every individual linear combination and the seven-product common space for the whole pair follow from [PARALLEL-REPAIR §§1–2](PARALLEL-REPAIR.md). Adjoin to (2) the six free old readout coefficients $w$ and use $Y=FG+w$. This weak incidence has dimension 45. It maps submersively to the 43-dimensional monic centered space at the branch of [ONE-DIRECTION](ONE-DIRECTION.md) by its square regular restriction. The exceptional pairs of (1) with the readout coefficients added have dimension at most 44. Over a general $Y$ their fibers have dimension at most one. Therefore they cannot occupy a real two-dimensional weak fiber patch at this branch. The all-direction high-preservation tests of [PENCIL-SELECTION](PENCIL-SELECTION.md) hold in an open weak neighborhood there, since the two root-end nonvanishings and the parallel repair guards are open in the full weak parameters. The starting mark at position zero is not used for these tests. We may also avoid the proper five-product closure for the first factor, by its dominant projection in [PENCIL-SELECTION](PENCIL-SELECTION.md). Thus for general $Y$ there is one weak pair for which all these assertions hold simultaneously. The [two-operand argument](MARKED-PAIR-TANGENT.md) below that dimension threshold also treats the original marked arc, and gives an obstruction to complex border realization. Even that stronger separation does not give a positive seven-product error for $Y$, since another weak pair over that target may be simultaneously attainable.
