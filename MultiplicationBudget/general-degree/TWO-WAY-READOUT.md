# Real error comparisons in both directions between six and seven products

Use $\mathcal E_{32},\mathcal E_{44}$ for the full same-degree Euclidean errors, with degrees as subscripts. We give two inequalities with defects evaluated only on faces and on exceptional sets in the **sending** targets. All ordinary interior balances can be discarded. At six products the sending side includes A, B and C simultaneously. It is important to change the three high parameters of A before applying the common determinant calculation.

For fixed trial choices specified below, there are $C<\infty$ and $a>0$ such that
$$
 \begin{aligned}
   \mathcal E_{44}&\le C(\mathcal E_{32}^{\,a}+\Gamma_{6\to7})^{2/41},\\
   \mathcal E_{32}&\le C(\mathcal E_{44}^{\,a}+\Gamma_{7\to6})^{2/29}. \tag{1}
 \end{aligned}
$$
Separate choices can be made in the two directions. The defects $\Gamma$ in §5 use actual programs at the sending budget, their limits, and signs and convex combinations of explicit bounded responses. They do not require enumerating any receiver inverse or computing either worst error. One may take a common smaller exponent $a\le1$ and larger constant $C$ for the two displayed inequalities.

For $6\to7$ the trial cube has dimension 27. For $7\to6$ it has dimension 17. In both problems three pairs of opposite faces are automatically oriented. The remaining face dimensions are 26 and 16, respectively. The possible interior defects occur only in a proper algebraic subset of each trial cube. There is no restriction on the number of real sending programs involved in forming the tests. In particular if the receiving error is positive and the sending error zero, **each** choice of trials in the corresponding direction must have a strictly positive defect. The argument does not establish vanishing of either defect.

## 1. Charts, exchanges and the joint scalar

Use centered monic targets with active rows $3,5,\ldots,n-2$ in ordinary degrees. The other four readouts in $E=\langle1,X,X^2,X^4\rangle$ are free in the charts used. Record the logarithmic triple $[Y]=(Y_{n-2},Y_{n-3},Y_{n-5}-Y_{n-2}Y_{n-3})$ instead of those three ordinary coefficients. The remaining active entries are kept in ordinary coefficients. This is an invertible polynomial coordinate change on each target, uniformly Lipschitz on compact sets in both directions.

Let $s=3$ at sending degree 32 and $s=4$ at sending degree 44. Put $k=7-s$ for the receiving index. Write $p$ for the active sending target and $y$ for the active receiving target, with triples $p^\circ,y^\circ$. Write $f(z)$ for a sending chart, $H,L$ for its octic and quartic, $U=H_6$, $V=H_5$. Every real unlabelled orbit here is required to have a real ordered lift. Use the ordered charts of [POLAR-LIFT §1](POLAR-LIFT.md) and [CUBIC-LINE §1](CUBIC-LINE.md). We use the following two established facts.

1. On bounded sending targets,
$$
             \inf_z \|f(z)-p\|\le C_0\mathcal E_{12s-4},             \tag{2}
$$
where $z$ runs over true regular sending programs of all dominant charts, omitting any specified proper algebraic exceptional sets in each chart. This is the polynomial avoidance argument of [SEVEN-COMPETITION §1](SEVEN-COMPETITION.md), followed by bounded monic centering. We always use the actual ordered charts where all displayed formulas are regular.
2. On a nonempty ordinary Zariski open set of the sending targets all inverse programs in these charts remain finite, unramified and away from the specified guards. The scalar $U$ separates their unlabelled orbits, including across the three charts at six. This is [READOUT-MOMENTS §§3–4](READOUT-MOMENTS.md). We shrink the open set to exclude the projections of any additional proper algebraic exceptions below. These sets are defined on the active targets. The use of (2) for approximating a target does not require an assertion that all exceptional histories remain thin after forgetting only the four low readouts.

For B, C and seven the common identity is
$$
                     [f(z)]=s[H]+(s-1)[L].                         \tag{3}
$$
For A it is $[f(z)]=2([H]+[L]+[\phi])$ with an extra quartic $\phi$. In all cases the five entries
$$
                     U,\ V,\ H_4,\ H_2,\ H_1
$$
together with the three actual output head entries can be used as independent coordinates, provided the other two quartic parameters of A are kept as explained next.

### An exchange-invariant list of 19 numbers at six

For B use all nineteen suffix coordinates of [POLAR-LIFT §1](POLAR-LIFT.md) in the listed order. For C use the two four-vectors specifying the factors of the fifth product followed by the other eleven suffix entries. The two four-vectors will be used only for their product, so their order is immaterial.

For A let the formula be $(\phi M+J)(\phi M+J')+w$, with $M\in HL+\langle H,X^4,X^2,X\rangle$, $J,J'\in\mathcal V=\langle HL,H,X^4,X^2,X,1\rangle$, $J'_0=0$, and with only the two final entries of $w$ retained. Put
$$
       c=J_0,\qquad
       C=(J-c+J')/2,\qquad K=(J-c-J')/2 .
$$
The 19 numbers are the four entries of $M-HL$, the two original entries of $L$, the five entries of $C$, five entries encoding $K$ modulo sign, $c$, and the two entries of $w-cK$ at the pivots $12,8$. These are entries in the indicated ordered bases, not ordinary polynomial coefficients when these differ. For the sign encoding write $K=(v_1,\ldots,v_5)$ with $v_1\ne0$ and use
$$
            v_1^2-v_1^{-2},\qquad v_1 v_2,\ldots,v_1 v_5 .
$$
This is onto $\mathbb R^5$ and is locally invertible on the sign quotient. The excluded locus $v_1=0$ is proper. Indeed the terminal product modulo $E$ is $(\phi M+C+c/2)^2-K^2-cK$. Thus the two retained entries of $w-cK$ are invariant under the forgotten exchange. Given $[f(z)],U,V,L$, one recovers $\phi$ from the first two head equations and $H_3$ from the fifth drop. In particular no assertion about a common **original** A readout quadric is used.

## 2. A square response with fewer rows

Take a cube $[-1,1]^q$, with $q=27$ for $6\to7$ and $q=17$ for $7\to6$. For the moment allow an arbitrary sending program $z$ and cube coordinates $\xi$. In making the receiving chart choose
$$
             U'=\frac{U}{\sqrt{1+\xi_1^2 U^2}},\qquad
             V'=\frac{V}{\sqrt{1+\xi_2^2 V^2}}.                    \tag{4}
$$
Retain $H_4,H_2,H_1$. Determine a **new** quartic and the remaining octic coefficient by
$$
  l=\frac{[f(z)]_2-sU'}{s-1},\quad
  e=\frac{[f(z)]_3-sV'}{s-1},\quad
  w=U' V'+\frac{[f(z)]_5+(s-1)le}{s}.
$$
Call the new centered octic and quartic $H',L'$, with $H'_6=U',H'_5=V',H'_3=w$, and put $T'=H'L'$. These are true four-product choices by [CUBIC-LINE](CUBIC-LINE.md). In particular,
$$
          [f(z)]=s[H']+(s-1)[L'] .
$$
The changes of $U,V$ in (4) are strictly increasing in the individual uncompressed variables and preserve separation at an ordinary sending value. They control two boundary faces uniformly without assuming bounded inverse parameters. All further uses of an old coefficient vector are in the **new** basis. A reassigned product is constructed afresh by the receiving chart.

### From six to seven

Use the first sixteen of the nineteen numbers in §1 as four ordered lists for the shifts of two monic products
$$
             P_i=(T'+C_i)(T'+C'_i),\qquad
             C_i,C'_i\in\langle H',X^4,X^2,X\rangle .
$$
For the second shift of the second product only, replace its $H'$ entry $a$ by the unique entry making
$$
         [X^{20}]\,(P_2-P_1)=a+\sqrt{1+a^2}>0 .
$$
This replacement is possible with unit pivot. It uses the symmetric sum of the first pair's octic entries, so the C exchange has no effect. Define $B=(P_2-P_1)/[X^{20}]\,(P_2-P_1)$. The chart will be
$$
                  Y'=(P_1+cB+I)(B+J)+w',
$$
with $I,J\in\mathcal V'=\langle T',H',X^4,X^2,X,1\rangle$ and $w'\in\langle T',H'\rangle$ modulo $E$. Use the last three of the nineteen numbers for $I_{T'},I_{H'},I_{X^4}$ in the basis. Determine exactly twelve remaining variables by imposing the following ordinary rows of $y$ in the displayed order:
$$
\begin{array}{c|l}
       40 & c\\
       36,32,28,26,25,24 & J_{T'},J_{H'},J_{X^4},J_{X^2},J_X,J_1\\
       22,21,20 & I_{X^2},I_X,I_1\\
       12,8 & w'_{T'},w'_{H'} .
\end{array}                                                       \tag{5}
$$
Every pivot is one. Indeed varying $c$ adds $B(B+J)$ with leading degree 40. Each new shift in $J$ multiplies a monic degree-24 polynomial. Lower shifts in $I$ multiply a monic degree-20 polynomial and cannot affect the previous rows. The final readouts preserve all earlier entries. The 27 remaining rows include the three head rows.

### From seven to six

Use the true sending mark with the smaller twentieth coefficient. Recreate its two shift vectors in the new basis, giving a product $P$ of monic twelves. Exchange of its factors or relabelling the two marks does not affect $P$. Write $\omega>0$ for the difference of the twentieth coefficients of the larger and the smaller mark. Choose the $X^4$ entry of $I$ to be $\omega-1/\omega$. The receiving C formula is
$$
                  Y'=(P+I)(H'+J)+w',
$$
where now $I\in\langle T',H',X^4,X^2,X\rangle$, $J\in E$ and $w'\in\langle T',H'\rangle$. Determine ten variables by imposing
$$
\begin{array}{c|l}
        28,26,25,24 & J_{X^4},J_{X^2},J_X,J_1\\
        20,16 & I_{T'},I_{H'}\\
        12 & w'_{T'}\\
        10,9 & I_{X^2},I_X\\
        8 & w'_{H'} .
\end{array}                                                       \tag{6}
$$
Again the pivots are one. The terms involving $J$ enter against a monic 24. The shifts in $I$ multiply a monic eight, and the row at 12 is set before the shifts whose leading degrees are ten and nine. The remaining 17 entries include the three head rows. The receiving C chart is sufficient for this direction. All seven-product sending programs in the dominant chart still compete. Any exclusion of programs used to make (2) is only by proper exceptional sets.

Both assignments depend only on the unlabelled sending orbit. Their outputs have the prescribed receiving degree with
$$
                       [Y']=k[H']+(k-1)[L']                         \tag{7}
$$
by the common head calculation. This can be checked directly in (5) by noting that the two marked products have the same degree-24 triple $2([H']+[L'])$. In their normalized difference the main term is a shifted twelve times a shifted octic. The remaining terms start at relative drop four without a fifth entry. The formula (6) gives (7) in exactly the same way.

## 3. Trial head coordinates and a bounded determinant

Set $U_*=2\xi_1$, $V_*=2\xi_2$, $\Delta=\xi_3$. Write the given receiving head as $a=y^\circ$. Define
$$
\begin{aligned}
       L_{*,2}&=(a_2-kU_*)/(k-1),&
       L_{*,3}&=(a_3-kV_*)/(k-1),\\
       L_{*,5}&=-L_{*,2}L_{*,3}
                       -s^2\Delta/(s-1)^2,&
       H_*&=(a-(k-1)L_*)/k,\\
       p^\circ&=sH_*+(s-1)L_* .
\end{aligned}                                                       \tag{8}
$$
Here $H_*,L_*$ denote triples, even when the quartic identity fails. The other sending rows of the trial $p=p(y,\xi)$ are
$$
                          c_0+T_0(\xi_4,\ldots,\xi_q)^t             \tag{9}
$$
for any fixed real column $c_0$ and full column rank matrix $T_0$ of the indicated dimensions. In the ascending case the size is $24$ by $24$, and in the descending case $36$ by $14$. These choices can be made so that the preimage of the ordinary exceptional set has dimension at most $q-1$ for **every** $y$. Indeed the first three entries range over an open set as the first three cube parameters vary, by the triangular form with nonzero pivots in (8) and $s\ne k$. In the second case choose $c_0$ so that a nonzero polynomial cutting out the exceptional values does not vanish identically as a polynomial of the first three entries at $c_0$. Then its restriction to the whole trial family is nonzero. In the first case full rank already suffices. The argument permits fixed affine functions of $y$ in (9) whenever this nonidentity property is retained.

With $\psi(t)=t/\sqrt{1+t^2}$ put
$$
   x=\psi(U'-U_*),\qquad v=\psi(V'-V_*),\qquad
   \delta=2\psi(\Delta),\qquad S=x+\delta v .
$$
Use response $r$ consisting of
$$
        (x,v,xv-\delta),\qquad
        \big(\psi(Y'_j-y_j)\big)_{j\text{ not already imposed or in the head}}.
                                                                         \tag{10}
$$
Thus this is a $q$-vector. The determinant relation in its first block persists exactly at limits, since $x,v$ remain bounded. Every component remains bounded regardless of the magnitude of the parameters of incoming programs.

At a zero of (10) with $f(z)=p$, all the remaining rows in (7) agree with the required ones. More generally, when $\|f(z)-p\|<\epsilon$ and $\|r\|\le\eta$ for small $\epsilon,\eta$,
$$
                        \|Y'_{\rm act}-y\|\le C(\epsilon+\eta).     \tag{11}
$$
Here the receiving targets range over a compact box, and $C$ is independent of the magnitudes of the actual sending and receiving program coefficients. In fact $|\delta|\le\eta+\eta^2$ and the three uncompressed differences $U'-U_*,V'-V_*,\Delta$ are $O(\eta)$. The first two entries of $[L']$ are therefore within $O(\epsilon+\eta)$ of those in (8). Its fifth entry is the negative product of those two entries. The corresponding statement for $[H']$ follows from its definition and (8). This proves the ordinary head comparison by (7). The other differences in (11) use only (5) or (6) and the elementary inverse of $\psi$ near zero.

For the first three face pairs we have, uniformly over all candidates and their limits,
$$
             \xi_1 x<0\quad (|\xi_1|=1),\qquad
             \xi_2 v<0\quad (|\xi_2|=1),\qquad
             \xi_3(xv-\delta)<0\quad (|\xi_3|=1).
$$
Indeed on the first two faces the corresponding entry in (4) has modulus at most one while the prescribed value has modulus two. On the last faces $|\delta|=\sqrt2>1$. This check involves the moving input variables as well, so limits at a face cause no problem.

## 4. Limits of simultaneous competition

Use a compact box $\mathcal B$ of receiving targets in active coordinates which contains the image, under the head change, of the ordinary centered unit box. Take e.g. all active coordinates in $[-2,2]$. All closures below are real. For $0<\epsilon<1$ take the candidates in (2) with
$$
                       \|f(z)-p(y,\xi)\|<\epsilon .
$$
Choose the supremum $b_\epsilon(y,\xi)$ of $S$ among these candidates. Give it the sentinel value $-3$ for the empty set. Here $|S|\le1+\sqrt 2<3$. Retain every response of a candidate with $S>b_\epsilon-\epsilon$, and let $W_\epsilon$ be the closure of that response graph in $(y,\xi,r)$ for this $\epsilon$. Define $W_0$ by taking all limits of points of $W_\epsilon$ as $\epsilon\to0^+$, **allowing both $y$ and $\xi$ to move**. The graphs are compact, the families are semialgebraic, and $W_0$ may have empty fibers. The notation $r\in W_i(y,\xi)$ refers to the corresponding fiber.

Let $m,M$ be the joint lower and upper limits of $b_\epsilon(y',\xi')$ as $(y',\xi',\epsilon)\to(y,\xi,0^+)$. Every $r\in W_0(y,\xi)$ still has first entries $x,v,xv-\delta$, and its score satisfies $m\le x+\delta v\le M$. Indeed one can take a diagonal sequence of genuine retained vectors, even if the original sequence lay in fiber boundaries of the closed graphs. This also shows that (11) controls the distance to the receiving closure at every such $r$ with small norm.

At an ordinary trial value $p(y,\xi)$, the real sending programs in the chosen charts are locally a finite collection of continuous branches, with the same assertion for all nearby inputs in the tolerance ball when $\epsilon$ is small. This follows by shrinking to a finite étale target open and excluding guard images as in §1. Nonreal branches at the point remain nonreal locally. Thus if there are real branches then $m=M$ and $W_0$ consists of maximizing responses, with the possible removal of a tied response immaterial here. If there are none then $W_0$ is empty. In particular no bound on the inverse coefficients at other targets is used.

Suppose that vectors of $W_0(y,\xi)$ cancel in a convex combination. Ignore the zero weights and use expectation with respect to the remaining ones. Then
$$
     \mathbb E x=\mathbb E v=\mathbb E S=0,\qquad
     \mathbb E xv=\delta,\qquad
     {\rm Cov}(x,S)={\rm Var}(x)+\delta^2.
$$
Since $(S-m)(M-S)\ge0$, one has $\mathbb E S^2\le-mM$. Cauchy–Schwarz gives
$$
                 ({\rm Var}(x)+\delta^2)^2
                           \le -mM\,{\rm Var}(x).                 \tag{12}
$$
Consequently there are only two possibilities.

* The scores are not all zero. There are both signs, $m<0<M$, $|\delta|\le1$, and $-mM\ge4\delta^2$. Indeed $\mathop{\rm Var}(x)=0$ would force $\delta=0$ and then $S=0$.
* All scores are zero. The covariance identity forces $x=\delta=0$ throughout the positive support. In particular $\Delta=0$, and all first and third response entries vanish. A balance of this kind needs at most $q-1$ vectors by Carathéodory in the remaining $q-2$ coordinates. Passing to a smaller support can only increase its minimum norm.

The first case is impossible at an ordinary value by $m=M$. In the second, the condition $x=0$ fixes the single scalar $U'$ and hence $U$ by strict monotonicity in (4). At an ordinary value all participating programs therefore belong to the same unlabelled orbit by §1. Their receiving responses are identical by §2. Thus any such cancelling support consists of zero vectors. This argument handles ties between distinct sending histories without requiring the three A, B, C readout spaces to obey one common linear normalization. A nonzero cancelling support can occur only over the exceptional polynomial set in §3, including its nonproper values.

## 5. Defects and proof of the comparison

One can fix any continuous semialgebraic invertible real matrix $Q(y,\xi)$ of size $q-3$, for example the identity. For the face tests put
$$
                  \widetilde r=(r_1,r_2,r_3,Qr_{4:q})
$$
where the tail includes the $q$th entry. For a fixed $(y,\xi)$, this linear change preserves convex cancellation. Define $\Gamma$ as the supremum of zero and of the following numbers at all $(y,\xi)\in\mathcal B\times[-1,1]^q$.

1. Take $\|r\|$ for $r\in W_0(y,\xi)$ whenever $|\xi_j|=1$ and $\xi_j\widetilde r_j\ge0$ for some $j\ge4$.
2. Over the exceptional sending polynomial set, take $\min_i\|r_i\|$ for a convex cancellation in $W_0(y,\xi)$ with at most $q+1$ positively weighted vectors and scores of both signs. Only points with $m<0<M,\ |\delta|\le1,\ -mM\ge4\delta^2$ need be tested.
3. Over the same exceptional set with $\Delta=0$, take $\min_i\|r_i\|$ for a convex cancellation in $W_0(y,\xi)$ with at most $q-1$ positively weighted vectors, all satisfying $x_i=0$.

Each test is bounded and uses only semialgebraic data. Denote the same supremum with $y$ held fixed by $\Gamma(y)$. One may retain the whole exceptional polynomial set in both interior tests, even if some values are harmless. These tests concern lower programs on proper subsets of the trial domains. They impose no further condition on an ordinary interior value.

For positive $\epsilon$ let $J(\epsilon)$ be the supremum with $W_\epsilon$ substituted, using all faces and all convex cancellations of at most $q+1$ vectors, without the restrictions on the exceptional locus or scores. Include zero in the supremum. We claim
$$
                       J(\epsilon)\le\Gamma+C\epsilon^a            \tag{13}
$$
for some $a>0$ and all small positive $\epsilon$. First, the upper limit is at most $\Gamma$ by compactness. Face violations persist at the limit and the first three face pairs are strictly oriented even there. For cancellations, take a subsequence of the same length, pass to the limit of every vector and every weight in the common trial fiber, then delete any zero weights. The minimum can only increase. Apply §4 and, in the second case there, the reduction to at most $q-1$ vectors. This proves the upper limit assertion. Now $(J(\epsilon)-\Gamma)_+$ is a one-variable semialgebraic function tending to zero. It is either eventually zero or has a positive leading power at zero by the semialgebraic growth lemma, which proves (13).

Fix $y$ and $\epsilon>C_0\mathcal E_{12s-4}$. Every trial fiber of $W_\epsilon(y,\cdot)$ is nonempty by (2). If there is no face violation, triangulate the trial cube by successively finer meshes respecting the faces. At every vertex choose a transformed response from that fiber and interpolate affinely on each simplex. The interpolant is strictly inward in the corresponding coordinate on every face, so it has a zero by Poincaré–Miranda. Take a subsequence of zero-containing simplices with diameters tending to zero. Their vertices converge to the same $\xi$. By compactness pass to the limit of their at most $q+1$ chosen responses and their barycentric weights. Closedness of $W_\epsilon$ and continuity and invertibility of the common linear change give a convex cancellation in $W_\epsilon(y,\xi)$. Thus in all cases there exists a trial point and a vector $r\in W_\epsilon(y,\xi)$ with
$$
                           \|r\|\le J(\epsilon).
$$
The graph closure here may use nearby $y$ as well. By the defining sequences of the graph and (11), the distance of the prescribed receiving target to the genuine receiving closure is at most $C(\epsilon+J(\epsilon))$. For large response norms the same estimate follows by increasing the constant and using boundedness of $\mathcal B$. Restore the four omitted coordinates by the free final readouts. In view of (13), after decreasing $a$ to at most one, this gives the uniform receiving bound $C(\Gamma+\epsilon^a)$ on the box.

Finally use the normalization in [SEVEN-COMPETITION §4](SEVEN-COMPETITION.md). At a positive full receiving error, a unit worst target can be given positive leading coefficient $c\ge\mathcal E_{12k-4}$ and its next coefficient is $O(\sqrt c)$ as in that argument. A dilation by $A/\sqrt c$ in the input followed by monic normalization and bounded centering puts it in the ordinary unit box, for a fixed large $A$. On reversing these transformations the approximation loss after restoring the free degrees zero through two is at most $C c^{-(12k-9)/2}$, since degree three is the first remaining coefficient. Hence for $n=12k-4$,
$$
                    \mathcal E_n^{(n-3)/2}
                            \le C(\Gamma+\epsilon^a).
$$
Let $\epsilon$ decrease to $C_0\mathcal E_{12s-4}$ in the small-error regime. If that quantity is outside the small interval, the trivial upper bound one suffices after enlarging $C$. This proves (1).

## 6. A defect confined to isolated receiving targets cannot suffice

For a receiving target $y$ let $d(y)$ be its distance to the full receiving closure in ordinary coefficients, using the representative with the four omitted readouts set to zero. This representative may be used in upper bounds because all constructed receiving programs can restore those entries for free. On the fixed box $d$ is Lipschitz by the head coordinate change.

If the sending error is zero, the proof above with $y$ fixed and $\epsilon\downarrow0$ gives
$$
                            d(y)\le C\Gamma(y).                    \tag{14}
$$
For this assertion only compactness is needed. The limit face or cancelling configuration is at this same $y$. To use (14) at an arbitrary prescribed representative, its distance to the receiving closure can be used on the left instead, since the actual constructions restore the omitted entries throughout the approximation. Equivalently one can replace $d(y)$ by the distance of $y$ to the projected receiving **chart** closures after the head coordinate change, a Lipschitz function in the active space. This replacement makes the same bound valid simultaneously for all omitted coefficients after undoing the head change on bounded sets.

In particular a positive receiving gap with zero sending error forces an entire open region of positive defects for **every** fixed permitted trial choice. More explicitly, in the active receiving chart metric just described, the normalization of the worst target in §5 gives a point inside the box at distance at least $c_1\mathcal E_n^{(n-3)/2}$ from the projected receiving chart closures. By taking $A$ sufficiently large one can ensure a fixed margin to the boundary of the box. Throughout a ball of radius $c_2\mathcal E_n^{(n-3)/2}$ around this point one has $\Gamma(y)\ge c_3\mathcal E_n^{(n-3)/2}$, with positive constants independent of $y$. At every point of this ball the finite-dimensional face or exceptional configuration of §5 must exist with minimum norm at least half that lower bound. In particular even a dense set of receiving targets admitting some trial choice with zero defect at each one would suffice for exact error propagation when the sending error vanishes. Existence of such choices remains a separate real problem.
