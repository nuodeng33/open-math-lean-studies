# A finite signed test in both directions between six and seven products

This note uses the ordered program assignments, row pivots and trial heads of [TWO-WAY-READOUT §§1–3](TWO-WAY-READOUT.md). It is an alternative to its limiting covariance argument. All interior tests and all exceptional sending programs disappear. The surviving test uses **finitely many ordinary points of a sphere** for almost every target and trial center. A normalization of the sign is essential. An odd count alone gives a weaker result.

Write $\mathcal E_n$ for the full same-degree worst Euclidean coefficient error at degree $n$ and its indicated budget. The cases are
$$
\begin{array}{c|cc|ccc|cc}
 \text{budgets}&n_s&n_k&m&t&b&h&q\\\hline
 6\to7&32&44&39&24&12&24&27\\
 7\to6&44&32&27&14&10&36&17 .
\end{array}
$$
Here $s,k=3,4$ in the relevant order, $n_i=12i-4$, and $m=n_k-5=3+b+t$ is the receiving active dimension. The sending active dimension is $3+h=n_s-5$. There are $b$ receiving pivots and $q=3+t$ trial variables.

For any fixed finite family of the choices below, define the common defect $\mathcal R$ in §5. It uses the inradius of a set given by signed counts of genuine **sending** programs, with a lower bound on the length of every counted ray. No receiver inverse and neither worst error occur in its definition. Then
$$
 \begin{aligned}
      \mathcal E_{44}^{41/2}&\le C(\mathcal E_{32}+\mathcal R_{6\to7}),\\
      \mathcal E_{32}^{29/2}&\le C(\mathcal E_{44}+\mathcal R_{7\to6}) .
 \end{aligned}                                                       \tag{1}
$$
The constants depend on the fixed trial choices. A positive receiving error together with zero sending error forces **every** such family to have a common open region with index exactly $+1$ in every test. The index constraint holds for almost all centers over an entire open set of receiving targets. A family for which this simultaneous index condition has empty interior would imply propagation. [The scale obstruction](INDEX-SCALE.md) rules out that strategy for any finite synchronized family of the displayed ascending assignments on the entire box. It also gives a scale-normalized replacement.

## 1. A continuous assignment with an explicit default

Write the receiving target as $y=(a,b',z')$, where $a$ is the logarithmic triple, $b'$ the pivot entries and $z'$ the other $t$ entries, all as in [TWO-WAY-READOUT §§1–3](TWO-WAY-READOUT.md). Use the compact active box $\mathcal B=[-2,2]^m$. The trial domain is
$$
             \mathcal M=[-1,1]^3\times\overline B^t,\qquad
              (\xi,\zeta)\in\mathcal M .
$$
Use precisely (8) there for $p^\circ=p^\circ(a,\xi)$ with $U_*=2\xi_1$, $V_*=2\xi_2$, $\Delta=\xi_3$. Use the other sending entries
$$
                           p_{\rm tail}=c+T\zeta                     \tag{2}
$$
with variable center $c\in\mathcal C=[-1,1]^h$ and a fixed $h\times t$ real matrix $T$ of full column rank. Fix also an invertible constant $t\times t$ matrix $Q$.

Let $D$ be a nonzero real polynomial in the active sending target which vanishes on all guard, branch, pole and scalar-separation exceptions in [TWO-WAY-READOUT §1](TWO-WAY-READOUT.md). The locus $D\ne0$ is called ordinary. It has finitely many unramified inverse branches locally, with the empty list permitted. An orbit in this test is the exchange orbit of a genuine **real ordered program**. A real point of the exchange quotient admitting only nonreal lifts does not qualify. Among all real unlabelled orbits over an ordinary $p$ take the one with the largest $U=H_6$ if any. At six products this takes the maximum **jointly** over A, B and C. The result is locally analytic in orbit coordinates by separation. Let $f$ denote the union of the sending charts, retaining only genuine regular inputs as in the reference.

Fix $A>0$. Before using the chosen orbit apply to each of its reassigned real numbers the operation
$$
                 C_p(v)=\frac{|D(p)|\,v}{\sqrt{D(p)^2+A^2v^2}} .   \tag{3}
$$
This is strictly increasing for ordinary $p$, and its absolute value is bounded by $|D(p)|/A$ uniformly in $v$. The list to which it is applied consists of $U,V,H_4,H_2,H_1$ and the nineteen suffix numbers in the ascending direction. In the descending direction use those five prefix numbers, the two shift vectors of the smaller mark and $\omega-1/\omega$. The two vectors in an exchanged pair are transformed entry by entry before forming their product. This respects the exchange. When $D(p)=0$, or when the ordinary real list is empty, take all reassigned numbers equal to zero. Call this the default assignment.

Use the sending head $p^\circ$ itself for the actual head in the reassignment formulas. Thus with $\bar U=C_p(U)$ and $\bar V=C_p(V)$, or their default values,
$$
 U'=\frac{\bar U}{\sqrt{1+\xi_1^2\bar U^2}},\qquad
 V'=\frac{\bar V}{\sqrt{1+\xi_2^2\bar V^2}},\qquad
 l=\frac{p_2-sU'}{s-1},\quad e=\frac{p_3-sV'}{s-1},\quad
 w=U'V'+\frac{p_5+(s-1)le}{s}.
$$
The new prefix uses $H'_6=U',H'_5=V',H'_3=w$ and the three remaining reassigned octic entries. Its quartic is $L'=X^4+lX^2+eX$. Impose the exact pivots (5) or (6) of the reference, using the reassigned suffix. Denote the $t$ unconstrained nonhead output rows by $Z$. Every resulting polynomial is a genuine receiving program, **including the default**. Indeed the new prefix is constructed directly, the extra mark spacing in the ascending formula is strictly positive, and all pivots have leading coefficient one. In particular zero reassigned numbers are allowed. At the default, $Z$ is independent of $c,\zeta$ for fixed $a,b',\xi$. In every case $Z$ is independent of $z'$.

The new coefficients and products are continuous throughout the trial domain. At ordinary values the real list is locally constant in cardinality, and when nonempty the maximizing orbit is locally unique. At $D=0$ the uniform bound after (3) applies to every reassigned entry, even at poles and switches. The construction is semialgebraic and is analytic on each ordinary region in the interior of the chosen local ordering. No continuation across singular values of a sending inverse is required.

## 2. Boundary rays

Put $\psi(v)=v/\sqrt{1+v^2}$, applied entrywise on vectors. Use
$$
 \begin{aligned}
 x&=\psi(U'-2\xi_1),\qquad v=\psi(V'-2\xi_2),\qquad
 \delta=2\psi(\xi_3),\\
 F&=(x,v,xv-\delta,\ Q\psi(Z-z')) .
 \end{aligned}                                                      \tag{4}
$$
Each of the first three entries is strictly inward on its corresponding faces as in §3 of the reference. If those entries vanish, the entire receiving head agrees with $a$, including for the default. Indeed $\xi_3=0$ and $U',V'$ equal the two trial values, so the solved quartic and octic triples coincide with the trial triples. All pivot rows already agree. Thus $F=0$ gives an exact receiving program after free final readouts.

An outward ray is a solution
$$
                |\zeta|=1,\quad \lambda>0,\qquad
              H=F-(0,0,0,\lambda\zeta)=0 .                        \tag{5}
$$
Call it actual if $D(p)\ne0$ and at least one real sending orbit exists. Only the actual rays will be counted in the test. At a simple ray use the sign of the determinant of $dH$ in the variables
$$
           \xi_1,\xi_2,\xi_3,\quad
           \text{positive tangent coordinates on }S^{t-1},\quad
           \lambda ,                                                \tag{6}
$$
in this order. The positive tangent basis $e_1,\ldots,e_{t-1}$ is the one for which $(\zeta,e_1,\ldots,e_{t-1})$ is positively oriented in $\mathbb R^t$. Write $\sigma(y,c)$ for the sum of these signs over all actual rays when finite and simple, including the value zero for the empty list.

We justify finiteness and simplicity for almost every $(y,c)$, with a semialgebraic exceptional set of smaller dimension. Parametrize the actual incidence by
$$
           p^\circ,\ \zeta,\ b',\ \lambda,\ c,\qquad |\zeta|=1 .
$$
These variables have dimension $3+(t-1)+b+1+h=m+h$. The assignment on an ordinary nonempty list is evaluated at $(p^\circ,c+T\zeta)$. The first three equations determine $\xi_3=0$ and the unique $\xi_1,\xi_2$ solving
$$
 \frac{\bar U}{\sqrt{1+\xi_1^2\bar U^2}}=2\xi_1,\qquad
 \frac{\bar V}{\sqrt{1+\xi_2^2\bar V^2}}=2\xi_2 .
$$
For each equation the signs of the solution and numerator agree when nonzero, and the derivative of left side minus right side is at most $-2$ at the solution. At zero numerator the solution is zero. These solutions lie strictly inside the indicated intervals. At fixed $\xi$ the head relation (8) of the reference is triangular from $a$ to $p^\circ$, with diagonal entries
$$
                      (s-1)/(k-1),\quad (s-1)/(k-1),\quad s/k .
$$
Recover $a$ by this change and finally set
$$
                z'=Z-\psi^{-1}(\lambda Q^{-1}\zeta).               \tag{7}
$$
The argument of every inverse must be in $(-1,1)$. Conversely these formulas give all actual rays. In these coordinates the equations are regular since one has solved the first three equations with nonzero pivots and the other $t$ using $z'$. Critical values of the projection to $(y,c)$ have smaller dimension by Sard's theorem and semialgebraicity. Over the remaining values its fibers are discrete semialgebraic sets, hence finite. Regularity of this projection is equivalent to invertibility of (6) by the kernel criterion on the incidence manifold. This argument also gives an implementation of the test that avoids any choice of real path through a discriminant.

## 3. The unique possible default ray and the signed law

At a default ray one necessarily has $\xi=0$. The required sending head is then
$$
 L_0(a)=
 \left(\frac{s-1}{k-1}a_2,\frac{s-1}{k-1}a_3,\
 \frac{s}{k}a_5+\frac{k-s}{k(k-1)^2}a_2a_3\right).                 \tag{8}
$$
Compute $Z_0(a,b')$ using the default numbers at $\xi=0$, regardless of whether default would be selected. Put
$$
  u_0=Q\psi(Z_0(a,b')-z'),\qquad \zeta_0=u_0/|u_0|,\qquad
  p_0(y,c)=(L_0(a),c+T\zeta_0).                                    \tag{9}
$$
If $u_0=0$ the receiving target has an exact real program already. This possibility occupies a lower-dimensional graph. Otherwise there is at most one default ray. It has $(\xi,\zeta,\lambda)=(0,\zeta_0,|u_0|)$, and occurs exactly when the default is used at $p_0$. The subset where $D(p_0)=0$ has smaller dimension, since the coordinates $(a,c)$ can vary the full sending input, with $b'$ and $Z_0-z'$ fixed. In particular the semialgebraic map in (9) is a submersion on $u_0\ne0$.

If $p_0$ is ordinary with empty real list, the default ray is simple with sign $+1$. The first three diagonal derivatives in (6) are $-2,-2,-2$. The last block in the remaining columns is
$$
                (-\lambda e_1,\ldots,-\lambda e_{t-1},-\zeta_0)
$$
and has negative determinant. Its product with the first block's determinant is positive. The use of a single default with $Z_0$ independent of $\zeta,c$ makes this calculation possible.

Call a pair $(y,c)$ good when $u_0\ne0$, $D(p_0)\ne0$, and all actual rays are finite in number and simple. This excludes a semialgebraic set of smaller dimension. At a good pair the following law holds whenever $y$ has no exact inverse in the receiving chart used here:
$$
                \boxed{\quad
                \sigma(y,c)=
                  {\bf1}\{p_0(y,c)\text{ has a real sending orbit}\}.
                       \quad}                                      \tag{10}
$$
The right side uses regular ordinary real programs in the specified sending charts. If $\sigma$ is different from both zero and one, the test already gives an exact receiver without checking the right side. More generally any disagreement in (10) gives one.

For the proof, consider $H$ on $\mathcal M\times[0,R]$ with $R>\|Q\|\sqrt t$. No zero can meet a face of the first three coordinates. At the top $\lambda=R$ the degree on $\mathcal M$ is $(-1)^q$. One may homotope the first three entries linearly to $-\xi$ and the last entries to $-R\zeta$, keeping the boundary zero-free by the strict face signs and the bound on $Q\psi$. At the bottom the degree is zero if the receiver has no solution, since the whole bottom has no zero. On the remaining boundary all zeros are the finitely many simple rays above.

Use the orientation $(\xi,\zeta,\lambda)$ of the product. The sum of local boundary indices of the restriction of $H$ is zero. This is degree additivity on the boundary of the product, or follows by mapping the closed oriented boundary to $\mathbb R^q$ and using that the image misses infinity. The top contributes $(-1)^q$ times its degree and the bottom contributes $(-1)^{q+1}$ times its degree. The spherical side has the **negative** of orientation (6), because its outward normal precedes the three $\xi$ directions. There are no corner zeros. Thus the sum of signs (6) over all rays equals one when the bottom has no zero. Subtract the unique possible default contribution to get (10).

## 4. What a positive receiving gap forces

Measure $d(y)$ as the distance in active coordinates to the closure of the receiving chart outputs. This function is $1$-Lipschitz. Use only C in the descending comparison and the ordered seven-product chart in the ascending one. If $d(y)>0$ the receiving hypothesis of (10) holds. Moreover every ray, including a default ray if present, satisfies
$$
                      \lambda\ge c_1\min(d(y),1) .                  \tag{11}
$$
Indeed the assigned receiving program has all head and pivot rows correct. Its remaining difference vector $Z-z'$ has norm at least $d(y)$. Since $\|\psi(w)\|\ge\|w\|/\sqrt{1+\|w\|^2}$, the least singular value of $Q$ gives (11).

Let $\mathcal P$ be a compact sending box containing all (9) for the given trial choices, enlarged by a fixed margin. On this box the distance to the regular real sending outputs is at most $C_0\mathcal E_{n_s}$ by (2) of [TWO-WAY-READOUT](TWO-WAY-READOUT.md). Consequently
$$
 \left.
 \begin{array}{l}
   d(y)>0,\quad (y,c)\text{ good},\\
   {\rm dist}(p_0,\{D=0\})>C_0\mathcal E_{n_s}
 \end{array}\right\}
       \quad\Longrightarrow\quad \sigma(y,c)=1 .                    \tag{12}
$$
In fact the ball of the stated distance consists of ordinary values. The number of real sending orbits is locally constant there. A real approximation within this ball forces the center to have a real orbit. The empty zero set is allowed with infinite distance. Only the chart approximation estimate uses the sending error, so the test itself asks for no approximation of a receiver by an inverse.

For comparison there is a direct measure bound. Write $G$ for any measurable subset of the receiving box on which $d(y)>0$. Up to a null set,
$$
 \begin{aligned}
 \operatorname{vol}_{m+h}\{(y,c)\in G\times\mathcal C:\sigma(y,c)\ne1\}
 \ \le\ C\,\operatorname{vol}_{3+h}
    \{p\in\mathcal P:D(p)\ne0,\ f^{-1}(p)(\mathbb R)=\varnothing\}
 \ \le\ C'\mathcal E_{n_s}.                                        \tag{13}
 \end{aligned}
$$
For the first inequality hold $b',z'$ fixed and change $(a,c)$ to $p_0$ in (9). It is one-to-one and its absolute Jacobian is the positive constant $(s/k)((s-1)/(k-1))^2$, irrespective of the derivatives of $\zeta_0$. The second inequality uses (12)'s ball argument. A bounded part of the zero set of a nonzero polynomial has tube volume $O(r)$ for radius $r\le1$. For an elementary proof start with its closure in a larger box, of volume zero. Add $[-r,r]$ in each successive coordinate direction. At every step the line sections have uniformly bounded numbers of components by semialgebraicity of the family in $r$ and the other coordinates. The length increase on each such line is at most twice $r$ times that bound. Apply Fubini, observing that the intermediate sets stay in a fixed bounded box. This also proves the assertion at zero sending error.

## 5. A common inradius and the error comparison

Take any nonempty finite list of trials of the given direction, sharing the center variable $c$. The choices $D,A,T,Q$ may differ. One may also independently permute receiving coordinates of equal status and change smooth exchange-invariant assignments of the suffix numbers, provided the construction stays continuous and semialgebraic, the ordinary assignments are smooth with the same head formulas, the default is independent of $\zeta,c$, every resulting chart is genuine, and the dependence on target rows in §1 is retained. The stated assignments alone suffice. For a list with several receiving assignments we use the distance to the closure of their union, so (11) applies to each.

For $0<r<1$ let $\mathcal D_r$ consist of pairs in the interior of $\mathcal B\times\mathcal C$ which are good for every trial and satisfy in **all** trials
$$
   \sigma(y,c)=1,\qquad
         \lambda\ge r\quad\text{at every actual ray}.               \tag{14}
$$
Define $\mathcal R$ as the supremum of $0$ and of those $r$ for which $\mathcal D_r$ contains an open Euclidean ball of radius $r$ in the full $(m+h)$-dimensional space. This is a semialgebraic test. The finite fibers in §2 have uniformly bounded cardinality by semialgebraic uniform finiteness. The conditions of being good and of having a given signed count therefore use only finitely many real quantifiers. Testing (14) requires no computation of $\mathcal E_{n_s}$ or $\mathcal E_{n_k}$.

For completeness, suppose the full receiving error $E=\mathcal E_{n_k}$ is positive. Apply the normalization of [SEVEN-COMPETITION §4](SEVEN-COMPETITION.md) as in [TWO-WAY-READOUT §5](TWO-WAY-READOUT.md). A worst unit polynomial has leading coefficient of magnitude at least $E$ and next coefficient $O(\sqrt{|p_{n_k}|})$ by [WORST-ERROR](WORST-ERROR.md) and [BOUNDARY-AXES](BOUNDARY-AXES.md). After choosing its sign and using the substitution $X\mapsto A_0 X/\sqrt{|p_{n_k}|}$ with $A_0$ a sufficiently large fixed constant, monic centering gives a target a fixed positive distance from the boundary of $\mathcal B$. The inverse change after removing the free rows $0,1,2$ costs at most $C|p_{n_k}|^{-(n_k-5)/2}$ in coefficient norm. The chart outputs can also restore the missing fourth row. Thus there is a ball in the interior of $\mathcal B$ of radius
$$
                      R_0=c_2 E^{(n_k-3)/2}
$$
on which $d(y)\ge R_0$, by taking $c_2$ sufficiently small and using the Lipschitz bound. In particular all $u_0$ in (9) are nonzero there. Take the product with an interior ball of the same radius about the origin of $\mathcal C$.

We give the uniform separation argument needed for the **linear** sending-error term in (1). For the finite list take the union of all nongood sets in the interior box. Its closure lies in a fixed proper algebraic set $\mathcal Z$ in the ambient $(y,c)$ space by semialgebraic dimension. Include the boundary of the box as well. There is a ball of radius $\gamma R_0$ inside the displayed product of balls on which
$$
                  {\rm dist}((y,c),\mathcal Z)\ge\gamma R_0         \tag{15}
$$
for some fixed $\gamma>0$. Indeed pull back the nonzero defining polynomial to a unit ball inside the product, divide by its supremum norm there, and use the uniform gradient bound on that finite-dimensional polynomial space. A point of maximum modulus yields a smaller ball of fixed radius separated from the zeros, moving its center slightly inward if necessary.

At each point of this ball the distance of **each** $p_0(y,c)$ to its own zero set $\{D=0\}$ is at least $c_3 R_0$. Here a uniform forward Lipschitz bound for the angle $\zeta_0$ would be unjustified. Instead, given a nearby change of $p_0$ of norm $u$, vary $a$ by the inverse of $L_0$ in (8), keeping $b'$ and $Z_0(a,b')-z'$ fixed. This adjusts $z'$ by $O(u)$, because the default rows are smooth with bounded derivatives on the compact enlarged box. Then $\zeta_0$ is unchanged, so varying $c$ by just the desired tail increment realizes the new $p_0$. The change of $(y,c)$ is $O(u)$ independently of how small $|u_0|$ was. If $u<c_3R_0$ with $c_3$ sufficiently small, the modified point is in the interior of the box and still avoids $\mathcal Z$ by (15), so cannot have $D(p_0)=0$. This proves the required distance for all trials simultaneously.

If $C_0\mathcal E_{n_s}\ge c_3R_0$ we already have (1). Otherwise (12) gives $\sigma=1$ for every trial on this whole smaller ball. Equation (11) gives $\lambda\ge c_4R_0$ for all their actual rays. Taking $r$ to be a sufficiently small fixed multiple of $R_0$ proves $\mathcal R\ge r$, and hence (1).

In particular at zero sending error a positive receiving gap forces (14) for almost every center over almost every receiving target in the ball just constructed, for one common positive $r$. A failure of simultaneous index one on a dense set of good pairs alone is enough to rule this out. No converse is claimed. For instance, if the reassigned numbers are all strongly suppressed by taking $A$ large, then for fixed $(y,c)$ with $u_0\ne0$ the entire continuous family (4) approaches the default family uniformly. The default has no zero at such a target. Thus even a target with a regular receiving inverse can have index one for this test when its $p_0$ has a real ordinary sending orbit. Such pairs exist by openness of regular image points, the submersion (8) in the head and the ability to choose $T,c$ and small dilations on both sides. An explicit open-set argument is given below.

## 6. Why a positive count does not certify a gap

Choose a regular real sending target in the indicated joint charts and a regular real receiving target in the assigned chart. Input dilation puts both in the interior of the small active boxes. The projection of each regular image onto its three head entries is a neighborhood of the projected point. To ensure overlap after (8), use regular points near the centered binomials $X^{n_i}+X^3$ from [ALL-LINES](ALL-LINES.md). Both binomials have zero head, and after dilation their active entries can be taken arbitrarily small. Perturb the sending point within this open image to an ordinary target $p$, then prescribe $a=L_0^{-1}(p^\circ)$ in the receiving open image. Vary the free receiving target rows there to ensure $u_0\ne0$. With $T$ sufficiently small of full column rank, take $c=p_{\rm tail}-T\zeta_0$ inside $\mathcal C$. Then $p_0=p$. These strict open conditions persist on an open neighborhood of the pair. For large fixed $A$, compactness gives a smaller open neighborhood on which (4) has no zero, even though every target there has a regular receiving inverse. For almost every such pair the index law obtained by applying the same top and bottom degree argument gives $\sigma=1$ since the selected assignments avoid a zero and $p_0$ is ordinary and attainable. Thus the simultaneous tests in (1) are genuine extra requirements on the trials.

## 7. Simultaneous use of all three receiving charts at six

The descending test need not be restricted to C. Here are two alternative receiving assignments with the same $q=17$, $t=14$ and $b=10$. All three may be included in a single family. Work with $s=4,k=3$. Take the two shift vectors $S_1,S_2$ of the smaller seven-product mark. Replace them by the mean and the half difference, coding the latter up to sign by the four numbers
$$
             j_1^2-j_1^{-2},\quad j_1j_2,\quad j_1j_3,\quad j_1j_4,
       \qquad (j_1,j_2,j_3,j_4)=(S_1-S_2)/2 .
$$
Here the first shift entry is the octic coefficient. Include $j_1=0$ for either mark among the exceptional images in $D$ before applying (3). This condition is proper since the two original shift vectors are freely chosen. Compress the four mean entries, the four coded entries and $\omega-1/\omega$ by (3). Call these lists $\beta,\gamma,\tau$. Keep $H',L',T'$ of §1 for the B assignment.

**B.** Use
$$
              Y'=(M D'+I)P_0+w',\quad
              M=T'+[\beta]_{H',X^4,X^2,X},\quad
              D'\in H'+\langle X^4,X^2,X\rangle .
$$
The shifts of $P_0-T'$ at $H',X^4,X,1$ are $\gamma$, with its $X^2$ shift to be solved. Take $I\in\langle T',H',X^4,X^2,X\rangle$ with $I_{H'}=\tau$. Impose the following rows in order:
$$
\begin{array}{c|l}
    28,26,25&D'_{X^4},D'_{X^2},D'_X\\
    24&I_{T'}\\
    22&(P_0)_{X^2}\\
    16,14,13&I_{X^4},I_{X^2},I_X\\
    12,8&w'_{T'},w'_{H'} .
\end{array}
$$
Every pivot is one. In particular the late $X^2$ shift of $P_0$ has initial degree 22 and does not affect 24. The head remains $3[H']+2[L']$.

**A.** First form the desired receiving triple $a'=3[H']+2[L']$. Use a separate quartic $L_A=X^4+\gamma_4 X^2+\tau X$. Choose $\phi=X^4+dX^2+eX$ by
$$
                    d=a'_2/2-U'-\gamma_4,\qquad
                    e=a'_3/2-V'-\tau .
$$
Keep all octic entries of $H'$ except for
$$
                  (H_A)_3=U'V'+a'_5/2+\gamma_4\tau+de .
$$
Then $2([H_A]+[L_A]+[\phi])=a'$. The intermediate $H',L'$ were only used to determine coefficients. Construct $H_A,T_A=H_A L_A$ by the four-product prefix. Set
$$
 \begin{aligned}
     M&=T_A+[\beta]_{H_A,X^4,X^2,X},\\
     Y'&=(\phi M+C+K)(\phi M+C-K)+w',\\
     C&\in\langle T_A,H_A,X^4,X^2,X,1\rangle,\qquad
     K\in\langle T_A,H_A,X^4,X^2,X\rangle,\\
     K_{T_A}&=\gamma_1+\sqrt{1+\gamma_1^2}>0,\qquad
     K_{H_A}=\gamma_2,\quad K_{X^4}=\gamma_3 .
 \end{aligned}
$$
This is a genuine A program. The equal constants of the two terminal operands are allowed, or one can shift them oppositely and alter the final readout in the old space. The reduction to $(\phi M+C)^2-K^2$ is only an identity for setting pivots and costs no extra product. Solve
$$
\begin{array}{c|l}
  28,24,20,18,17,16 & C_{T_A},C_{H_A},C_{X^4},C_{X^2},C_X,C_1\\
  14,13 & K_{X^2},K_X\\
  12,8 & w'_{T_A},w'_{H_A}.
\end{array}
$$
The first six pivots are $2$ because the initial degree of $\phi M$ is 16 and all shifts are of degree at most 12. In the next two the pivot is $-2K_{T_A}$, and the last two are one. These pivots are nonzero at every assigned value, including at the default where $K_{T_A}=1$. The A chart therefore obeys the same head and dimension calculation without imposing a false common identity on its original prefix.

All three descending assignments use the same three head equations (4). Each uses its own decomposition $y=(a,b',z')$ by an ordinary permutation of the nonhead coordinates. In a family one can take $d(y)$ to be the distance to the union of the three active receiving chart closures. The full receiving error controls this distance at worst targets in precisely the direction used in §5, since each of these closures comes from genuine programs.

## 8. A common reference target and a pointwise comparison without errors

There is a useful strengthening of (10) and (1). Fix the direction and finitely many trials, possibly including all of §7 in descent. In each trial replace (2) by
$$
                   p_{\rm tail}=\alpha+T(\zeta-\zeta_0(y))          \tag{16}
$$
with the same $\alpha\in[-1,1]^h$ in every trial. Each trial uses its own $\zeta_0(y)$ from (9). If its $u_0=0$ the corresponding target is already attained. Otherwise (16) amounts, at this $y$, to $c=\alpha-T\zeta_0(y)$. The arguments for fixed $c$ apply without change. The proof of generic simplicity also holds, since $(y,\alpha)\mapsto(y,c)$ is a smooth semialgebraic diffeomorphism where defined. In applying that argument one simply allows a larger compact range of centers on the original side. All default reference targets are now **the same**
$$
                             p_0=(L_0(a),\alpha).
$$
For every pair good in all trials, a receiver without an exact inverse in the whole family forces
$$
          \sigma_1(y,\alpha)=\dots=\sigma_\ell(y,\alpha)
                          ={\bf1}\{p_0\text{ has a real sending orbit}\}.
                                                                    \tag{17}
$$
Use a common exceptional polynomial or include all guards in every trial. A disagreement between two of the finite signed sums alone implies a genuine receiving program, even if the sending error is positive. Moreover (17) shows that on an open receiving gap the common count is independent of every nonhead receiving coefficient at fixed $(a,\alpha)$, wherever the good pairs are defined.

For (1) one can use this synchronized family instead, defining $\mathcal R$ in $(y,\alpha)$ by (14). The uniform separation argument (15) becomes immediate since a small change of $p_0$ is lifted by changing only $a,\alpha$ with uniformly bounded cost on the box. Formula (13) likewise holds with $\alpha$ in place of $c$. If the receiving error is positive and the sending error is zero then, for almost every receiving target in the normalized worst ball, the index equals one for almost every $\alpha$ simultaneously in every trial. All these statements use only boundary solutions at genuine ordinary sending programs. They give no assumption of a common sending inverse across distinct trials.

## 9. Independent arithmetic checks

The short standard-library script [boundary_index_67.py](boundary_index_67.py) checks twelve rational instances of all four receiving constructions, including each leading pivot and the vanishing of every higher coefficient under a displacement, the common triples, both formulas for the default head, and the two orientation sign products. See the [local replay](boundary-index-67-replay.txt). These arithmetic checks supplement the degree and projection arguments above.

For the limitation of synchronized versions see
[the moving-scale audit](SCALED-INDEX-67.md). The independent
reference neighborhoods there can replace the sending-error
hypothesis. With unrestricted planes, scales and orbit ranks
the disagreement test recovers the receiving cone itself.
