# A five-condition linear slice with full real error control

Let $n=32,44,56$ with the corresponding budgets $6,7,8$ and full real same-degree cones $K_n$. Use Euclidean coefficient norm and let $\mathcal E_n$ be the worst unit-sphere distance to $K_n$. Write $m=n-3$. Fix
$$
       B>0,\qquad A>\frac m4\binom n3^{1/m} B^{(m-1)/m}.
$$
Consider the linear space
$$
 \Sigma_n(A,B)=
  \{P\in\Pi_n:P_0=P_1=P_2=0,\ P_3=B P_n,\ P_4=A P_n\},
 \qquad P_j=[X^j]P .
$$
Denote the worst distance on its unit sphere to the **whole** $K_n$ by $e_\Sigma$. Then
$$
         e_\Sigma\le\mathcal E_n\le C(n,A,B)e_\Sigma^{\,2/(n-3)} .
                                                                    \tag{1}
$$
Every polynomial of degree $n$, except a shifted scaled monomial modulo $\Pi_2$, can be put in the monic slice by a free invertible affine input change with positive scale, a nonzero output scaling and addition of a quadratic. The exceptional polynomials are in $K_n$ by the monomial chains. The proof makes no assumption on any quartic readout or the choice of a dominant history. In particular it works for the entire degree-56 union.

## 1. A real crossing with uniform bounds

Center and make the input monic. Denote it by $P$. Suppress the terms of degree at most two. If
$$
        R=\max_{3\le j\le n-2}|P_j|^{1/(n-j)}
$$
is nonzero, use $Q(X)=R^{-n}P(RX)$. These $Q$ form a compact set with maximum displayed scale one. None is a shifted monomial modulo $\Pi_2$, since the missing next coefficient would force the shift to vanish.

For each $Q$ put $f(t)=Q'''(t)/6$. This is an odd-degree polynomial with degree $m$ and positive leading coefficient $a=\binom n3$. Write $r$ for its largest real root. Its multiplicity $l$ is less than $m$, since otherwise $Q$ would be a shifted monomial modulo $\Pi_2$. On $t>r$ one has $f(t)>0$, with
$$
 \lim_{t\downarrow r}\frac{f'(t)}{4 f(t)^{(m-1)/m}}=+\infty,
 \qquad
 \lim_{t\to+\infty}\frac{f'(t)}{4 f(t)^{(m-1)/m}}
                              =\frac m4 a^{1/m}.
$$
The first limit holds also for multiple roots. Indeed write $f(t)=(t-r)^l g(t)$ with $g(r)>0$. The leading positive term in this ratio has exponent $l/m-1<0$.

Choose two points to the right of $r$ giving strict opposite signs after subtracting $A/B^{(m-1)/m}$ from the displayed ratio. On the whole compact interval between them the polynomial is strictly positive. These facts persist on a neighborhood in the compact set of $Q$, with the same interval and a uniform positive lower bound for $f$. A finite subcover gives, for every $Q$, a solution $t$ with
$$
            d=(f(t)/B)^{1/m},\qquad
            |t|+d+d^{-1}\le C_0(n,A,B),\qquad
            f'(t)/(4d^{m-1})=A .
$$
Consequently $d^{-n}Q(t+dX)$ after deleting $\Pi_2$ is monic in the slice and has uniformly bounded norm. No selection of the root as a continuous function of $Q$ is needed.

## 2. Return to the unit sphere

If $\mathcal E_n>0$ take a worst unit polynomial $p$, oriented with leading coefficient $c>0$. Then $c\ge\mathcal E_n$ by the degree-drop hyperplane. Also $|p_{n-1}|\le C_1\sqrt c$ by [BOUNDARY-AXES](BOUNDARY-AXES.md). Indeed a larger next entry relative to $\sqrt c$ would give the regular degree-drop inequalities there, since $|p_j|\le1$ and $c\le1$. Write $u=p_{n-1}/(nc)$.

The centered monic polynomial $p(X-u)/c$ has $R\le C_2 c^{-1/2}$. To see this, put $t=c^{-1/2}$. The coefficients of $p(tX)/(ct^n)$ are bounded, since the next one is bounded by the preceding estimate and each lower drop $j\ge2$ is bounded by $c^{j/2-1}\le1$. Its centering translation $-u/t$ is bounded. This proves the claim about $R$, with $R>0$ since the exceptional case is already attainable.

The actual input change from §1 has the form $X\mapsto a_0+d_0 X$, where
$$
       a_0=-u+Rt,\qquad d_0=Rd,\qquad
             |a_0|+d_0\le C_3 c^{-1/2} .
$$
Here $t,d$ are the bounded pair selected in §1. Hence
$$
     z=\operatorname{pr}_{\ge3}\frac{p(a_0+d_0 X)}{c\,d_0^n}
      \quad\text{lies in }\Sigma_n(A,B),\quad \|z\|\le C_4 .
$$
Approximate $z$ within $C_4e_\Sigma$ by a member of $K_n$. Undo the input change and output scale and restore the low quadratic exactly. A coefficient discrepancy of degree $i$ contributes to a degree $j\ge3$ with multiplier
$$
               c\binom ij d_0^{n-i}(-a_0)^{i-j}\qquad (i\ge j).
$$
Its modulus is at most $C_5 c^{1-(n-3)/2}$. In particular no inverse power of $R$ is needed even if $R$ is very small. Summation gives $\mathcal E_n\le C_6 c^{-(n-5)/2} e_\Sigma$, proving (1).

The same argument gives a comparison if the error on the slice allows only approximants belonging to the slice, with that possibly larger error on the right. It does not assert that intersecting a dense family of actual outputs with the slice always gives a dense family on the slice.

## 3. A simultaneous product choice for all three degrees

At every degree take
$$
                 B_n=1,\qquad A_n=n-3.
$$
These constants satisfy the strict inequality in §1 since $\binom n3<4^{n-3}$. Write $\Sigma_n$ for the resulting slice. In monic coordinates it consists exactly of
$$
               X^3(1+X)^{n-3}+X^5 V,\qquad V\in\Pi_{n-6}.
$$
Let $r<n$ be two such degrees and put $k=n-r$. Any monic polynomial $D$ of degree $k$ with $D_0=1,\ D_1=k$ takes $\Sigma_r$ into $\Sigma_n$ by multiplication. Moreover there is the linear direct sum
$$
                     \Sigma_n=D\Sigma_r\ \oplus\ X^5\Pi_{k-1}.       \tag{2}
$$
Indeed the two subspaces lie in $\Sigma_n$. Every nonzero $x\in\Sigma_r$ has degree at least five, so $Dx$ has degree at least $k+5$. The other space ends at $k+4$. This proves disjointness and the dimensions add up. In particular the exact monic splitting at $k=12$ has the remainder in rows $5,\ldots,16$. The two splittings compose with the same $D=(1+X)^{12}$.

There is a useful exact link with the normalized derivative $\mathcal D=(r!/n!)\partial_X^k$. For $D=(1+X)^k$ define the invertible operator
$$
       J_{r,n}=\frac{r!}{n!}
                \prod_{j=1}^k\big((X+1)\partial_X+j\big).
$$
Then
$$
       \mathcal D\big((1+X)^k x+X^5 R\big)
               = J_{r,n}x+\mathcal D(X^5 R),\qquad
          \mathcal D(X^5\Pi_{k-1})=\Pi_4 .                          \tag{3}
$$
The identity follows on the basis $(X+1)^i$, where the multipliers are $(r!/n!)(i+k)!/i!$. The last statement holds since $k\ge5$ and differentiation reaches each monomial of degree zero through four from degree $k$ through $k+4$. The kernel on this remainder space is $X^5\Pi_{k-6}$. Also
$$
                    \Pi_r=J_{r,n}\Sigma_r\ \oplus\ \Pi_4 .
$$
Indeed $J_{r,n}$ preserves degree. Thus the 12-dimensional free remainder in either adjacent step supplies exactly the five lower rows of the derivative and has seven independent directions invisible to differentiation.

Formulas (2)–(3) are polynomial identities, with no claim that the lower program supplies the factor or the remainder, or that $J_{r,n}$ preserves its cost. They locate the difference between a pure derivative comparison and a multiplication comparison on the slices.

## 4. Real programs and the low five-row map

For the rest of this note extend the simultaneous choice to
$$
      B_j=1,\qquad A_j=\lambda(j-3),\qquad \lambda\ge1
$$
at each degree $j$. Denote the corresponding slice by $\Sigma_j^\lambda$. The direct sum (2) continues to hold with $D_0=1,D_1=k\lambda$ by exactly the same argument. In particular at $k=12$ the choice $D=(1+X)^{12}$ in §3 corresponds to $\lambda=1$.

Let $x$ be monic of degree $r=32$ or $44$, with central shift $b=x_{r-1}/r$ in ordinary coefficients. We use a given real lower program with common first four spaces of the standard form
$$
 \begin{aligned}
    E_b&=\Pi_2+\langle(X+b)^4\rangle,\qquad V_8=E_b+\langle H\rangle,\\
    V&=V_8+\langle T\rangle ,
 \end{aligned}                                                       \tag{4}
$$
where $H,T$ are monic of degrees 8 and 12 with next coefficients $8b,12b$. The spaces, including the quadratic, are literally available by four products. This holds after translation in the dominant ordered charts A, B, C at six products and the two-mark history at seven. It also holds for the seventh product obtained by the extension from six below. An arbitrary exceptional history may lack these spaces. Define
$$
           \chi_b(H)=[X^3]H-4b[X^4]H .
$$
The projection of $V_8$ to degrees zero through four is invertible exactly when $\chi_b(H)\ne0$.

For any such monic $x$ in the sense of (4), other than a shifted monomial modulo $\Pi_2$, the input change in §1 can be selected to give a monic representative in $\Sigma_r^\lambda$ with this additional guard, using one of just $\lambda=1,2,\ldots,6$. Indeed the scalar equation for $t$ has distinct right sides in the six tests. Consequently the six resulting translations before the final dilation are all distinct in the original variable as well. If the original translation by $t'$ is used, the exceptional expression is
$$
       [X^3]H(X+t')-4(b+t')[X^4]H(X+t').
$$
As a polynomial in $t'$ it has degree five with leading coefficient $\binom83-4\binom84=-224$. A further nonzero input dilation, with leading normalization, only multiplies this expression by a nonzero scalar. Thus at least one representative has the desired guard. The uniformity of §1 holds simultaneously for a fixed finite list of $\lambda$ by taking the worst constants. If a common parameter is required for several independent programs, $5l+1$ distinct choices suffice for $l$ programs by the same count.

## 5. Actual products with prescribed free derivative entries

Take $r=32$ or $44$, $n=r+12$, and a monic $x\in\Sigma_r^\lambda$ computed as in (4). Choose any monic $D\in V$ with $D_0=1,D_1=12\lambda$. There are three independent parameters for this choice, since $1,X\in V_8$. Put
$$
      S_D=(V+D E_b)\cap X^5\Pi_{11},\qquad
      J_D x=\mathcal D(Dx),\qquad \mathcal D=(r!/n!)\partial_X^{12}.
$$
Then
$$
        Dx+w\in\Sigma_n^\lambda\cap K_n
                          \qquad(w\in S_D) .                        \tag{5}
$$
These outputs use **one actual additional product**. For $w=v+D u$, $u\in E_b,\ v\in V$, multiply $D(x+u)$ and add $v$. The normalized derivative of (5) is $J_Dx+\mathcal D w$, and both $J_Dx$ and the output in (5) have central shift $b$. The linear map $J_D$ preserves degree and is invertible, with the same top diagonal as $J_{r,n}$ in §3.

The space $V+D E_b$ has dimension nine, since only the constant input of $D E_b$ yields degree at most twelve. Its projection onto the first five ordinary rows always has rank five. Indeed $E_b$ already has rank four there, annihilated by the contrast $\chi_b$. On $D(X^4+4bX^3)$ the contrast is $-16b^2D_1$, nonzero if $b\ne0$. At $b=0$ use $DX^2$, with contrast $D_1$. Thus $S_D$ has dimension four. Also
$$
              \mathcal D S_D\subseteq E_b .
$$
The only possible high pair at degrees 16 and 15 in $V+D E_b$ comes from $D(X+b)^4$ with next coefficient $16b$, which becomes a next-to-leading ratio $4b$ after twelve differentiations. A member of $S_D$ of degree less than twelve belongs to $V_8$ and has no terms below degree five. It is zero if $\chi_b(H)\ne0$. Consequently under that guard the map $\mathcal D:S_D\to E_b$ is an isomorphism. All four lower free entries of $J_Dx$, in this tilted coordinate system, can be prescribed independently, even though the construction need not supply a lower program for $J_Dx$.

At fixed $x$ the three divisor parameters and the four remainder parameters give distinct upper outputs. In fact $D=[(Dx+w)/x]_+$ by ordinary division. Thus (5) gives a seven-dimensional family for each guarded input. Even when $x$ varies, this particular construction with a fixed $\lambda$ has at most $r-5+7=n-10$ monic dimensions, five short of a full upper slice. For this dimension count one can work with the lower program chart itself since the normalized low rows impose five independent equations via the available $V_8$ readout on the guard. In the usual terminal charts these shifts are actual independent parameters, since old readouts can be absorbed into constants of the last operands when necessary.

There is a two-step version with the same $V,D,b$ at degrees 32, 44 and 56. It is
$$
                  Y=Dx+w,\qquad N=DY+w',\qquad w,w'\in S_D .
$$
Each step uses one further product. Write $\mathcal D_{a,j}=(a!/j!)\partial_X^{j-a}$. The two maps
$$
         w\longmapsto\mathcal D_{32,56}(Dw),\qquad
         w'\longmapsto\mathcal D_{44,56}w'
$$
are isomorphisms onto $E_b$ under the guard. For the first, degrees 28 and 27 have next-to-leading ratio $28b$ when present, and degree below 24 requires $\deg w<12$. Also $\mathcal D_{32,56}w'=0$. Therefore the two free corrections
$$
  \mathcal D_{32,56} N-\mathcal D_{32,56}(D^2x),\qquad
  \mathcal D_{44,56} N-\mathcal D_{44,56}(DY)
$$
can be prescribed independently in $E_b$. The first determines $w$ and the second determines $w'$.

## 6. All twelve additional parameters in the extension from seven

Keep $\chi_b(H)\ne0$. At seven let the space before the final product be
$$
            W=V+\langle F,G\rangle,\qquad \deg F=24,\quad\deg G=20 .
$$
Here $F,G$ are monic, obtained by the two genuine marks of [CUBIC-LINE](CUBIC-LINE.md) with distinct positions, modulo $V$. In the centered variable $X+b$ these marks are products of shifted twelves. Their difference divided by its degree-twenty coefficient supplies $G$ modulo $V$. In particular $W$ is available before the final seven-product output $x$. For every monic $D\in V$ one has
$$
             \pi_D W\subseteq V,\qquad \rho_D V=V_8 .              \tag{6}
$$
Indeed for a mark $(D+C)(D+C')$ the quotient is $D+C+C'+\pi_D(CC')$ with $C,C'\in V_8$. The last term lies in $E_b$, because in the centered variable the product has degree at most 16 and no term at degree 15. The second assertion follows by subtracting multiples of $D$.

For each **fixed** monic lower $x\in\Sigma_{44}^\lambda$ with this real program, use parameters
$$
       D\in V\ \text{monic of degree 12},\qquad u\in V_8,\qquad
                      a_1,a_2\in\mathbb R .
$$
The counts are $5+5+2=12$. Choose $v\in V_8$ by the unique low five-row solve giving
$$
          N=D(x+u)+a_1\rho_D F+a_2\rho_D G+v
                                   \ \in\ \Sigma_{56}^\lambda .     \tag{7}
$$
In (7) the two low divisor rows are now free, since $v$ makes the required adjustment. The output is genuine. Use $D$ times the available readout $x+u-\pi_D(a_1F+a_2G)$ and add $a_1F+a_2G+v$. Only the single multiplication by $D$ is used. All other operations in this expression are linear readouts.

If the two columns $\rho_D F,\rho_D G$ are independent modulo $V_8$, (7) has rank twelve. In its differential $\dot D\,x$ has degree at least 44 for $\dot D\ne0$ while all other terms have degree at most twenty. Then ordinary quotient recovers $\dot u$ and the two columns recover $\dot a_1,\dot a_2$. The same argument proves injectivity. This column condition is a genuine open guard. For example with $D=T$ in centered coordinates choose marks $(D+H)^2$ and $(D+H)(D+X^2)$. Their remainders modulo $V_8$ have independent rows 11 and 10 because the first has row 11 equal to $h=\operatorname{res}(H/L)\ne0$ and the second has row 11 zero and row 10 one. Indeed $\rho_D(H^2)=H(H-L[H/L]_+)$, and the cubic coefficient of the factor in parentheses is $h$. These examples can also be taken with $\chi_0(H)\ne0$. Nonvanishing persists after passing to the basis $F,G$. A low adjustment of $x$ to the required slice uses just $V_8$ and does not change either mark.

Conversely consider an ordinary history-39 upper program on this slice with the indicated lower chart, divisor and low guard. It has the form $N=D z+w_0$ with an actual seven-product readout $z$ and $w_0\in W$. The quotient $q=\pi_D N=z+\pi_D w_0$ is an actual readout by (6). Solve uniquely for $u\in V_8$ so that $x=q-u$ is in $\Sigma_{44}^\lambda$. The residue of $w_0$ is a combination of the two displayed columns and $V_8$. This proves (7) including the actual lower and upper readings. It proves coverage of the guarded history. Whether it supplies every $N$ remains open.

## 7. Why a literal extension of the six-product output falls short

For each of A, B, C, let $P$ denote the additional fifth product. Then $W=V+\langle P\rangle$ has just one extra column. Formula (6) continues to hold. In A, $P$ is a shifted twelve times a quartic, in B a shifted twelve times a shifted eight, and in C a pair of shifted twelves. Dividing by $D$ leaves as quotient the smaller factor plus the quotient of the product of two shifts, which lies in $E_b$. The argument for (7) therefore gives at most $5+5+1=11$ parameters beyond the fixed guarded six-product point. This is one short of the dimension needed for a full upper slice. At a general lower target there is no ambiguity from infinitely many normalized lower programs.

The dimension loss also holds before imposing any slice or low guard, for the ordinary lower charts. Indeed the ordered monic uncentered lower chart has $r$ parameters. A further monic twelve in $V$ costs five parameters. The upper readout modulo the lower output is in $W$, of dimension seven at six products. Its coefficient of $D$ can be absorbed in the constant of the lower output by changing that readout. This removes one parameter, giving $32+5+7-1=43$ monic dimensions in degree 44. This is the literal $(32,12)$ continuation. It is not the dominant seven-product history. At seven the parallel count is $44+5+8-1=56$, consistent with the dominant extension.

For clarity, imposing the slice cannot turn a lower-dimensional monic image invariant under affine input changes and quadratic readouts into a full slice. The three free low variations and the translation and dilation derivatives are transverse to the slice at its general point. On rows 3 and 4 the last two derivatives give columns $(4A_j,5P_5)$ and $((j-3)B_j,(j-4)A_j)$ at a monic point of degree $j$. The determinant is nonzero for general $P_5$. A relatively open slice of such an image would yield a full-dimensional image by the inverse function theorem. The same argument applies to the lower exceptional target set where normalized inverse fibers fail to be finite, using the intrinsic affine and readout invariance or the ordinary chart coordinates restored by those operations.

## 8. Removing the lower readout before taking any inverse

At degree 56 let a monic skew-slice target $N$ be given, with central shift $b=N_{55}/56$. Any compatible $D$ in (7) is a monic twelve with central shift $b$, so there are eleven trial coordinates for it. In the centered variable $X+b$, let $[Q]$ denote the three logarithmic drops $2,3,5$ of a centered monic polynomial $Q$. Explicitly these equal $q_2,q_3,q_5-q_2q_3$ with $q_i$ the descending coefficients after centering.

The candidate octic space is known without taking any inverse. Define the centered monic octic $H_*$ modulo $E_b$ by
$$
                       [H_*]=[N]-4[D].
$$
This means that only the three entries in degrees $6,5,3$ need to be fixed in the centered variable. Put $V_{8,*}=E_b+\langle H_*\rangle$. At any actual solution these prescriptions are forced, since $[N]=5[H]+4[L]$ and $[D]=[H]+[L]$ by the head formulas in [HEAD-CORRECTIONS](HEAD-CORRECTIONS.md). The guard $\chi_b(H_*)\ne0$ is computable and is independent of the representative. On this open set compute
$$
      q=\pi_D N,\qquad
      x=x_N(D)=q-u,\qquad
      u\in V_{8,*},\quad x\in\Sigma_{44}^\lambda .
$$
The low five-row solve is unique and rational. Also
$$
                         D=[N/x]_+ ,
$$
because $\deg(N-Dx)\le20$. This is a left inverse on the whole trial set, so $D\mapsto x_N(D)$ is an injective immersion there.

A guarded solution of (7) exists exactly when for some trial $D$ the corresponding $x_N(D)$ has a true lower inverse of the specified chart such that
$$
      D\in V,\qquad
      \rho_D N\in V_8+\langle\rho_D F,\rho_D G\rangle .             \tag{8}
$$
In fact $D\in V$ and the heads of $q$ imply $[H]=[x]-3[D]=[N]-4[D]$, and hence $V_8=V_{8,*}$. Thus the already calculated $u$ works. The residue condition gives the remaining coefficients in (7), with the required $v$ precisely the one from the low solve. Necessity follows by ordinary division of (7).

In particular the count of twelve free auxiliary coordinates describes full-dimensional incidence in the receiving problem. It does not make the last conditions in (8) automatic when the lower cone is full. They still select the actual lower inverse, beyond the membership of its output in the lower cone. This is the same compatibility issue as in [SEVEN-COMPETITION](SEVEN-COMPETITION.md), expressed using only skew-normalized lower targets.

## 9. Seven remainder coordinates suffice in both adjacent derivative comparisons

Use $n=r+12$, $r=32$ or 44. Let $K_r^*$ be the closure of the regular outputs of the dominant lower charts (A, B, C together at 32). Put $\mathcal D=(r!/n!)\partial_X^{12}$, and use the right inverse $\mathcal I$ whose coefficients below degree 12 vanish. Fix any $\lambda\ge1$.

The entire inclusion $\mathcal D^{-1}(K_r^*)\subseteq K_n$ is equivalent to
$$
     \mathcal I x+X^3+\lambda(n-3)X^4+X^5R\ \in K_n
       \quad(x\text{ any regular monic lower output},\
                                      R\in\Pi_6).                   \tag{9}
$$
It suffices in (9) to impose fixed sufficiently large bounds on $\|x\|,\|R\|$, depending only on $n,\lambda$. This second assertion is special to the bounded normalization in §1.

Indeed the displayed primitives are exactly the monic slice above $x$. Given any monic primitive of a regular lower target, apply §1, handling the shifted monomial separately. Under $N\mapsto d^{-n}N(t+dX)$ the normalized derivative changes by $x\mapsto d^{-r}x(t+dX)$. Removing an arbitrary quadratic does not affect this derivative. Thus the lower output stays regular, and the resulting skew-slice point and its derivative are bounded by §1. Both directions use only free operations preserving the entire receiving cone, including at degree 56. There is no need to subtract a quartic from an uncertain upper branch. Extend from regular monic targets by closure while fixing the actual polynomial remainder, then use homogeneity and the degree-drop hyperplane as in [ONE-WAY-APPELL](ONE-WAY-APPELL.md). This proves the equivalence.

There is a uniform version with errors. Compare also the [fivefold-root section](FIFTH-SLICE.md), whose zero low entries give a linear space of multiples at the first two degrees. Let $\Delta$ be the supremum of the distance to $K_n$ in (9) on the indicated bounded set of true regular inputs, increasing the fixed bounds by one if needed. Then
$$
                \mathcal E_n\le C(\mathcal E_r+\Delta)^{2/(n-3)} .   \tag{10}
$$
To see this, start at a worst unit receiving polynomial and form its bounded monic representative $z$ of §2. Its derivative $x$ is bounded and monic. An actual regular lower monic output $x'$ can approximate $x$ within $C_1\mathcal E_r+\eta$ for every $\eta>0$ when $\mathcal E_r$ is sufficiently small. Use the polynomial avoidance bound for $\mathcal E_r^*$ in [ONE-WAY-APPELL §4](ONE-WAY-APPELL.md), followed by division by the leading coefficient near the compact monic set. This requires no bound on real inverse parameters. Use the same $R$ as for $z$ and replace $x$ by $x'$ in (9). This costs at most $\|\mathcal I\|(C_1\mathcal E_r+\eta)$, with a fixed operator norm. Apply the return estimate of §2 and let $\eta$ tend to zero. For larger sending errors a constant from the fixed threshold suffices. Formula (10) does not assert that the compact defect vanishes.
