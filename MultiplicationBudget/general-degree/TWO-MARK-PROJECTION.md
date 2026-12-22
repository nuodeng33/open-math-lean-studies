# Two true marks after completing only the low part of the twenty

Fix the real four-product prefix of [PENCIL-44 §1](PENCIL-44.md) in the notation
$$
 L=X^4+dX^2+eX,\qquad H=X^8+uX^6+vX^5+b_4X^4+wX^3+b_2X^2+b_1X,
 \qquad T=HL.
$$
Write $E=\langle1,X,X^2,X^4\rangle$, $V=E+\langle H,T\rangle$, and
$$
 D=(u-2d,v-2e),\qquad h=w-ue-vd+2de\ne0 .
$$
Fix a complete monic $F\in V^2$ of degree 24 and a realizable monic high part of $G\in V^2$ of degree 20 through ordinary degree seven. The question is whether one can choose only the remaining coefficients of $G$ to have two distinct finite real positions $\ell$ at which $F+\ell G$ modulo $V$ is a product of two monic twelves from $V$.

**Results.**

1. For **each fixed prefix with $D\ne0$**, a nonempty Zariski open set of these data is completable. More precisely, on it there are infinitely many real completions with both marks having strictly positive first square coordinate. One position can be taken arbitrarily large in absolute value. The other can be taken arbitrarily close either to a simple root of the first quadratic or to zero as specified in §3. The two tests arise from the same single real argument.
2. No fixed prefix has universal exact completion. There is an explicit failure with strictly positive first quadratic for every prefix. Thus for $D\ne0$ the failures form a thin set.
3. For **each fixed prefix with $D=0$**, there is a relatively open set of genuine failures, and there are also relatively open sets of successes. Consequently the qualifier concerning the fixed prefix cannot be dropped from the generic assertion. In the full space allowing the prefix to vary there is no open failure.

No agreement with a prescribed degree-44 product target is asserted beyond the data held fixed here. Varying the low part of $G$ changes $FG$ through degree 30.

## 1. Free coefficients and the reciprocal position

Use the independent classes modulo $V$
$$
    T^2,\quad T(H,L,X^2,X),\quad
    \mathcal B=(H^2,HX^2,HX,LX^2,LX,X^3)
$$
of [PENCIL-44 §3](PENCIL-44.md). Write
$$
        F+\ell G=T^2+T(P_0+\ell R)+[m+\ell n]_{\mathcal B}
                         \pmod V,\qquad R=H+rL+\beta_1X^2+\beta_2X.
$$
The free part of $G$ modulo $V$ consists exactly of its three coefficients on $LX^2,LX,X^3$. These are the free ordinary rows $6,5,3$ after a triangular change. Use the six $\mathcal B$-coordinates of $(P_0+\ell R)^2-4[m+\ell n]_{\mathcal B}$ modulo $V$:
$$
     p(\ell),\quad 2b_1(\ell),\quad 2b_2(\ell),\qquad
      z^0+\ell z^1+\ell^2 z^2 ,
$$
where $b=(b_1,b_2)$ in this formula denotes a polynomial vector, distinct from the octic's fixed coefficients. Then
$$
 \begin{aligned}
 p(\ell)&=\ell^2+p_1\ell+p_0,\qquad b(\ell)=\beta\ell^2+b'\ell+b^0,\\
 z^2&=(2r\beta-r^2D,\ 2\beta_1\beta_2-hr^2).
 \end{aligned}
$$
The three-vector $z^1$ is freely selectable by the indicated three rows. For genericity statements the data $p_0,p_1,\beta,b',b^0,r,z^0$ are independent real coordinates, together with unused coordinates. Indeed at fixed $P_0,R$ one can prescribe $p_0,b^0,z^0$ via $m$ and $p_1,b'$ via the first three entries of $n$. The coefficients of $R$ are themselves free. The other entries of $G$ above degree six merely include the old readout directions and do not affect the calculation.

At a position with $p>0$ set $A=\sqrt p$. The square test of PENCIL-44 says that the last three coordinates must equal
$$
             (2\rho b-\rho^2 pD,\quad 2 b_1 b_2/p-h\rho^2p)       \tag{1}
$$
for some real $\rho$. Indeed the difference of the two inputs has coefficients $A,\rho A,b_1/A,b_2/A$ on $(H,L,X^2,X)$. Conversely every such difference gives real inputs by taking the two half-sums with $P_0+\ell R$. No additional guard on a determinant of these coordinates is necessary.

For $\ell\ne0$ write
$$
 x=1/\ell,\qquad
 P(x)=1+p_1x+p_0x^2,\qquad B(x)=\beta+b'x+b^0x^2,\qquad
 \rho=r+x t .
$$
The first condition is now $P(x)>0$. Put
$$
 D_*=D/h,\qquad
 R_*(x)=\frac{B_1(x)B_2(x)/P(x)-\beta_1\beta_2}{x}.
$$
The singularity of $R_*$ at zero is removable. Split $z^0=(z^0_{\rm pl},z^0_3)$ into two entries and one. Set
$$
           c=rb^0-\tfrac12(z^0_{\rm pl}-D_*z^0_3),\qquad
           K=\tfrac12(z^0_3+h r^2p_0) .
$$
These three constants can be prescribed independently when $z^0$ varies. Solving (1) for the common unknown $z^1$, projecting its first two entries along $(D,h)$ and removing fixed constants gives the surface
$$
 \begin{aligned}
    \Pi(x,t)&=B(x)t+L_*(x),\qquad L_*(x)=x c-D_*R_*(x),\\
    W(x,t)&=R_*(x)-Kx-\tfrac h2 P(x)(2rt+xt^2).                    \tag{2}
 \end{aligned}
$$
Explicitly $\Pi=(z^1_{\rm pl}-D_*z^1_3)/2-r b'$ and $W=z^1_3/2+h r^2p_1/2$. This is an invertible affine change of the three unknowns. It follows by substituting $p=P/x^2$, $b=B/x^2$ and using
$$
      \frac{P(r+xt)^2-r^2}{x}=r^2(p_1+p_0x)+P(2rt+xt^2).
$$
Two positions as above are equivalent to a double value of (2) with distinct nonzero $x,y$ and $P(x),P(y)>0$. We use $x=0$ only as an auxiliary limiting position.

## 2. The intersection function

For any $x,y$ with $\det(B(x),B(y))\ne0$ let $t_x,t_y$ be the unique intersection parameters of the two projected lines, so
$$
              t_y B(y)-t_x B(x)=L_*(x)-L_*(y).                   \tag{3}
$$
In particular
$$
             t_y=\frac{\det(B(x),L_*(x)-L_*(y))}
                           {\det(B(x),B(y))}.
$$
All these expressions are rational, also at $y=0$ when the determinant is nonzero. The remaining scalar comparison is
$$
               J(x,y)=W(x,t_x)-W(y,t_y).                          \tag{4}
$$
For generic data $J(x,0)$ is **not** identically zero as a rational function of $x$. Indeed when $B(x)$ is not identically parallel to $\beta$, it is defined on an open set and its dependence on the independent coordinate $K$ has coefficient $-x$. Clearing denominators makes identity in $x$ a proper algebraic condition. Thus outside this exception only finitely many admissible $x$ have $J(x,0)=0$.

Here is a common crossing criterion. Let $x$ approach an end at which $P(x)>0$ on the chosen side. Suppose on a small fixed interval $|y|\le\varepsilon$ there is no parallel pair and $P(y)>0$. If $|t_y|\to\infty$ uniformly there and
$$
        \sup_{|y|\le\varepsilon}
               |W(x,t_x)|/|t_y|^2\longrightarrow0,               \tag{5}
$$
then $J(x,-\varepsilon)$ and $J(x,\varepsilon)$ have opposite signs for every sufficiently near $x$. Indeed the leading term at each endpoint of (4) is $hP(y)y t_y^2/2$. Thus there is an intersection between them. Avoid the finitely many $x$ with $J(x,0)=0$, ensuring the second position is finite. Any resulting $y$ tends to zero, since outside a smaller neighborhood of zero the leading term has fixed nonzero sign on each side. The common projected value tends to infinity in norm provided $\beta\ne0$, because $t_y B(y)$ is unbounded whereas $L_*(y)$ is bounded. This proves infinitely many distinct completions.

## 3. Two ends that suffice for a generic theorem

We always assume the nonidentity condition of §2.

**Finite root.** Let $a$ be a nonzero real root of $P$ approachable through $P>0$. It suffices that
$$
            B_1(a) B_2(a)\ne0,\qquad
            \det(B(a),D_*)\ne0,\qquad \det(B(a),\beta)\ne0 .       \tag{6}
$$
Indeed $R_*(x)\sim B_1(a)B_2(a)/(aP(x))$. On a sufficiently small interval about $y=0$ the determinant in (3) is bounded away from zero and the coefficient of $R_*(x)$ in $t_y$ is bounded away from zero. Hence uniformly $|t_y|\asymp1/P(x)$ and $t_x=O(1/P(x))$. In (2) it follows that $W(x,t_x)=O(1/P(x))$, proving (5). This works also at a double root if (6) holds.

**Infinite end.** Suppose $p_0>0$, and put $e_*=b^0$ and
$$
                  f_*=c-D_*e_{*,1}e_{*,2}/p_0 .
$$
The required conditions here are
$$
                \det(e_*,\beta)\ne0,\qquad
                \det(e_*,f_*)\ne0 .                               \tag{7}
$$
As $x\to+\infty$ or $x\to-\infty$, one has
$$
 B(x)=x^2 e_*+O(|x|),\qquad
 R_*(x)=x e_{*,1}e_{*,2}/p_0+O(1),\qquad
 L_*(x)=x f_*+O(1).
$$
The determinant in (3) has magnitude comparable to $x^2$ uniformly for $|y|\le\varepsilon$ small, while the numerator of $t_y$ has magnitude comparable to $|x|^3$. Thus $|t_y|\asymp|x|$ and $t_x=O(1/|x|)$. It follows that $W(x,t_x)=O(|x|)$, proving (5). This argument is valid even for $D=0$.

**Genericity.** For fixed $D\ne0$ one can impose $p_0\ne0$, simple roots of $P$, all the nonvanishings (7) and the nonidentity of §2. Impose (6) at both complex roots by nonzero resultants with $P$. These are proper exclusions. For fixed $P$ with two distinct nonzero roots and generic real $\beta$, the values of $B$ there can be chosen to avoid all the finitely many indicated lines, by varying $b',b^0$ (using conjugate data for conjugate roots). Each remaining exclusion is proper by the freedom of $c,K$ and of $B$. The intersection of finitely many nonempty algebraic open sets in these independent coordinates is nonempty. If $p_0>0$ use the infinite end. If $p_0<0$ the two roots of $P$ are real and have opposite signs, with $P>0$ on the interval between them, so use the finite-root end. This proves the asserted Zariski-open result for each such fixed prefix. The same proof with (7) alone and the nonidentity condition produces relatively open successes when $D=0$.

There is a useful stronger quantifier about the finite-root calculation. At fixed admissible data except for $K$, at most one real value of $K$ can be missed by that argument. At fixed $K$ with the nonidentity property the proof works on an entire one-sided interval of $x$ sufficiently near the end. It imposes no prior restrictions on the signs of $K$ or of the residues in (6).

## 4. Failures

**An exact counterexample at every fixed prefix.** Take
$$
                      F=T^2-\tfrac14(H^2+2LX),\qquad
                      G=T(H+X^2)+G_{\rm low}
$$
where $G_{\rm low}\in\Pi_6$ is arbitrary. The square data have $p(\ell)=\ell^2+1$, $b(\ell)=(\ell^2,0)$, $z^0=(0,2,0)$, and $r=0$. Thus $B=(1,0)$ and $R_*=0$ in (2). The second projected component is $-x$, independently of $t$. It precludes two distinct nonzero positions. At $\ell=0$ the two coefficients of $X^2,X$ in the input difference would be zero since $p_0=1,b^0=0$. The last of (1) would force $\rho=0$ by $h\ne0$, contradicting $z^0_2=2$. No second mark can be obtained even if positions with a zero difference of octic coefficients are admitted.

**Relative open failure at $D=0$.** Keep any such fixed prefix, and choose
$$
          P(x)=1-x^2,\qquad B(x)=(1,1+x/2),\qquad
                      r=0,\qquad z^0=0 .
$$
These are permissible by the independence in §1. The interval $P>0$ is $(-1,1)$. The direction determinant is $(y-x)/2$ and $L_*=0$, so every projected crossing at distinct positions has $t_x=t_y=0$. The vertical coordinate is then
$$
                      R_*(x)=\frac{1/2+x}{1-x^2},\qquad
          R_*'(x)=\frac{1+x+x^2}{(1-x^2)^2}>0 .
$$
There is no crossing. At either root of $P$ the vector $B$ is nonzero and $p=0$ cannot hold in the true square test, which would force $b=0$. Also $\ell=0$ has $p_0<0$.

For stability, perturb the freely chosen data slightly within the same fixed prefix. The two roots stay in $[-3/2,3/2]$, the allowed interval stays between them, and $B$ remains nonzero at the endpoints. The divided determinant $\det(B(x),B(y))/(y-x)$ stays bounded away from zero on the full square of this larger interval, including its diagonal. Since $D=0$, equation (3) has right side $(x-y)c$. Its Cramer formulas after cancelling $y-x$ give smooth $t_x,t_y$ converging uniformly in $C^1$ on the square to zero. They are exchanged by interchange of the two arguments. The divided difference of
$$
              Kx+\tfrac h2P(x)(2rt_x+xt_x^2)
$$
and its exchanged version therefore tends uniformly to zero, including near the diagonal. On the other hand $R_*'(x)$ is a polynomial continuous in the data divided by $P(x)^2$, with numerator $1+x+x^2\ge3/4$ at the original data. Thus its derivative stays bounded below by a fixed positive constant throughout the allowed interval. The mean value theorem excludes zeros of (4) at distinct positions. The endpoint and $\ell=0$ exclusions persist, proving relative openness.

## 5. A stronger end criterion, uniform in the low part of F

At a finite root $a$ satisfying (6) put
$$
  C_a=\det(B(a),\beta),\qquad A_a=B_1(a)B_2(a)/a,\qquad
  \alpha=-A_a\frac{\det(B(a),D_*)}{C_a},\qquad
  \nu=-A_a\frac{\det(\beta,D_*)}{C_a} .
$$
Then $\alpha\ne0$ and
$$
              \lim_{x\to a} P(x)J(x,0)
                  =j=A_a-\tfrac h2 a\nu^2+h r\alpha .            \tag{8}
$$
In fact $P(x)t_0\to\alpha$, $P(x)t_x\to\nu$ in (3) at $y=0$, where $t_0$ is the parameter on the line for the limiting reciprocal position zero. Substituting these limits in (2) gives (8). Thus $j\ne0$ suffices, uniformly in all three coordinates of $z^0$. This criterion is also valid for proving nonidentity by using a complex root when (6) holds there.

Consequently for $D\ne0$ and **every fixed complete $F$** there is a nonempty Euclidean open set of high parts of $G$ giving infinitely many double completions. Choose $p_1$ to produce a simple nonzero real root of $P$. This is always possible even with $p_0$ fixed, by choosing $|p_1|$ sufficiently large. Choose $\beta,b'$ so (6) holds there, which is possible since $b'$ changes $B(a)$ arbitrarily. Then $r$ can avoid the one forbidden scalar in (8), without changing $p,\beta,b'$ or $b^0$. These choices are open, and for a fixed $F$ above degree six they work for **every** low part of $F$. The bound on how close to the end the two positions need to be can depend on the remaining entries.

Here is an analytic version of the argument that also gives the leading term of the other position. In the finite-root case let $M=1/P(x)$, and in the case $p_0>0$ with $x\to+\infty$ set $M=x$. In the second case define
$$
   \alpha=\frac{\det(e_*,f_*)}{\det(e_*,\beta)},\qquad
   \nu=\frac{\det(\beta,f_*)}{\det(e_*,\beta)},\qquad
   j=\frac{e_{*,1}e_{*,2}}{p_0}-K-\tfrac h2 p_0(2r\nu+\nu^2)+h r\alpha.
                                                                    \tag{9}
$$
The Cramer formulas in (3) show that $t_y/M$ extends analytically in $y$ and the end coordinate ($x-a$ or $1/x$) to a nonzero function near $y=0$, with value $\alpha$ at the end and $y=0$. In the finite-root case $t_x/M$ similarly has limit $\nu$, and at the infinite end $x t_x$ has limit $\nu$. The function $J(x,y)/M^2$ extends analytically as well, with end value
$$
           \tfrac h2 P(y)y\,\left(\left.t_y/M\right|_{\rm end}\right)^2 .
$$
Its $y$ derivative at zero is $h\alpha^2/2\ne0$. By the implicit function theorem there is a unique analytic solution $y=y(x)$ in this neighborhood of zero. The condition $J(x,0)\not\equiv0$ ensures that this solution is nonzero on a punctured neighborhood. Since $J(x,0)/M\to j$ in either case, the mean value theorem yields
$$
                 M y\longrightarrow b_*=-2j/(h\alpha^2) .         \tag{10}
$$
The generic case $j\ne0$ gives reciprocal second position of exact order $M^{-1}$. At zeros of $j$ the nonidentity from §2 still suffices.

## 6. The common B and C space at the limit

Denote by $G_x$ the completed twenty at the two positions of §5, fixing the four previously arbitrary entries of $E$ in a bounded way. Then $G_x/M$ tends to a nonzero polynomial $\Delta G$ concentrated in the low rows. In the quotient it satisfies
$$
        \boxed{\qquad
              \Delta G\equiv-\frac{\alpha}{2} L D_8\pmod V,
      \qquad D_8=R+\frac{\alpha b_*}{2}L\in H+E .
                      \qquad}                                     \tag{11}
$$
Indeed use the second position $y$ in (2). From (10), $\Pi/M\to\alpha\beta$ and $W/M\to-h(2r\alpha+b_*\alpha^2)/2$. Restoring $z^1/M$ gives the first two coordinates $2\alpha\beta-(2r\alpha+b_*\alpha^2)D$ and the third coordinate $-h(2r\alpha+b_*\alpha^2)$. The last three coefficients of $n$ vary by $-z^1/4$ up to fixed translations. Now use
$$
       LH=T\in V,\qquad
       L^2\equiv -D_1 LX^2-D_2 LX-h X^3\pmod V .
$$
This proves (11). The projected value $\alpha\beta\ne0$ guarantees that $\Delta G\notin V$. Thus the true seven-product preterminal spaces tend, in the real Grassmannian, to
$$
                          V+\langle F,L D_8\rangle .               \tag{12}
$$
They contain the **same** $F$ throughout and have the **same** prescribed high part of the twenty. In this limit the line over $V$ given by $LD_8$ belongs to both the B and C fifth-space closures. Indeed use the B products $(T+mL)D_8$ and the C products $(T+mL)(T+mD_8)$ and let $m\to+\infty$. No assertion about a nondegenerate degree-20 register equal to $LD_8$ is intended.

At a finite root the two actual mark lines coalesce into this low line. The first position $1/x$ tends to $1/a$ and the second $1/y$ goes to infinity. In addition define
$$
       Z_*={\rm sgn}(a)\nu L+
               \frac{B_1(a)}{|a|}X^2+\frac{B_2(a)}{|a|}X .
$$
At the first position, multiply the difference of the two marked inputs by $\sqrt{P(x)}$ and it tends to $Z_*$. Their sum stays bounded. Therefore $(F+G_x/x)/M\equiv-Z_*^2/4$ in the limit modulo $V$. Equating with $\Delta G/a$ gives the signed square identity
$$
                       LD_8\equiv\frac{a}{2\alpha}Z_*^2\pmod V .
$$

At the infinite end the first position $1/x$ tends to zero, so the first mark tends instead to $F+\Delta G$ modulo $V$. It is a genuine monic product of twelves modulo $V$, with limiting input difference
$$
            Z_*=\sqrt{p_0}H+\sqrt{p_0}(r+\nu)L+
                   \frac{b^0_1X^2+b^0_2X}{\sqrt{p_0}} .
$$
In fact its two inputs tend to $T+(P_0\pm Z_*)/2$. The second mark still tends projectively over $V$ to the low line. The limit (12) contains the genuine C fifth space $V+\langle F+\Delta G\rangle$ and the limiting B fifth space from (11). In particular $(F+\Delta G)D_8$ has a true six-product C evaluation, with the usual freedom to absorb an additive constant into the readout. This is a limit-space statement for the seven-product pencils. The seven-product outputs themselves, after division by $M$, tend to $F\Delta G$ if no diverging readouts are used.

[FIXED-FACTOR](FIXED-FACTOR.md) decides which fixed complete factors admit an open failure with $D\ne0$. [FIXED-FACTOR-ESCAPE](FIXED-FACTOR-ESCAPE.md) proves a sharp cost of approaching such a failure and gives the limiting family of true six-product C realizations.
