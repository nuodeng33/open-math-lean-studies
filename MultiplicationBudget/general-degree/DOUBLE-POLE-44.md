# Two escaping input differences at a fixed real twelfth derivative

Use the degree-44 seven-product chart of [CUBIC-LINE](CUBIC-LINE.md) and the global wall results [COLLISION](COLLISION.md) and [SIGNATURE](SIGNATURE.md). The polynomial coordinates are centered and monic. Suppress the four free output rows $0,1,2,4$. Write
$$
                   \mathcal D Y=(32!/44!)Y^{(12)} .
$$
We give one smooth real inverse chart in which the two singular mechanisms from [SIGNATURE](SIGNATURE.md) meet. It keeps the entire normalized derivative fixed on every low section below.

**Theorem.** There is a nonempty open set of fixed high coefficients $Y_7,\ldots,Y_{42}$ with the following properties.

* For those coefficients the single polynomial $\mathcal D Y$ has genuine regular real six-product inverses of types A, B and C.
* With only $(Y_3,Y_5,Y_6)$ varying, there are real analytic coordinates $(\kappa,u,v)$ on a neighborhood of the origin in these new coordinates. One unlabelled inverse is described there away from the two walls
$$
                 \kappa=0,\qquad u^2=\kappa v^2.                    \tag{1}
$$
Its genuine real sector is $\kappa>0,\ u>\sqrt\kappa\,|v|$. The second wall has the equation of a Whitney umbrella. The sector and its relative boundary lie in the full real closure. Interior points of the sector have actual regular programs.
* In this neighborhood the changes of the **global** signed counts of the four unlabelled real types generate the full integer sum-zero lattice. For ordinary counts modulo two they generate the even-sum subspace. In particular this remains true after fixing the entire lower polynomial and every real inverse one may choose for it. Each of the four generating changes can be realized by varying $Y_3$ alone, with possibly different fixed values of $Y_5,Y_6$.

The assertion about the genuine sector concerns the indicated inverse. Other inverses may be genuine anywhere, including outside that sector. The result supplies a real set of regular upper completions and rules out explaining those completions by an invariant type count depending only on the lower data, except for common weights. It does not prove a gap or full-fiber coverage.

## 1. A polynomial chart through the simultaneous escape

Take
$$
\begin{aligned}
 H&=X^8+h_6X^6+h_5X^5+h_4X^4+h_3X^3+h_2X^2+h_1X,\qquad
 L=X^4+dX^2+eX,\qquad T=HL,\\
 M&\in T+\langle H,X^4,X^2,X\rangle,\qquad
 R\in H+\langle X^4,X^2,X\rangle,\\
 A,B&\in\langle H,X^4,X^2\rangle,\quad
 V=\langle T,H,X^4,X^2,X,1\rangle,\quad U,W\in V .
\end{aligned}
$$
Let $b,\lambda,\mu,\kappa,u,v$ be real. Define
$$
\begin{aligned}
 C&=A^2+\kappa B^2,\qquad J=AB,\\
 P&=M^2+\kappa R^2-2XA-uC-2\kappa vJ,\\
 Q&=MR-XB-uJ-vC/2,\\
 F&=P+bQ+U,\qquad G=Q+W,\qquad Y=FG+\lambda T+\mu H .                 \tag{2}
\end{aligned}
$$
This is a polynomial map in 39 variables. For $s^2=\kappa$ put $z_\pm=u\pm sv$. Its two marked products are determined by
$$
 P\pm2sQ=(M\pm sR)^2-2X(A\pm sB)-z_\pm(A\pm sB)^2 .                \tag{3}
$$
For $z_\pm\ne0$, subtracting $X^2/z_\pm\in V$ gives a difference of squares with half-difference
$$
            X/\sqrt{z_\pm}+\sqrt{z_\pm}(A\pm sB).                 \tag{4}
$$
Thus for $\kappa>0$ and both $z_\pm>0$, two genuine products over $V$ supply $P,Q$ modulo $V$. They supply the exact $F,G$ after shifting by $V$. This realizes (2) in seven products using the four-product construction of [CUBIC-LINE](CUBIC-LINE.md). Changes of sign in (4) only exchange factors. Choosing the negative square root of $\kappa$ exchanges marks.

Off (1) this agrees locally with ordinary unlabelled marked coordinates. Indeed for nonzero $X$ coefficient $c$ of a half-difference, take $z=c^{-2}$ and multiply its remaining three coordinates by $c$ to recover the vector $A\pm sB$. These operations are independent of the half-difference sign. Recover $u,v$ and $A,B$ by half sums and divided differences. Corrections in $V$ are triangular changes of the terminal shifts. For $\kappa>0$, a negative $z_\pm$ gives purely imaginary half-difference. For $\kappa<0$ the marks are conjugate. Hence the inverse type is
$$
\begin{array}{c|c}
 \text{condition} & \text{type}\\ \hline
 \kappa<0,\ (u,v)\ne(0,0) & C_{\rm conj}\\
 \kappa>0,\ u>\sqrt\kappa\,|v| & ++\\
 \kappa>0,\ u<-\sqrt\kappa\,|v| & --\\
 \kappa>0,\ |u|<\sqrt\kappa\,|v| & +-
\end{array}                                                        \tag{5}
$$
At $u=v=0$ both $X$ coefficients in (4) have gone to infinity. Formula (2) has no denominator there, including when $\kappa=0$.

## 2. The two ordinary walls in this chart

At $\kappa=0$, $u\ne0$, use either local square root of $u$ and expand the half-difference for the plus mark in $s$. The collision half-difference and its first variation are
$$
 N=X/\sqrt u+\sqrt u A,\qquad
 K=-vX/(2u^{3/2})+\sqrt u B+vA/(2\sqrt u).
$$
They are both real for $u>0$ and both purely imaginary for $u<0$. The change to these coordinates is locally invertible. One recovers $u,v$ from the $X$ coefficients, then $A,B$ by the displayed formulas. In a neighborhood use the even and odd parts of (4), dividing the odd part by $s$, so that the change extends analytically. Corrections by $X^2$ are absorbed in $U,W$. This is the collision chart of [COLLISION](COLLISION.md), with the two real forms of [SIGNATURE §2](SIGNATURE.md).

At $\kappa>0$ and exactly one of $z_\pm$ zero, order the marks with $z_-=0$ and choose $s$ accordingly. In the notation of [SIGNATURE §3](SIGNATURE.md) the first mean is $M-sR$, the spacing parameter there is $t=2s$, the singular direction is $K=A-sB$ and its transverse parameter is $\tau=z_-$. The second half-difference is (4) for the plus mark. The spacing is nonzero, and the second $X$ coefficient is finite nonzero. Formula (3) gives that chart, again up to shifts in $V$. The inverse change uses the second $X$ coefficient to recover $z_+$, then the remaining three coordinates and $K$ give $A,B$. In particular this is again an invertible local change, also on the ordinary wall.

It follows that the generic global unit transfers of [SIGNATURE](SIGNATURE.md) apply on each of these four open pieces of the two walls. The extraordinary locus where the walls meet is not used to count global changes.

## 3. Exact submersion with the high coefficients fixed

Order the inputs in (2) as follows. In a vector space or affine translate use the ordered bases displayed in §1.
$$
\begin{array}{c|c}
 (d,e,h_6,h_5,h_4,h_3,h_2,h_1)&(-7,-4,11,3,-9,7,2,-1)\\
 (M-T,R-H,b)&(-2,-1,2,7,\ -9,0,11,\ 1)\\
 (U,W)&(-7,10,6,4,4,6,\ 10,-7,1,11,0,-9)\\
 (A,B)&(-2,1,3,\ 4,-7,1)\\
 (\lambda,\mu,\kappa,u,v)&(3,1,0,0,0)
\end{array}
$$
The output rows are $3,5,6,\ldots,42$ in increasing order. For the Jacobian $J_0$ one gets modulo 1009
$$
 \det J_0=156,\qquad
 (J_0^{-1})_{(\kappa,u,v),(3,5,6)}
       =\begin{pmatrix}349&542&425\\630&928&778\\685&127&612\end{pmatrix},
 \qquad \det(\text{displayed block})=794 .
$$
The standalone checker [double_pole44.js](double_pole44.js) uses truncated polynomials over dual numbers for the derivatives and elimination over the prime field. Run with Node and no dependencies. The [independent Python check](double_pole44_check.py) evaluates the polynomial at fourteen points on each input line. Total input degrees of $C,J,P,Q,F,G$ are bounded by $5,4,6,6,7,6$ respectively. Thus interpolation is exact through degree thirteen. The two [executions](double-pole44-replay.txt) agree on the whole inverse block. The complementary $36$ by $36$ high minor is $766$ modulo $1009$. Every expression has rational coefficients with power-of-two denominators, so the nonzero residues prove nonvanishing over the reals.

In particular, in the inverse of (2), $(\kappa,u,v)$ are local analytic coordinates when all entries $Y_7,\ldots,Y_{42}$ are fixed, and $\partial\kappa/\partial Y_3\ne0$. These properties persist near the indicated center. The ordinary charts have invertible coefficient differentials off the walls by §1.

At the seed $Y_{41}=4h_5+3e=0$ and $Y_{39}\equiv821\bmod1009$ is nonzero. The normalized derivative has the same vanishing third and nonvanishing fifth drops because differentiation preserves centering and rescales each retained descending coefficient by a positive constant. By [THIRD-DROP](THIRD-DROP.md), for all sufficiently close high data with $Y_{41}\ne0$ it admits genuine regular real inverses in A, B and C. This gives an open set of high data with the stated lower conclusion.

## 4. Fixing the same lower data in all four changes

Use the product of a small open high box and a small open $(\kappa,u,v)$ box given by §3. For the collision wall use $u>0$ or $u<0$ at $\kappa=0$. For the input escape wall take $\kappa>0$ and $v\ne0$, with $u=\sqrt\kappa\,|v|$ or $u=-\sqrt\kappa\,|v|$. The four changes from (5) are respectively
$$
                  C_{\rm conj}\leftrightarrow ++,\quad
                  C_{\rm conj}\leftrightarrow --,\quad
                  ++\leftrightarrow +-,\quad
                  --\leftrightarrow +- .
$$
All four pieces have nonempty relative interior over every high value in the box. On the latter two pieces transversality in $Y_3$ follows, for example, near $\kappa=0,u=0$ at any sufficiently small fixed $v\ne0$. The derivative of $u^2-\kappa v^2$ in that direction tends to $-v^2\partial\kappa/\partial Y_3\ne0$.

On each piece the exceptional set for the generic conclusion of [SIGNATURE](SIGNATURE.md) has dimension at most 37 by §2. The high space has dimension 36. By semialgebraic fiber dimension, after removing a lower-dimensional set of high values none of the four exceptional sets can contain a relatively open two-dimensional piece in the fixed-high wall. Thus the four global unit changes apply with the very same high data, using ordinary transverse cubic crossings. The cubic lines can be chosen with general values immediately on both sides, since each relevant wall patch projects openly to the coordinates omitting $Y_3$. Shrink to a nonempty open high set where all requirements hold.

The four edge differences generate the stated lattices by connectivity of their graph. The whole derivative and any selected lower inverses are fixed on this section. A linear weighting allowed to depend on these data must therefore take equal weights on the four types if it is to be invariant throughout the section.

There is also a precise local arrangement of these changes. At fixed high data take $v_0\ne0$ small and start at $\kappa=0,u=a,v=v_0$, with $a$ small. On the cubic line through this point use $\kappa$ as parameter. Along this line the equation $u^2-\kappa v^2=0$ has, near zero, a simple solution
$$
                    \kappa=a^2/v_0^2+O(a^3).
$$
This follows by the implicit function theorem at $a=0$, since the derivative there is $-v_0^2$. Between the two crossings the local type is $++$ for $a>0$ and $--$ for $a<0$. The other two adjacent local types are $C_{\rm conj}$ and $+-$ respectively. For $a>0$ this gives a genuine regular interval whose width in $Y_3$ is asymptotic to a positive constant times $a^2$. This last description follows one inverse only. No exclusion of unrelated inverses between the two crossings is needed.

## 5. An alternative parameterization with a pair of ordinary polynomials

This version uses the two polynomials in place of separate variables for the first four computation spaces. It changes the basis for the input differences, so the modular replay of §3 should still use (2). Take any centered monic $M,R$ of degrees 12 and 8, both with zero constant term. Let $m_j,r_j$ be their respective descending coefficients. Require just
$$
      m_5=r_5+r_2(m_3-r_3)+r_3(m_2-r_2).                           \tag{6}
$$
Put
$$
\begin{aligned}
 E&=\langle1,X,X^2,X^4\rangle,\qquad V=E+\langle M,R\rangle,\\
 B_0&=\langle R,X^4,X^2\rangle,\qquad
 S=V\oplus X B_0=\Pi_5+\langle M,R,XR\rangle .
\end{aligned}
$$
Choose arbitrary $U_*,W_*\in S$, $b\in\mathbb R$. Write uniquely
$$
       U_*=U-2XA-bXB,\qquad W_*=W-XB,\qquad
       U,W\in V,\quad A,B\in B_0 .
$$
With $\kappa\ge0$, $u\ge\sqrt{\kappa}\,|v|$, $C=A^2+\kappa B^2$, $J=AB$, form
$$
\begin{aligned}
 F&=M^2+\kappa R^2+bMR+U_*
            -u(C+bJ)-v(2\kappa J+bC/2),\\
 G&=MR+W_*-uJ-vC/2.                                                \tag{7}
\end{aligned}
$$
Then **every** $FG+V$ belongs to $K_{44}$. With all parameters except $u,v$ fixed, this is a quadratic polynomial in two variables on the indicated closed cone. Its zero-parameter section gives the explicit family
$$
       (M^2+\kappa R^2+bMR+S)(MR+S)+V\ \subseteq\ K_{44}.            \tag{8}
$$
The closure of the family (7), with all parameters varied, contains the full dominant history.

To prove the assertions set $d=m_2-r_2$, $e=m_3-r_3$, $L=X^4+dX^2+eX$. Now $M-RL$ has degree at most eight with degree-seven entry zero by (6). For
$$
               h=r_5-r_2e-r_3d+2de\ne0
$$
one can solve
$$
           M-RL=aR+(b_4X^4+b_2X^2+b_1X)L \pmod E .
$$
The columns span degrees $8,6,5,3$ modulo $E$. Indeed division by $L$ and the residue at infinity kill all terms except $ah$, and after $a=0$ the remaining columns are independent. Thus $H=R+b_4X^4+b_2X^2+b_1X$ is a true third product up to readout, $T=HL$ gives the fourth product, and $V$ is the same space as in §1. In particular $M-T\in\langle H,X^4,X^2,X\rangle$ and $R-H\in\langle X^4,X^2,X\rangle$. The reverse implications give (6) for every pair from §1.

Apply (3) with the new basis, since $A,B$ still belong to $V$. On the open sector $\kappa>0,\ u>\sqrt\kappa|v|$ this supplies genuine programs. The indicated closed sector is its closure, including $\kappa=0,u=0$ with arbitrary finite $v$. Also, the locus $h\ne0$ is dense in (6) by varying $r_5$ and readjusting $m_5$. One can transport arbitrary choices in $S$ continuously by the displayed bases. This proves (7) and (8) in the full closure.

Conversely take a general true polar program with positive spacing in [CUBIC-LINE](CUBIC-LINE.md). Its two half-differences belong to $\langle R,X^4,X^2,X\rangle$ by the identity of the two bases. On a dense open set both $X$ coefficients in this basis are nonzero. Recover the two positive $z_\pm$ and the two vectors $A\pm\sqrt\kappa B$ from those coefficients exactly as in §1. Thus (7) recovers its output, giving the claim about the dominant history.

## 6. A different simultaneous limit with all corrections on the smaller factor

Keep $M,R$ as in §5. Then
$$
 G\in MR+\Pi_6+\langle M,R,XR,X^2R,R^2\rangle,\qquad
 F\in M^2+bG+V
       \quad\Longrightarrow\quad FG+V\subset K_{44}.               \tag{9}
$$
Here $G$ can use every vector in the displayed affine space, independently of the choices $b$ and the shifts in $V$. Compare the general real factorization in [POLAR-CUBIC §1](POLAR-CUBIC.md). We include the short argument to make the simultaneous limit explicit.

First suppose $h\ne0$ and use the particular $H$ recovered in §5. Write $V_8=E+\langle R\rangle=E+\langle H\rangle$. As vector spaces,
$$
 \Pi_6+\langle M,R,XR,X^2R,R^2\rangle
     =\Pi_6+\langle M,H,XH,X^2H,H^2\rangle .
$$
Indeed $R-H\in E$, so the first three shifted octic terms agree modulo $\Pi_6$. Write $R^2-H^2=2H(R-H)+(R-H)^2$. The square of this correction belongs to $\Pi_6+\langle H\rangle$ because it has no seventh entry. Also $HX^4=HL-dHX^2-eHX$ and $HL\in V$. This proves inclusion in the right side, and both sides have dimension twelve by the distinct leading degrees. The difference condition $R-H\in E$ alone would not justify $RL\in V$. For example for $H=X^8+X^3,L=X^4,R=H+X$, the space $\langle E,H,HL\rangle$ has no vector of degree five, whereas $RL-HL=X^5$.

Modulo $V$, products in $V_8$ span the six classes
$$
        H^2,\quad HX^2,\quad HX,\quad LX^2,\quad LX,\quad X^3 .
$$
Indeed $HL\in V$ from the construction in §5, and
$$
             L^2=pLX^2+qLX-hX^3\pmod V,\qquad
                  p=2d-r_2,\qquad q=2e-r_3 .
$$
The six classes are independent by their degrees.

In particular $MR-G$ itself has such coordinates modulo $V$, expressed in this $H$ basis. Every vector of six real coordinates $(a,b_1,c_1,d_1,e_1,g_1)$ is attained by a **single** product in these coordinates. Take
$$
 A_1=H+\ell L+i X^2+jX,\qquad A_2=aH+D L+f X^2+g X .
$$
Set $f=b_1-ai$, $g=c_1-aj$, and
$$
 i=\frac{d_1-\ell b_1-p\ell D}{D-a\ell},
 \qquad j=\frac{e_1-\ell c_1-q\ell D}{D-a\ell}.
$$
The remaining coordinate is $c_1 i+b_1 j-2aij-h\ell D$. Take $\ell=k/D$ and use $1/D$ as small parameter. The expression is analytic there through zero, with value $-hk$. Its derivative in $k$ is nonzero at zero inverse scale. Thus for any prescribed $g_1$ the implicit function theorem gives real finite coefficients with the exact six entries.

In the polar pair take $\kappa=t^2$, $t>0$, and the two half-differences $\sqrt t(A_1+A_2)$ and $\sqrt t(A_1-A_2)$. The two products have means $M\pm tR$. Their half sum and their difference divided by $4t$ equal
$$
   M^2+t^2R^2-t(A_1^2+A_2^2),\qquad MR-A_1 A_2 .
$$
The factorization just proved makes the second quantity any prescribed $G$ modulo $V$. The first tends to $M^2$, proving (9). The same density argument as in §5 removes the condition $h\ne0$. Formula (9) is a closure statement. The simultaneous limit has a redundancy, since changing $M$ infinitesimally along $R$ can be compensated to first order by the $R^2$ shift of $G$ and by changing $b$ when $G=MR$ modulo $V$.

In fact there is a two-parameter extension in which the first four spaces, $G$ and a single chosen factorization all stay fixed. For $A_1,A_2\in V_8$ with $A_1 A_2=MR-G$ modulo $V$ and any $s_1,s_2\ge0$, one has
$$
   \left(M^2+bG+s_1s_2 R^2-s_1 A_1^2-s_2 A_2^2+V\right)G+V
                                       \subseteq K_{44}.           \tag{10}
$$
For $s_1s_2>0$ and $h\ne0$, use $t=\sqrt{s_1s_2}$ and the half-differences $\sqrt{s_1}A_1\pm\sqrt{s_2}A_2$. The same calculation gives (10) exactly with genuine real products. The boundary follows by continuity. At $h=0$ the displayed inclusion holds for every factorization that exists, by transporting $A_1,A_2$ with the basis and adjusting $G$ accordingly. Conversely a general true marked pair with half-differences $N\pm t K$ and $t>0$ is obtained with $s_1=1$, $s_2=t^2$, $A_1=N$, $A_2=K$. Thus (10), allowing the choice of factorization, retains the entire dominant chart. This formula does not assert that every factorization gives the same upper outputs.
