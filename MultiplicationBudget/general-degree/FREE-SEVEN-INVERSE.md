# Real upper inverse for the free-seven center

This uses the common seven of [FREE-SEVEN-56](FREE-SEVEN-56.md).
In the notation of that note, $V_4$ has basis
$$
 (1,X,X^2,Q,L,H),\qquad Q=X^4+tX^3,\quad L=X^5+uX^3,\quad
 H=X^7+aX^6+bX^3 .
$$
For any centered monic fourteen $T$ set $V_5=V_4+\mathbb R T$.
It is harmless to leave the rows of $T$ on $V_4$ unreduced.

**Theorem.** All 34 upper coefficients $N_{54},\ldots,N_{21}$ of a
monic centered real target at degree 56 can be prescribed simultaneously
in the common center. Realize them with $t=0$, $u\ne0$, two true products
of monic fourteens, two distinct real final factors of degree 28, and
full derivative rank 34. The same statement holds for actual eight-product
programs of history 49. In those programs one can simultaneously prescribe
$N_{14},N_7,N_{4},N_3,N_2,N_1,N_0$ by readout. The projection theorem
includes the pure monomial and the sign wall in §4.

A restriction with real content is that for $N=X^{56}+cX^{38}+\Pi_{37}$
and $c>0$, every common center with separated positions as in §4 must
have $a=0$. In particular this same projection onto the upper rows with
$a\ne0$ fails. It would be incorrect to infer a scalar gap, or even a
gap in the upper projection after closure.

The theorem does not control the full block through row six.

## 1. Two genuine positions and the three upper blocks

For polynomial parts at infinity write $[\,]_+$. From the target compute
$$
 T=[N^{1/4}]_+,\quad B=[\sqrt N]_+-T^2,\quad
 C=\left[\frac{N-(T^2+B)^2}{2T}\right]_+ .
$$
These have degrees $14,\le13,\le13$. Only $C_{13},\ldots,C_7$ are
used. Together with all the entries of $B$ and the thirteen free entries
of $T$ these are triangular coordinates for the requested 34 rows.

Take monic sevens $R,U$ in $V_4$ and $Z\in V_4\cap\Pi_5$. Define
$$
 \begin{aligned}
 P_1&=(T+R)^2-(U+3Z/8)^2,\\
 P_2&=(T+4R)^2-(2U-3Z/4)^2 .
 \end{aligned}
$$
Each displayed difference of squares is one real product. Their
combinations are
$$
 \begin{aligned}
 (4P_1-P_2)/3&=T^2-4R^2-2UZ,\\
 (P_2-P_1)/6&=TR+(5/2)R^2-U^2/2+5UZ/8-9Z^2/128 .
 \end{aligned}                                                     \tag{1}
$$
In particular the difference has a genuine pivot at degree 21.
Use the second combination minus $2T$, plus an old readout $v_0\in V_4$,
as $J=TR+D$, where
$$
 D=(5/2)R^2-U^2/2+5UZ/8-9Z^2/128-2T+v_0,\quad \deg D\le13 .
$$
Put
$$
 \Xi=[RD/T]_+,\quad \Psi=RD-T\Xi,\quad
 \Lambda=B+R^2/2+\Xi-1/8,\quad M=T^2+\Lambda,\quad k=9/2 .
$$
Then $M$ is the first combination in (1) plus an old readout if
$$
                    F=B+k(R^2-T)+2UZ+\Xi\in V_4 .                  \tag{2}
$$
Here $v_0$ only affects the constant of $\Xi$.
For the final product $(M+J)(M-J)$ we have the identity
$$
 M^2-J^2-(T^2+B)^2=-2T\Psi-D^2+\Lambda^2-B^2-T^2/4 .
$$
The right hand side has degree at most 27. Thus (2) realizes
all rows down to 28. The remaining seven rows are equivalent to
$$
     \left[\frac{\Lambda^2-B^2-D^2-T^2/4}{2T}\right]_+-\Psi
                              =C\qquad\text{in degrees 13 to 7}.   \tag{3}
$$
The quotient on the left uses only $\Lambda_{\ge7},D_{\ge8}$ and
the fixed data in those degrees. In particular $v_0$ enters (3)
only through $-\Psi$.

## 2. Solving the mean equation with a spare linear variable

Hereafter use $t=0$. Let
$$
 \begin{aligned}
 W&=X^7+aX^6+vX^5+wX^4+cX^3,\qquad V=W+\rho L+\sigma X^4,\\
 R&=W+I,\quad I=dX^2+eX,\qquad U=V+P,\quad P=pX^2+qX,\\
 Z_0&=zX^5+az X^4+zuX^3+h_0X^2+j_0X,\qquad Z=Z_0-k I,\\
 h&=h_0-kd,\quad j=j_0-ke,\quad b=c-uv .
 \end{aligned}                                                     \tag{4}
$$
Use $\rho=\sigma=0$ for $a\ne0$. Choose $\sigma$ outside $\{0,B_{11}/k\}$ for
$a=0$. Define
$$
 F_0=B+k(W^2-T)+2VZ_0+\Xi .
$$
Then
$$
                   F=F_0+k I^2-2k(\rho L+\sigma X^4) I+2PZ .                \tag{5}
$$
In degrees six, five and three $\Xi$ depends only on
$D_{13},\ldots,D_{10}$ and $R_7,\ldots,R_4$ besides $T$.
These data are independent of $d,e,p,q$. The polynomial $\Xi$ has
degree at most six.

Solve $(F_0)_{13},\ldots,(F_0)_8=0$ in descending order.
The first two give
$$
 a=-B_{13}/(2k),\qquad 2z=-B_{12}-k(a^2+2v-T_{12}).
$$
Choose $v$ making $z\ne0$. For $a=0$ choose $\rho$ so that
$2k\rho\ne z$ and $B_{10}+2\rho z\ne0$.
Row 11 determines $w$ by
$$
                 B_{11}+k(2w+2av-T_{11})+4az=0.
$$
Take $c$ large. Rows ten through eight then solve for $u,h_0,j_0$
with pivots $2z,2,2$. Directly,
$$
             u=-kc/z+O(1),\qquad h_0=O(1),\qquad j_0=(-z+2k\rho)c+O(1).
$$
Only after row ten is solved need one insert the value of $u$ in
$V$, since the contribution of $\rho u X^3 Z_0$ starts at row eight.
The terms linear in $c$ from $2kac$ and $2azu$ cancel
in row nine. In row eight the terms from $2kvc$ and $2vzu$ cancel,
leaving $2cz+4\rho zu$ besides $2j_0$ and bounded terms.
Choose
$$
              e=(j_0-z(u^2+b))/k,\qquad j=z(u^2+b).
$$
Thus $e=-kc^2/z+O(|c|)$ and
$$
                         X^2 Z=zH+zuL+hQ\in V_4.                   \tag{6}
$$
This makes (2) independent of $p$.

For the two remaining tests on $F$ write
$$
 q_*=-\frac{(F_0)_6-a(F_0)_7}{2z}+\frac{k\rho e}z,\qquad
 G_*=\frac{(F_0)_3-u(F_0)_5-b(F_0)_7}{2}.
$$
Then $q_*=k(1-4k\rho/z)c^2/(2z)+O(|c|)$ and $G_*=O(c^2)$.
Indeed $(F_0)_6=-k(1-2k\rho/z)c^2+O(|c|)$, with quadratic terms
from $kc^2+2(c+\rho u)zu$, while rows seven, five and three are
$O(|c|)$.
For $\Xi_3$ one uses $D_{10}=O(|c|)$ and $D_{13},D_{12},D_{11}=O(1)$.
The tests $F_6-aF_7=F_3-uF_5-bF_7=0$ become by (5)
$$
 \begin{aligned}
 q&=q_*+k(\sigma-a\rho)d/z,\\
 0&=G_*+kde+ku\sigma e+k\rho(u^2+b)d+q(h_0-kd-ua z).
 \end{aligned}                                                     \tag{7}
$$
After substitution the coefficient of $d$ is
$-3k^2(1-2k\rho/z)c^2/(2z)+O(|c|)$, the constant is $O(|c|^3)$ and the
quadratic coefficient is $-k^2(\sigma-a\rho)/z$. Thus for sufficiently
large $c$ there is a simple real root, directly linear for
$\sigma=0$ and with positive discriminant otherwise. This finishes
(2) while retaining all choices of $p,v_0$.

## 3. Seven linear solves

Vary $p$ while keeping the preceding choices. By (6) its term
in $5UZ/8$ can be absorbed by $v_0$. Hence at $p=0$ the derivative
of $D$, after this free adjustment, is
$-(V+qX)X^2$, and the quadratic coefficient is $-X^4/2\in V_4$.
The changes have degree at most nine, so they affect the quotient
in (3) only in degrees at most eight. In particular they do **not**
affect that quotient in degrees 13 through 10.

The $V_4$ readout in (3) acts by subtracting
$R V_4\bmod T$. In degrees 13 through 10 its columns come from
$R^2-T,RL,RQ$. Once these four entries are set, the last three
are always obtained in order by $RX^2,RX,R$ with unit pivots.
Thus it suffices to test the extra column
$$
                    P_* = R(V+qX)X^2\bmod T                        \tag{8}
$$
against the first three. Lower rows affected by $p$ are evaluated
only after $p$ is fixed.

If $a=0$, the three old columns have zero coefficient in row 13.
In (8) that coefficient is
$$
           2w+\sigma-T_{11}=\sigma-B_{11}/k\ne0 .
$$
The old columns span the next three rows exactly when
$$
    2c+v^2-T_{10}-(u+v)(2v-T_{12})
                =(-B_{10}-2\rho z+(u+v)B_{12})/k\ne0 .
$$
This follows from the choice of $\rho$ when $B_{12}=0$, and
otherwise from $|u|\to\infty$.

If $a\ne0$, use $\sigma=0$ and on these four entries define
$$
 \begin{aligned}
 L_0(Y)&=Y_{10}-aY_{11}+(a^2-v-u)Y_{12},\\
 L_*(Y)&=L_0(Y)-Y_{13} L_0(R^2-T)/(2a).
 \end{aligned}
$$
The three old columns have distinct pivots and are killed by $L_*$.
For (8), division subtracts
$(X^2+2aX+a^2+2v-T_{12})T$. Its coefficients are independent
of $c$. Thus $(P_*)_{13}=O(1)$, $(P_*)_{12}=2c+O(1)$, and
$$
 (P_*)_{10}-a(P_*)_{11}
      =e+q+O(|c|)=-kc^2/(2z)+O(|c|).
$$
Here $d$ cancels exactly. Since $L_0(R^2-T)=O(|c|)$, it follows that
$$
                    L_*(P_*)=3kc^2/(2z)+O(|c|)\ne0.
$$
This proves the seven solves in both cases. The output does not
depend on any limiting choice of $c$. A sufficiently large finite
choice works.

At any such solution the mean equations have independent triangular
pivots (including the simple solve (7)), and the last seven equations
have the just proved derivative rank. More directly, retain fixed
$v,c,\rho,\sigma$ in a neighborhood. All the mean solves continue there
by the implicit function theorem, using (7) also when the base has
$a=0$ and nearby $a$ changes. The same four-by-four linear solve
continues without choosing a branch in $a$. The old corrections are
obtained by linear readout. This gives a local analytic right inverse
on all 34 rows.

Now pass to the two-sided 49 approach of FREE-SEVEN-56 §1.
The fourteen can be reduced first by $V_4$ and all its old terms
then restored on the varying effective basis. The upper derivative
rank persists, so all 34 specified entries are realized exactly for
small nonzero approach parameter. Finally use the fourteen, the
effective $H-X^8/s$, $Q$, $L+X^6/s$ and $\Pi_2$ as successive
readouts. They set $N_{14},N_7,N_4,N_3,N_2,N_1,N_0$
with nonzero pivots since $t=0$ and $u\ne0$.

## 4. A real obstruction and a singularity forced away from $a=0$

Here allow any $t$ and any two actual products of monic fourteens.
Assume their difference has degree 21 and the two final monic
operands differ in degree 21. These conditions include (1).
Write the final operands as $M\pm\sqrt K J$, $K>0$, with $J$
monic of degree 21. Old readouts on the two earlier products can
be absorbed by changing constants of the final operands. Hence
$N=M^2-KJ^2$ modulo $V_5$. Use the canonical $T=[N^{1/4}]_+$
as before. Indeed, if the two earlier products are taken on an
initial fourteen $T_0$, the upper part of $M$ is $T_0^2+T_0 V$
modulo $\Pi_{14}$ for some $V\in V_4$. Taking the fourth root
gives $T_0+V/2$ modulo constants, still a representative in $V_5$.

Write $J=TR+D$ by monic division. Then $R\in V_4$ is a monic seven,
since the two earlier products differ by $T V_4$ modulo $\Pi_{14}$.
The analogue of the mean formula is
$$
 M=T^2+B+(K/2)R^2+K[RD/T]_+-K^2/8.
$$
It follows by expanding the square root at infinity. The old final
readout cannot contribute at any of these nonnegative powers.
There are distinct real positions $\lambda_1,\lambda_2$ with
$$
        M+\lambda_i J\equiv
            (T+\lambda_i R/2)^2-(r_i R+S_i)^2 \pmod {V_5},
       \qquad S_i\in\langle1,X,X^2,Q,L\rangle .
$$
In fact each earlier product agrees with one such position modulo
$V_5$. Comparing degrees 21 through 15 fixes the operand half sum
up to a constant, absorbable in the readout.

Suppose $a\ne0$ and $B_{13}=B_{12}=B_{11}=0$. For each marked
position put $\lambda=\lambda_i,r=r_i,S=S_i$. Row 13 gives
$$
         4r^2=\lambda^2-4d\lambda-2K=:\mathfrak q(\lambda),
                  \qquad d=D_{13}/(2a).
$$
In particular $\lambda\ne0$. Rows 12 through 10 are
$$
       B+\lambda(D-d(R^2-T))+2rRS+S^2=0
                             \qquad\text{in those three rows}.
$$
Set $c_*=(D-d(R^2-T))_{12}$. Row 12 gives
$2rS_5=-\lambda c_*$. Eliminate rows 12 and 11 by taking
the linear functional on rows 12 through 10 that annihilates
$RL,RQ$ and takes value one on $X^{10}$. Thus
$$
                   S_5^2=\nu+\mu\lambda,\qquad \nu=-B_{10}
$$
for some common $\mu$. Opposite signs of the two positions give
$\nu\ge0$ by interpolation. On a single sign component
$\mathfrak q>0$ with $c_*\ne0$, use
$$
        \frac{S_5^2}{\lambda}
               =\frac{c_*^2\lambda}{\mathfrak q(\lambda)} .
$$
The derivative of the right side is
$-c_*^2(\lambda^2+2K)/\mathfrak q(\lambda)^2<0$.
Comparing $\nu/\lambda+\mu$ at the two positions gives $\nu>0$.
If $c_*=0$, every point with $\mathfrak q>0$ has $S_5=0$.
For two positions of the same sign at most the nearer one to the
origin can have $\mathfrak q=0$. Nonnegativity there and zero
at the farther position again give $\nu\ge0$.

Consequently $B_{10}\le0$ is necessary. In equality both values
of $S_5$ are zero and $\mu=0$. This gives a rank loss even in
the full 49-control high map. To see it, before specializing the
upper coefficients use the same elimination with
$B$ replaced by
$$
                B-\frac{B_{13}}{2a}(R^2-T)
$$
in the three rows. The identity $S_{i,5}^2=\nu+\lambda_i\mu$
continues to hold with $\nu$ minus the functional of this adjusted
$B$. At equality the two distinct positions give
$d\nu+\lambda_i\,d\mu=0$, hence $d\nu=0$. Since $B$ vanishes
on all four rows there, the variations in the functional and in
$(R^2-T)/(2a)$ do not contribute to $d\nu$. The resulting covector
on the upper target is nonzero, with coefficient $-1$ on $dB_{10}$.
The exception $a=0$ is essential even for this differential
conclusion, as the full-rank construction in §§1–3 shows.

## Exact cross-check

[free_seven_inverse.py](free_seven_inverse.py) uses SymPy to reconstruct
three examples over the rationals or a real quadratic extension. It
forms both products, checks the old readouts and computes the final
product directly. The examples include the pure upper monomial and
the case $B=X^{10}$. The proof for arbitrary real data is above.
The [run record](free-seven-inverse-replay.txt) also includes the arbitrary
low directions of [FIXED-LOW-FLAG](FIXED-LOW-FLAG.md).
