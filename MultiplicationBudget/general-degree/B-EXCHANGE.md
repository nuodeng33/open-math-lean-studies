# B and the exchange of the two degree-twelve inputs

This note uses the centered monic chart of [J44F](../degree32/function-field-abc/J44F/README.md), with its two
degree-twelve inputs ordered, and retains every one of the
27 output coordinates. It gives a parity formula involving
only poles in an exchange pencil. The result is partial. We exclude poles on an open set of bounded prefixes and
exhibit three types of contributing branches. Exhaustion and the
parity of their total contribution remain open.

Unless a statement explicitly concerns real inputs, work over
the algebraic closure of the generic target field in characteristic
zero. Curve orders are taken on the normalization there. In particular
a simple pole in a chosen parameter is not assumed to be a
simple point over the pencil.

## 1. The pencil and the parity to be tested

Write $S=X^2,\ Q=X^4,\ E_+=\langle Q,S,X\rangle,\ E=E_++\langle1\rangle$.
The fourth prefix has eight coordinates in centered units, as
in [DROP-B](DROP-B.md) §1. It gives $V_8=\langle E,H\rangle$ and
$V=\langle V_8,T\rangle$. At first $H,T$ are just ordinary
echelon representatives, without constants. Choose
$$
 D\in H+E_+,\qquad M\in T+V_8^+,\qquad N\in V_8^+ ,
$$
where the plus superscript removes constants. These make
$8+3+4+4=19$ parameters. Introduce eight more affine variables
$c,d_*,e,f,g$ and $P_*\in E_+$, and consider
$$
  Y=(D+c)(M^2-N^2)+d_* D M+eDN
        +(M+tN)P_*+fM+gD\pmod E .                                  \tag{1}
$$
At $t=1$ this is precisely the ordinary B output. Indeed the
three monic factors without constants are $D,M+N,M-N$. Their
three pairwise products have arbitrary independent coefficients
by adding constants in the three factors, with the two degree-20
coefficients combined by an invertible constant change. All
remaining single-factor terms lie in $V$, and $P_*$ is the
extra quartic readout in the degree-20 input. This is the
coordinate form of J44F (4). The parameter change is triangular
and invertible.

Fix a geometric generic $Y$. The inverse family has a curve
over the $t$-line since (1) is dominant and generically finite
with $t$ adjoined to the target. Complete and normalize its
horizontal components. Keep all of them, including components
that may have no finite affine point over $t=1$. The original
affine fiber at $1$ is finite étale. Its points are simple on
the curve and are unramified over $t$, by the invertible source
Jacobian. Call a point over a finite parameter an escape if
some original affine coordinate has a pole there. All other
points over $1$ are precisely the original affine fiber.

The involution
$$
               (t,N,e)\longmapsto(-t,-N,-e)
$$
extends to the normalized complete curve, permuting components
if needed. Write $d_B$ for the ordinary generic complex degree.
Then
$$
 d_B\equiv
 \sum_{\text{escapes above }1}\operatorname{ord}(t-1)
 + \#\{\text{fixed points above }0\}\pmod2 .                         \tag{2}
$$
Indeed every fiber of this proper curve has the same total
length. Points above $0$ not fixed by the involution pair at
equal orders. A fixed point has an odd order for $t$, since
the local involution has derivative $-1$ and $t$ changes sign.
The derivative cannot be $+1$ since a nontrivial finite order
automorphism of a smooth curve in characteristic zero has a
nontrivial linear term at a fixed point. There is no finite
fixed point above $0$ at generic $Y$, by the source condition
$N=e=0$. In particular every candidate there has the coefficient
$q=N_8$ tending to zero or infinity, since $q$ changes sign.
No assertion of flatness of the affine family at $t=0,1$ is
used in (2).

**No escape at bounded ordinary shape.** This holds at any
prescribed finite $t_0$ and for generic $Y$, including over the
fourth-product divisor. Change to $M'=M+tN$, absorb $d_*t$ in
$e$, and absorb $f tN$ into $gD$ modulo $E$. All seven
affine columns other than that of $c$ now depend only on the
new 19 shape coordinates and are independent of $t$. Their
degrees are at most 20. The coefficient $c$ is recovered at
24 with unit pivot, since its column is
$(M')^2-2tM'N+(t^2-1)N^2$. Take the closure over the affine
19-dimensional base of the graph of the 7-plane of the other
columns in the Grassmannian. This graph has dimension 19, as
full column rank holds generically by dominance at $1$. Its
closed subset over a rank loss has dimension at most 18.
If the shape is bounded and $Y$ finite, the other seven
columns give a bounded total vector after subtracting the
bounded offset and $c$ column. Thus any escape with bounded
shape can contribute at most $18+1+7=26$ output dimensions,
using the limiting 7-plane. At full rank all coefficients
remain bounded. This argument works equally at each fixed
$t_0$ of interest and requires no particular prefix guard.

## 2. Bounded canonical prefix

Use now J44F §§1,3. On $h\ne0$ choose $H$ so $T=HL$ with
$$
 H=X^8+A X^6+B X^5+H_4 Q+\chi X^3+H_2 S+H_1X,\qquad
 L=Q+kS+lX,\qquad h=\operatorname{res}(H/L)=\chi-Al-Bk+2kl .
$$
In terms of the given target,
$$
 k=(Y_{30}-3A)/2,\quad l=(Y_{29}-3B)/2,\quad
 \chi=(5AB-A Y_{29}-B Y_{30})/2+Y_{27}/3-Y_{30}Y_{29}/6 .
$$
Write
$$
 D=H+R,\quad M=H J+P,\quad J=L+a,\quad N=qH+U,\qquad R,P,U\in E_+.
$$
For a polynomial of degree at most eight with no seventh
coefficient, $\pi$ is reduction modulo $H,E$, with coordinates
$6,5,3$. Put
$$
 K=K_2 S+K_1 X,\qquad
 K_2=R_2+(k-A)R_4,\quad K_1=R_1+(l-B)R_4,\qquad
 \sigma=\operatorname{res}(RL^2/H).
$$
The first two entries of $\pi(RL)$ are $K_2,K_1$ and
$$
      \sigma=-h R_4+(2l-B)K_2+(2k-A)K_1.                            \tag{3}
$$

**Claim.** At any point above $t=1$ where the canonical $H$
remains bounded and $h,q,K$ have finite nonzero limits
($K$ as a vector), there is *no* escape.
Here $q$ is automatically bounded if $h$ has a nonzero limit.
In (2) this deletes the entire stated region of the pencil.

For clarity the formulas for the upper elimination follow.
They are independent of $t$ because $(M+tN)P_*$ stays in
$V^2$ and has degree at most 16. Write $[\,]_{>0}$ for the
strictly positive polynomial part and $\operatorname{res}$ for
the coefficient at $-1$. Use
$$
\begin{aligned}
 a&=\operatorname{res}(Y/T^2)/(2h),&
 R&=[Y/T^2-H-2aH/L]_{>0},\\
 F_1&=Y-DH^2J^2,&
 q^2&=-\operatorname{res}(F_1/(HT))/h,\\
 b&=\tfrac12[(F_1+q^2 D H^2)/(HT)]_{>0},&
 G&=Y-D((HJ+b)^2-q^2H^2),\\
 w&=-\tfrac12[G/(DH)]_{>0},&
 w^\perp&=w-w_4L .
\end{aligned}
$$
These quantities are bounded under the hypotheses. With unknown
$m,n$ the remaining upper equations are
$$
\begin{aligned}
 P&=b+mL,\qquad qU=nL+mK+w^\perp,\qquad
 2m\sigma=\operatorname{res}(G/(DH)),\\
 c&=-2m,\qquad d_*=2n+(2a-2R_4)m-2w_4,\\
 \operatorname{res}(Y/H)&=\operatorname{res}(R(P^2-U^2)/H).
\end{aligned}                                                           \tag{4}
$$
These are J44F with $n$ translated by $m(R_4+a)+w_4$. They
also follow by dividing successively at $T^2,HT,DH$ and
retaining the positive part and residue each time. In this
elimination $[RL^2/D]_{>0}=R_4L+K$. No division by $\sigma$
is needed in (4).

Set
$$
 F=Y-(D-2m)(M^2-N^2)-d_* DM,\qquad D_F=[F/H]_{\ge0}.
$$
The remaining equations say
$$
\begin{aligned}
 D_F&\equiv e(qD+U)+(J+tq)P_* \pmod{\langle1,J\rangle},\\
 0&=\pi\big((F-eDN-(M+tN)P_*)\bmod H\big).
\end{aligned}                                                           \tag{5}
$$
The seventh coefficient after reduction is zero by (4).
The quotient $D_F$ is in $\langle H,LE_+,E\rangle$, a direct
sum since $h\ne0$. Its $H$ coordinate is $eq$, and its
$LE_+$ coordinate is $LP_*$. Both are uniformly recovered
from $D_F$, since $D,H$ differ by a member of $E_+$ and $q$
has nonzero limit.

At an escape at least one of $m,n$ has a pole by §1.
If $|n|\gg 1+|m|$ in the sense of strictly higher pole order,
then $U\sim nL/q$, $P=o(n)$. Equation (5) first gives
$D_F/n^2\to L^2/q^2$ modulo $E$ and hence
$e=o(n^2),\ P_*/n^2\to L/q^2$. In fact the possible
$m(P^2-U^2)/H$ term in the quotient is constant. The second
line divided by $n^3$ now gives $-\pi(L^2)/q^3=0$ at the
limit, impossible by the invertibility of $\pi(L\,\cdot)$
on $E_+$.

Thus $m$ has a pole and $n=O(m)$. Introduce
$$
 x=1/m,\quad u=n/(mq),\quad p=L+xb,\quad
 Z=xU=uL+rS+sX,\quad rS+sX=(K+xw^\perp)/q,\quad
 d=xd_*=2qu+2a-2R_4-2xw_4 .
$$
Write $C=xe,\ v=x^2P_*$, and $\mathcal X=x^2 D_F$.
The quotient equation is now
$$
        \mathcal X\equiv xCq D+C Z+(J+tq)v
                              \pmod{\langle1,L\rangle}.                 \tag{6}
$$
The following expansion is exact modulo constants:
$$
\begin{aligned}
\mathcal X={}&-(p^2-Z^2)+4(Jp-qZ)-[R(p^2-Z^2)/H]_{>0}-d p\\
 &+x\{2H(J^2-q^2)-2D(Jp-qZ)-d D J\}\\
 &+x^2\{[Y/H]_{>0}-DH(J^2-q^2)\}.
\end{aligned}                                                           \tag{7}
$$
It follows by expanding $F$. In particular $\mathcal X,v$
are bounded. Since the projection of $Z$ on $E_+/\langle
L\rangle$ has nonzero limit, (6) gives bounded $C$.
Taking the residue after division of (6)–(7) by $L$ shows
$2rs=O(x)$. At the limit $d_0=rS+sX$ therefore lies on
one nonzero coordinate axis. The $LE_+$ coordinates give
$v\to(3+u^2)L+2u d_0$ as a limit identity.

Write $\mathcal R(B)=\pi(B\bmod H)$, extending it to discard
the seventh coefficient when applied to individual summands.
The last three equations of (5) are exactly
$$
 0=\mathcal R\left(
 (p+Z)(2(p-Z)-v)-(t-1)Zv
 -xR(p^2-Z^2+d p+C Z)+x^3Y
 \right).                                                              \tag{8}
$$
At $x=0,t=1$ this gives
$-(1+u)^3\pi(L^2)-3(1+u)^2\pi(Ld_0)=0$, because $d_0^2\in E$.
The columns are independent. Thus $u\to-1$.
In (6) the $E$ coordinates modulo $1,L$ now require
$d_0^2$ to lie in $\langle1,L,d_0\rangle$. Indeed the
only other potentially troublesome term is
$[R(2Ld_0-d_0^2)/H]_{>0}=2R_4d_0$.
The $X$ axis is impossible, and the $S$ axis requires
$l\to0$. Thus $r$ has a nonzero limit and $s=O(x)$.
The same $E$ coordinate along $X$ shows $l=O(x)$, since
modulo $1,L$ the $X$ coefficient of $r^2Q$ is $-lr^2$
and every other contribution there is $O(x)$ (terms
proportional to $1-u^2$ multiply $K$, whose $X$ coordinate
is $O(x)$). From (3) and (4), at the limit
$$
          h=\chi-Bk,\quad R_1=B R_4,\quad
          R_4=-Bqr/h,\quad C=d-kr,\quad d=2a-2q-2R_4.                 \tag{9}
$$
Here the formula for $C$ uses the $S$ coordinate of (6).

## 3. The order at the remaining axis

All equalities giving leading coefficients below are evaluated
at the limit. The variables $A,B,H,R,q,r,u$ may themselves
approach their limits more slowly than $x$. Therefore in
extracting a coefficient of $x$ in (8) we first subtract
the exact expression at the moving $u,L,r$ with
$p=L,\ Z=uL+rS,\ v=(3+u^2)L+2urS$.
Set $w_0=u+1$. This gives
$$
 0=-w_0^3\pi(L^2)-3r w_0^2\pi(LS)
       +(t-1)(4\pi(L^2)-6r\pi(LS)+o(1))+
         x\{\mathcal D+o(1)\}.                                        \tag{10}
$$

The first two columns retain the moving prefix. The coefficient is
$$
                       \mathcal D=q r^3(1,0,B).                        \tag{11}
$$
We give the calculation. At the limit write
$$
             RL-R_4H=qr(X^6+B X^3)+b_E,\qquad b_E\in E .              \tag{12}
$$
This follows since $\sigma=0$, $K_1=0$, $l=0$. In particular
the third coordinate of $\pi(RL)$ is $Bqr$.

Let $s'=\lim s/x$ and set
$v'=\lim(v-(3+u^2)L-2urS)/x$. This limit exists by taking
the $LE_+$ component in (7) and using $s=O(x)$. The first
order change in the first product in (8) is
$rS(2b-2s'X-v')$, since the second factor vanishes at the
limit. To read the coordinates $4,1$ of $v'$ from (6),
use rows $8,5$ of (7). The changing $L$ has already been
accounted for in subtracting the moving expression. At these
two rows the derivative of the first line of (7) in $p,Z$
equals $2L(b-s'X)$. The second line after division by $x$
can be written modulo $E$ as
$$
 -2 L(RL-R_4H)+2qrDS+(2R_4-4a)(RL-R_4H)+C_H H,
 \qquad C_H=2(a^2-q^2)-da+(2R_4-4a)R_4 .
$$
Inserting (12) and $C_H-Cq=-dR_4+qkr$ gives
$$
\begin{aligned}
 [2b-2s'X-v']_4 &= 2(b_E)_4-2qr A+qr k+d R_4,\\
 [2b-2s'X-v']_1 &= 2(b_E)_1-2qr(\chi-Bk)+B(dR_4-qkr).
\end{aligned}
$$
Finally the other term of order $x$ to *subtract* in (8) is
$$
   2r\,\mathcal R(RSL)-r^2\,\mathcal R(RQ)
        +(d-C)\mathcal R(RL)+Cr\,\mathcal R(RS).
$$
The four reductions are respectively
$$
 ((b_E)_4-Aqr,0,(b_E)_1-\chi qr),\quad
 (qr-kR_4,0,-\chi R_4),\quad (qr,0,Bqr),\quad (R_4,0,B R_4).
$$
For the first one, the term $Bqr X^3$ in (12) cancels the
fifth row of the reduction of $qrX^8$. Using (9) gives (11).

The limiting columns $\pi(L^2),\pi(LS)$ are
$(2k-A,-B,-\chi),(1,0,0)$. Equation (10) first forces
$w_0^2,t-1=O(x)$ by independence and $r\ne0$. On division
by $x$ it then forces $\mathcal D$ to lie in the span of
these two columns. This is impossible by (11) since
$B=Y_{29}/3\ne0$. This proves the claim.

## 4. Scope

In the parity test (2), a fixed point over zero must have $q$
tending to zero or infinity. An escape over one requires an
unbounded canonical $H$, a vanishing $h$, or a vanishing $q$
or $K$. At a bounded canonical prefix with $h$ staying nonzero
the $q^2$ formula in §2 excludes $q$ tending to infinity.
Also $K=0$ at such an escape implies $R=0$ at the limit if
$m$ has a pole, by (3)–(4). This note does not evaluate the
exceptional contributions. In particular it does not assert
that the degree is even or that any real target is missing.

## 5. Removing the condition on q above 1

The exclusion above $1$ also holds when $H$ is bounded,
$h,K$ have nonzero limits, and $q\to0$. All comparisons
refer to the same normalized branch. The proof needs the full
three low rows.

By (4), if the shape is unbounded then $U$ must be unbounded
and $1+|m|=o(\|U\|)$. Indeed $mK+w^\perp=q(U-U_4L)$ and
$K$ stays away from zero. Also $n=qU_4=o(\|U\|)$.
In the unscaled notation of §2 the last three equations are
$$
 0=\mathcal R\left((2m-R)(P^2-U^2)
          -R(d_*P+eU)-(P+tU)P_*+Y\right).                            \tag{13}
$$
Write $U=yL+V$, $V\in\langle S,X\rangle$.

### 5.1. Dominant L

First take $V=o(y)$. The quotient equations give
$P_*/y^2\to L$ as in §2. In (13), $\pi(L^2)\ne0$ forces
$|e|\gtrsim |y|^2$. Since $\pi(RL)$ has nonzero limit,
$e/y^2$ has a finite nonzero limit and $\pi(RL)$ is proportional
to $\pi(L^2)$. By $h\ne0$ this forces $R=\rho L$ in the
limit, with $\rho\ne0$. By (4) also $\sigma=0$ there.
In (5) the $E$ coordinates modulo $1,L$ give
$e(V+q(R-R_4L))=O(y^2)$, hence $V$ is bounded.
Now $m$ is bounded, $w^\perp$ is proportional to $K$ at
the limit, and $\operatorname{res}(G/(DH))=0$.

These conditions cannot hold on a generic target. There are
five available prefix variables $A,B,H_4,H_2,H_1$.
Use $R$ instead of the last three. By the formulas of §2
$a$ is independent of those three and $R$ varies by
$-3\,\delta H$ there. This follows by differentiation since
the higher terms of the quotient do not enter its positive
part or residue. The condition $R=\rho L$ costs two variables.
The condition $\operatorname{res}(L^3/H)=0$ costs one more,
since it depends only on $A,B,k,l,\chi$ and has coefficient
$-1$ on $\chi$. The other three conditions
$q^2=0$, $w^\perp\parallel K$, $\operatorname{res}(G/(DH))=0$
use successively $Y_{19}$, one of $Y_{18},Y_{17}$, and
$Y_{15}$ with nonzero pivots. This gives six independent
conditions with only five variables, as claimed.

### 5.2. A nonzero transverse leading direction

Take a scalar $\lambda$ comparable to $\|U\|$, with
$U/\lambda\to a_0L+v_0$, $v_0\in\langle S,X\rangle$ nonzero.
From the quotient equations $P_*=O(\lambda^2)$ and
$e=O(\lambda)$, the latter by the $E$ coordinates modulo
$1,L$. Hence $\operatorname{res}(v_0^2/L)=0$, so $v_0$
is on one of the axes. Indeed modulo $E$ the leading quotient
$D_F/\lambda^2$ is $(a_0L+v_0)^2$, and its $H$ coefficient
is zero in the limit. Thus
$P_*/\lambda^2\to a_0^2 L+2a_0v_0$. Dividing (13) by
$\lambda^3$ forces
$a_0^3\pi(L^2)+3a_0^2\pi(L v_0)=0$, whence $a_0=0$.
In the $E$ coordinates of (5) this leaves
$v_0^2\in\langle1,L,v_0\rangle$. The term
$[R v_0^2/H]_{>0}$ vanishes by degree. Consequently the axis
is $S$ and $l\to0$.

Choose $\lambda$ to be the $S$ coefficient in $V$ and write
$$
 U=yL+\lambda S+zX,\qquad y,z=o(\lambda),\qquad M_0=1+|m|.
$$
Equation (4) gives $q\lambda=O(M_0)$, $n=o(M_0)$ and
$d_*=O(M_0)$. The quotient $E$ equation first gives
$e/\lambda\to-k$. More precisely the $H$ and $LE_+$ components
of (5) give
$$
 \lambda z=O(M_0),\qquad
 P_*=(3m^2+y^2)L+2\lambda yS+O(M_0).                                  \tag{14}
$$
To check the first bound, in $D_F$ modulo $E$ retain
$3m^2L^2+U^2+O(M_0)$. Indeed $[R(P^2-U^2)/H]_{>0}\in E_+$,
and $2m(P^2-U^2)/H$ has no positive polynomial part.
The other terms of quadratic order follow from (7) with
the scaling removed, using $qU=O(M_0)$. Division by $L$
and taking residues now gives $2\lambda z=eqh+O(M_0)$.
The second assertion follows from $yz=O(M_0)$ and
$S^2,X^2\in E$.

In (13) the cubic terms, modulo $o(\lambda^2)$, are
$$
\begin{aligned}
 &\big(2m(m^2-y^2)-(m+ty)(3m^2+y^2)\big)\pi(L^2)\\
 &\hspace{15mm}-3\lambda\big(2my+t(m^2+y^2)\big)\pi(LS).
\end{aligned}
$$
The remaining part is $\lambda^2\pi(RL)+o(\lambda^2)$,
since $e/\lambda\to-k$ and $l\to0$. This keeps the
moving $t$ in both cubic coefficients. Projection modulo
the two moving columns gives
$\pi(RL)\in\langle\pi(L^2),\pi(LS)\rangle$ in the limit,
so $R\in\langle L,S\rangle$ there. The last equation of (4) gives
$$
       \sigma y^2 +2\lambda yK_1+2yzK_2+2\lambda z R_4=O(M_0)
$$
since $m\sigma$ stays bounded and
$\operatorname{res}(R S^2/H)=0$. If $m$ has a pole, then
$qz=mK_1+(w^\perp)_1$ forces $K_1\to0$. If $m$ is bounded
but $K_1$ has nonzero limit, the last display and $y=o(\lambda)$
give $y=O(1/\lambda)$. Both cubic coefficients above are then
$o(\lambda^2)$, forcing $\pi(RL)\to0$, impossible. Thus
$K_1\to0$ in either case. As $l\to0$, $R\in\langle L,S\rangle$
at the limit and $B=Y_{29}/3\ne0$, this implies $R_4\to0$.
It follows that $R=K_2 S$ with $K_2\ne0$ at the limit.
Therefore $\sigma=-B K_2\ne0$.
Now $m$ is bounded by (4). The $\pi(LS)$ coordinate gives
$$
                        y^2/\lambda\to K_2/3.                         \tag{15}
$$

Finally $l=O(1/\lambda)$. Take the $X$ coordinate modulo
$1,L$ of (5). The $\lambda^2 Q$ term contributes $-l\lambda^2$.
The term $[R U^2/H]_{>0}$ contributes $y^2 K_1$
and $2yzR_4$ there. Everything else is bounded by (14),
as $ez$ is bounded. Returning to the last equation of (4)
and dividing by $y^2$ now gives
$$
 \lambda(R_1-BR_4)/y=\lambda(K_1-lR_4)/y\longrightarrow
                  -\sigma/2=B K_2/2.
$$

Take the fifth coefficient of (13) after reduction by $H$
and divide by $\lambda y$. The surviving terms are
$B y^2/\lambda$, $-2B K_2$ and $B K_2/2$. Indeed
$\pi(L^2)_5\to-B$, $\pi(LS)_5=l=O(1/\lambda)$, and
$\mathcal R(R L S)_5\to-B K_2$ since $R\to K_2S$.
The $\lambda^2$ term has fifth coefficient $R_1-BR_4$,
the $ey$ term has coefficient proportional to $K_1$, and
the product of the bounded $P$ with $2\lambda yS$ has zero
fifth coefficient. The error in (14) is now bounded.
It follows that $y^2/\lambda\to3K_2/2$, contradicting (15).
This finishes the exclusion when $q\to0$ and $K\ne0$.

Thus in (2) the escapes above one require either unbounded
canonical $H$, vanishing $h$, or vanishing $K$. The total number of fixed
points above zero has not been determined.

## 6. A genuine odd-order escape at the missing prefix

The exception at $K=0$ cannot simply be removed. At $t=1$
there is a family of branches of order **three**, dominant over
the full target. This shows that an exchange argument assuming
no odd-order escape would give a false premise. The parity of
the number of these branches is a separate question.

Continue at $h\ne0$ with $H,L$ canonical. Introduce
$$
 A_0=H(L+a)+p,\qquad B_0=H(L+b_0)+\psi+\tau^{-1}L,
 \qquad D=H+\tau R_0,\qquad
 p,R_0\in E_+,\quad\psi\in\langle S,X\rangle.
$$
Here $a,b_0$ and the other letters of this section are fresh
coordinates. Set $M=(A_0+B_0)/2,\ N=(A_0-B_0)/2$.
Use the following representation of the original output at
$t=1$:
$$
 Y_1=(A_0+c_0)\{(D+c)(B_0+b_1)+V_0\}+g_0H\pmod E,
$$
where
$$
 c=-1/\tau+\nu,\quad b_1=b_0/\tau+\kappa,\quad
 V_0=\tau^{-2}L+\tau^{-1}(\psi-\nu L)
        +e_0-b_1(\nu-\tau^{-1}),\qquad e_0\in E .
$$
At any $\tau\ne0$ this is a birational coordinate chart of
(1) with $P_*=(V_0)_+$. Indeed the $L$ coefficient of the
last three entries of $B_0$ in the basis $L,S,X$ determines
$\tau$. Then $A_0,B_0,D$ recover all their displayed coordinates,
and $c,d_*,e$ recover $\nu,b_1,c_0$ by $d_*=b_1+c_0$,
$e=b_1-c_0$. Finally $P_*,f,g$ recover $V_0,g_0$.
These last recoveries are triangular since the constant of
$V_0$ multiplies $M$ modulo $H,E$.

In the braces, the poles cancel identically. The constant term
in $\tau$ of the braces equals
$$
 H^2(L+b_0)+H(\psi+\nu L)
     +R_0L+(\nu b_0+\kappa)H+\nu\psi+b_0 R_0+e_0 .
$$
The residual polynomial after the first two terms ranges
freely and uniquely in $E^2=\langle X^8,X^6,X^5,Q,X^3,S,X,1\rangle$
by varying $R_0,\kappa,e_0$. Use $\pi(R_0L)$ first, whose
matrix has determinant $-h$. Also $\tau^3NP_*\to -L^2/2$.
Thus with $t=1-2j\tau^3$, the full output has an analytic
extension at zero, equal there in independent coordinates to
$$
    Y=(H(L+a)+P)\{H^2(L+b_0)+H C+W\}+g_0H+j L^2
        \pmod E,\qquad P\in E,\ C\in E_+,\ W\in E^2.                 \tag{16}
$$
All 27 coordinates of this map are free. Use the source order
$H_{6,5,3,4,2,1},k,l,a,P_{4,2,1,0},b_0,C_{4,2,1},
W_{8,6,5,4,3,2,1,0},g_0,j$ and target order $3,5,6,\ldots,30$.
At
$$
 H=X^8+X^3,\quad L=Q,\quad a=1,\quad b_0=-1,\quad
 P_i=C_i=W_i=g_0=j=1
$$
for the indicated coordinates, the Jacobian determinant is
$-182736$. See [exchange_sweep.py](exchange_sweep.py).
Therefore a geometric generic target has a nonempty finite
simple fiber of (16). None of the points has $j=0$ or $h=0$.
At each point the implicit function theorem for the extended
map solves the 27 coordinates uniquely in $\tau$, and
$t-1=-2j(\tau)\tau^3$ has order three. Since $\tau$ is
itself recovered rationally on the punctured chart, and is
a local uniformizer on this smooth graph, these count as
distinct normalized points with that exact order. This is
the sweep by $L^2$ of the ordinary $\beta$ seam, now imposing
a genuine contribution in (2).


## 7. Two simple fixed families at the opposite end

There are also genuine fixed points above $t=0$. Their
presence does not follow from counting affine inverses at
$t=0$. The two families below both dominate, so their counts
cannot be discarded individually without a parity argument.

Keep the canonical $H,L$ and use $D=H+R,\ M=H(L+a)+B_+$,
with $R,B_+\in E_+$. Use new variables $z,V,\eta,p,\phi,\gamma$,
where $V,p\in E_+$, in (1) by setting
$$
 N=t z H+t^{-1}V,\quad e=t^{-1}\eta,\quad
 P_*=t^{-2}p,\quad f=t^{-2}\phi,\quad g=t^{-2}\gamma.
$$
These are invertible changes on the punctured line. Multiply
the low twelve residual rows $3,5,\ldots,14,16$ by $-t^2$
and leave $15,17,\ldots,30$ unchanged. All equations are
now polynomial in $t^2$. At zero they become, with
$d=d_*$,
$$
\begin{aligned}
 Y_{\rm hi}&=\left((D+c)M^2+d D M-2zD H V\right)_{\rm hi},\\
 0&=\left((D+c)V^2-\eta D V-(M+V)p-\phi M-\gamma D\right)_{\rm lo}.
\end{aligned}                                                         \tag{17}
$$
There are no terms of the low polynomial in the high slots.
The prescribed twelve low labels disappear entirely.

The low equation after polynomial division by $H$ and
taking residue of the quotient divided by $L$ gives
$\operatorname{res}(V^2/L)=0$. Thus $V=s(L+rI)$ for
$I=S$ or $I=X$ on the open set with $s,r\ne0$. The two cases
are disjoint there. For clarity, the $H$ quotient of the
low equation modulo $E$ is $V^2-Lp$ and the scalar quotient
of an allowed low output is zero. Because $I^2\in E$,
$p=s^2(L+2rI)$ follows from $h\ne0$.

In each case one can eliminate the entire low equation
rationally on an open set. In the notation of §2 the remaining
$E$ component modulo $1,L$ gives
$$
       K+r^2(I^2-[I^2]_4L)+(2R_4-\eta/s-2a)rI=0 .
$$
It fixes $K_1=lr^2$ for $I=S$, or $K_2=-r^2$ for $I=X$,
and recovers $\eta$. Row seven after division by $H$ gives
$\sigma+2r K_i=0$, where $i=1$ for $I=S$ and $i=2$ for
$I=X$. This fixes $R_4$ by (3), after which the remaining
constant in the quotient fixes $\gamma$ and the $L$ component
fixes $\phi$ (the latter is used first). The final three rows
are linear in $B_+$ since $\phi B_+\in E$. Their matrix is
multiplication by $p$ modulo $H,E$ and is invertible on a
nonempty open set. This leaves the 15 free coordinates
$H,L,a,c,d,z,s,r$ and the remaining entry of $K$,
with $H,L$ accounting for eight. In particular each of
these open sets is irreducible.

The exact determinant check in [exchange_fixed.py](exchange_fixed.py)
uses
$$
 H=X^8+2X^6+X^5+3X^3+Q+S+X,\quad L=Q+S+X,\quad a=c=d=z=s=r=1.
$$
For $I=S$ take $(R_4,K_2,K_1)=(2,2,1)$.
For $I=X$ take $(-3/2,-1,2)$. In either case the code
recovers $\eta,\phi,\gamma,B_+$ by linear algebra in (17)
and checks the original equations. The two full Jacobian
determinants in the displayed script order are respectively
$-9995651316$ and $-11368857600$. Thus both maps to the
15 high labels are dominant and generically finite, with
nonempty simple generic fiber. All required pivots are
nonzero at the witnesses. For every simple point above a
generic high target, and arbitrary low labels, the equations
at small $t$ now have a unique lift analytic in $t^2$.
It gives a fixed point on the normalization with order one
for $t$. Distinct leading data give distinct points because
all changes of coordinates are invertible away from zero.
At a simple real witness, and for nearby real high targets,
these are real branches as well.

Sections 6–7 rule out a shortcut to even parity by asserting
that exchange has neither fixed points nor odd-order escapes.
They do not show that these are the only families contributing
to (2), or evaluate the parity of their degrees.

## 8. Reproduction and independent audit

Run the following in `general-degree` with assertions enabled,
SymPy and python-flint. The [run log](exchange-replay.txt)
records both derivative calculations.

~~~sh
python -B exchange_sweep.py
python -B exchange_fixed.py
python -B exchange_check.py
~~~

[The independent check](exchange_check.py) uses the coordinate
maps themselves. Each partial degree is at most three, so the
four evaluations at displacements $1,-1,2,-2$ with weights
$(8,-8,-1,1)/12$ give the exact derivative. This reproduces
all three nonzero integer determinants without coding the
differentials. Polynomial identities also check the cancellation
inside the braces in §6 and the leading pencil correction.

In checking §5.2 it is essential that
$\operatorname{res}(R S^2/H)=0$. The coefficient $R_1-BR_4$
is detected in row **five** of $RQ\bmod H$, not its seventh row.
Using the mixed term $2\lambda yK_1$ of the residue equation
produces the contribution $BK_2/2$ in the final test. This
corrects an intermediate calculation before using that exclusion.
Sections 6 and 7 are independent of §§2–5 except for the
definitions of the coordinates. None of these local counts is
a total count on the normalized curve.

The genuine odd-order end at $t=1$ has $P_*$ of pole order
two and $N$ of pole order one. The product $(t-1)NP_*$
therefore has a generally **nonzero** limit, as seen in (16).
The existence of real inverses arbitrarily near the original
pencil parameter does not transfer a general target to the
real closure of B by this path. In particular the results
above do not decide either $D_B\bmod 2$ or $d(6)$.
