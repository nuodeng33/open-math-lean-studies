# Three real choices for the thirteen remaining equations of history 35

Use [the complete upper reduction](SQUARE-35.md) and a fixed general four-product space $V$, a fifth product $A$, and
a monic last factor $S$ of degree eight. Throughout,
$$
 \mathcal F=\langle X^4,X^2,X\rangle,\qquad
 L=X^4+d_0X^2+e_0X,\qquad
 V=\langle 1,\mathcal F,H,HL\rangle,\qquad S\in H+\langle1,\mathcal F\rangle ,
$$
where $H$ is a centered monic eight. Complete the square in
$A=(HL+u_1)(HL+u_2)$ with $u_i\in\langle 1,\mathcal F,H\rangle$:
$$
 T=HL+(u_1+u_2)/2,\quad W=(u_1-u_2)/2,\quad A=T^2-W^2,\qquad
 W=s S+w\bmod\mathbb R,\quad w\in\mathcal F .
$$
Thus $V=\langle1,\mathcal F,S,T\rangle$. The $T$ in this note
includes the change of mean.

**Result.** After the linear projection fixing $SP+Q$ modulo
$\langle1,S\rangle$, the thirteen-dimensional problem admits
a test with three arbitrary real scalars. Everything else down to
the real labels is obtained by rational operations on the general
incidence. Four label choices remain over the complex numbers, and
an explicit sign test accepts all four or none as real programs.
[The dual description](SCALAR-35.md) gives the same test from one
algebraic branch and its first derivative.
The assertion applies to all solutions of a general right side
at a general fixed choice of the data. It leaves a three-variable
existence question and does not establish global real coverage.

## 1. The residual and its coordinates

For completeness, the two middle products have the form
$P_i=(A+p_i)^2-d_i^2$ with $p_i,d_i\in V$. After absorbing the
constant of the last factor, the last expression may be written
$$
 S(\eta P_1+(1-\eta)P_2)+\zeta(P_1-P_2)
                     \pmod{V+SV+\langle A,SA\rangle}.
$$
For $\zeta\ne0$ put
$$
 P=\eta p_1+(1-\eta)p_2,\quad D=\eta d_1+(1-\eta)d_2,\quad
 Q=\zeta(p_1-p_2),\quad E=\zeta(d_1-d_2),
 \quad c=\eta(1-\eta)/\zeta^2,\quad e=(1-2\eta)/\zeta .
$$
The result of expansion is
$$
 S(A+P)^2+2(A+P)Q-SD^2-2DE+(cS+e)(Q^2-E^2).
$$
In particular $e^2+4c=1/\zeta^2$. The converse uses
$\zeta=\pm1/\sqrt{e^2+4c}$ and $\eta=(1-e\zeta)/2$.
The two signs simply exchange the two middle products.

Assume the linear data have fixed $SP+Q$ modulo $\langle1,S\rangle$.
Since $V\cap SV=\mathbb R S$ generically, $P$ is fixed up to a
constant, $Q$ up to a multiple of $S$ and a constant. Subtract the
first two terms above using any such representatives. Divide the
remainder by $q^2$ with $q=Q_{12}\ne0$, simultaneously dividing
$Q,D,E$ by $q$. We retain the letters $Q,D,E$ for the new polynomials.
The resulting problem is to represent a prescribed class by
$$
             -SD^2-2DE+(cS+e)(Q^2-E^2)
 \quad\text{in}\quad
 \mathcal R=\frac{V^2+SV^2}{\mathcal H},\qquad
 \mathcal H=V+SV+\langle A,SA\rangle .                              \tag{1}
$$
All constant choices disappear in this quotient. Use
$$
 Q=T+\lambda S+v,\qquad D=d T+x S+a,\qquad E=f T+y S+b_1,
 \qquad v,a,b_1\in\mathcal F ,
$$
with $v$ fixed. The thirteen variables are $c,e,\lambda,d,x,a,f,y,b_1$,
counting the two free vectors as three entries each.

Set $\mathcal B=\langle X^6,X^5,X^3\rangle$. For $J\in\Pi_8$
with $J_7=0$, write $\pi J$ for the three entries on $\mathcal B$
after subtracting $J_8 S$. Let $T=S(L+\epsilon)+R$, with
$\epsilon$ constant and $\deg R\le6$. For $Y\in\mathcal F$ write
$\rho(Y)=(RY\bmod S)_7$ and $\pi_0(RY)$ for the entries at $6,5,3$
of this remainder. A bar denotes reduction in $\mathcal B$ modulo
$\pi R$. Use coordinates of the prescribed class in the following
basis:
$$
 2ST(u S+U)+a_0 S^3+2S^2 F+S C+G_7 X^7+G,\quad
 U\in\mathcal F,\quad F\in\langle X^2,X\rangle,\quad
 C\in\mathcal B,\quad G\in\mathcal B/\langle\pi R\rangle.            \tag{2}
$$
Here $u,a_0,G_7$ are scalars. One may retain rows $5,3$ for the last
quotient if $R_6\ne0$.

Indeed $T^2,W^2$ agree in the quotient, as do $ST^2,SW^2$.
The products remaining besides $ST\mathcal F,S^2T,S^3$ reduce by
$$
 S^2L\equiv-SR,\qquad
 TY\equiv SLY+(RY\bmod S)\quad(Y\in\mathcal F).
$$
The ordinary squares and cross products of elements of $\mathcal F$
reduce by $\pi$ and so do their multiples by $S$, with that factor
kept. Also $R\in V+SV$. This gives the spanning list (2).
The exact rank check in §5 proves independence generically, as
well as $\dim(V+SV)=11$.

## 2. A change of variables preserving the real signs

Write $V_1=\lambda S+v$, $D_1=xS+a$, $E_1=yS+b_1$, and define
$$
 g=d^2+cf^2,\qquad j=c-g,\qquad t=1/g,\quad p=c/g=1+jt,
$$
$$
 \ell=(2df+ef^2)/g,\qquad n=e-c\ell,\qquad
 m=(cf^2-d^2-efd)/g,\qquad \alpha=n+j\ell .
$$
One checks $m^2=1+\ell n$. The first four coordinates of (2) impose
$$
 uS+U=cV_1-dD_1-cfE_1 .
$$
Use the auxiliary polynomial variables
$$
 Z_1=uS+U-jV_1,\qquad M=m(fD_1-dE_1),\qquad
 \mathcal Y=\alpha V_1+\ell Z_1-M .
$$
Below $M_s$ means the coefficient of $S$ and $M_F$ the part in
$\mathcal F$. Use $Z=U-jv$ and $Y=\mathcal Y_F$.

The remainder after the first four coordinates is
$S\mathcal C+2T Y+\mathcal D$ in (1), where
$$
\begin{split}
 \mathcal C&=2V_1(uS+U)+j(W^2-V_1^2)-t Z_1^2-(p/m^2)M^2,\\
 \mathcal D&=2vY+\alpha(w^2-v^2)
           +t(-\ell Z^2+2Z M_F-nM_F^2/m^2).                         \tag{3}
\end{split}
$$
For verification put $J=dD_1+cfE_1=gV_1-Z_1$ and $I=fD_1-dE_1$.
Then
$$
 D_1=(dJ+cfI)/g,\qquad E_1=(fJ-dI)/g,\qquad
 D_1^2+cE_1^2=(J^2+c I^2)/g .
$$
The analogous second form is
$2D_1 E_1+e E_1^2=(\ell J^2+2mJI+nI^2)/g$.
The coefficient beside $2T$ in the second form of (1) is
$eV_1-fD_1-(d+ef)E_1=\mathcal Y$, and its $T^2$ coefficient is
$\alpha$. These identities prove (3) after dropping terms in
$\mathcal H$.

## 3. The three choices and rational reconstruction

Choose real $j,r,z$. Their meanings on the incidence are
$$
  j=c-g,\qquad r=(c\lambda-u)/g,\qquad
  M_0=u v+j s w+rZ-F+zL=\frac{pM_s}{m^2}\,M_F .                    \tag{4}
$$
The scalar $z$ accounts for reduction modulo $L$ in the $2S^2F$
row. Write $h=m^2/(pM_s)$ and $b=p h^2/m^2$. Thus
$M_F=hM_0$ and $M_s=h/b$.

First regard $t,b$ as variables. The remaining rows involving $S$
and the row seven equation give
$$
\begin{aligned}
 2\pi(LY)&=C-\pi\left(2vU+j(w^2-v^2)-tZ^2-bM_0^2+2zR\right),\\
 2\rho(Y)&=G_7,\\
 f_2&=b\big(p(j s^2-a_0)+2ur-jr^2+t u^2\big)-p=0.                  \tag{5}
\end{aligned}
$$
In fact the mixed row of $S\mathcal C$ in (3) has the form
$2S^2(F-zL)$. The omitted multiple of $L$ contributes **positive**
$2zSR$ in the first equation of (5). For the $S^3$ row use
$\lambda=(r+tu)/p$ and $(p/m^2) M_s^2=1/b$.
The first map in (5) from $\mathcal F$ to $\mathcal B$ is invertible
generically. Solve for $Y$ affine in $t,b$. The second equation
then gives $b$ affine in $t$. Solve
$$
             Y=\alpha v+\ell Z-hM_0
$$
for $\alpha,\ell,h$, again affine in $t$. Set $n=\alpha-j\ell$.
Besides the quadratic $f_2$ we now have
$$
                     f_3=b(1+\ell n)-p h^2=0 .                      \tag{6}
$$
The remainder of the cubic $f_3$ on division by $f_2$ is generically
a **nonconstant linear polynomial** on a true incidence. Use its
unique root for $t$ and check both equations directly. In particular
there is no independent root choice at this stage.

Set $c=p/t,\ g=1/t,\ e=n+c\ell,\ \lambda=(r+tu)/p$.
The two remaining equations in (2) are
$$
 G=\overline{\pi\left(2vY+\alpha(w^2-v^2)
            +t(-\ell Z^2+2h ZM_0-(nb/p)M_0^2)\right)+2\pi_0(RY)}.   \tag{7}
$$
The factor $nb/p$ uses $M_F^2/m^2=(b/p)M_0^2$.
Reject a candidate with a failed required equation or a vanishing
pivot or denominator. The generic qualifications are justified below.

## 4. A single test for all four labels

The strict conditions for real reconstruction are
$$
        1+\ell n>0,\qquad e^2+4c>0,\qquad g(ne+2c)>0 .              \tag{8}
$$
Take either $m=\pm\sqrt{1+\ell n}$, then put
$$
   \xi=-(1+m)/n,\qquad d=\pm\sqrt{g/(1+c\xi^2)},\qquad f=\xi d .
$$
Indeed $n\xi^2+2\xi-\ell=0$, and substituting these values in §2
gives the specified $\ell,n,m$. For the two roots $\xi$, the
quantities $1+c\xi^2$ have product $(e^2+4c)/n^2$ and sum
$2(ne+2c)/n^2$. Thus on the strict domain $e^2+4c>0$ either both choices
of $m$ work over the reals or neither does. Without that domain
the algebraic equations for $D,E$ alone can have exactly two real
labels, since the product of the two denominator values can be
negative. They would not give a real pair of positions. This proves the exact sign test.
Set $M=(h/b)S+hM_0$, use $J=gV_1-Z_1$ and $I=M/m$, and recover
$D_1,E_1$ from §2. Direct substitution verifies (1).
These four labels refer to $D,E$ with $Q$ normalized. If the two
middle products themselves are ordered, the additional sign of
$\zeta$ in §1 orders them. The condition $e^2+4c>0$ is essential
for this last real step.

## 5. One exact verification of the generic qualifications

The [exact script](three_35.py) uses only rational polynomial
arithmetic. Take
$$
 \begin{gathered}
 S=X^8,\quad L=X^4+X^2+X,\quad H=S+(X^4+X^2-X)/2,\quad
 T=SL+X^6,\quad W=S+X^4,\quad A=T^2-W^2,\\
 Q=T+2S+X^4,\quad D=T+S+X^2,\quad E=2T+X,\qquad c=e=1.
 \end{gathered}
$$
Here $T-HL\in\langle S,\mathcal F\rangle$. The script verifies
rank 26 for a basis of $\mathcal H$ followed by (2), and the same
rank when (2) is replaced by the thirteen derivatives of (1).
In particular the residual map at fixed general data is dominant
and generically finite over characteristic zero. At this sample
$j=-4,r=1/5,z=2$, $M_0=(0,4/5,-2/5)$ in decreasing degree order
on $\mathcal F$, and
$$
 f_2=-3(5t-1)(65t-23)/8,\qquad
 f_3=(5t-1)(25t^2+175t-61)/8 .
$$
Their remainder is $685(5t-1)/1352$.
The linear maps of §3 are invertible where required, and the lower
rows and the real guards pass. See [the replay](three-35-replay.txt).

All exclusions used in the reconstruction are nonvanishings of
rational expressions on the original parameter space. The sample
proves that each holds generically. For general fixed data the
excluded points therefore have dimension at most twelve in the
thirteen-dimensional source, so their image misses a general
right side. For special inputs the reconstruction still certifies
a solution whenever all operations and tests succeed, without
claiming necessity on those exceptional fibers.
