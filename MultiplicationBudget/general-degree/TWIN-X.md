# Two independent corrections of degree eleven on one seven-product flag

All limits are in real coefficient space. Use history **48** of
[EIGHT-FLAGS](EIGHT-FLAGS.md). After the quadratic and quartic its
products have degrees
$$
       4+4,\quad 8+2,\quad 10+4,\quad 14+14,\quad
                        14+14\to24,\quad 28+28 .
$$
The arrow includes subtraction of the preceding product. In
particular none of the program outputs used to approximate a
degree-56 target has degree higher than 56.

**Theorem.** Take a real monic seven $M$ and a real monic
centered fourteen $R$. All other entries are free.
In a single common seven-product readout space one can
simultaneously approximate the list below.
$$
 \boxed{\quad 1,\ X,\ X^2,\ X^3,\ X^4,\ M,\ R,\quad
      P_i=(R+a_iM)^2-\mu_i\quad(i=1,2),\quad \mu_i\in\Pi_{11}.\quad} \tag{1}
$$
Both scalars $a_i$ and both **whole** polynomials $\mu_i$
are arbitrary and independent. In particular they may have
either relative sign at degree eleven. Here $\Pi_j$ denotes
polynomials of degree at most $j$.
The two approximating $P_i$ are monic centered of degree 28.
For $a_1\ne a_2$ the limiting nine columns are independent.

Consequently with one more multiplication the same-degree
closure contains the whole family
$$
                    FG+W,\qquad
 F,G\in P_1+\langle P_2-P_1,M,R,\Pi_4\rangle,\quad
 W\in\langle P_1,P_2,M,R,\Pi_4\rangle .                             \tag{2}
$$
This uses one common prefix for both corrections. No assertion
that $\Pi_{11}$ itself is available by readout is made.

**A uniform degree consequence.** For every centered monic seven
$S$, scalar $b$ and polynomial $f\in\Pi_{11}$, the closure of
history 48 contains the **entire** affine space
$$
                (S^4+bS^2+f)^2+\Pi_{27}.                          \tag{3}
$$
In particular it contains $X^{56}+\Pi_{39}$. For this special
monomial family the [third-drop theorem](THIRD-DROP.md) already supplies closure
in another history. In (3) even the coefficient at 53 is free
by varying $S_4$. There is no prescribed bound on the 28
independent entries of the perturbation. This result is in
closure. It does not assert exact computation of all these
targets.

## 1. The two successive limits yielding (3)

We prove (3) first using (1), with all degenerations ordered.
Fix $P=S^4+bS^2+f$ and $E\in\Pi_{27}$. Write
$$
     U=[E/(2S^3)]_{>0},\qquad V=E-2S^3 U.
$$
Here brackets denote the specified powers of the Laurent
expansion at infinity. We have $U\in\Pi_6$, $U_0=0$, and
$V\in\Pi_{21}$. For a nonzero scalar $\theta$ put
$$
 \begin{aligned}
 M&=S-U/\theta,\\
 J&=\left[\frac{2\theta(bS^2+f)+\theta^2-V}{2S}\right]_+,\\
 W&=J-J_{14} S^2 .
 \end{aligned}                                                    \tag{4}
$$
The entries $W_{13},W_{12}$ are independent of $\theta$,
since all $\theta$-dependent terms in $J$ have degree at
most seven. Require
$$
       U_6 W_{13}\ne0,\qquad W_{12}/W_{13}\ne S_6+U_5/U_6 .
$$
These are open dense conditions on $E$ for **every** fixed
$S,b,f$. Indeed $U$ and $V$ are independent linear coordinates,
and at fixed $V_{21}$ the entries $V_{20},V_{19}$ set
$W_{13},W_{12}$ triangularly with diagonal $-1/2$.
The ratio
$$
       \frac{(M^2-S^2)_{12}}{(M^2-S^2)_{13}}
                = S_6+\frac{U_5}{U_6}-\frac{U_6}{2\theta}
$$
therefore determines a finite nonzero $\theta$ making it equal
to $W_{12}/W_{13}$. Match row 13 using a nonzero $\xi$. Then
$$
                     J=\xi M^2+v S^2+g,\qquad g\in\Pi_{11},
                     \quad v=J_{14}-\xi.                          \tag{5}
$$
By (4) the difference
$$
 q=E-\big((P+\theta)^2-P^2-2S(\theta S^2 M+J)\big)
$$
has degree at most six. This uses
$P-S^3 M=bS^2+f+S^3 U/\theta$ and ordinary division by $S$.

For each fixed large $L>0$ set
$$
 \begin{aligned}
 R_L&=S^2+L^{-2}q,\qquad P_L=R_L^2+b R_L+f+\theta,\\
 J_L&=L S+L^{-1}(\theta R_L M+\xi M^2+v R_L+g).
 \end{aligned}
$$
The two operands $P_L\pm J_L$ in (2) are available. In fact
take $R=R_L$, $a_1=0$, $a_2=d=2\xi/\theta$ and
$$
         \mu_1=-f-\theta,\qquad
         \mu_2=\mu_1-\frac{2d}{\theta}(L^2 S+g).
$$
These are allowed degree-eleven corrections. Then
$$
            P_L=P_1+bR_L,\qquad
            J_L=\frac{\theta}{2dL}(P_2-P_1)+vR_L/L.              \tag{6}
$$
In particular **$S$ need not be in the old space**. Its
large multiple is supplied by the second correction. The
permitted final expression has limit
$$
   P_L^2-J_L^2+L^2R_L
        \ \longrightarrow\ (P+\theta)^2-2S(\theta S^2M+J)+q
        = P^2+E .                                                 \tag{7}
$$
First take the common-flag limit of (1) for each fixed $L$.
It is legitimate to use the fixed coefficients of (6) and
the readout $L^2R_L$ in that limit. Only after obtaining (2)
in the closed set do we let $L\to\infty$. Finally approximate
exceptional $E$ by general $E$ and use closedness once more.
Thus no uniformity in $L$ or exchange of limits is required.
For $X^{56}+\Pi_{39}$ take $S=X^7,b=0$, and set the twelve
coefficients of $f$ by rows 39 through 28 of the target.
The remaining difference is in $\Pi_{27}$.

## 2. A single moving prefix

We prove (1) initially at $a_1\ne a_2$ and
$\mu_{1,11}\mu_{2,11}\ne0$. Use a small nonzero real scalar
$e$, put $t=1/e$ and set $y=eX$. A hat denotes rescaling to
the $y$ variable by the stated nominal degree, for example
$\widehat R=e^{14}R(y/e)$. Introduce real parameters
$p,o,\rho,a,b,c$ with $o\rho(1+2p)\ne0$. In §§2–4 the
unsubscripted $a,b$ are auxiliary variables, independent of
the data in §§1 and (3).

The effective basis through product five is
$$
 \begin{aligned}
    Q_e&=X^3+eX^4,\\
    L_e&=X^5-(\rho/e)X^4+p e X^6+2o e^2 X^7+o e^3X^8,\\
    M_e&=M+\alpha e X^8+\beta e^2 X^9-\beta e^3X^{10},\\
    &1,\ X,\ X^2,\ Q_e,\ L_e,\ M_e,\ R .
 \end{aligned}                                                    \tag{8}
$$
In the convergent basis replace $L_e$ by
$-e L_e/\rho=X^4-(e/\rho)X^5+O(e^2)$. Thus the first seven
columns tend to the requested independent list.
In the scaled basis use degrees $3,5,7$ on $Q_e,L_e,M_e$.
In particular
$$
 \begin{aligned}
   \widehat Q&=y^3+y^4,\qquad
   \widehat L=y^5-\rho y^4+p y^6+2o y^7+o y^8,\\
   \widehat M&=e^7M(y/e)+\alpha y^8+\beta y^9-\beta y^{10}.
 \end{aligned}
$$
These scaled coefficients are analytic through zero.

Set $\gamma=p/o,\ \Delta=1/o$ and use the octic
$$
        C=X^8+2tX^7+\gamma t^2X^6+\Delta t^3X^5+\rho\Delta t^5 X^3.
$$
Then $L_e=C/(\Delta t^3)-\rho t^2 Q_e$.
The first three products supply the quadratic, the quartic
$X^4+tX^3$, and this octic modulo old readouts.
For completeness, multiply two quartics with that common
cubic entry and additional free quadratic and linear entries.
Set the sum of their quadratic entries to $\gamma t^2-t^2$
and the difference to 1. The sum of the linear entries then
sets degree five, and the remaining difference sets degree
three after removing the quartic. The latter pivot is
nonzero since the quadratic entries are distinct.

For product four use
$$
         (C+m t^4(X^4+tX^3)+v_0X)(X^2-3tX)+z t^2 C .
$$
Comparing with $B_0 t^3 M_e$ through degree five gives
$$
 \begin{aligned}
   A_0&=\gamma-6+z,\qquad B_0=\Delta-3\gamma+2z,\\
   m-3\Delta+z\gamma&=e M_6 B_0,\qquad
   \rho\Delta-2m+z\Delta=e^2 M_5 B_0,\\
   \alpha&=A_0/B_0,\qquad \beta=-1/B_0 .
 \end{aligned}                                                    \tag{9}
$$
At zero $z=(6-\rho)/(1+2p)$ and the linear system for
$m,z$ is invertible. We require $B_0\ne0$. The fourth row
after subtracting the cubic multiple of $Q_e$ is set freely
by $v_0$ with pivot $-e$. The remaining entries are old.
These are actual products even though $v_0$ may diverge.

For the fifth use $W=y^4+y^3+a y^2+b y+c$ and set
$$
 Z=[(\widehat R-n\widehat C)/W]_{>0},\quad
 S_*=\widehat R-n\widehat C-ZW,\qquad \widehat C=e^8 C(y/e).
$$
The positive-part quotient $Z$ is monic of degree ten,
with ninth entry $-1$. Define $j_5=Z_5-B_0e^2 M_5$. Impose
$$
 \begin{aligned}
 Z_8-o j_5&=A_0,&
 Z_7-2o j_5&=B_0,\\
 Z_6-p j_5&=e M_6 B_0,&
 Z_4-Z_3+\rho j_5&=B_0(e^3 M_4-e^4 M_3),\\
 (S_*)_4-(S_*)_3&=0 .
 \end{aligned}                                                    \tag{10}
$$
The first four conditions are exactly
$Z-B_0\widehat M\in\langle\widehat Q,\widehat L,\Pi_2\rangle$.
The last condition puts the remainder into
$\langle\widehat Q,\Pi_2\rangle$. Thus $Z$ and $W$ are available
in the scaled variable, and this one product gives $R$ after
rescaling and old readouts. The subtraction involving
$\widehat C$ is old as well.

In (10), $n$ enters only the last equation, linearly. Indeed
subtracting $n\widehat C$ in the numerator shifts $Z_4,Z_3$
both by $-n$. The second equation minus twice the first,
then the third minus $\gamma$ times the first, solve for $b,c$
with unit pivots up to sign at zero. Their solutions there are
$$
    b=2a-1-B_0-2(1-a-A_0),\qquad
    c=a^2-3a+2b+1-\gamma(1-a-A_0).
$$
The required nonzero pivot in $n$ will be verified in §4.

## 3. Two simultaneous escaping squares

In scaled coordinates reduce by
$\widehat R,\widehat M,\widehat L,\widehat Q,y^2,y,1$
at degrees $14,7,5,3,2,1,0$. This is analytic at zero.
Indeed the pivot submatrix there has determinant one, even
with the higher terms of $\widehat L$ and $\widehat M$.
Write $[\,\cdot\,]_j$ here for the resulting nonpivot
entry. Use independent variables $x_i,v_i,j_i,l_i,k_i,w_i$
for $i=1,2$. Put
$$
    D_i=y+x_i y^2+v_i\widehat Q+l_i\widehat L+k_i\widehat M,
    \qquad j_i=v_i-\rho l_i.
$$
The latter equation defines an auxiliary coordinate for
elimination at zero. The actual fourth row of $D_i$ can
differ from $j_i$ by $k_i e^3 M_4$ at nonzero $e$.
Impose the twelve equations
$$
       w_i[D_i^2]_j=[e^{11}\mu_i(y/e)]_j,\quad
         j=4,6,8,9,10,11,\quad i=1,2.                             \tag{11}
$$
The right sides are analytic even at $e=0$. At zero the
first five vanish and the last is $\mu_{i,11}$.

Suppose this system, together with the common (9)–(10), has
a nonsingular real solution at zero with both $w_i$ nonzero
of the same sign. Use the analytic implicit function theorem
and take $e$ of that sign. The actual degree-ten polynomials
$$
              Z_i=\sqrt{w_i/e^9}\ e^{-1}D_i(eX)
$$
belong to the common space after gate four. Here a degree
ten is a cap. In gates six and seven form the two products
$$
                   (R+a_i M_e+Z_i)(R+a_i M_e-Z_i).
$$
After old readout changes these supply
$$
 P_{i,e}=(R+a_iM_e)^2-\mu_i-
              \sum_{j=12}^{20}w_i e^{j-11}[D_i^2]_j X^j .         \tag{12}
$$
Indeed after reduction $w_i D_i^2-e^{11}\mu_i(y/e)$ has all
rows below twelve zero by (11). The subtracted pivot vectors
all rescale to available old columns. Since $\deg\mu_i\le11$,
it has no pivot at 14 and its reduction cannot reach degree
twelve. This proves (12) without discarding any high row.
The corrections vanish as $e\to0$. The difference of the
two products has degree exactly 24 since its leading entry
is $-2(a_2-a_1)\beta e^3$, unchanged by the old corrections.
The span of the nine resulting readouts therefore converges
to the indicated space when $a_1\ne a_2$. At the limit
$P_2-P_1$ has degree 21 and $P_1$ degree 28, so these two
columns remain independent over the first seven.

It remains to prove the simultaneous solvability. At zero
temporarily omit the subscript $i$, and write $b_j=[D^2]_j$.
After division by $w$ the equations at rows 6 and 8 solve
for $l,k$ in the following form:
$$
 \begin{aligned}
 l&=p(j+xv)-v^2/2-xj,\\
 r_*&=v j+(x+p)l-2o(j+xv),\\
 k&=\alpha r_*-j^2/2-(v+p x+2o)l+o(j+xv).
 \end{aligned}                                                    \tag{13}
$$
These equations use $j$ as an independent coordinate in
the coefficient array of $D$ at zero, subject to the
constraint $j-v+\rho l=0$. Equivalently replace the coefficient
at degree four of $D$ in the whole system by $j+k e^3 M_4$
and keep this same constraint. The elimination pivots are
2 in the unhalved equations. The reduced seventh entry after
removing the fifth one, before removal of $\widehat M$, is
$2r_*$. The remaining four equations per square are
$$
     j-v+\rho l=0,\qquad b_4/2=b_9/2=b_{10}/2=0 .                 \tag{14}
$$
For example $b_4/2=x^2/2+v-x+\rho(j+xv)$.
For the two squares together use these eight equations and
the first and fourth equations of (10) after eliminating
$b,c$ and taking $n=0$. This gives ten equations in
$$
              p,o,\rho,a,x_1,v_1,j_1,x_2,v_2,j_2 .
$$
All ten are independent of the data $R,M,\mu_i,a_i$.
At a simple solution take
$$
       w_i=\frac{\mu_{i,11}}{b_{11,i}},\quad
           b_{11,i}=[D_i^2]_{11}\big|_{e=0}.
$$
These are the remaining two pivots of (11). Thus we need
precisely the **relative sign**
$\operatorname{sgn}(b_{11,1}b_{11,2})
 =\operatorname{sgn}(\mu_{1,11}\mu_{2,11})$ to choose
one compatible side of zero for both.

## 4. Universal real shapes

Run [twin_x.py](twin_x.py) with [twin_x_seeds.json](twin_x_seeds.json)
and python-flint. The first seed group gives positive relative
sign and the second gives negative. For (1) just the first row
of each group suffices. The additional directions are for the
uniform interior assertion below.

The script evaluates the ten rational equations with simultaneous
real ball bounds for the first derivatives by the chain rule.
It computes rows of the square by direct convolution with
the coefficient list
$$
           (0,1,x,v,j,l,pl,k+2ol,\alpha k+ol,\beta k,-\beta k).
$$
It uses ordinary monic division for $Z$ and checks the pivot
in $n$ from the quotient of $-\widehat C$, whose degree-three
entry in the numerator is $-\rho\Delta$.
After six midpoint Newton proposals at 320-bit precision
let $u$ be the resulting dyadic center, $J$ the function
derivative and $P$ the midpoint approximate inverse. The
checks on the radius $r=2^{-100}$ closed box in maximum norm
are
$$
        \|P F(u)\|_\infty<r/8,\qquad
        \sup_{\rm box}\|I-PJ\|_\infty<1/4 .
$$
They give existence and nonsingularity throughout the solve
by contraction. The denominators $o,\rho,1+2p,B_0$, the
pivot in $n$, and both $b_{11,i}$ have absolute value above
$2^{-30}$. The first two signed pairs in their respective
groups have approximate values
$(0.1087247,0.0320937)$ and $(15.05949,-2.80259)$.

This proves the required analytic lifts for all nonzero
eleventh entries and distinct $a_i$. Perturb the exceptional
data to that open set and use closure in the product of nine
coefficient spaces. The two upper operands may always be
formed monic centered of degree 28, since the coefficient sum
on the two columns is one. Taking their product and adding
the readout therefore also proves (2), at exact degree 56
on every approximating sequence.

There is a stronger result on each group. At a shape put
$\Gamma_i=b_{12,i}/b_{11,i}$ using the same reduced square.
The five signed vectors
$$
             \operatorname{sgn}(b_{11,1})
                    (\alpha,\Gamma_1,\Gamma_2,1/\rho)              \tag{15}
$$
span a four-dimensional simplex containing zero strictly
inside. The ball check solves the augmented system with
total mass one and these four averages zero. In each group
the five weights are all greater than $0.02$. Thus for every
nonzero linear functional there is a vector in each group
giving a positive value, and one giving a negative value, of
size at least a fixed positive constant times the norm of
the functional. The role of **both** groups is to preserve
this conclusion regardless of the relative sign of the two
independent corrections.

## 5. A full-angular neighborhood, including unbounded fourth-root shifts

Here is a true interior consequence of the five directions.
Use 49 parameters $z$ ordered as in
[twin_x_high.py](twin_x_high.py). Put
$$
 \begin{aligned}
 R&=X^{14}+\sum_{j=1}^{12}r_j X^j,&
 M&=X^7+\sum_{j=1}^6 m_j X^j,\\
 F&=P_1+\frac{\ell-a_1}{a_2-a_1}(P_2-P_1)+u R,&
 G&=P_1+\frac{-\ell-a_1}{a_2-a_1}(P_2-P_1)+v R,\\
 Y&=FG+w R+q M,\qquad
 h=\pi Y=(Y_6,\ldots,Y_{54}).                                    \tag{16}
 \end{aligned}
$$
The entries of $R,M$ are indexed in descending order, followed
by $a_1,a_2,\ell$, both $\mu_i$ in increasing order, and
$u,v,w,q$. This family uses every entry of each independent
correction and takes its two degree-28 operands with opposite
coefficients on $R M$. In particular
$[Y^{1/4}]_+=R\bmod\mathbb R$.

**Theorem.** At a general real parameter the high map $z\mapsto h$
is locally invertible. On a common neighborhood there is $c>0$
such that the history-48 closure contains
$$
   Y+sR+xX^4+bX^3+dX^5+\Pi_2,\qquad
   |d|<c\big(1+|x|^{1/2}+|b|^{1/3}+|s|^{1/6}\big)                 \tag{17}
$$
for **all** real $x,b,s$ simultaneously. For $d\ne0$ there are
actual same-degree programs. Every target in (17) is interior
in the full real closure. In particular there is a whole
interval of fifth-degree coefficients missing from the
projection of any tilted gap for these high data, independently
of the quartic and cubic entries. No existence of a real
center over *arbitrary* high data is being assumed.

To prove the derivative assertions write $Y(z,e)$ for the
same formula as (16) with $M_e,\mu_{i,e}$ in place of $M,\mu_i$,
using (12) for the latter correction and keeping $R$ unchanged.
For each of the five paths one has
$$
            \partial_e Y|_{e=0}=\alpha U_M+\Gamma_1 U_1+\Gamma_2 U_2.
$$
Here the three derivatives are, respectively, from changing
$M$ by $X^8$ and $\mu_i$ by $\mu_{i,11} X^{12}$ in the whole
formula (16). This follows from (8),(12) since
$w_i(0)=\mu_{i,11}/b_{11,i}$. Put
$$
      J=\partial_z\pi Y,\qquad
      f_j=(U_j)_5-(\partial_z Y_5)J^{-1}\pi U_j .
$$
The determinant of $J$ and all three $f_j$ are nonzero
generically. With $s_0=1$, $s_{j+1}=48271s_j\bmod2147483647$,
use $z_j=s_{j+1}\bmod65537$. The determinant modulo 65537 is
24264. Appending each of the three columns in order and using
rows $5,\ldots,54$ gives 17329,2770,41355. This is checked by
reading each first derivative at offset 64, including the
first-order reciprocal at $a_2-a_1$. The output degrees are
at most 56. In addition impose
$$
       (a_2-a_1)\ell\mu_{1,11}\mu_{2,11}\Delta\ne0,\qquad
                         \Delta=-a_1a_2/2-\ell^2 .
$$
These are open algebraic conditions, and all calculations for
real signs below use real data or ball bounds.

### Removing a shift exactly

Let $V(z,e)=[Y(z,e)^{1/4}]_+-R\bmod\Pi_2$ with low entries zero.
For any solved high equations the target in (17) and the moving
unshifted output have the same fourth-root entries above the
constant, provided their entries at 42 through 54 agree. To
verify the high and low equations, after subtracting the desired
shift $sR(z)$ use
$$
                          Y(z',e)-sV(z',e).                       \tag{18}
$$
Indeed the actual operation is to add the available $sR(z')$,
and the two roots in this comparison are the same modulo
$\Pi_2$ by the matches at 42 through 54. All the terms outside
$Y(z',e)$ which will be used in setting up (18) are below 42.

One has $V_j=0$ above degree six. In rows $3\le j\le6$ the
expansion is
$$
   V_j=\Delta e^j c_j+O(e^{j+1}),\qquad
       (c_3,c_4,c_5,c_6)
       =\big(2\beta(\alpha-1),\beta^2-2\alpha\beta,-2\beta^2,\beta^2\big).
                                                                    \tag{19}
$$
For verification write the two terminal operands as
$R^2+R s_i+v_i$ with $s_i=\pm2\ell M_e+$ a constant.
The coefficients on $M_e^2$ in $v_i$ are
$-a_1a_2\pm(a_1+a_2)\ell$. The remaining terms in $v_i$ are
linear combinations of the two corrections. In the fourth
root the linear shift $(s_1+s_2)/4$ is constant. The terms
of second order in $s_i$ and first order in $v_i$ are
$$
       \left[\frac{(v_1+v_2)/4-3(s_1^2+s_2^2)/32+s_1s_2/16}{R}\right]_+ .
$$
The coefficient on $M_e^2$ in this numerator is $\Delta$.
The contributions of the two corrections in row $j$ are of
order at least $j+3$ by (12). Terms of higher order contribute
only in $\Pi_2$, by the bounds 10 and 20 on the degrees of
$s_i,v_i$. The leading coefficient in row $j$ therefore comes
from $[M_e^2]_{14+j}$ before division. This proves (19).
All these expansions hold analytically also for moving controls.

At a fixed base $z$ write $Z=Y(z',e)$, $V=V(z',e)$. The free
low readouts on $Q_e$ and $-e L_e/\rho$ are respectively
$$
         B'=Y_3+b-Z_3+s V_3,\qquad
         A'=Y_4+x-Z_4+s V_4-eB' .
$$
These solve degrees three and four exactly in (18). The high
equation and the attained degree-five displacement are
$$
 \begin{aligned}
    h&=\pi Z-s\pi V-\frac{A'}{\rho}
                (p e^2 e_6+2o e^3 e_7+o e^4 e_8),\\
    g(e)&=Z_5-Y_5-s V_5-\frac{e}{\rho}A'.
 \end{aligned}                                                    \tag{20}
$$
The symbols $e_j$ are row units. The high equation is analytic
in $z'$ and the four independent small variables
$e,xe^2,be^3,se^6$ by (19). Its derivative in $z'$ at zero
is $J$. Solve on a uniform small neighborhood of a general
base, restoring those four parameters afterwards.
With
$$
  Q_* = |e|+|x|\,|e|^2+|b|\,|e|^3+|s|\,|e|^6,\qquad
  F_* = (1+|x|)|e|+|b|\,|e|^2+|s|\,|e|^5
$$
we have $z'-z=O(Q_*)$ and
$$
 \begin{split}
 g(e)={}& e(\alpha f_M+\Gamma_1 f_1+\Gamma_2 f_2-x/\rho)
           + e^2 b/\rho -s e^5\Delta C+O(Q_* F_*),\\
 C={}&\beta\big(-2\beta+(\beta-4\alpha+2)/\rho\big).
 \end{split}                                                      \tag{21}
$$
The coefficients on the right use the shape values at zero.
Indeed the linear term in $Z_5-Y_5$ is obtained by solving the
high equations at $x=b=s=0$. Its remaining error is bounded by
$O(e^2+|x|e^2+|b||e|^3+|s||e|^6)$. The shift terms in the
second line of (20) combine as
$-s(V_5+(e/\rho)(V_4-eV_3))$, giving the displayed $C$.
Replacing the analytic coefficients by their base values costs
at most $O(Q_* F_*)$. This proves (21) uniformly whenever
$Q_*$ is small. No upper bound on any of $x,b,s$ has been used.

### All angular regimes

In each group of §4 the five values of $1/\rho$ contain
both signs. So do the five values of
$\operatorname{sgn}(b_{11,1}) C$. In both statements each
sign occurs with magnitude above $1/10$ by the ball check
in [twin_x.py](twin_x.py). Together with (15) these sign tests
resolve the different relative sizes in (21).

More explicitly put $L=\max(1,|x|^{1/2},|b|^{1/3},|s|^{1/6})$.
For $0\le\delta\ll1$ use on each path
$e=\operatorname{sgn}(\mu_{1,11} b_{11,1})\,\delta/L$.
After division by $L$ the three leading terms of (21) have
orders $\delta,\delta^2,\delta^5$ with coefficient arrays
bounded respectively by constants times
$$
                X_*=(1+|x|)/L^2,\quad
                B_*=|b|/L^3,\quad S_*=|s|/L^6 .
$$
Each array has a positive and a negative extreme of magnitude
at least a uniform positive constant times its corresponding
quantity. For the first array this uses the full simplex (15)
and $\|(f_M,f_1,f_2)\|$ bounded below. For the other two this
uses the two sign tests and $\Delta\ne0$. The normalized error
is bounded by $C'\delta(\delta X_*+\delta^2 B_*+\delta^5 S_*)$,
because $Q_*=O(\delta)$.

For clarity, take the compact closure of the arrays together
with their three bounds $X_*,B_*,S_*$. At least one bound
is at least one at each point. Take the first positive bound
in the displayed order and then a sufficiently small *fixed*
$\delta>0$ there. The two extreme signs of that order dominate
all higher terms and the error strictly. These inequalities
remain strict in a neighborhood even when earlier orders
reappear. A finite subcover gives a uniform positive lower
bound for the reached heights of both signs in units of $L$.
Continuity on each of the one-sided paths to $e=0$ proves
(17) by the intermediate value theorem. At nonzero displacement
the crossing is at nonzero $e$, hence the program is genuine.
Each central value belongs to the closure by (2). For fixed
$s$ the change $h\mapsto h+s\pi R$ is locally invertible
since $R$ is determined by the unchanged high entries from
42 up. The remaining free variables in (17) give the full
local low neighborhood. This proves interior in the original
coefficient space after restoring translation and scale.

## 6. Independent check of the full, unreduced shape system

The independent [twin_direct.py](twin_direct.py) uses the ten
starting proposals in the same JSON file. It imports neither
of the preceding checkers. It works with 23 scalar unknowns,
retaining $\gamma,\Delta,m,z,n,\alpha,\beta,b,c$ and both
complete square inputs and amplitudes. The ten-variable
elimination enters only in the starting guesses.

At $e=0$ the first two equations are $o\gamma=p$, $o\Delta=1$.
Multiply the actual fourth operands in the scaled variable,
add $z\widehat C$ and subtract its seventh coefficient times
$\widehat M$. Check rows 10, 8, 6 and 5. Row 9 is minus row
10 and the row-four adjustment is separate as in §2.
Use the full positive quotient from $\widehat R-n\widehat C$
to check four nonpivot entries and the remainder. In this
calculation rows 10 and 9 of the reduced quotient are also
opposites. Each square supplies the six equations of (11)
with target eleventh entries $+1,\pm1$. Its input is formed
directly in the moving basis. Elimination at the actual pivots
is done by polynomial subtraction. Thus the system retains
two plus four plus five plus twelve equations, with no
projection to the ten-dimensional reduced system in the check.

The checker evaluates the derivative by taking the coefficient
of the linear term on each coordinate line in these polynomial
equations. A separate 384-bit contraction on boxes of radius
$2^{-100}$ gives the same two groups with the stated signs,
simplicities and positive balances. General nonzero eleventh
entries of the same relative sign rescale the two amplitudes
independently, reversing both approach signs if needed.
The [two primary runs](twin-x-replay.txt) and
[independent full-system run](twin-direct-replay.txt) record
the scope of the checks.
