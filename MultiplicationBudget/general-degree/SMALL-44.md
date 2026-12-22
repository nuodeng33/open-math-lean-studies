# The singular end of a degree-eight readout at 44

This completes [BALANCE-44](BALANCE-44.md). All statements concern
the real seven-product problem, with no assumption involving a
different budget.

**Theorem.** At a general point of a smooth separating boundary
patch transverse to the cubic, consider ordinary programs tending
to that point with bounded $H,L$ in the notation of
[OUTER-44](OUTER-44.md). If the old readout $W$ is unbounded
along a subsequence, every limiting direction along a subsequence
with $\|W\|\to\infty$ belongs to
$$
                         E=\langle 1,X,X^2,L\rangle .
$$
Here $W$ is taken after absorbing the two terminal readouts in
the factors. No bounds on the two product positions, the factors,
their classes or the inverses of the prefix residues are required.

OUTER-44 already removes a limiting direction of degree twelve.
We prove that a limiting direction of degree eight is impossible
as well. The result leaves the lower readout directions, unbounded
prefixes and the possible bounded critical limits open. It does
not establish density.

## 1. Conventions and the additional centered equation

Suppose there is such a degree-eight limit. Write
$$
\begin{aligned}
 L&=X^4+lX^2+mX,\quad k=uX^2+vX,\quad D=L+k,\\
 H&=LD+hX^3+C,\qquad C=cL+aX^2+bX,\qquad T=HL,\\
 V&=\langle 1,X,X^2,L,H,T\rangle,\qquad
 S=H+rD+\Theta+z,\quad \Theta=x X^2+yX,\\
 Y&=FG+\omega T-s^3 S,\qquad
 \epsilon=1/s,\quad \delta=-\omega/s^3,\quad
 \tau=\delta/\epsilon,\quad \sigma=\delta^2/\epsilon,\quad
 \eta=\delta^3/\epsilon .
\end{aligned}                                                       \tag{1}
$$
The degrees of $F,G$ are $24,20$, both monic. Here $s$ is real
of either sign, $|s|\to\infty$, $S$ bounded. This section uses
$D$ for a quartic and $b$ for a prefix coefficient. We take
converging subsequences whenever needed, retaining the notation
for the limits. By BALANCE-44 we have
$$
       h\to0,\qquad uv\ \text{bounded away from zero},\qquad
       \sigma=O(1),\qquad \delta,\eta\to0 .
$$
As in [OLD-SHIFTS-44](OLD-SHIFTS-44.md), the conormal $n$
annihilates limiting lines obtained by varying actual programs.
We normalize by $n(X^3)=1$ and have $n(V)=0$. The free rows are
understood. Generality in this proof uses only rows $Y_{42}$
through $Y_{23}$, among the local coordinates of the patch.

Use $\ell(U)=\operatorname{res}(U/H)$, with residue the coefficient
at $-1$ at infinity. For the factors one has
$\ell(F)=\ell(G)=0$. This follows term by term from
[ZERO-WALL-44 (1)](ZERO-WALL-44.md).
For quadratic-linear pairs write
$\langle(x,y),(x',y')\rangle=xy'+yx'$ and
$\Theta_+=\langle k,\Theta\rangle=vx+uy$.

Put
$$
 A=T/S,\quad B=(Y/S)^{1/3}=P+\sum_{i\ge1}\beta_i X^{-i},
 \qquad P=[B]_+,\quad P^\circ=[B]_{>0}.
$$
The cube root is monic. Since $P,T$ agree at logarithmic drops
$2,3,5$ and both are centered, write
$$
 P=T+\alpha H+E_P+J,\qquad E_P\in E,\quad
                 J\in\langle LX^2,LX,X^3\rangle .
$$
Define $R_1=T-(L-r)S$ and $R_2=-\operatorname{rem}((L-r)R_1,S)$.
Then $A=L-r+R_1/S$ and $R_1$ has degree at most six.
For the rows $-2,-3,-5$, denoted by $\mathcal T$,
$$
 \begin{aligned}
 \mathcal T(A)&=(-x,-y,rh+(v+m)x+(u+l)y),\\
 \mathcal T(A^3/B)&=(-u,-v,-h+um+vl+2uv).
 \end{aligned}                                                      \tag{2}
$$
For the second identity the logarithmic triple of $A^3/B$,
of order zero, is the negative of that for $H/L^2$.

Use (10) of BALANCE-44 with **one more row**. For
$i=1,2,3,5$ we have
$$
 0=-\tfrac23\delta A_{-i}
       -\tfrac5{81}\eta(A^3/B)_{-i}+\epsilon\beta_i
       +O(\delta^2+\epsilon^2+|\delta\eta|+\eta^2).                  \tag{3}
$$
Indeed the prescribed first logarithmic drop of $F$ is also that
of $B^2$, zero. The same annular log calculation applies there,
and $A_{-1}=(A^3/B)_{-1}=0$. In particular $\beta_1$ tends to
zero as soon as $\sigma\to0$, since after division by $\epsilon$
the error is $O(|\sigma|+|\epsilon|+\sigma^2+|\sigma|^3)$.

## 2. Expansions used in the two regimes

All roots of $F$ and the twelve roots of $G_{\rm out}$ are
large, with the grouping of BALANCE-44 §7. The other monic
factor $g$ of $G$ has degree eight. Put
$$
 \widehat F=F/F(0),\qquad \widehat G=G/G_{\rm out}(0).
$$
Then $g=S+\delta R_1+\delta^2 R_2+O(|\delta|^3+|\epsilon|^3)$.
In fact $g$ tends to $S$ in the sense of a vanishing difference
and divides $S+\delta T+\epsilon^3 Y$. Expand the remainder
identity at the monic divisor $S$. The derivative of the remainder
in the eight divisor entries is minus the identity, so repeated
roots in $S$ present no issue.

For the log formulas of BALANCE-44 let $[\,]$ mean strictly
positive powers in this section. Use
$$
 \begin{array}{ll}
 K_F=-[A^2]/3+2L^2/9,& K_G=-[A^2]/6+L^2/18,\\
 U_F=[AB]/3-2LP^\circ/3,& V_F=([B^2]+(P^\circ)^2)/2,\\
 W_F=2[A^3]/9-2L[A^2]/9+4L^3/81,\\
 U_G=R_2+R_1 L/3+S K_G,\\
 V_G=R_1 P^\circ+S(LP^\circ-[AB])/3,&
 W_G=S((P^\circ)^2-[B^2])/2 .
 \end{array}
$$
The starting terms are
$$
\begin{aligned}
 \widehat F&=1+2\delta L/3-\epsilon P^\circ
       +\delta^2 K_F+\epsilon\delta U_F+\epsilon^2 V_F+\cdots,\\
 \widehat G&=S+\delta(T-2SL/3+rS)+\epsilon S P^\circ
       +\delta^2 U_G+\epsilon\delta V_G+\epsilon^2 W_G+\cdots .
\end{aligned}                                                       \tag{4}
$$
The pure $\delta^3$ coefficient in the first line from the inner
terms and $\log(1+\delta A)$ is $W_F$. More precisely take
the exponentials after positive-power projection of
$$
 \begin{aligned}
 &\tfrac23\log(1+\delta A)
          +\log(1-\epsilon B_\delta+\epsilon^2 B_\delta^2),\\
 &\tfrac13\log(1+\delta A)+\log(1+\epsilon B_\delta),
                 \qquad B_\delta=B(1+\delta A)^{-1/3},
 \end{aligned}
$$
and multiply the second by $g$. These expressions have ordinary
Taylor remainders, uniformly for the bounded data. To account
also for the last outer logs, add to (4) terms in
$\delta\eta E$ and $\delta\eta S E$, respectively, with bounded
coefficients, plus errors
$$
        O\big(|\delta\eta|(|\delta|+|\eta|+|\epsilon|)\big).
$$
Indeed at the first positive-power contribution one has a
multiple of $[A^4/B]$, a centered quartic. All other contributions
satisfy the indicated bound by the geometric estimates there.

We will use
$$
\begin{aligned}
 K_F,\ K_G&\equiv -L^2/9\pmod E,\qquad
       \ell(SL^2)=-\ell(LR_1)=-rh-\Theta_+,\\
 \ell(U_G)&=5\ell(SL^2)/9,\qquad
 \ell(U_F)=(\ell(LR_1)-\ell(LJ))/3,\\
 \ell(V_F)&=\ell(P^2)+\beta_5+l\beta_3+m\beta_2+\alpha\beta_1 .
\end{aligned}                                                       \tag{5}
$$
For the first line use $LD=H-C-hX^3$ and $\ell(SE)=0$.
For $U_G$, $R_2$ has the same residue functional as $-LR_1$,
since the quotient by $S$ in its definition has degree at most two.
For $U_F$ use $P/S=L+\mathrm{const}+O(X^{-2})$ in $R_1P/S$.
For $V_F$ the only extra residue comes from $P(B-P)$.

## 3. Unbounded ratio

Assume $|\tau|\to\infty$, and put $p=1/\tau=\epsilon/\delta$.
Then $\delta=\sigma p$ and $\epsilon=\sigma p^2$.

**First bounds.** The old line tests give $n(SV)=n(LV)=0$
using $\widehat G$ and $(\widehat F-1)/\delta$ in (4).
In fact $h=O(p)$. Multiply the latter expression by $D$ and
remove $2(H-C)/3$ by the old readout. The result is
$-2hX^3/3+O(p)$. If $|h/p|$ were unbounded, scaling and moving
the opposite factor would give an entire line in the cubic
direction, impossible.

At slots $18,17,15$ the factor $F$ has zero remainder after
removing its $T^2,TH$ coefficients by descending degree.
We claim this forces
$$
                   J\equiv-\sigma L^2/18+O(\delta)
                              \pmod{\langle H,E\rangle}.             \tag{6}
$$
Here are details of the extraction. In the degree-twenty factor
one may ignore all rows up to ten and the twelfth row when
computing these slots of $[Y/G]_+=F$. Changing those entries
affects the quotient by a term of degree at most sixteen with
missing slot fifteen, by centering. Further, the retained
coefficients are bounded. Indeed (4) for $\widehat G$ divided
by $\epsilon$ gives, in the retained rows,
$$
                           SP-\sigma SL^2/9+O(\delta).
$$
The order-$\delta$ term before division has no retained row.
The contribution $R_2+R_1 L/3$ has degree at most ten.
The order-$\delta\eta$ term in $SE$ is again invisible, and
$|\delta|^3/|\epsilon|=O(|\delta|)$. The leading coefficient is
$1+O(\delta)$, so making the factor monic gives the same estimate.
Using $Y=SB^3$, division now gives
$$
                  P^2+\sigma P L^2/9+O(\delta)
$$
in the upper tests. The quadratic correction in $\sigma$ has
degree sixteen with missing next slot. In $P^2$ only $2TJ$
contributes to the three remainders, and in $PL^2$ one may
use $TL^2$. The remainder map on $T$ times the three terms
of $J$ is triangular with diagonal one. This proves (6).

Apply $\ell$ in the second line of (4), divide by $\epsilon$
and use (5),(6). Here $\ell(S\langle H,E\rangle)=0$. Thus
$$
             0=\tfrac12\sigma\,\ell(SL^2)+O(\delta).
$$
On dividing (3) by $\delta$ and using (2) we get
$\Theta=-5\sigma k/54+O(p)$. Since $h=O(p)$ and $uv$ has
nonzero limit, the two displays give $\sigma=O(p)$.
Write
$$
 \chi=\lim\sigma/p,\qquad K=\lim h/p,\qquad
                   \theta=\lim\Theta/p .
$$
In particular $\beta_1\to0$ by (3) and $J\to0$ by (6).

**One additional order.** We now have
$S=H+rD+z$ in the limit. Write
$R_{10}=\lim R_1=r C-zL+r^2D+rz\in E$ using limiting data.
The refinement of (6) is
$$
          J\equiv-\sigma L^2/18+\delta L R_{10}/3+o(\delta)
                                \pmod{\langle H,E\rangle}.           \tag{7}
$$
In the retained rows of $\widehat G/\epsilon$ the only
additional term at order $\delta$ is $\delta V_G$.
Indeed $\delta^3/\epsilon=\delta\sigma=o(\delta)$ and all
outer errors after division are $o(\delta)$.
In those rows at the limit,
$$
                    V_G=2R_{10}P/3+rSP/3 .
$$
Use $A=L-r+R_1/S$ in $[AB]$ and $\beta_1\to0$, since a nonzero
$\beta_1$ could enter slot eleven. The $rSP/3$ term is absorbed
on making $G$ monic. Thus in the tests for $F$ the added term is
$-2\delta P^2 R_{10}/(3S)$. Replace $P^2/S$ by $TL$ here since
the difference has degree at most twelve with missing eleventh
slot. This proves (7).

At the limit $\ell(SLR_{10})=0$ because $(S-H)L$ belongs to
$\langle H,E\rangle$. Also $\ell(V_G)=0$ there.
For the latter, $\ell(R_{10}P)=\ell(SLP)=0$ by $P\in V$ and
the same property of $(S-H)L$. In $S[AB]$ use $A=L-r+R_1/S$.
The only possible residue changes from dropping nonpositive
powers are zero, since
$\operatorname{res}(R_{10}P/S)=0$ by $P/S=L+\mathrm{const}+E/S$
at the limit and $\beta_1=0$ in $(L-A)(B-P)$.
Equivalently rewrite $LP^\circ-[AB]$ as
$[rB-R_1 B/S-L(B-P)]$ modulo $E$, and note that
the strictly positive part of $L(B-P)$ lies in $E$.

The $G$ residue in (4) divided by $\epsilon\delta$ with (7)
therefore gives
$$
                            rK+\theta_+=0 .                         \tag{8}
$$
Indeed its only remaining term is
$\sigma\ell(SL^2)/(2\delta)=-(rh+\Theta_+)/(2p)$.

For $F$ divide the residue by $\epsilon^2$.
Use $\ell(K_F)=0$ and retain also $\delta^3 W_F$.
All further errors are negligible because
$\delta^3/\epsilon^2=\sigma/p$ is bounded,
$\delta^2/\epsilon=\sigma\to0$, and the leading outer correction
lies in $E$. At the limit $\ell(L^3)=2uv$ by $H=LD+C$,
and $\ell(W_F)=8uv/81$. Indeed $A-L=-r+O(X^{-4})$ there,
so $[A^3]-L[A^2]$ has zero residue functional.
Thus (5),(7) give
$$
  0=(rK+\theta_+)/3+(11/81)\chi uv+\beta_5+l\beta_3+m\beta_2 .
$$
Here $3/81$ in $11/81$ comes from $-\ell(LJ)/(3p)$ and
$8/81$ from $W_F$. By (2),(3),
$$
 \begin{aligned}
 (\beta_2,\beta_3)&=-2\theta/3-5\chi k/81,\\
 \beta_5+l\beta_3+m\beta_2
                   &=2(rK+\theta_+)/3+10\chi uv/81.
 \end{aligned}
$$
Together with (8) this gives $\chi=0$.

**The last independent condition.** With the improved rate
$\sigma\to0$ we can move the opposite factor by an old vector
using $(\widehat F-1)/\epsilon$. Its leading part is
$2L/(3p)-P^\circ+o(1)$. Multiply by $H$ and by $D$ in turn,
removing the old contributions of $LH=T$ and
$LD=H-C-hX^3$. This proves
$$
               n(PH)=0,\qquad n(PD)=-2K/3 .
$$
Since $P\in V$, $n(PS)=0$ and $S=H+rD+z$ at the limit,
we obtain $rK=0$. Hence $\theta_+=0$ by (8). In conclusion,
$$
       \beta_1=0,\qquad \beta_5+l\beta_3+m\beta_2=0,\qquad
                        v\beta_2+u\beta_3=0 .
$$
These high data cannot be general. The limiting $S$ and $L$
use eight parameters, namely $l,m,u,v$ and the four entries
in $S-LD\in E$. Since $P-SL\in\langle S,E\rangle$ this permits
five more for $P$. The five $\beta_i$ through $\beta_5$ have
only two remaining parameters. Consequently the sixteen rows
of $Y=SB^3$ from 42 through 27 come from at most fifteen
parameters. This ends the unbounded-ratio case.

## 4. Finite ratio and the three free low columns

Let $\tau$ stay bounded. The final high-slot argument of
BALANCE-44 §7 gives $J=O(\epsilon)$, also directly from (4)
by the three upper tests in §3. We have
$F(0)\epsilon^2=1+O(\epsilon)$ and
$G_{\rm out}(0)\epsilon=1+O(\epsilon)$ from the top coefficients
of (4). At the limit (2),(3),(5) and $\ell(\widehat F)=0$ give
$$
 \begin{aligned}
 \beta_1&=0,\qquad
 (\beta_2,\beta_3,\beta_5)=\tfrac{2\tau}3\mathcal T(A),\qquad
                      \tau\Theta_+=0 .
 \end{aligned}                                                       \tag{9}
$$
Indeed after division of the residue by $\epsilon^2$,
$\ell(P^2)$ vanishes at the limit by $P\in V$,
and the terms $\tau\Theta_+/3$ and $2\tau\Theta_+/3$ remain.

Use the moving monic representative and octic
$$
                 Q=P-J-2\tau L/3\in T+\langle H,E\rangle,
                 \qquad R=H+rD .
$$
Throughout §§4–6 we work modulo $V$. The six lower classes
$$
               R^2,\ RX^2,\ RX,\ LX^2,\ LX,\ X^3
$$
form a basis for products from $\langle H,E\rangle$ modulo $V$,
as with $H$ in place of $R$. Append the independent class
$HX^3$. Write $\varphi$ for the coordinate on this final class
on their span, extended by zero on $QX^2,QX$.
These two extra classes have pivots $14,13$. Thus $\varphi(QD)=-h$ by $LD=H-C-hX^3$.
One can use these coordinates through $h=0$.

The factors have the following exact form modulo $V$:
$$
 \begin{aligned}
 F&=Q^2+Q(\tau L+D_F)+M,\qquad D_F=o(1),\\
 G&=Q(S+D_G)+\epsilon B_1,\qquad D_G=O(\epsilon),
 \end{aligned}                                                       \tag{10}
$$
where $D_F$ uses $H,X^2,X$, $D_G$ uses $X^2,X$ and $M,B_1$
are bounded on the seven classes just given. For the form in
(10) use the direct basis with $Q$ as moving representative
of $T$.
The $TH$ term in the second line is already exact by monicity.
The two remaining cross entries are read at $14,13$. Formula
(4) gives the second line since its first non-old term after
division by $\epsilon$ is $SQ$. For the first line it gives
$$
          F\equiv -J/\epsilon+\tau^2 K_F+\tau U_F+V_F+o(1).
$$
In this formula the data can be projected onto the direct basis
at each step. Its limit has shape
$$
              M=-\tau R\Theta
                    +m_4 LX^2+m_5 LX+m_6 X^3 .                     \tag{11}
$$
Indeed subtract $Q^2+\tau QL$ first. In the remaining expression
the terms in $PL$ cancel. The term $P(B-P)$ has degree at most
ten in the limit and contributes the upper pair
$-2\tau\Theta/3$. The term $\tau[R_1 P/S]/3$ contributes
$-\tau\Theta/3$. All other terms besides $H\Theta$ now have
degree at most eight modulo $V$, with zero seventh entry by
the residue after subtracting $Q^2+\tau QL$ and $H\Theta$.
Replacing $H$ by $R$ changes only low entries. This proves
(10),(11), in particular $\varphi(M)\to0$.

We detail the parameter freedom, including one condition from $G$
at the next order. In what follows write $\mathbf m=(m_4,m_5,m_6)$
for the three low slots, separately from the quartic coefficient $m$. At a limit, $J_*=\lim J/\epsilon$ is determined
by the high data through $\beta_9$. Indeed use the upper tests
on (4) at order $\epsilon^3$. At order two the remainder of
$V_F$ in those tests comes from $2TJ$, and the other two
terms $K_F,U_F$ give no tested remainder. Thus solve for $J_*$
by the invertible triangular matrix on
$2T\langle LX^2,LX,X^3\rangle$. The order-three coefficient used
here is the Taylor coefficient specified in §2 setting
$\delta=\epsilon\tau$, since the outer correction at this order
has degree at most four. It uses only the limiting data.
In particular in (10) the limit of $B_1$ is also determined:
use the second-order term for $\widehat G$ in (4), add $S J_*$,
make the factor monic and remove its cross entries. The scalar
normalization adds a multiple of $SQ$ modulo $V$ at this order.

Vary $\beta_6,\beta_7,\beta_9$ alone, keeping the other data.
Let $Z$ be the polynomial part of $P$ times this variation of
$B$, taken modulo $E$. Use coordinates on $LX^2,LX,X^3$.
These three variations give a triangular change to $Z$ with
diagonal one. In the order-three tests above, the variation is
exactly that of $P Z$. To see it, the only terms that can reach
the tested degrees from these variations occur in
$$
        2[B^3]/3-P^\circ[B^2]/2-(P^\circ)^3/6 .
$$
They give $2P^2\,dB-P^2\,dB$ there.
Consequently $dJ_*=-Z/2$ modulo $E$ and
$$
   d(m_4,m_5,m_6)=3Z/2,\qquad
          d\varphi(B_1)=-dm_6.                                      \tag{12}
$$
Indeed the variation of the second-order term of $\widehat G$
including $S J_*$ is $-3SZ/2$ modulo $SE$.
This follows from $W_G$ in (4), where one takes the positive
powers of $P\,dB$ before multiplying by $S$.
Here $\varphi(SZ)$ is the $X^3$ entry of $Z$, because
$H LX^i=T X^i$ for $i=1,2$ and $(S-H)Z$ has degree at most ten.
Removing the $QX^2,QX$ entries leaves this coordinate unchanged.

In particular $\ell(\widehat G)=0$ at order $\epsilon^2$
gives one affine equation on $\mathbf m$, with row up
to sign
$$
                          (y,x,r).                                 \tag{13}
$$
Indeed $\ell(SZ)$ gives this row by $DL=H-C$ at the limit.
The first-order terms removed from this residue vanish identically
except for $\epsilon\,\ell(SJ)$ included in the calculation.
The row also vanishes on $SE$.

Here is the dimension count used below. Take seven entries of
$H,L$ at $h=0$, four in $S-H$, five in $P-T$, one for $\tau$ and
nine $\beta_i$. This gives 26 parameters mapping by $SB^3$
to the twenty rows $Y_{42}$ through $Y_{23}$. In (9) there
are five conditions. The cases are $\tau=0$ and
$\Theta_+=0$ with $\tau\ne0$, each rational on $uv\ne0$.
If $x=y=r=0$ then even without (13) the dimension is too small.
Otherwise (13) is one further condition by (12), leaving twenty.
Hence each additional proper algebraic exclusion on either
rational family is permitted. In particular take
$$
 xy\ne0,\qquad vx-uy\ne0,\qquad
        \Theta_+\ne0\ \text{when }\tau=0,\qquad
             m_6\ne0,\quad\varphi(B_1)\ne0 .                         \tag{14}
$$
The last two are legitimate since we can vary $m_6$ freely
subject to (13) and have (12). This count only imposes necessary
conditions, and suffices whether or not the two maps are dominant.

## 5. Excluding an infinite position in the finite-ratio regime

All products here are reduced modulo $V$. Input representatives
from $\langle H,L,X^2,X\rangle$ may be changed by a constant.
For a marking $\lambda\to\infty$ put $\xi=1/\lambda$.
The two inputs, after normalization, give exactly
$$
 \begin{aligned}
  G+\xi F&\equiv (Q+I)(\xi Q+U-\xi I),\\
  U&=S+D_G+\xi(D_F+\tau L)+\zeta D,\\
  \xi M+\epsilon B_1&\equiv U I-\xi I^2+\zeta QD.
 \end{aligned}                                                      \tag{15}
$$
Indeed remove the two leading monic twelves before multiplying
and match cross entries of degrees $20,14,13$. The only remaining
change of the input sum is a multiple of $D$, since $QD$ has
zero entries there. Applying $\varphi$ gives the exact equation
$$
               -h\zeta=\xi\varphi(M)+\epsilon\varphi(B_1).            \tag{16}
$$

The parameter $\zeta$ stays bounded. In the direct coordinates
of ZERO-WALL-44 §3 the rescaled cross coefficient differs from
$\zeta$ by bounded terms. The six square coordinates there are
bounded for the factors after old shifts by (10).
The pair $a,b$ of that calculation tends to $(x,y)$ since
$TD$ contributes no $TX^2,TX$ after reduction.
Thus an unbounded cross would imply $vx-uy=0$ by (5) of that
note, contradicting (14). This use only needs the initial
estimates there, with no nonzero limit assumption on either
eleventh coordinate.

After exchanging the inputs if necessary, $\xi I\to0$.
Indeed the normalized difference $U-2\xi I$ has square tending
to the square of $S+\zeta D$ by multiplying the last line
of (15) by $\xi$. To see boundedness and uniqueness up to
sign, in the coordinates $(H,L,X^2,X)$ the first square entry
is the square of the first coordinate. It tends to one.
The next two determine the last two coordinates after choosing
this sign. The fourth bounds the $L$ coordinate since $u\ne0$.
Two distinct limiting $L$ coordinates for that sign would force
the last two coordinates to be proportional to $k$ by the fourth
and fifth square entries, contrary to $vx-uy\ne0$.

For every scalar $d$ the multiplication map
$I\mapsto(S+dD)I$ on the four inputs is injective modulo $V$.
At the limit, in basis $R,L,X^2,X$, the first three square
classes first force the coefficients on $R,X^2,X$ to vanish,
then $(S+dD)L\equiv\Theta L\ne0$. Hence (15) and $\xi I\to0$
give $I=O(1)$, either by division by its norm or by a lower
bound for the limiting linear map.

At a general point of either family in §4,
$$
        QD\notin(S+dD)\langle R,L,X^2,X\rangle\pmod V
                            \quad\text{for every } d.              \tag{17}
$$
To prove this, work at the limit where $R=LD+C_R$ for
$C_R=C+rD\in E$ and
$$
         Q=RL+a_* R+E_*,\qquad E_*\in E .
$$
Let $q$ be the pair of $E_*$ on $X^2,X$ relative to $L,1$,
and $g_*=a_* k-(C_R)_{\rm pair}-\Theta$.
Subtract $(S+dD)(R+g_*-dk)$ from $QD$. This removes all
three upper classes and leaves
$$
              D Z-\Theta(g_*-dk),\qquad Z=q-d(g_*-dk)
$$
modulo $V$, by $DL\in V$. Membership requires this to be
a multiple of $\Theta L$. In coordinates it requires
$$
             Z=t\Theta,\qquad
             (t+d)\Theta_+=\langle\Theta,g_*\rangle .
$$
For $\Theta_+\ne0$ this confines the free pair $q$ to a
one-parameter set. For $\Theta_+=0$ it imposes
$\langle\Theta,g_*\rangle=0$, a proper additional equation
by the freedom of the two low entries of $C_R$. The three
low $\mathbf m$ entries can still accommodate (13). This proves (17).

Consequently (15) forces $\zeta,I\to0$.
The five columns of the linear map
$(I,\zeta)\mapsto SI+\zeta QD$ at the limit are independent.
Moreover $M$ lies outside their span at a general point.
Indeed the five columns project onto the three upper classes.
The remaining two-dimensional space on the low classes contains
$\Theta L$. A nonzero linear functional annihilating this plane
vanishes on $\Theta L$. By contrast the row (13) takes the
value $2xy\ne0$ there. Thus membership of (11) imposes an
additional independent condition on $\mathbf m$.

Now (15) implies
$|I|+|\zeta|=O(|\xi|+|\epsilon|)$ by the five-column bound,
and $\xi=O(\epsilon)$ by including the independent sixth
column $M$. For the latter assertion divide (15) by $\xi$
if $|\epsilon/\xi|\to0$. Equation (16) divided by $\epsilon$
therefore gives $\varphi(B_1)=0$ in the limit, contradicting
(14). No position can tend to infinity.

## 6. Varying both inputs of an actual finite product

We have two bounded positions before passage to limits.
Use either one, denoted by $\lambda$, with the other $\mu$.
For the chosen product its inputs modulo constants are
$Q+(U\pm Z)/2$, where
$$
 \begin{aligned}
 U&=\lambda(S+D_G)+\tau L+D_F+\zeta D,\\
 Z^2&\equiv U^2-4M-4\lambda\epsilon B_1+4\zeta QD\pmod V.
 \end{aligned}                                                      \tag{18}
$$
Here $\zeta$ is bounded by the finite-position estimate of
ZERO-WALL-44 §1, again using just boundedness of the direct
coefficients, $h\to0$ and $u\ne0$. We have $n(SV)=n(QV)=0$
from (4), by varying the opposite factor, removing a constant
in $F$ and using the old readout.

The input differences are bounded and
$$
                          n(ZE)=n(UE)=0                            \tag{19}
$$
at the limit. For clarity take an old vector $B_0\in E$, and move
either input by $(\lambda-\mu)tB_0/s^2$ at the chosen product.
Hold the other product and the old shifts fixed. The change in
$G$ is $J_0=tB_0$ times the untouched input divided by $s^2$,
the change in $F$ is $-\mu J_0$. Here $\deg J_0\le16$, so
monicity, the leading degrees and centering persist.
Thus the output changes by
$(F-\mu G)J_0-\mu J_0^2$, where $(F-\mu G)/s^2\to1$.
The inputs may have their constants removed by old shifts.
If $Z$ were unbounded, divide the input variation additionally
by $\|Z\|$. Its limiting direction $Z_0$ then satisfies
$n(Z_0 E)=0$ and $Z_0^2\in V$ by (18). In the four coordinates
$(H,L,X^2,X)$ the square entries at $h=0$ are
$$
      (i^2,2ia,2ib,2ja-uj^2,2jb-vj^2,2ab)
                \quad\text{for }(i,j,a,b).
$$
Since $uv\ne0$ the vanishing of the square leaves only a
multiple of $X^2$ or $X$, each impossible by $n(X^3)=1$.
For bounded $Z$ the two input motions give (19) by taking
their sum and difference and using $n(QV)=0$. This argument
also applies if $\lambda-\mu\to0$.

Put $e=n(LX^2), f=n(LX)$. The identities $LD\in V$,
$RL\in V$ and (19) give
$$
 \begin{gathered}
 xe+yf=0,\qquad n(L^2)=-ue-vf,\\
 (\tau+\zeta)(e,f)+\zeta(v,u)=0,\qquad
                              \tau(ue+vf)=0 .
 \end{gathered}
$$
For the first row use $n(SL)=0$. For the second pair
$U-\lambda S$ with $X^2,X,L$. If $\tau\ne0$, these force
$\zeta=0$ and $e=f=0$ since $uv\ne0$. If $\tau=0$, then
$\zeta\ne0$ would imply $\Theta_+=0$ against (14).
Thus always $\zeta=0$.

Use coordinates $R,L,X^2,X$ in (18). They have the same
square formula modulo $V$ since $RL\in V$ at the limit.
For $Z=(i,j,a,b)$, (11) gives
$$
 \begin{aligned}
    i^2&=\lambda^2,\qquad
    i(a,b)=\lambda^2\Theta+2\tau\Theta,\\
    2ab&=2\lambda^2 xy-4m_6 .
 \end{aligned}
$$
If $\tau\ne0$, then $\lambda=0$ is impossible by the middle
equation. Otherwise sign $i=\lambda$. Pairing
$Z-\lambda S$ with $X^2,X$ gives $(a,b)=\lambda\Theta$
since $e=f=0$, a contradiction. If $\tau=0$ and
$\lambda\ne0$, the middle equation instead directly gives
$(a,b)=\lambda\Theta$ after the same sign choice, contradicting
$m_6\ne0$.

The last case is $\tau=\lambda=0$. Here $i=0$ and (19) gives
$$
 (a,b)=-j(f,e),\qquad j(ue+vf+2ef)=0 .
$$
The option $j=0$ contradicts $m_6\ne0$. Together with
$xe+yf=0$ the remaining equation allows only finitely many
$(e,f)$ since $xy\ne0$. The last three entries of (18) then
restrict $\mathbf m$ to a finite union of lines parameterized by $j^2$.
This is an additional restriction on the two-dimensional affine
plane of (13). All cases are excluded, proving the theorem.

## 7. Checks

[small44.py](small44.py) checks the coefficients and signs at
three specializations in each regime by convolution modulo 1009.
See the [replay](small44-replay.txt). It uses Python and NumPy
with assertions enabled. The unbounded-ratio check expands with
$\epsilon=\chi p^3$, $\delta=\chi p^2$, $h=pK$ and
$\Theta=p\theta$, checking (7), the two leading residues and
the three upper remainders. The finite checks solve for $J_*$
from the positive-log expansion, then check (11)–(13) by
changing the three negative Laurent coefficients separately.
They also reduce the identity in (17) by direct multiplication.
These finite checks supplement the symbolic derivations above.
