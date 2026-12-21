# A logarithmic action at degree 44

Here is a variational reduction of the weak equations. It does
not use compactifications or limit strata. It leaves both
real product tests as additional constraints. Use the
notation of [HIGH-PAIR-44](HIGH-PAIR-44.md) §§1,6, with its $d,e$ on the quartic
and $u,v,w$ in the octic. Work at fixed monic centered $Y$ and
**fixed** $L=X^4+dX^2+eX$, with $h\ne0$. All data are real.
Write
$$
  E=\langle1,X,X^2,L\rangle,\quad T=HL,\quad
  V=E+\langle H,T\rangle,\quad
  \mathcal D=HE+\Pi_6,\qquad \dim\mathcal D=11 .
$$
The six heads of [SIX-CHOICES](SIX-CHOICES.md) are now the two fixed quartic
coefficients and four free coordinates $a_0,r,A,B$ as in
HIGH-PAIR-44 (17)–(20). Put
$$
 n=c_G-r=(4\eta_0-a_0)/3,\qquad
 j=-h\delta/4
   =h(\xi+a_0^2/3-3r^2/8)+3AB/4 .
$$
Here $\eta_0,\xi$ depend only on $Y,L$.

Use the family
$$
 \begin{split}
 H&=Z_{>0}-\lambda\psi+(AX^2+BX)/4,\quad
       \lambda=\eta_0+r/4,\quad \psi=X^4+(u-d)X^2+(v-e)X,\\
 G&=H^2(L+c_G)-HL(AX^2+BX)-rh HX^3+D+\theta X^7,\quad
              D\in\mathcal D,\qquad F=[Y/G]_+ .                    \tag{1}
 \end{split}
$$
The polynomial $Z_{>0}$ is the strictly positive part of
$(Y/L^3)^{1/4}$. The $D$ in (1) denotes a polynomial change,
not the scalar $v-2e$ in related notes. At $\theta=0$ these
are exactly the aligned upper equations. At any $\theta$
the sole new defect in $G$ relative to the direct basis is
$\theta X^7$. The fixed upper equations on $F$ are unchanged.
Throughout, $j$ denotes the displayed head polynomial, evaluated
before this added defect. At nonzero $\theta$ the corresponding
residue of $Y R_*/G^2$ is $j-2\theta$, as used below.

Define the real polynomial
$$
          \mathcal A_Y(G)=\mathrm{res}\big(Y\log(G/X^{20})\big)
$$
by the formal series at infinity. Only 45 Laurent coefficients
can enter. No choice of a branch of a logarithm is made.

**Proposition.** For fixed $L,a_0,\theta-j$, the following are
equivalent at (1).

* $Y-FG\in V$.
* $G$ is stationary for $\mathcal A_Y$ on the fourteen variables
  $r,A,B,D$ with $\theta-j$ held fixed.

These are free real affine coordinates. The complete weak problem
thus additionally requires just the two vanishing scalar defects
$\theta=0$ and $\mathrm{res}(F/H)=0$ when the four held quantities
$d,e,a_0,\theta-j$ are allowed to vary. For two genuine products
one must still impose the [two-position split test](PENCIL-44.md).

**More precisely**, stationarity on the eleven $D$ variables
alone is equivalent to
$$
          R:=Y-FG=w_T T+w_H H+w_E
                      +s_1 LX^2+s_2 LX+s_3 X^3,\qquad w_E\in E.
                                                                    \tag{2}
$$
At such a point the full differential in (1), still at fixed $L$,
is
$$
\begin{split}
 d\mathcal A_Y={}&
 \frac{h(2a_0+n)w_T-hw_H-s_3}{3}\,da_0
      +w_T\,d(\theta-j)\\
 &+\tfrac12\big(s_3\,dr-s_2\,dA-s_1\,dB\big).                      \tag{3}
\end{split}
$$
In particular if one insists on $\theta=0$ and fixes the full
quadratic $(\ell+a_0)^2+\delta$, then at $(r,A,B)\ne0$
stationarity on that thirteen-dimensional leaf is equivalent
to (2) with $(s_1,s_2,s_3)$ proportional to $(A,B,hr)$.
The latter vector is the low projection of $[YH/G^2]_+$.

## Proof

The trace pairing
$\langle C,D'\rangle=\mathrm{res}(CD'/G)$ on $\Pi_{19}$
is nonsingular, by the anti-diagonal of ones. Also
$$
 d\mathcal A_Y=\mathrm{res}((Y/G)\,dG)
                         =\mathrm{res}(R\,dG/G).
$$
The space $\mathcal D$ is perpendicular under this pairing
to $\Pi_6+\langle H,T\rangle$. For factors of degree at most
six this is immediate by degree. For the other products
write $H^2/G=(L+c_G+O(X^{-2}))^{-1}$, which together
with the three top rows suffices for the four tests on $HE$.
More explicitly for $H\cdot HE$ use the reciprocal of
$L+c_G$: the only degree-four factor is $L$, which gives a
constant plus a tail of order at most $-4$. For $T\cdot HE$
use $H^2 L/G=1-c_G X^{-4}+O(X^{-6})$ with missing fifth
drop. Dimension gives equality of perpendicular complements.
This proves (2).

For the remaining differential write $d\log G=dG/G$ and
let $u_i$ be its entry at $-i$. The first, second, third,
fifth entries vanish. Set $\Theta=AX^2+BX$ and
$$
              S=c_G/L-\Theta/H-rhX^3/T.
$$
When pairing with $V$ or with $\Pi_6$, the relevant terms of
$d\log G$ are those of
$$
        2dH/H+dS-\tfrac12d(S^2)+\frac{X^7}{G}d\theta .             \tag{4}
$$
Indeed every term with $S^3$ starts in order $-12$ with
missing $-13$. The derivative of the added $\theta$ term
through the other heads has too low degree. To see that the derivative
of $D/(H^2L)$ is invisible, pair it with $T$ to get
$dD/H-2D\,dH/H^2$. Here $dH\in E$, $D\in HE+\Pi_6$,
and all products in $E^2$ miss degree seven. For the pairing
with $H$ use the same degree bound after division by $L$.
Cross terms involving $D$ in the logarithm start at $-12$
with missing $-13$. These checks hold for all variations,
including the variation of the basis $HE$.

The entries at $-4,-6,-7$ of (4) are
$$
         u_4=dn+dr/2,\qquad
         u_6=-dA/2-d\,u_4,\qquad
         u_7=-dB/2-e\,u_4 .
$$
In this display the $d$ multiplying $u_4$ is the quartic
coefficient. These identities follow by using
$dH=-\psi\,dr/4+d\Theta/4$ and $dc_G=dn+dr$.
Thus the three pairings against $X^3,LX,LX^2$ are exactly
$dn+dr/2,-dA/2,-dB/2$.

For the two remaining pairings one obtains
$$
 \mathrm{res}(H\,d\log G)=h\,dn,\qquad
 \mathrm{res}(T\,d\log G)=d(\theta-j)
                               +h(2a_0+n)da_0/3.                   \tag{5}
$$
For the first, $dS$ contributes $h(dc_G-dr)$ and every
other term is invisible. For the second, the needed identities
are
$$
 \begin{aligned}
 \mathrm{res}(T\,dS)&=d(AB)/4-rh\,dr/4,\\
 \mathrm{res}(T S^2)&=h(c_G^2-2c_G r)+2AB,\qquad
                    \mathrm{res}(S^2dT)=0 .
 \end{aligned}
$$
In the first line the terms remaining after polynomial terms
are dropped are
$\mathrm{res}(L\Theta\,dH/H)+rh\,\mathrm{res}(X^3\,dH/H)$.
Use $\mathrm{res}(L\psi\Theta/H)=0$, since
$L\psi-H$ has degree at most four and $\deg\Theta\le2$.
In the second line expand the three terms in $S$, using
$\mathrm{res}(H/L)=h$, and use the missing next slot of
$S^2 dT$. Substitution into (4) gives
$$
  \mathrm{res}(T\,d\log G)=d\theta-3d(AB)/4
                          +3hr\,dr/4-hn\,dn ,
$$
which is (5). Now use $dn=-da_0/3$ in (2) to get (3).
Its last line on the indicated fourteen variables forces
$s_1=s_2=s_3=0$ and proves the proposition.
For the last statement restrict to $dj=0$ and use
$dj=3(B\,dA+A\,dB-hr\,dr)/4$ at fixed $a_0$.

The construction also has a coordinate-free interpretation.
At fixed $V$, the equations for $R\in V$ are constrained
stationarity in all twenty coefficients of a monic $G$,
holding the six affine logarithmic moments
$\mathrm{res}(v\log(G/X^{20}))$, $v\in V$, fixed.
Here the first twenty logarithmic coefficients are triangular
coordinates. Formula (5) gives the precise modification when
$V$ moves with the aligned heads in (1).

## Two exact consequences

First, adding $v_1 LX^2+v_2 LX+v_3 X^3$ to $Y$ leaves all
upper labels unchanged. At fixed $L,a_0,\theta-j$ it adds to
the potential the linear function
$$
                 (v_3 r-v_2 A-v_1 B)/2
$$
up to a constant. In particular it does not change the low
eleven-variable stationary equations. This follows directly
by pairing the added polynomial with the preceding differential
of the logarithm.

Second, on a scalar guard one can eliminate two of the
fourteen variables globally, including at the level of the
Morse index. Choose $R_*=H+r\psi-\Theta$ and use as coordinates
on $\mathcal D$ a fixed complement of $1,H$ with no coefficient
at 0 or 8 and the two coefficients on $1,R_*$. Write
$G=G_*+sR_*+b$ with those last two coefficients removed
in $G_*$. Put
$$
  C_1=\mathrm{res}(Y/G_*),\quad
  C_2=\mathrm{res}(YR_*/G_*),\quad
  C_3=\mathrm{res}(YR_*^2/G_*^2),\quad
  C_4=\mathrm{res}(YR_*^3/G_*^3).
$$
The exact expansion in these variables gives
$$
 \mathcal A_Y(G)=\mathcal A_Y(G_*)+bC_1+sC_2
           -(j-2\theta)bs-C_3s^2/2+C_4s^3/3.
$$
Indeed $\mathrm{res}(Y/G_*^2)=0$ and
$\mathrm{res}(YR_*^2/G_*^3)=0$ by the top drops.
The mixed coefficient uses HIGH-PAIR-44 (18) at
$\theta=0$ and the change $-2\theta$ in the $-9$ slot of
$Y/G_*^2$ at nonzero $\theta$. No higher term reaches the
residue. Thus on $j-2\theta\ne0$ the two equations have the
unique real solution
$$
 s=C_1/(j-2\theta),\qquad
 b=(C_2-C_3s+C_4s^2)/(j-2\theta).
$$
Critical points of the resulting rational function of twelve
variables correspond exactly to the original critical points
on this guard by the chain rule. The Hessian in $(s,b)$ has
determinant $-(j-2\theta)^2$. Block congruence with its Schur
complement shows that the original Hessian has one additional
positive and one additional negative direction, with unchanged
nullity. Every actual weak point with $\delta\ne0$ satisfies
the guard. This reduction gives a potential for the weak
system and does not certify a second real product.

## The complete five-variable part with the pencil held fixed above its low triple

At the same fixed head choose $G_*$ now with all five
directions $R_*,E$ removed. These are precisely the old
directions of degree at most eight. The other six coordinates
of $\mathcal D$ are still free. Use $J=Y/G_*^2$ and let
$u$ denote a polynomial in $E$ in this section. Then
$$
 \boxed{\displaystyle
 \mathcal A_Y(G_*+sR_*+u)=\mathcal A_Y(G_*)+
 \mathrm{res}((Y/G_*)(sR_*+u))
 -\tfrac12\mathrm{res}(J(sR_*+u)^2)+\tfrac{h a_0}{3}s^3 .}          \tag{6}
$$
Indeed set $Z_*=YH^2/G_*^3$. This has order zero and drops
$2,3,5$ equal to zero. The terms with at least four factors
of the change have negative order below $-1$. Among cubic
terms the pure $u$ term has order at most $-4$. The $R_*u^2$
term has order at most zero with missing next slot, and
$Z_*(R_*/H)^2u$ has zero residue by the same missing drops.
For the leading cubic write $R_*=H+C_*$ with $C_*\in E$.
In the residue of $Z_*R_*^3/H^2$, the terms other than
$Z_*H$ vanish by the missing drops or by degree. Finally
$\mathrm{res}(Z_*H)=ha_0$ since the drops of $Z_*$ at
$4,6,7,9$ are
$$
 k_4,\quad 2A-d k_4,\quad 2B-e k_4,\quad
          2C-2dB-2eA+2de k_4
$$
with $k_4=a_0-2r$ and $C=rh-(u_6-d)B-(v-e)A$,
where $u_6=H_6$. These follow by multiplying by $G_*/H^2$.

On the ordered basis $b=(1,X,X^2,X^4)$ of $E$ put
$$
 \begin{gathered}
 Q_{ij}=\mathrm{res}(J b_i b_j),\quad
 c_i=\mathrm{res}(J R_* b_i),\quad l_i=\mathrm{res}((Y/G_*)b_i),\\
 d_*=\mathrm{res}(J R_*^2),\qquad l_*=\mathrm{res}((Y/G_*)R_*).
 \end{gathered}
$$
Whenever $Q$ is invertible, let $[\,]_b$ denote the coefficient
column on $b$. The five stationary equations become
$$
 [u]_b=Q^{-1}(l-sc),\qquad
 h a_0 s^2-(d_*-c^TQ^{-1}c)s+l_*-c^TQ^{-1}l=0.                     \tag{7}
$$
In particular the discriminant test is exact over the reals
on $ha_0\ne0$. At a simple root the Hessian restricted to these
five variables is congruent to $-Q$ plus the one-dimensional
derivative of the displayed quadratic. The two real roots,
when distinct, therefore have adjacent indices.
Only these five equations are solved by (7).

The guard $\det Q\ne0$ holds at genuine general inverses.
For example take $L=X^4$, $H=X^8+X^3$, $T=HL$,
$$
 P=(T+H)(T-H),\qquad Q'=(T-H/2+L)(T+3H/2),\qquad
 F=P,\quad G=Q'-P,\quad Y=FG.
$$
Here $h=1$, $r=1$, $a_0=-1/2$, $\delta=15/4$.
For $F/G$ the entries at $-2,-3,-4,-5$ are
$0,0,-15/16,1$, respectively. In fact
$F/H^2=L^2-1$ and
$G/H^2=L+5/4+(3/2)X^{-4}-X^{-5}+O(X^{-6})$.
Removing the five old entries does not change $Q$, since
$\mathrm{res}(Y D b_i b_j/G^3)=0$ for $D\in R_*\mathbb R+E$
by degree and the missing next coefficient. Hence expansion
along its first row and column gives $\det Q=(15/16)^2$.
This proves nonvanishing on a dense open set of the rational
ordered program chart. By the equal dimensions its exceptional
image cannot contain general targets.

For use with two markings, set $\theta=0$ and keep the six
remaining coordinates of $D$ and all heads fixed. As $s$ varies
on the affine line of (7), the class of $G$ modulo $V$ is
fixed. Also $F$ changes modulo $V$ only in its last triple
on $LX^2,LX,X^3$. In fact
$$
           F=[Y/G_*]_+-s[J R_*]_+-[J u]_++s^2
                \equiv [Y/G_*]_+-Lu\pmod V,
$$
by HIGH-PAIR-44 (17). The map from $E/\mathbb R$ to the
three low slots of $Lu$ is invertible by $h\ne0$.
If $\delta\ne0$ this line has nonzero direction: $Q^{-1}c$
cannot be constant since $c_1=j\ne0$ while $Q_{11}=0$,
using one-based indices. Consequently for any tentative
position and difference whose first three square equations
hold, the remaining three equations force a unique value of
$s$ if they are compatible. Genuine positions must force
the same root of (7). The six other stationary equations,
the imposed heads and both scalar defects still matter.

## A spurious stationary point and independent checks

Use the genuine example above, now taking its $G$ as the origin of
the translations in (6). Equation (6) is unchanged by a shift of
origin, with $J,l,c,d_*,l_*$ recomputed there. The scalar equation
after elimination is
$$
                   -s^2/2+845s/512=0 .
$$
The additional root $s=845/256$ gives a real $G'$ with the five
derivatives zero, $\theta=0$, $\mathrm{res}(G'/H)=0$,
$\mathrm{res}([Y/G']_+/H)=0$ and
$\mathrm{res}(YR_*/G'^2)=-15/16$. Yet $Y\bmod G'$ has degree
sixteen. In particular it lies outside the right side of (2).
Thus even the two vanishing scalar defects do not allow one to
drop the other six $D$ derivatives.

[Independent exact checks](log_action_audit.py) compute the action
from its formal logarithmic derivative. At a second example with
$\theta\ne0$ they check (3) on the sixteen coordinate axes by
univariate interpolation. On each axis the coefficients of $G$ have
degree at most three and the moving terms start at drop four.
Only the first eleven powers in the varying part can therefore
contribute to the residue. They also check (6) at both examples
on the degree-three interpolation simplex of five variables.
For (7) the code tests the reduced derivative directly by division,
including the extra stationary point above. These finite checks
supplement the identities and use Python with python-flint.
[Local replay](log-action-audit-replay.txt).
