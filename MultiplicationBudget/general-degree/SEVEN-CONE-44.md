# Exact seven-product evaluation on two cones at degree 44

Let $Y$ be real monic of degree 44 with $Y_{43}=0$. Put
$$
 \gamma=Y_{41},\qquad \Delta=Y_{39}-\tfrac{10}{11}Y_{42}\gamma,\qquad
 I=\{3\}\cup\{5,\ldots,42\},\qquad
 R=\max_{j\in I\setminus\{39,41\}} |Y_j|^{1/(44-j)} .
$$

**Theorem.** For $\gamma\ne0$, either inequality
$$
 \boxed{\ \tfrac43|\gamma|\ge R^3\ }\qquad\text{or}\qquad
 \boxed{\ |\Delta|\ge \tfrac19\sqrt{|\gamma|R^7}\ }                \tag{1}
$$
suffices for exact evaluation with seven nonscalar real products.
The first condition allows arbitrary $Y_{39}$. All 37 other active
rows enter $R$. The four free coefficients $Y_0,Y_1,Y_2,Y_4$ are
unrestricted. More than **95.23 percent** of the centered monic
coefficient cube is covered. The [conditional volume calculation](SEVEN-VOLUME.md)
improves the bound to **96.511 percent** using the same certificates. At $\gamma=0$ the target belongs to
the closure by taking limits in the second test, first with
$Y_{39}\ne0$.

## The two generators

Write
$$
 c=Y_{42}/22,\qquad
 Y=P(X^2+c)+\gamma X Q(X^2+c),\qquad
 \Omega=Q_{19}=\Delta/\gamma .
$$
Uniquely, $P_{22}=Q_{20}=1$ and $P_{21}=0$. Define
$$
 M_*=\max\left\{\max_{3\le i\le20}|P_i|^{1/(22-i)},
  \max_{1\le i\le18}|Q_i|^{1/(20-i)},
  |\gamma|^{2/3},\ |c\gamma^2|^{1/4}\right\}.
$$
We first prove the independent sufficient condition
$$
                         M_*\le (109/10)|\Omega| .                 \tag{2}
$$

For $T,a\ne0$ set $Z=T(X^2+c)$ and $U=\gamma T^2 X/a$. Then
$$
 U^2=\tau Z+\rho,\qquad \tau=\gamma^2T^3/a^2,\quad \rho=-c\tau T .
$$
Use the slots $2i,2i+1$ for $Z^i,UZ^i$. The slots of $T^{22}Y$
at $44,43,42,41,39$ are $1,0,0,a,\xi$ with $\xi=a\Omega T$.
The free slots $0,1,2,4$ span $E=\langle1,U,Z,Z^2\rangle$.
The remaining 36 slots, denoted by $S$ in decreasing order, have
desired entries
$$
 y_{2i}=P_iT^{22-i},\qquad y_{2i+1}=aQ_iT^{20-i}.
$$
Write $m_j$ for the exponents of $T$, all at least two. The slots
are linearly independent for either sign of $T$ by their degrees.

## The seven genuine products

The [system](seven_cone.py) uses 37 coordinates $x_0,\ldots,x_{36}$.
The first five are $h,b,j,k,v$. The coordinate $x_5$ is either
$\xi$ or $a$, specified below. Set
$$
\begin{aligned}
 d&=-4h/3,\quad e=(a-4v)/3,\quad w=h(v-e)+\xi/4,\\
 H&=Z^4+hZ^3+vUZ^2+wUZ,\qquad L=Z^2+dZ+eU,\\
 T_0&=Z^6+(h+d)Z^5+(v+e)UZ^4+(w+he+vd)UZ^3
                        +bZ^3+jUZ^2+kUZ,\\
 g&=w-he-vd+2de .
\end{aligned}
$$

Products one and two form $X^2,Z^2$, giving $E$. Put
$\alpha=(h+1)/2$ and $\delta=(h-1)/2$. Product three gives $H$
modulo $E$ by multiplying
$$
 (Z^2+\alpha Z+(\alpha v-w)U)(Z^2+\delta Z+(w-\delta v)U).
$$
For $g\ne0$ set
$$
 b_0=b-\tau ve+dh^2,\qquad j_0=j-wd+dhv,\qquad
 \lambda=(eb_0+dj_0-dhw-k)/g .
$$
Product four is
$$
 (H+\lambda Z^2+(b_0+(h-d)\lambda)Z+(j_0+(v-e)\lambda)U)L
                  \equiv T_0+(dh+\lambda)H\pmod E .
$$
The terms involving $\rho$ in this identity are all in $E$.

Use $D=(H,Z^2,Z,U)$, $V=(T_0,D,1)$ and write $[i]_D$ for the
linear combination with consecutive coefficients starting at $x_i$.
Define
$$
\begin{aligned}
 M&=T_0+[6]_D,\qquad R_0=H+[10]_{(Z^2,Z,U)},\quad
 N=[13]_D,\qquad K=[17]_D,\qquad \kappa=x_{21},\\
 A&=M^2-N^2+\kappa(R_0^2-K^2),\qquad B=MR_0-NK,\\
 F&=A+x_{22}B+[23]_V,\qquad G=B+[29]_V,\\
 Y_*&=FG+x_{35}T_0+x_{36}H.
\end{aligned}
$$
With $\kappa>0$, products five and six are the two real products
$(M+N\pm\sqrt\kappa(R_0+K))(M-N\pm\sqrt\kappa(R_0-K))$.
Their half sum gives $A$ and the difference divided by
$4\sqrt\kappa$ gives $B$. Product seven gives $FG$.
The slots of $Y_*$ at $44,43,42,41,39$ already agree. Indeed
the drops 2, 3, 5 equal those of $H^4L^3$, namely
$4h+3d=0$, $4v+3e=a$ and $4(w-hv)-3de=\xi$.
Corrections at drop four have no next slot and multiplying
two odd terms cannot affect these drops. Thus our 36 equations
are precisely $f_j=[Y_*]_j-y_j=0$ for $j\in S$. Restoring $E$
and multiplying by $T^{-22}$ finishes an exact program.

## A uniform box test and the first cone

In each certificate $\theta$ is a list of 38 external parameters
in a closed box of center $p$ and component radii $\epsilon$.
Use a fixed $37\times36$ real matrix $V_0$ and let
$$
 x=x_0+L_0(\theta-p)+V_0 z,\qquad |z_i|\le r_i .
$$
The [ball calculation](seven_cone_check.py) verifies $g\ne0$,
$\kappa>0$ and, for an invertible $36\times36$ matrix $B_0$,
$$
                    |(z-B_0 f(x,\theta))_i|<r_i .                  \tag{3}
$$
Whenever the required parameter list $\theta_*(x)$ lies in its
box for all $z,\theta$ and varies continuously, the map
$(z,\theta)\mapsto(z-B_0 f,\theta_*(x))$ preserves this compact
convex box. Brouwer's fixed point theorem gives $f=0$ and all
the desired parameters simultaneously.

For box 0 take $a=1$, $x_5=\xi$ and
$\theta=((y_j)_{j\in S},\tau,\rho)$, centered at zero with radii
$\eta^{m_j},\eta^3,\eta^4$, where $\eta=0.028$.
The verified bound is $0<|\xi|<\eta/(109/10)$. Under (2) we have
$\Omega\ne0$. Set $T=\xi/\Omega$, possibly negative. Then
$M_*|T|\le\eta$, so all required parameters lie in their box.
This proves (2).

## Coefficient comparisons and the second scale

For $R^2\le D_0,\ R^3/|\gamma|\le A_0,\ |\Omega|\le b_*$, the
absolute shifted coefficients in the 36 slots before scaling are
bounded by
$$
\begin{aligned}
 B_{2i}&=D_0^{22-i}
   \left(\sum_{r=i}^{20}\binom ri22^{i-r}
         +(21-i)\binom{22}i22^{i-22}\right),\\
 B_{2i+1}&=D_0^{20-i}
   \left(A_0\sum_{r=i}^{18}\binom ri22^{i-r}
         +(19-i)\binom{20}i22^{i-20}\right)
         +b_*\binom{19}i(D_0/22)^{19-i}.
\end{aligned}
$$
Indeed expand in $X^2=(X^2+c)-c$, substituting
$Y_{42}=22c$ and $Y_{39}/\gamma=\Omega+20c$. At fixed
$D_0,A_0$ each $B_j/b_*^{m_j}$ decreases for $b_*>0$.

Normalize $|\gamma|=1$ by dilation of the target.
For $R^3\le4/3$ take
$$
           (D_0,A_0,b_*)=(303/250,4/3,31/200).
$$
The [rational checks](seven_bounds.py) give $D_0^3>A_0^2$
and $B_j<((109/10)b_*)^{m_j}$ for every slot, with the analogous
comparisons for $1,D_0/22$ of weights 3,4. By monotonicity
(2) therefore covers $|\Omega|\ge b_*$.

For $|\Omega|\le b_*$ let $x_5=a>0$, $T=a^{2/3}$, so $\tau=1$,
and use $\theta=(\rho,\xi,(y_j)_{j\in S})$.
Put $q=|Y_{42}|/D_0$ and $p_{40}=Y_{40}/D_0^2$.
The five boxes are as follows. The bounds on $a,T$ use units of
$10^{-3}$. At zero take either sign.

| Box | Sign of $\rho=-cT$ | $q$ | $p_{40}$ | $a$ | $T$ |
|---|---|---|---|---|---|
| 1 | $+$ | $[0,1]$ | $[-1,1]$ | $[10,28]$ | $[46,93]$ |
| 2 | $-$ | $[0,1/2]$ | $[-1,1]$ | $[17,32]$ | $[66,101]$ |
| 3 | $-$ | $[1/2,3/4]$ | $[-1,1]$ | $[20,35]$ | $[73,108]$ |
| 4 | $-$ | $[3/4,1]$ | $[-1,0]$ | $[20,40]$ | $[73,117]$ |
| 5 | $-$ | $[3/4,1]$ | $[0,1]$ | $[20,40]$ | $[73,117]$ |

Write the respective intervals as $[q_0,q_1],[p_0,p_1]$,
$[a_0,a_1],[t_0,t_1]$. The certificates verify
$a_0<a<a_1$, and $t_0^3<a_0^2<a_1^2<t_1^3$.
For $\rho$ use the given sign and modulus between
$r_0=D_0 q_0 t_0/22$ and $r_1=D_0 q_1 t_1/22$.
For $\xi$ use modulus at most $b_*a_1t_1$. Since
$y_{40}=Y_{40}T^2-231\rho^2$, use the interval
$$
 [D_0^2p_0t_1^2-231r_1^2,\ D_0^2p_1t_1^2-231r_0^2].
$$
The remaining bounds are $B_jt_1^{m_j}$ for even slots and
$a_1 B_jt_1^{m_j}$ for odd ones. These boxes contain all required
parameters, so (3) proves the first condition of (1).

## Width and volume

For $R=0$ the first condition suffices. Otherwise normalize $R=1$.
It remains to consider $t=\sqrt{|\gamma|}<\sqrt{3}/2$.
With $K_*=1/9$, substitute $(D_0,A_0,b_*)=(1,t^{-2},K_*/t)$.
Each $t^{m_j} B_j$ has nonnegative powers and coefficients in $t$.
At $t=867/1000$ the script verifies
$$
 t^{m_j}B_j<((109/10)K_*)^{m_j},\quad
 t^7<((109/10)K_*)^3,\quad t^8/22<((109/10)K_*)^4.
$$
This suffices for every smaller positive $t$ and every
$|\Omega|\ge K_*/t$ by monotonicity, proving (1).

In the unit coefficient cube, freeze the 37 entries controlling
$R$. The possible uncovered fraction in the other two active
coordinates is at most
$$
 \frac14\int_{-3R^3/4}^{3R^3/4}
     \frac29\sqrt{|\gamma| R^7}\,d\gamma
       =\frac{2}{27}(3/4)^{3/2}R^8.
$$
The weights on the 37 entries sum to 812, so the mean of $R^8$
is $812/820$. This gives an uncovered fraction below $0.0477$.
Dilation gives the same bound for $|Y_j|\le L^{44-j}$ at any
$L>0$. The remaining region still matters for Euclidean density.

## Reproduction

Run **python -B seven_cone_check.py** with python-flint and
assertions enabled. The [integer proposals](seven-cone-seeds.json)
give $x_0,V_0,r$ in units of $10^{-15},10^{-10},10^{-13}$
respectively. The basis proposals came from a singular value
decomposition. No numerical decomposition is trusted.
At the center take $J=f_x,D=f_\theta$ by coefficient differentiation,
$B_0=\operatorname{mid}((JV_0)^{-1})$ and
$L_0=-\operatorname{mid}(V_0B_0D)$. The script checks the determinant
of $B_0$ separately.

The 184-bit ball calculation uses the quadratic enclosure of
[B-CONE-32, §5](B-CONE-32.md) on the unit cube in 74 variables.
For a scalar represented by constant $c$, linear row $u$, quadratic
matrix $B$ and remainder bound $r$, write $a=\sum|u_i|$,
$b=\sum|B_{ij}|$. In a product the new absolute remainder bound is
$$
 |c_1|r_2+|c_2|r_1+a_1(b_2+r_2)+a_2(b_1+r_1)+(b_1+r_1)(b_2+r_2).
$$
This bounds every discarded term. The verifier applies $B_0$
before taking norms of the retained terms, subtracts the error
coordinates in the linear part and symmetrizes the quadratic part.
The omitted remainders are combined with $|B_0|$ entrywise.
The [replay](seven-cone-replay.txt) includes 64 exact substitutions
in the original polynomial variable, both signs of $T$, and the
six closed-box verifications. An [additional feedback check](seven_feedback.py)
uses 120 exact physical substitutions. See the [separate log](seven-volume-replay.txt).
