# Crossing zero prefix residue with a fixed target

Consider the adjacent steps with outer degree $n=12k+8$, $k=3,4$. In particular the upper step at $k=4$ uses the real history 39 of [CUBIC-LINE](CUBIC-LINE.md). Below $N$ is monic and centered and always stays **fixed**. Use $\pi_D,\rho_D$ for quotient and remainder by a monic twelve. Write $\operatorname{res}$ for the coefficient of $X^{-1}$ at infinity. Brackets denote the logarithmic drops $2,3,5$ as in [RESIDUE-SCALAR](RESIDUE-SCALAR.md).

**Results.** The uniform theorem of §8 applies to every degree-56 target. There are two independently prescribable scalars at every fixed target and every fixed quartic head. They continue the ratios $R_{11}/h$ and $\operatorname{res}(N/D^k)/h$ without dividing by the prefix residue $h$. They can both be prescribed across $h=0$ by a smooth real family of divisors. The first controls the whole residue in a space of products. The second is necessary to keep the seven-product quotient with bounded coordinates in the reduced prefix.

At degree 56, at every target there are such crossings in which **two true marked products** on both sides simultaneously supply the entire remainder and the quotient down through degree 31. The continued first ratio can change sign independently of $h$, and both orientations of the scalar-divisor derivative are possible. At $h=0$ the proof supplies limits of genuine real programs. An actual finite four-product prefix is subject to a further constraint there.

These crossings concern the scalar conditions and the indicated quotient rows. We do not know that they join the full one-error families of [QUOTIENT-CORRECTION](QUOTIENT-CORRECTION.md) with every other quotient entry retained.

## 1. Two charts for the same residue condition

Choose $L=X^4+dX^2+eX$ and the reduced octic
$$
 H=X^8+u X^6+v X^5+w X^3,\quad
 [N]=(k+1)[H]+k[L],\quad h=w-ue-vd+2de .
$$
The head identity uniquely gives $u,v,w$ for all $d,e$. Set
$$
 D=H(L+j)+Q,\quad Q\in\Pi_6,\quad \mu=Q_3-eQ_6-dQ_5,\qquad
 E=\langle1,X,X^2,X^4\rangle,\quad
 V_8=E+\langle H\rangle,\quad V=V_8+\langle D\rangle .
$$
At $h\ne0$, $V$ is available in four products. Indeed subtracting a multiple of $H$ and lower readouts from $(H+aX^4+bX^2+cX)L$ gives a linear map of $(a,b,c)$ to the reduced entries $6,5,3$ of $Q$. The matrix and determinant are in [SEVEN-GENERIC-FIBER §3](SEVEN-GENERIC-FIBER.md). In particular $\mu=-ah$. At $h=0$ the matrix has rank two, so a finite prefix of this form exists exactly when $\mu=0$. Allowing arbitrary $Q$ gives only a limit assertion on this locus, by varying $d,e$ through $h\ne0$ with the reduced data bounded.

Write
$$
 Z=\pi_D N,\quad R=\rho_DN,\qquad
 \Xi(R)=R_7-uR_9-vR_{10}+u^2R_{11}.
$$
The elementary identities are
$$
        R_{11}=\operatorname{res}(N/D),\qquad
        \Xi(R)=\operatorname{res}((L+j)N/D).
$$
For the second, $(L+j)/D-1/H=-Q/(HD)$ has order at most $-14$, and the polynomial quotient contributes no residue. On all of $V_8^2$, the linear map
$$
          C\longmapsto\big((\rho_D C)_{11},\Xi(\rho_D C)\big)
$$
is zero on $\Pi_6+HE$ and takes $H^2$ to $(h,-\mu)$. To verify the last coordinate, expand
$$
    (L+j)H^2/D=H-HQ/D=H-Q/(L+j)+O(X^{-4}).
$$
The first follows by the drops of $H^2/D$. The vanishing on $HE$ follows from the same identity with one $H$ replaced by an element of $E$ or directly from degree and centering. Here $V_8^2=\Pi_6+HE+\mathbb R H^2$ is the span of products. Also $\rho_D V^2=\rho_D V_8^2$.

Consequently whenever $(h,\mu)\ne(0,0)$ one has
$$
 R\in\rho_D V^2
 \quad\Longleftrightarrow\quad
     R_{11}=h\lambda,\qquad \Xi(R)=-\mu\lambda
                       \quad\text{for some real }\lambda .           \tag{1}
$$
Indeed $\Pi_6+H\Pi_2$ supplies ten independent directions in the common kernel, and the two functionals are independent on $\Pi_{11}$. When $h=\mu=0$ the same equivalence holds with arbitrary $\lambda$ on the right and just ten directions on the left. At $h\ne0$ the scalar from RESIDUE-SCALAR is exactly $\Phi=\Xi(R)+\mu R_{11}/h$.

## 2. A necessary extra residue and its exact affine dependence

Put
$$
    \Theta=\operatorname{res}\frac{N}{D^k},\qquad
    \Theta_*=\operatorname{res}\frac{N}{(HL)^k}.
$$
Then
$$
       \Theta=\Theta_*-k(hj+\mu).                                  \tag{2}
$$
Indeed $N/D^{k+1}$ has degree $-4$ and the drops of $1/L$. Its product with $H$ has residue $h$. Its product with any polynomial $U\in\Pi_6$ has residue $U_3-eU_6-dU_5$. Differentiate with respect to $j,Q$ and integrate these constant derivatives. Thus one can impose
$$
                   \Theta=h\theta
$$
for any prescribed $\theta$ by setting
$$
           \mu=(\Theta_*-h\theta)/k-hj,\qquad
                 Q_3=eQ_6+dQ_5+\mu .                              \tag{3}
$$

Here is why this second condition matters. At $k=4$ write the two final seven-product operands in the reduced coordinates as
$$
     F=D^2+DU+M,\qquad G=DS+B,\qquad
           U,S\in V_8,\quad M,B\in V_8^2 ,
$$
where $S$ is monic of degree eight. Let $a$ be the coefficient of $H$ in $U$, and $b_2,m_2$ the coefficients of $H^2$ in $B,M$. Suppose $Z$ agrees with $FG$ in rows 44 through 35. Then
$$
                     \Theta=h(a+b_2) .                             \tag{4}
$$
Indeed $\Theta=\operatorname{res}(Z/D^3)$. In $FG/D^3$ the terms contributing to the residue are $B/D$ and $US/D$, and the terms $UB/D^2,MS/D^2$ have cap zero with no next entry. The term $MB/D^3$ has degree at most $-4$. Thus even bounded reduced parameters through $h=0$ force $\Theta=0$ there. In particular solving only (1) by making $D_3$ large with the other high entries bounded would miss this test by (2).

There is a companion necessary condition for agreement through degree 31. Put
$$
           \Omega=\operatorname{res}\frac{(L+j)N}{D^4}.
$$
By §1 the terms $(L+j)(B+US)/D$ now contribute $-\mu(a+b_2)$. The next two terms with denominator $D^2$ have residue $h(ab_2+m_2)$ by their logarithmic drops of $H/L$ at degree four. The final term has degree at most zero and its next entry vanishes. Therefore
$$
                \Omega=-\mu(a+b_2)+h(ab_2+m_2).                    \tag{5}
$$
The analogous first identity for a six-product B or C quotient at $k=3$ follows from the common leading terms $D^2S+D\,US+M_0$, where the remaining products after expansion have degree at most 24 and no row 23. Thus $\operatorname{res}(Z/D^2)=ha$ there. This statement is for a literal extension of B or C by $D$, which need not be dominant at 44.

## 3. Solving (1) and (3) through the sign change

**Theorem.** At either degree, for any $N,d,e,j,\theta,\lambda$, one can choose the remaining reduced coefficients of $D$ to solve (1) and (3) exactly. On any compact set of these data the solutions can be taken real analytic on a neighborhood, using a common sufficiently large parameter $\gamma$ of either sign.

Let $P=(L+j)N/D^{k+1}$. It has degree zero and logarithmic drops all zero, hence
$$
             P=1+p_4X^{-4}+p_6X^{-6}+p_7X^{-7}+O(X^{-8}).
$$
By varying $Q_6,Q_5$ one can prescribe independently
$$
                       A=p_6+d p_4,\qquad B_0=p_7+e p_4 .
$$
Both pivots are $-(k+1)$, since these are the drops six and seven in the denominator, with first drop zero. Choose both nonzero, for example both one, then impose (3). The entry $Q_4$ may be chosen freely. None of $p_4,p_6,p_7,\Theta$ depends on $Q_2,Q_1,Q_0$. At degree 56 the same independence holds for $\Omega$, since its partials with respect to those entries are $-4p_3,-4p_2,-4p_1$.

**Degree 56.** Write $D=D_*+\nu X^2+\gamma X+\tau$ with $D_*$ comprising all entries in degrees three and above. In the two residues of (1) the possible order-four terms in $\gamma$ vanish. The first has degree zero with no next entry and the second has residue $p_5=0$. After division by $\gamma^3$, the limiting vector of left sides minus right sides in (1) is
$$
     -\begin{pmatrix}\operatorname{res}(X^3N/D_*^4)\\
               \operatorname{res}(X^3(L+j)N/D_*^4)\end{pmatrix}
          +4\begin{pmatrix}1&-d\\ p_4&p_6\end{pmatrix}
                           \binom{\tau}{\nu}.                       \tag{6}
$$
Indeed the coefficient of $\gamma^3$ is obtained with denominator $(D_*+\nu X^2+\tau)^4$. Only the linear correction in the two low entries can contribute, since the second correction has relative drop at least 20. The determinant is $16A\ne0$. Also on these solutions
$$
                h\partial_{D_0}\Phi=4\mu\gamma^3+
                       4h p_4\gamma^3+O(\gamma^2)                 \tag{7}
$$
where $h\ne0$. At $h=0$ the left side means the derivative of $h\Xi+\mu R_{11}$. In particular when $h=0,\mu\ne0$ this continued orientation can be chosen either way by choosing the sign of $\gamma$.

**Degree 44.** Take $D=D_*+\gamma(\nu X^2+X+\tau)$. At order three use
$$
             I=\nu X^2+X+\tau,\qquad
       \operatorname{res}\frac{I^3 N}{D_*^4},\quad
                   \operatorname{res}(I^3 P)
$$
with $P$ evaluated at $D_*$. Higher powers cannot contribute by degree. The limits after division by $-\gamma^3$ are
$$
    F=1+6\nu\tau-3d\nu^2-e\nu^3,\qquad
                p_4 F+3\nu^2 A+\nu^3 B_0 .
$$
Use $\nu=-3A/B_0$ and solve $F=0$ for $\tau$. The first pivot is $6\nu$ and the second, after subtracting $p_4 F$, is $\nu^2 B_0$. They are nonzero.

At both degrees the rescaled equations are polynomial in $1/\gamma$ and the two unknowns. The limiting solutions are single analytic formulae with invertible derivatives. The real implicit function theorem gives the stated solutions locally. On compact sets a uniform small ball about the limiting formula and a common small bound on $|1/\gamma|$ work by applying the inverse of the limiting derivative as preconditioner. The derivative defect tends uniformly to zero and so does the correction at the center. This gives uniqueness in the balls and glues the local solutions.

## 4. A genuine change of sign locally in the quartic data

At $k=4$, condition (5) can be kept as well. We prove this for every fixed $N$ with $b=[N]_3\ne0$. We first choose a real point on $h=0$ with $\mu=\Theta_*/4\ne0$, $de\ne0$, and nonzero gradient of $h$. Here the following calculation is valid at both degrees.

Let $(a,b,c)=[N]$, $m=3k+2$, $a_0=a/m,b_0=b/m$, $d=a_0+x,e=b_0+y$. Then
$$
        h=\frac{c+ab/m}{k+1}+
             \frac{m(2k+1)}{(k+1)^2}xy .
$$
At $h=0$ let $x$ be large and positive and $y=O(1/x)$ the corresponding value. Put $\alpha=k/(k+1)$. One has
$$
  \Theta_*=\frac{k(2k+1)(3k+2)}{6(k+1)^2}\,b_0 x^3 +O(x^2).         \tag{8}
$$
To see the leading term, write $z=1/X$, $t=x z^2$. A cubic power of $x$ at drop nine requires one odd contribution at drop three, also allowing a drop-five term proportional to $x$. Use $u=-\alpha x+O(1)$, $v=2b_0+O(1/x)$ and $w=ue+vd-2de=-\alpha b_0 x+O(1)$. For
$B(t)=(1-\alpha t)^{-k}(1+t)^{-k}$, the coefficient of $b_0x^3$ is
$$
 [t^3]\,B(t)\left(m-k\frac{2-\alpha t}{1-\alpha t}
                                 -\frac k{1+t}\right)
           =[t^3]\,(2B-t B')=-[t^3]B .
$$
The binomial expansion gives (8). In particular this choice lies off both coordinate axes and $h$ changes sign there by varying $e$.

Keep $j,Q_4,A,B_0$ fixed as in §3. Prescribe any bounded $\delta$ in a compact interval and require, in addition to (1) and (3),
$$
                    \Omega+\mu\theta=h\delta .                     \tag{9}
$$
On the chosen point of $h=0$ the values of $\Omega,\mu$ are independent of $\theta$, by (3) and the independence of the last three entries of $D$. The equation fixes $\theta=-\Omega/\mu$ with nonzero derivative $\mu$. Hence there is a real analytic solution for $\theta$ for all nearby heads, uniformly on the compact interval. Apply (6), now allowing any $\lambda$ in a compact interval, including both signs and zero. The same sign of the continued derivative in (7) can be retained throughout. Shrink the neighborhood first and then increase $|\gamma|$ to achieve this. In particular one can prescribe the negative sign occurring at both centers of QUOTIENT-CORRECTION. This sign agreement does not prove that the centers are on this component.

## 5. Simultaneously supplying the residue by a single first mark

For the family of §4 write $\mathcal B=(H^2,HX^2,HX,LX^2,LX,X^3)$ in the quotient $V_8^2/V$. The indicated six elements indeed form a basis by distinct pivot degrees. After reduction modulo $D$ they also give a basis of $\rho_D(V^2)/V_8$ by (1) and $\mu\ne0$. The residue class of $R$ has coordinates
$$
                      (\lambda,r,C,g)
$$
in blocks of sizes $1,2,2,1$. In particular $R$ can be corrected by an element of $V_8$ after these six coordinates have been matched.

The four lower normalizations in the product formula use
$$
       Q^\flat=(Q_6,Q_5),\qquad k_0=(u-2d,v-2e),\qquad
       B(x,y)=x_1y_2+x_2y_1,\qquad x\cdot X=x_1X^2+x_2X.
$$
Modulo $V$, $HL$ has low three coordinates $(-Q^\flat,-\mu)$ and $L^2$ has $(-k_0,-h)$, since $D=H(L+j)+Q$. Let
$$
       A_1=H+a L+i\cdot X,\quad
       A_2=\lambda H+b L+(r-\lambda i)\cdot X .
$$
They give the first three entries of $R$ automatically. The remaining equations for $A_1 A_2$ are
$$
 \begin{aligned}
 C &= a r+(b-\lambda a)i-ab k_0-(b+\lambda a)Q^\flat,\\
 g &= B(i,r-\lambda i)-hab-\mu(b+\lambda a).
 \end{aligned}                                                     \tag{10}
$$

Here is a simultaneous real solution, even when $\lambda$ passes through zero. Put $b=\omega\gamma^4$, with a small fixed $\omega>0$. The normalized data $(r,C,g)/\gamma^4$ have analytic limits at $1/\gamma=0$, and the limit of $r/\gamma^4$ is $r_*=(-d,-e)$. In fact in the ordinary long division, terms involving five occurrences of $\gamma X$ require a drop of at least 55 and cannot affect any of the active entries $3,\ldots,11$. For the two high entries use
$$
 R_{10}=\operatorname{res}(XN/D),\qquad
 R_9=\operatorname{res}(X^2N/D)+(u+d)R_{11}.
$$
The fourth powers of $\gamma$ give the claimed coefficients from the drops of $N/D^5$. Subtracting $\lambda\rho_D H^2$ costs only $O(1+|\gamma|)$ since $\pi_D H^2$ is independent of $D_1$. The remaining representatives and row operations use bounded $H,L$.

Divide (10) by $\gamma^4$. At the limit the first equation solves for $i$, with derivative in $a$ equal to $k_0-r_*/\omega$. The last equation after this substitution is affine in $a$, with slope
$$
                B(k_0-r_*/\omega,r_*)-h\omega .
$$
It is uniformly nonzero for small fixed $\omega$ since $de$ stays away from zero. First choose $\omega$, then choose $|\gamma|$ sufficiently large. The implicit function theorem, uniformly as in §3, gives an analytic solution throughout the compact test. Therefore for any $s\ne0$ the real product
$$
                    P=(D+sA_1)(D+A_2/s)
$$
has $\rho_D P=R$ modulo $V_8$. This product uses the same four-product space on either side of the crossing. At the crossing itself it is interpreted in the reduced limiting space.

## 6. The same mark, a second real mark and all rows through 31

Take $s$ large and positive, after fixing the previous scales. Put $a_*=s+\lambda/s$. Choose the small real root $n_0$ of
$$
           2n_0^2+(a_*-2\theta)n_0+\delta-\lambda=0,
                      \qquad b=\theta-n_0-a_* .                    \tag{11}
$$
It exists analytically by dividing by $s$ near $1/s=0$. In this section $b$ is a new scalar. Seek
$$
   G=DS+B,\qquad F=P+bG,\qquad S\in H+E,\quad B\in V_8^2
$$
with $H^2$ coefficient $n_0$ in $B$. Then the $a,b_2,m_2$ of §2 are $a_*+b,n_0,\lambda+b n_0$. Their two combinations $a+b_2$ and $ab_2+m_2$ are exactly $\theta,\delta$ by (11).

Use $C_*=Z/D^3$ and $\psi=L+k_0\cdot X$. Set the nonconstant coefficients of $S$ equal to those of $[C_*]_+-\theta\psi$. This belongs to $H+E$ up to the constant since $[C_*]=[H]$. We will realize $G$ by taking $P'-P$ modulo $V$, where
$$
 P'=(D+U_1)(D+U_2),\qquad
 U_1+U_2=sA_1+A_2/s+S\pmod{\mathbb R},\qquad U_i\in V_8.
$$
Choose zero constants in $U_i$. Their two octic coefficients have sum $a_*+1$ and product $\lambda+n_0$. They are distinct real numbers for large $s$. The positions of $P,P'$ differ by one in degree 20, so $G$ is an available readout if $B$ agrees with $U_1U_2-A_1A_2$ modulo $V$. We can and do arrange agreement modulo $V_8$ by the steps below. In particular every such $B$ has the right $H^2$ coefficient.

For completeness write $C'=FG/D^3$. Expanding gives
$$
 C'=S+(B+US)/D+(UB+MS)/D^2+MB/D^3,\quad
 U=sA_1+A_2/s+bS,\quad M=A_1 A_2+bB .
$$
The nonconstant polynomial part of the middle quotient $(B+US)/D$ equals that of $\theta\psi$, by the leading octic entries of the products. Terms with denominator $D^2$ or $D^3$ have no strictly positive powers. Thus all positive coefficients agree. To match the rest use the following order.

1. Fix any split of the prescribed coefficient at $L$ between $U_1,U_2$. Use $B=U_1U_2-A_1A_2$ initially. Its coefficient at 12 is now known independently of the split at $X^2,X$. The constant in $S$ matches the constant of $C_*$ with unit pivot. Indeed changing that constant in $G$ adds a multiple of $D$, changing $C'$ by the same constant through order zero. The coefficient at $-1$ already agrees by (4).
2. Split the prescribed sums at $X^2,X$ to match the coefficients at $-2,-3$. A change $(\eta_2,\eta_1)$ in the first and its negative in the second changes $B$ in rows $10,9$ by $(\eta_2,\eta_1)$ times the difference of the second and first octic coefficients. All other changes are lower. The variation of $C'$ in the specified entries is exactly this pair, by the monic centered denominator in $B/D$. The other affected terms have degree at most $-6$. This solves the two linear equations uniquely.
3. Add a multiple of $H$ to $B$ to match $-4$ with unit pivot. Now $-5$ agrees by (5) and (9), since $\operatorname{res}((L+j)(C_*-C'))$ reads the remaining $-5$ entry with coefficient one. This uses no division by $h$.

Consequently $Z-FG$ has degree at most 30. One may also add any old readout in $V$ to $FG$. By §5, $R=\rho_D(P+v)$ for some $v\in V_8$. The corresponding upper output is
$$
            D(FG-\pi_D(P+v))+P+v=D FG+R .
$$
Indeed $\pi_D(P+v)$ belongs to $V$, since dividing $A_1A_2$ by $D$ gives a centered quartic or lower in $E$. These are eight products at $h\ne0$. At $h=0,\mu\ne0$ take the limits along the constructed family, in full ordinary coefficients. No equality of the finite program spaces on the two sides has been assumed.

## 7. What is connected

One can fix a small closed real interval transverse to $h=0$, a compact interval of the readout ratio $\lambda$, and a compact interval of the second scalar $\delta$. All the choices in §§4–6 can be made simultaneously there, with one sign for the continued derivative in (7), and with the genuine marks always separated. Thus the resulting family of upper **partial** matches connects all four sign choices for $h,\lambda$ in the same-degree closure, even with the head of the quotient through 31 and the whole remainder retained. It has not been shown to retain the other quotient entries along this connection. In particular one cannot draw an intermediate-value conclusion for a single remaining error without first matching those other entries.

## 8. Uniform version with no genericity restriction on the target

An alternative choice of the low rows removes the third-drop restriction of §4 and lets one prescribe $\theta$ in addition to $\delta$.

**Theorem.** For degree 56 prescribe **any**
$$
                      N,d,e,j,\theta,\delta,\lambda
$$
with $N$ monic centered of the indicated degree and all other entries real. There is a reduced prefix and a pair of distinct real marks as in §6, matching the entire remainder and the quotient through 31, with (1), (3), (9) all exact. On any compact set of data these choices can be made jointly continuous. For $h\ne0$ or $\mu=0$ the prefix is available by four actual products. For $h=0,\mu\ne0$ the conclusion is in the joint closure, keeping the limiting marks distinct in their reduced coordinates. At $h=\mu=0$ the residue alone cannot determine $\lambda$ uniquely. The value specified in the theorem selects a lift of its class.

**Proof.** First set $\mu$ by (3) and vary $Q_6,Q_5$ using $Q_3=eQ_6+dQ_5+\mu$. With the notation of §3 one has
$$
     \frac{\partial\Omega}{\partial Q_5}
         =-4\operatorname{res}((X^5+dX^3)P)=-4(p_6+d p_4),
     \qquad
     \frac{\partial\Omega}{\partial Q_4}=-4p_5=0 .
$$
Choose $Q_6$ so that $p_6+d p_4=1$. Its slope is $-5$. The first derivative above is then constantly $-4$, so solve (9) uniquely for $Q_5$. The four coefficients $Q_4,Q_2,Q_1,Q_0$ remain free.

Use the [large-parameter construction in HEAD-CROSSING §§4,6](HEAD-CROSSING.md). For sufficiently large positive $t$ put
$$
      Q_4=f t^8,\qquad Q_2=t^{10},\qquad Q_1=\eta t^{11},
                \qquad Q_0=\tau t^{12},\qquad \eta\in\{-1,1\}.
$$
The bounded choice of $Q_6,Q_5,Q_3$ has no effect on the limiting divisor after input dilation. In rows 11 and 7 the limiting division is that of $X^{56}$ by $X^{12}+fX^4+X^2+\eta X+\tau$. At $(\tau,f)=(-1/3,0)$ the two limiting equations vanish and have derivative $\eta\operatorname{diag}(-4,-20)$. Their normalized $R_{10},R_9$ are $14/27,-4\eta/27$. The nonzero right sides in (1) are bounded and are scaled to zero here. Thus the two corrections solve (1) exactly by uniform analytic inversion. Neither (3) nor (9) has changed.

For the single product representing $R$ one can use §6 of HEAD-CROSSING with zero weight on its first mark and unit weight on its second. Its leading coefficient test uses the two nonzero normalized rows just obtained. The argument still applies to the bounded $Q_6,Q_5,Q_3$ here. They enter no leading limit in that calculation, and $\pi_D H^2$ still has bounded coefficients. Write the resulting pair of shifts with first octic coefficient one and second $\lambda$, before the optional final reciprocal rescaling. This gives the $A_1,A_2$ used at the end of §5. Apply §6 of this note without change, taking $s$ large after $t$.

At $h=0,\mu\ne0$, the derivative of the continued scalar $h\Xi+\mu R_{11}$ in $D_0$ has sign $-\eta\operatorname{sgn}\mu$ for large $t$, by the first diagonal entry above. Both choices persist in a small neighborhood. An appropriate transverse interval exists even at a target with zero third drop. In the variables of [HEAD-CROSSING §2](HEAD-CROSSING.md), take $t$ large and $s=\rho/t$ on $h=0$. Then $\partial_s h\ne0$ and its formula (4) gives $\Theta_*=-Kt^3+O(|t|)$ with $K>0$. Thus $\mu\ne0$ at this center. At a simultaneous zero $h=\mu=0$ the multiplied derivative vanishes, and no sign assertion is made.

At a simple root of the finite crossing equation in HEAD-CROSSING §2, the two equations $h=\xi,\ \Theta_*=(\theta+4j)\xi$ admit a local real solution for $d,e$ for small signed $\xi$, so that $\mu=0$ throughout. This yields a passage with a finite standard prefix even at the middle point. The same reference gives an open set of targets where no such finite-prefix passage can occur.

For the entire closure statement one can approach any prescribed $h=0$ by nearby $d,e$ with $h\ne0$, keeping $N,\theta,\delta,\lambda$ fixed in this construction. The reduced coefficients and all specified real polynomial identities pass to the limit. The implemented product count applies to each prelimit polynomial. No convergent choice of the original four gate parameters is required.

## 9. Verification and remaining condition

The [mixed-residue check](residue_crossing.py) uses 306 basis products for (4) and (5), as well as the leading constant in (8) and the two mark identities. The [head calculation](head_crossing.py) checks the two scalar solves, the closed and finite prefix distinction, and the alternative large-parameter construction. See the [local replay](head-crossing-replay.txt). All these are checks of classical identities.

Matching the upper quotient at its remaining coefficients, with the same divisor and two actual products, is still required for an upper density theorem. Even a continuous passage with the stated rows retained does not show such simultaneous matching.
