# A real obstruction to crossing with a genuine four-product space

Use $k=3,4$, $n=12k+8$, and centered monic real $N$ of degree $n$. This note distinguishes a limiting space at $h=0$ from a space obtained by four ordinary real products of the specified degrees. It computes a complete one-variable test for simultaneous vanishing of $h,\mu,\Theta$. The test fails on a nonempty open set at **each** degree.

This complements the [bounded-ratio construction](RESIDUE-CROSSING.md). The notation $a,b$ in §2 here divides the first two ordinary head entries by $3k+2$.

The independent symbolic verification is in [head_crossing.py](head_crossing.py), with [head-crossing-replay.txt](head-crossing-replay.txt). Run using Python with SymPy and assertions enabled.

## 1. Space, residual class and the ninth descending row

Write $[P]$ for the logarithmic drops $2,3,5$ and $\operatorname{res}$ for the coefficient of $X^{-1}$ at infinity. Set
$$
 \begin{aligned}
 L&=X^4+dX^2+eX,\qquad H=X^8+uX^6+vX^5+wX^3,\\
 E&=\langle1,X,X^2,X^4\rangle,\qquad V_8=E+\langle H\rangle,\qquad
 V=V_8+\langle D\rangle,\\
 [N]&=(k+1)[H]+k[L],\qquad D=H(L+j)+Q,\quad Q\in\Pi_6,\\
 h&=w-ue-vd+2de,\qquad
 \mu=Q_3-eQ_6-dQ_5.
 \end{aligned}
$$
The head fixes $u,v,w$ at any $d,e$. Here $H$ is the reduced octic with no entries in $E$.

For a true standard fourth gate one needs $D=(H+U)(L+j')+f$ with $U,f\in E$. This forces
$$
                         \mu=-h U_4 .                                \tag{1}
$$
Indeed $j=j'+U_4$, and modulo $E$ the correction to $H(L+j)$ is $U_4(X^4L-H)+U_2X^2L+U_1XL$. The functional $\mu$ on those three columns is $-h,0,0$. This condition suffices as well. After selecting $U_4$ solve rows six and five uniquely for $U_2,U_1$ and absorb the rest in $E$. In particular when $\mu=0$ the choice $U_4=0$, $U_2=Q_6$, $U_1=Q_5$ works through $h=0$. At $h=0,\mu\ne0$ the displayed $V$ is a limit of such spaces by perturbation to $h\ne0$, yet cannot be supplied by those four gates.

Write $R=\rho_D N$ and
$$
   \Xi=R_7-uR_9-vR_{10}+u^2R_{11}.
$$
Then $\Xi=\operatorname{res}(R/H)=\operatorname{res}((L+j)N/D)$ because $\deg(RQ/(HD))\le-3$. Modulo $V$ the six classes
$$
              H^2,\ HX^2,\ HX,\ LX^2,\ LX,\ X^3
$$
are a basis of $V_8^2/V$ at every parameter, using the span of products as the square of a space. Indeed $V_8^2$ has the twelve distinct leading degrees from $\Pi_6,HE,H^2$, and contains $D$. When the classes are taken modulo $D$ and $V_8$, the last five remain independent and their pair of entries $(R_{11},\Xi)$ vanishes. On $H^2$ that pair is $(h,-\mu)$. To check it, use $P=\pi_D H^2=[H/(L+j)]_+$, so $\rho_D H^2=H(H-(L+j)P)-PQ$. The cubic coefficient of the inner parenthesis is $h$, and $\operatorname{res}(PQ/H)=\mu$ by $P_2=u-d$, $P_1=v-e$. Thus the prescribed lift with first class coefficient $\lambda$ exists exactly when
$$
                  R_{11}=h\lambda,\qquad \Xi=-\mu\lambda.          \tag{2}
$$
The residue space $\rho_D(V^2)$ has dimension eleven unless $(h,\mu)=(0,0)$, when the dimension is ten. Equivalently $V^2/V$ has dimensions eleven and ten respectively, since $D V\subset V^2$ gives the full kernel of reduction modulo $D$ in $V^2$. For this last assertion, the quotient of every member of $V_8^2$ on division by $D$ lies in $E$ by degree and centering.

There is another independent condition when the quotient is required to be represented with this same prefix. Put
$$
       \Theta=\operatorname{res}\frac{N}{D^k},\qquad
       \Theta_*=\operatorname{res}\frac{N}{(HL)^k}.
$$
Then
$$
                      \Theta=\Theta_*-k(hj+\mu).                    \tag{3}
$$
Indeed the logarithmic triple of $N/D^{k+1}$ is $-[L]$ and this series has degree $-4$. Differentiating in $Q_6,Q_5,Q_3$ gives $ke,kd,-k$ respectively. The other derivatives in $Q$ vanish. Differentiation in $j$ gives $-k\operatorname{res}(NH/D^{k+1})=-kh$, since the series has degree four and logarithmic triple $[H]-[L]$. Integrating these constant derivatives proves (3).

For a true degree-56 continuation with $N=DZ+w_0$, $\deg w_0\le24$, write
$$
    Z=FG+w_1,\qquad F=D^2+DS+C,\qquad G=DR_8+B
$$
with $S,R_8\in V_8$, $R_8$ monic of degree eight, $C,B\in V_8^2$, and $\deg w_1\le24$. Then
$$
                   \Theta=\operatorname{res}\frac{B+SR_8}{D}
                          =h(B_{16}+S_8).
$$
In fact $SB/D^2$ and $CR_8/D^2$ have degree at most zero and zero residue, by centering, and the remaining terms beyond these have degree below $-1$. The same divisibility by $h$ holds for $k=3$ in true B or C continuations because the leading part of $Z$ is $(D+U_1)(D+U_2)R_8$, and dividing by $D^2$ leaves residue $h((U_1)_8+(U_2)_8)$. The shifts $U_1,U_2$ are in $V_8$. Extra terms from $V$ in the original B or C formulas have zero residue after this division by degree or centering. Hence $h=0$ forces $\Theta=0$ for these actual continuations. This is a finite-program implication. A limiting family with a diverging factor multiplying $h$ need not have the same implication.

## 2. Exact criterion at a genuine crossing

Put
$$
 m=3k+2,\quad g=\frac{2k+1}{k+1},\quad
 K=\frac{k(2k+1)m}{6(k+1)^2},\quad
 a=[N]_2/m,\quad b=[N]_3/m .
$$
Write $d=a+s,\ e=b+t$. Put $z=X^{-1}$, $L_0=1+az^2+bz^3$, and define ordinary power-series coefficients $n_i$ by
$$
                  \frac{N/X^n}{L_0^m}=\sum_i n_i z^i.
$$
Thus $n_0=1$, $n_1=n_2=n_3=0$. Direct expansion gives
$$
           h=\frac{n_5+gmst}{k+1},\qquad
           \rho=-\frac{n_5}{gm}.
$$
At $h=0$ we have $st=\rho$. For a genuine four-product space (1) forces $\mu=0$, so (3) requires $\Theta_*=0$. At $h=0$ one can compute $\Theta_*$ using $H=LL'$ modulo $E$, where
$$
              L'=X^4+(a-gs)X^2+(b-gt)X.
$$
Indeed its entries at degrees six and five in $LL'$ are $u$ and $v$, and the cubic agrees by $h=0$. Replacing the reduced octic by $LL'$ leaves $\Theta_*$ unchanged by (1) and (3).

Let $c=-k/(k+1),\ c'=3k(2k+1)/(2(k+1))$ and set
$$
 \begin{aligned}
 C_0&=n_9+2a n_7+2b n_6+a^2n_5+2ab n_4+2c'\rho n_4,\\
 C_1&=c(n_7+a n_5+b n_4)+3Ka\rho,\qquad
 C_{-1}=c(n_6+a n_4).
 \end{aligned}
$$
On $st=\rho$ the remaining formula is
$$
       \Theta_*=K\left(bs^3-t^3-\frac{2k}{k+1}\rho s^2\right)
                         +C_1s+C_0+C_{-1}t .                       \tag{4}
$$
For a derivation put $Z=sz^2+tz^3$. One must extract $[z^9]$ from
$$
       \left(\sum_i n_i z^i\right)L_0^2
             (1+Z/L_0)^{-2k}(1-gZ/L_0)^{-k}.
$$
The coefficients of powers $0,1,2,3,4$ in $Z/L_0$ are
$$
      1,\quad c,\quad c',\quad -K,\quad
           \frac{K(18k^2+25k+9)}{4(k+1)} .
$$
All higher powers vanish at the required order. Substitution of $n_5=-gm\rho$ gives (4).

If $\rho=0$, taking $s=0$ leaves a real cubic in $t$. Otherwise the test is the real-root condition on
$$
  P(s)=Kb s^6-\frac{2kK}{k+1}\rho s^5+C_1s^4+C_0s^3+
                   C_{-1}\rho s^2-K\rho^3 .                        \tag{5}
$$
Its nonzero constant excludes zero as a solution. At $b=0$ the degree is five. At $b\rho>0$ there is a root of each sign. At $b\rho<0$ it suffices and is necessary that $\operatorname{sgn}(b)P$ take a nonpositive value at one of the real roots of the quartic $P'(s)/s$, since its value at zero is positive and it tends to positive infinity at either end. These cases exhaust the real test.

**Open obstruction.** Specify the target through drop nine by
$$
   N/X^n=(1+z^3)^m
       \left(1+gm z^5-\frac{K(k+1)}k z^7\right)\pmod {z^{10}}.
$$
Here $a=0,b=1,\rho=-1$ and $C_1=K$, $C_0=C_{-1}=0$. Consequently
$$
             P(s)/K=s^4\left(s^2+\frac{2k}{k+1}s+1\right)+1>0 .
$$
The leading coefficient and the minimum are strictly positive. Both properties persist on a neighborhood of these heads, by uniform control at infinity and compactness on a bounded interval. Higher drops are arbitrary. Thus a general-target assertion of real solvability of the three crossing equations is false. This does not exclude different prefixes away from the crossing, or other histories.

At a simple nonzero root of (5), the two equations $h=0$ and $\Theta_*=0$ have independent differentials in $(d,e)$. Indeed $\partial_t h\ne0$ and the restriction of $\Theta_*$ to $st=\rho$ has nonzero derivative there. The implicit function theorem therefore permits simultaneous target perturbations, a small signed value of $h$, and
$$
                \Theta_*=(\theta+kj)h,
$$
for any bounded prescribed $\theta,j$. This keeps $\mu=0$ identically while realizing $\Theta=\theta h$.

The sextic checks the finite prefix together with the ninth-drop equation. It is independent of the lower inverse required for the remaining quotient. [RESIDUE-CROSSING §8](RESIDUE-CROSSING.md) gives the simultaneous extension through quotient degree 31 at degree 56 and permits reduced limiting prefixes on the open obstruction here.

## 3. Checks of two large-parameter constructions

First take $D_3=A^9,\ D_2=A^{10}\nu,\ D_1=A^{11}\eta,\ D_0=A^{12}\tau$, keeping all higher coefficients bounded. Under $X\mapsto AX$ and leading normalization the divisor tends to $X^{12}+X^3+\nu X^2+\eta X+\tau$. Divide the two errors in (2) by $A^{n-11}, A^{n-7}$ respectively. Since $\mu/A^9\to1$, the right sides do not affect the limits even with bounded $\lambda$. Monic division of $X^n$ gives
$$
\begin{array}{c|ll}
 n&p&q\\ \hline
 56&4\tau^3+12\nu\eta\tau^2+4\eta^3\tau-1
       &-5\nu^4-30\nu^2\eta-10\eta^2-20\nu\tau\\
 44&-3\tau^2-6\nu\eta\tau-\eta^3&4\nu .
\end{array}
$$
At 56 and $\eta=0$ the roots are $\tau=4^{-1/3}$ and either $\nu=0$ or $\nu^3=-4\tau$. Both are simple, with $p_\tau>0$ and opposite signs of $q_\nu$. For $\eta=-M$ set $\nu=B\sqrt M,\ \tau=W/M^3$. As $M\to+\infty$ the pair $(p,q/M^2)$ tends to
$$
                       -1-4W,\qquad -5B^4+30B^2-10.
$$
The four roots $W=-1/4,\ B^2=3\pm\sqrt7$ are simple. Fix a sufficiently large $M$ before sending $A$ to infinity. Then $p_\tau<0$ on all four nearby branches. At 44 take $\eta=-1,\nu=0,\tau=\pm1/\sqrt3$ with $p_\tau=-6\tau$.

With the other divisor entries held fixed,
$$
 \partial_{D_0}(h\Xi+\mu R_{11})=
    A^{n-14}\big(p_\tau+o(1)\big).
$$
Indeed the $h\Xi$ derivative is $O(A^{n-19})$, and the other term has the stated scale since $\mu/A^9\to1$. Thus the transverse signs refer to the derivative of the multiplied equation, and not to the determinant of the two-row system. At $h=0$ only the multiplied expression is used. In this construction $\Theta$ necessarily diverges by (3), and a true crossing is impossible.

For the second construction impose
$$
           \mu=(\Theta_*-\theta h)/k-hj,
$$
so that (3) holds with $\Theta=\theta h$. Write
$$
       P=(L+j)N/D^{k+1}=1+p_4X^{-4}+p_6X^{-6}+p_7X^{-7}+\cdots,
       \qquad A_6=p_6+d p_4,\qquad B_7=p_7+e p_4.
$$
The absent entries follow from the logarithmic head. The two parameters $D_6,D_5$ give diagonal derivative $-(k+1)$ on $A_6,B_7$, with no mixed terms. Correcting $D_3$ to keep $\mu$ fixed has no effect on these drops.

At $k=4$ take $D_1=\gamma,\ D_2=\nu,\ D_0=\tau$, with $\nu,\tau$ bounded. Expand the two residues of $N/D,(L+j)N/D$ in $\gamma$. Terms above power four have zero residue by degree. The fourth coefficients are the residues of $X^4P/(L+j)$ and $X^4P$, hence zero. The cubic coefficients are affine in $(\tau,\nu)$ with derivative
$$
            4\begin{pmatrix}1&-d\\p_4&p_6\end{pmatrix}.
$$
This follows by differentiating $-\operatorname{res}X^3 N/(D-\gamma X)^4$ and its version with $L+j$ in the numerator. The determinant is $16 A_6$. At $k=3$ take $D_1=\gamma,D_2=\gamma\nu,D_0=\gamma\tau$. The negative cubic coefficients are
$$
 \begin{aligned}
 F&=1+6\nu\tau-3d\nu^2-e\nu^3,\\
 G&=p_4 F+3\nu^2 A_6+\nu^3 B_7 .
 \end{aligned}
$$
Indeed multiply $P/(L+j), P$ by $(\nu X^2+X+\tau)^3$ and take residues. The root $\nu=-3 A_6/B_7$ and the corresponding $\tau$ are simple when $A_6 B_7\ne0$. Bounded $\lambda$ is immaterial to these leading equations. Thus this version solves (2) through $h=0$ while prescribing $\Theta$. It does not remove the independent genuine-space condition (1).

## 4. An alternative with two large and independent low corrections

The following alternative avoids any nonzero tests on $A_6,B_7$ and supplies nonvanishing of the two normalized entries $R_{10},R_9$ needed in §6. Keep $j$ bounded, prescribe $\mu$ as in §3, and take either fixed sign $\eta=\pm1$. Use the following table for the ordinary entries of $Q$:
$$
\begin{array}{c|rrrrrrr}
 n& Q_6&Q_5&Q_4&Q_3&Q_2&Q_1&Q_0\\ \hline
 56&0&0&f A^8&\mu&A^{10}&\eta A^{11}&\tau A^{12}\\
 44&c A^6&0&0&\mu+e c A^6&A^{10}&\eta A^{11}&\tau A^{12}.
\end{array}
$$
Use $X\mapsto AX$ as before. In the limiting pair of scaled equations the divisor is respectively
$$
   X^{12}+fX^4+X^2+\eta X+\tau,\qquad
   X^{12}+cX^6+X^2+\eta X+\tau.
$$
Direct monic division gives the following values at the indicated common zeros. The last two columns are the limits of $R_{10}/A^{n-10}$ and $R_9/A^{n-9}$.
$$
 \begin{array}{c|c|c|cc}
 n&(\tau,f)\ \text{or}\ (\tau,c)&
 \text{Jacobian in that order}& R_{10}^{\rm lim}&R_9^{\rm lim}\\ \hline
 56&(-1/3,0)&\eta\operatorname{diag}(-4,-20)&14/27&-4\eta/27\\
 44&(-1/6,0)&\eta\operatorname{diag}(-6,12)&5/12&-\eta/12
 \end{array}
$$
The equations are analytic through $1/A=0$, and the displayed Jacobians are invertible. The real implicit function theorem therefore supplies both equations of (2) with (3) for every large $A$. On compact parameter sets the choices are joint and continuous, including through changes of sign of $h,\theta,\lambda$. This follows either by the parameter theorem and uniqueness in a fixed small box about the limiting solution, or directly by using the inverse of the displayed constant Jacobian for a uniform contraction. For the simple genuine crossings of §2 one can take the continuous choice with $\mu=0$. At $h=0$ the finite rank of the residue map is then ten, and $\lambda$ labels which six-coordinate lift is used.

## 5. A continuous pair of real marks

Use (2) and assign to the required residue the six class coordinates in §1, with first coordinate $\lambda$. The other five are obtained by the distinct leading rows $10,9,6,5,3$ after subtracting $\lambda\rho_D H^2$ and reducing by $V_8$. These operations have no divisions by $h$ or $\mu$. The two identities needed for products modulo $V$ are
$$
 \begin{aligned}
 H L&=-Q_6 LX^2-Q_5 LX-\mu X^3,\\
 L^2&=p LX^2+q LX-hX^3,\qquad p=2d-u,\qquad q=2e-v .
 \end{aligned}
$$
Fix any two nonzero readout coefficients $\alpha,\beta$. One can choose two real marks $P_i=(D+C_i)(D+C'_i)$ with shifts in $V_8$ and distinct degree-twenty coefficients so that
$$
                  R=\rho_D(\alpha P_1+\beta P_2+w_0),
                 \qquad w_0\in V_8 .                              \tag{6}
$$
To see this, write the required coordinates as $(a,b,c,r,s,g_0)$. Give the first mark the shifts
$$
        H,\qquad (aH+(b-\beta)X^2+(c-\beta)X)/\alpha .
$$
The second after division by $\beta$ needs the coordinates $(0,1,1,r/\beta,s/\beta,g_0/\beta)$. In the next formula abbreviate the latter three by $r',s',g'$. Take
$$
             H+\ell L+iX^2+j'X,\qquad M L+X^2+X.
$$
Then $i=(r'-\ell)/M-p\ell+Q_6$ and $j'=(s'-\ell)/M-q\ell+Q_5$. The final coordinate is
$$
        (r'+s')/M+Q_6+Q_5-\mu M-(2/M+p+q+hM)\ell .
$$
Choose $M>0$ sufficiently small. The coefficient of $\ell$ is nonzero, giving a unique continuous choice. One can use $M=1/(1+|p|+|q|+|h|)$ everywhere. Rescale the second pair of shifts by opposite reciprocal factors $z,1/z$ with $z>1+|a/\alpha|$. Its class is unchanged, and the two degree-twenty coefficients differ since the shift contributions to them are $1+a/\alpha$ and $z$. This gives (6) continuously and without a factorization test. If $h\ne0$ or $\mu=0$ the shifts are supplied by the genuine standard space. At $h=0,\mu\ne0$ they are statements in its limit.

## 6. Prescribing an arbitrary first mark on the alternative branch

Keep the large-scale choice of §4. In (6) now prescribe the first pair of shifts arbitrarily and take $\beta\ne0$, allowing $\alpha=0$. On compact parameter sets include the two prescribed shifts in their $V_8$ coefficients and the scalars $\alpha,1/\beta,\beta$. All data are fixed or vary continuously in such a set. The first pair need not be chosen to match any residual entry. There is a continuous choice of the second mark for all sufficiently large $A$.

Subtract the class of the first product with its weight and divide by $\beta$. Let the resulting six target coordinates be $(a,b,c,r,s,g_0)$. Since the first coordinate of the actual residue was chosen as $\lambda$, this $a$ is bounded. Furthermore
$$
       \left(\frac{b}{A^{n-10}},\frac{c}{A^{n-9}},
             \frac{r}{A^{n-6}},\frac{s}{A^{n-5}}\right)
                 \longrightarrow (B,C,P B,W C),\qquad BC\ne0,
       \qquad g_0=O(A^{n-3}).                                     \tag{7}
$$
Here $B,C$ are the two final entries in the table of §4 divided by $\beta$, and $P,W$ are the limiting ratios at rows six to ten and five to nine. The class extraction is triangular in those rows. Contributions of $\rho_D H^2$ are $O(A^{12})$ since its quotient is a bounded centered quartic. The contribution of the prescribed first product modulo $V$ is $O(A^6)$ by the two identities of §5. Thus the limits are those of the ordinary scaled division above. Each normalized expression extends analytically through $1/A=0$ for fixed auxiliary parameters.

Take second shifts
$$
           H+\ell L+iX^2+j'X,\qquad aH+M L+fX^2+gX .
$$
The first five coordinates prescribe
$$
 \begin{aligned}
 f&=b-ai,\qquad g=c-aj',\\
 i&=\frac{r-\ell b-p\ell M+Q_6(M+a\ell)}{M-a\ell},\\
 j'&=\frac{s-\ell c-q\ell M+Q_5(M+a\ell)}{M-a\ell}.
 \end{aligned}
$$
The last coordinate is $ic+j'b-2aij'-h\ell M-\mu(M+a\ell)$. Set $M=A^4 M_0,\ \ell=A^4 l$. For $M_0$ large and $l$ bounded the last equation, after subtracting $g_0$ and dividing by $A^{2n-19}$, has limit
$$
         BC\left(\frac{P-l}{M_0-al}+\frac{W-l}{M_0-al}
                      -2a\frac{(P-l)(W-l)}{(M_0-al)^2}\right)=0 .
$$
Its numerator after removing $BC$ is
$$
                  (P+W-2l)M_0-a(2PW-l(P+W)).
$$
Choose $M_0$ positive sufficiently large on the fixed compact set. Then the numerator has a simple real root near $(P+W)/2$ and $M_0-al$ is bounded away from zero there. The implicit function theorem gives the exact last coordinate, uniformly in the parameters by compactness. Finally multiply these two shifts by $z,1/z$, respectively. Their class is unchanged while their contribution to the twentieth coefficient is $z+a/z$. Taking $z$ large and positive separates it from that of the prescribed first mark uniformly.

This is an existence statement after choosing the scale large enough for the prescribed data. It does not assert that every mark chosen after a divisor is fixed admits such a completion. The constructions match the required residue and head equations. They do not assert that the remaining quotient can be computed by a true program reusing the two marks.
