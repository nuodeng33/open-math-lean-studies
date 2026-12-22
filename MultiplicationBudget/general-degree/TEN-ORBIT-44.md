# No outer tenfold orbits for a quartic leading readout at 44

Use [LOW-READOUT-44](LOW-READOUT-44.md) and the cubic-transverse
smooth separating boundary patches of that note. Here $Y$ denotes
the moving centered monic output. Write
$$
 L=X^4+lX^2+mX,\quad
 H=L^2+(uX^2+vX)L+hX^3+cL+aX^2+bX,\qquad T=HL .
$$

**Theorem.** For bounded $H,L$, case (3) of LOW-READOUT-44
is impossible at a general point of the patch, including for
a constant ordinary limiting direction of $W$.
In particular, if the quartic coefficient is the only surviving
one at the largest root scale, the remaining possibility is the
pair of opposite regular twenty-element orbits in case (1) with
$d=0$. It has $h\to0$.
The proof makes no nonzero-residue assumption.

## 1. A bounded perturbation of the grouped roots

Suppose we are in case (3). Normalize the quartic coefficient
to $-4s^4$ and choose the real sign of $s$ according to which
tenfold orbits form $G$. Thus in the variable $x=tX$, with
$t^{-10}=s$, the scaled limiting factors are
$$
       x^4(x^{20}-2x^{10}+2),\qquad x^{20}+2x^{10}+2 .
$$
A fixed complex tenth root may be used for the scaling if
$s<0$. This only normalizes the limiting equations. Put
$\epsilon=1/s$, real of either sign.

We have
$$
 \begin{aligned}
 W&=-4s^4 K+4s^3(\eta T+wH),\qquad
 K=L+\alpha X^2+\beta X+z,\\
 A&=(\eta T+wH)/K,\qquad D=(Y/K)^{1/4}.
 \end{aligned}                                                       \tag{1}
$$
The coefficients $\alpha,\beta$ are bounded by §1 of
LOW-READOUT-44. Initially we have $t^4z\to0$, and we will prove
that $z,\eta,w$ are bounded as well.

At the scaled limit the monic factors are coprime. In a
neighborhood they are analytic in the product coefficients.
Treat the actual scaled coefficients on $T,H$ in $W$ as
independent small variables, and also treat $\nu=t^4 z$ as an independent
variable near zero. Impose vanishing of the
remainders at slots $22,18$ of the scaled $F$ after reduction
by the scaled $T^2,TH$. The derivative matrix in these two
variables at zero is diagonal with entries $1/8,1/8$.
Indeed reduce $-x^{12}$ and $-x^8$ times the inverse of the
second limiting factor modulo the first. The remaining input data
are independent bounded parameters. Under
$(x,t)\mapsto(\xi x,\xi t)$ with $\xi^{10}=1$ the two
variables have weights $32,36$, $\nu$ has weight four and the equations are equivariant,
by the degrees of their monic polynomials and the uniqueness
of the analytic factorization. The limiting groups are preserved.
Consequently in the scaled $G$ coefficient of $x^j$, each
Taylor monomial $t^i\nu^k$ after substitution satisfies
$i+4k+j\equiv20\bmod10$, with $i,k\ge0$.

Suppose $|z|\to\infty$, so $|t|^4=o(|\nu|)$. At $t=0$ the
implicit solutions for the two scaled variables start at
$\nu^3,\nu^4$ or later. Thus to second order one just factors
$x^{44}+4x^4+4\nu$. The terms of order one in the two factors are
$$
             x^{20}/2-3x^{10}/2+2,\qquad -x^{16}/2-x^6/2,
$$
and the term of order two in the second is
$3x^{12}/8+5x^2/16$. These are obtained by monic division.
Hence the original $G_2$ is asymptotic to
$5t^{-18}\nu^2/16$. Indeed at $j=2$ the $k=0,1$ terms require
$i\ge8,4$ respectively. For **every** $j\ge4$ the original
coefficient $G_j$ is $o(|t|^{-18}|\nu|^2)$. For $k=0,1$ use
$i+j\ge10,6$ respectively. For $k\ge2$ use the extra factor
$t^{j-2}$. All bounds hold for the summed terms by analyticity.
The nonconstant part of $G$ divided by its norm would now have
a nonzero limit of degree at most three, excluded by the old
line test in LOW-READOUT-44 §1. This proves boundedness of $z$.

Putting $\nu=t^4 z$ back into the implicit solutions, they
start at $t^2,t^6$ respectively and then proceed in powers of
$t^{10}$. This proves the rates of (1).

At the limit $K$ is the quartic in §1 of LOW-READOUT-44, up
to its constant. In fact $G/(2s^2)\to1$ and
$F/(2s^2)-K\to0$ in the original variable, also seen below.
The last paragraph of §2 there and its conormal identity give
$$
             m=\beta=0,\qquad h=\alpha v,\qquad v\ne0              \tag{2}
$$
at the limit, since $Y_{41}\ne0$.

## 2. A single Laurent expansion on both sides

Use strictly positive powers for $[\,]$ in this note.
We use the following expression only at specified powers of
$X$, expanding first in $\epsilon$ in each of the two logarithms:
$$
 \begin{aligned}
 D_\epsilon&=D(1-\epsilon A)^{-1/4},\\
 \mathcal B={}&
 \log(1+\epsilon D_\epsilon+\epsilon^2 D_\epsilon^2/2)
 +\tfrac12\log(1-\epsilon A)
 -\log(1+2s/D_\epsilon+2s^2/D_\epsilon^2).
 \end{aligned}                                                       \tag{3}
$$
In the last log use powers of $s/D_\epsilon$.
As in [BALANCE-44 §7](BALANCE-44.md),
$\log(G/G(0))=[\mathcal B]$ at positive powers,
and the coefficients at $-1,-2,-3,-5$ of the log of monic
$G$ at infinity are those of $2\log D-\mathcal B$.
Indeed the large zeros defining $G$ are exactly the zeros of
$D_\epsilon^2+2sD_\epsilon+2s^2$ in the annulus between a fixed
large circle and a sufficiently large multiple of $|s|^{1/10}$.
The expansions hold uniformly there on the respective circles.
For the last log, write
$c_i=[q^i]\log(1+2q+2q^2)$. At order $\epsilon^j$ its signed
contribution to (3) is the sum of
$$
              -c_i(-1)^{i+j}\binom{i/4}{i+j}A^{i+j}/D^i           \tag{4}
$$
of degrees $8j-2i$ at infinity. Thus only finitely many terms
at each order affect any of the tested coefficients, and the
tails are bounded by geometric sums using estimates on a fixed
large circle, as in BALANCE-44. In particular the expansions
are valid with moving bounded parameters.

Write $\mathcal B_j$ for the term at order $\epsilon^j$
without that power. For the indicated negative entries the
zeroth order is $A/(2D)$, since $c_2=0$ in (4).
There is no positive part at order zero. At the next order set
$$
       P=2[\mathcal B_1],\qquad
       U=K(P+2A),\qquad B_i=[X^{-i}]\mathcal B_1\quad (i\ge0).
$$
Here $P$ now denotes a polynomial of degree ten. We have
$\mathcal B_1=D-A/2+3A^2/(16D)+O(X^2)$.
For fixed $K,A$, passing from $Y$ to $\mathcal B_1$ is
triangular, with diagonal $1/4$ from $Y_{34-i}$ to $B_i$,
also at positive powers using negative indices.
The upper three prescribed drops of $Y$ are imposed first.

Comparison at the negative entries in (3) gives
$$
 \begin{aligned}
 B_1&=O(\epsilon),\\
 -\alpha-\eta&=2\epsilon B_2+O(\epsilon^2),\\
 -\beta&=2\epsilon B_3+O(\epsilon^2),\\
 l\beta+\alpha m+\alpha\beta+\eta(m/2+3\beta/4)
                    &=2\epsilon B_5+O(\epsilon^2).
 \end{aligned}                                                       \tag{5}
$$
Indeed the target triple for $G$ is
$2\mathcal A(H)+\mathcal A(L)$ in the log notation of
OUTER-44. Subtracting it from $2\mathcal A(D)$ gives
$(\mathcal A(L)-\mathcal A(K))/2$, while the three coefficients
of $A/D$ are $\eta,0,\eta(-m/2-3\beta/4)$.

Put $B=P/2$ in expressions without a subscript, and write
$$
 C=[\mathcal B_2]+B^2/2,\qquad
 D_*=[\mathcal B_3]+B[\mathcal B_2]+B^3/6.
$$
Define $\kappa=G(0)/(2s^2)=1+O(\epsilon)$, where the limit
and rate follow by the leading coefficient of the expansion
of $G/G(0)$, or by the same equivariance as in §1.
The positive logs and the product $FG=4s^4K(1-\epsilon A)+Y$
give
$$
 \begin{aligned}
 G/\kappa&=2s^2+sP+2C+2\epsilon D_*+O(\epsilon^2),\\
 \kappa F&=2s^2K-sU+F_2+\epsilon F_3+O(\epsilon^2),\\
 F_2&=2K(B^2-C+AB),\\
 F_3&=2K(-B^3+2BC-D_*-A(B^2-C)).
 \end{aligned}                                                       \tag{6}
$$
Each equality in (6) concerns the polynomial coefficients.
The terms of $A$ always appear multiplied by $K$ on the $F$
side. The inner parts of $\mathcal B_2,\mathcal B_3$ before
the terms (4) are respectively
$$
          AD/4-A^2/4,\qquad
             5A^2D/32-D^3/6-A^3/6 .
$$
Here inner includes the middle log of (3).

Let $\mathcal R(Z)=\operatorname{res}(Z/H)$.
Since $\mathcal R(P)=m-\beta/2$ from the expansion of $D/H$,
the residue for $G$ gives
$$
                  m-\beta/2=-2\epsilon\mathcal R(C)+O(\epsilon^2).
                                                                        \tag{7}
$$
Thus $m,\beta,\eta+\alpha=O(\epsilon)$.
The limits of these three variables divided by $\epsilon$
are determined by (5),(7). In particular $B_1=0$ at the limit,
and the fourth equation of (5) divided by $\epsilon$ fixes $B_5$.
The change of $(m/\epsilon,\beta/\epsilon)$ when only the
free coordinate $B_3$ increases by one is $(-1,-2)$.
Indeed a change of $D$ starting in degree $-3$ changes $C$
at degree at most five by (4) and the inner formula in (6).

## 3. The high label count including the dependent seventeenth row

For a polynomial $I$ of degree at most 24, let $R_i(I)$ at
$i=22,21,19,18,17,15$ denote its coefficient after removing
$T^2,TH$ by descending pivots $24,20$. Thus $R_i(F)=0$.
The high slots of $F_2$ and $2C$ can be computed without
further log expansions. At all slots from eleven upwards in
$2C$ and from fifteen upwards in $F_2$, use respectively
$$
                  G_*=\frac{U P^2}{2(U+KP)},\qquad
                  F_*=\frac{UP}{2}-K G_* .                         \tag{8}
$$
These are Laurent expressions at infinity. To see the identities
at arbitrary bounded parameters, factor the polynomial from
(1) analytically with $\epsilon$ variable, using the same outer
groups and without requiring the weak constraints.
By (6) the coefficient of $s^2$ in the product gives
$F_2=UP/2-2KC$. In the coefficient of $s$ at degrees
$25,\ldots,34$ the terms besides $F_2 P-2CU$ vanish since
$F_3$ has degree at most 24 and $D_*$ at most 20.
This proves (8). The degrees of these Taylor coefficients
follow also because the exact factors have these degree bounds.

At $m=\beta=0,\ \eta=-\alpha$ put
$$
 P=2HX^2+(l+\alpha/2)H+d LX^2+eL+r_3 X^3+xX^2+yX .                 \tag{9}
$$
This follows from (3). At general moving parameters one must
also allow slots $7,5$ and change the $H$ coefficient.
The coefficients at $8,7,5$ after removing $2HX^2$ and then
the eighth pivot are determined by the log triples, since
at $D/H$ the leading power is two and the relevant drops are
$2,3,5$. For example the coefficient on $H$ is
$l-\alpha/2-\eta$. At the specialization of (9) the seventh
and fifth slots vanish for every $h$ by the same direct expansion.
The five coefficients $d,e,r_3,x,y$ use the independent entries
of $P$ at $6,4,3,2,1$.

The following triangular identities from (8) are checked
symbolically in [ten_orbit44.py](ten_orbit44.py):
$$
       R_{17}(F_2)=\mathcal R(U)=r_3-dv
             \qquad(m=\beta=0,\ \eta=-\alpha).                     \tag{10}
$$
The $18$ row has unit coefficient on $e$ and does not read
$y$. The $15$ row has unit coefficient on $y$.
Thus at the limit the $F$ residue fixes $r_3=dv$, and the
$18,15$ rows fix $e,y$.
Equation (10) holds with $h$ unrestricted, which matters since
we only know $h-\alpha v=o(1)$.

There is one further constraint from slot 17. For all moving
data expand $R_{17}(F_2)-\mathcal R(U)$ about the specialization
of (9), retaining the **current** other parameters.
After division by $\epsilon$ its limit $J_*$ is the differential
in $m,\beta,\eta+\alpha$ applied to their rates from (5),(7).
By (10) there is no unknown derivative of $h-\alpha v$ or of
other moving labels here. From (6),
$\mathcal R(U)=\epsilon\mathcal R(F_2)+O(\epsilon^2)$.
We therefore require
$$
              0=J_*+\mathcal R(F_2)+R_{17}(F_3)                    \tag{11}
$$
in the limit. This equation fixes $B_7$ with unit coefficient.
Indeed changing $B_7$ by one changes $D$ first at $X^{-7}$
with coefficient one. In $\mathcal B_2$ it can only change
positive entries up through degree one, and in
$\mathcal B_3$ up through degree thirteen, with change $-1/2$
there from $-D^3/6$. All terms from (4) have smaller degree
in the variation, since varying a negative power of $D$ here
costs at least seventeen drops. Hence $F_2$ changes only through
degree five, and $F_3$ only through degree seventeen with
change one there. Neither the differential in (11) nor the
other terms change. The same bounds show no dependence in
(11) on still lower labels.

We have a rational list of sixteen parameters for the sixteen
high labels $Y_{42},\ldots,Y_{27}$:
$$
   l,u,v,\alpha,c,a,b,z,w,d,x,\qquad B_0,B_2,B_3,B_4,B_6.            \tag{12}
$$
Use (2), (5), (7), (9)–(11) and the triangular inversion of
$\mathcal B_1$. In particular all these are necessary limits
of variable targets, with no restriction on the cubic.
Each additional proper algebraic condition in (12) can be excluded
over a general point of the patch. This includes $\alpha=0$.
No division by $\alpha$ was used in obtaining (12).

## 4. The limiting pencil coefficients

Use (1)–(2) of [ZERO-WALL-44](ZERO-WALL-44.md).
Here write the direct coordinates with the following letters:
$$
 \begin{aligned}
 F&\equiv T^2+T(rH+x_F X^2+y_F X)+A_F HX^3+[M],\\
 G&\equiv TH+T(x_G X^2+y_G X)+A_G HX^3+[N]\pmod{\mathcal V},
 \end{aligned}
$$
where the six lower classes in brackets are
$H^2,HX^2,HX,LX^2,LX,X^3$. The following entries have the stated
limits, using the same letters as needed:
$$
 \begin{aligned}
 r&\to d+l^2/4-l\alpha/2+7\alpha^2/16+z,\qquad
 N_1\to d+l^2/4+3\alpha^2/16,\\
 (x_G,y_G,A_G)&\to (C_*,0,v C_*),\qquad
             C_*=(-8d\alpha-4l^2\alpha+\alpha^3-16w)/16,\\
 x_F/s&\to-2,\qquad
 M_2/s\to m_2=-d+l\alpha-\alpha^2/2-2z,\qquad
 M_6/s\to m_6=d(b-vz),\\
 (N_2,N_3,N_4,N_5,N_6)/s&\to(2,0,d,0,dv).
 \end{aligned}                                                       \tag{13}
$$
All remaining coordinates scaled by $1/s$ are bounded.
In fact $y_F,A_F,M_1,M_3,N_3$ themselves are bounded.
The formulas follow by using (8) for the upper entries and
reducing $-U,P$ in (9) for the entries divided by $s$.
These reductions are included in the symbolic check.

We specify dependence on $B_3$ in the unscaled entries.
The limits of $y_F,M_1,N_3$ are independent of $B_3$.
The limits of $M_3,A_F$ are affine in $B_3$, with slope 4 for
$A_F$. For a verification, the positive powers of
$\mathcal B_1$ are fixed in (12) under this variation.
The change in $C$ at degrees at least five is confined to
degree five with coefficient $\eta/4$ from $AD/4$.
Thus $F_2$ changes at degrees at most nine, linearly there.
In using $-sU$ and $sP$ also note the following:

* For any current parameters the thirteenth entry of $U$ is
  zero by centering, and $P$ has no ninth entry.
* The $HX$ coordinate of $U$ vanishes under the specialization
  of (9), for every $h$. Indeed after division by $H$ the
  positive entries for the relevant rows are given by
  $2KD/H+\eta L+w$ plus a term of degree two missing degree
  one. In degree one use that $D/H$ has order two, with
  its logarithmic drops $3,5$ zero in (9).
  Therefore the limit after multiplication by $s$ is determined
  by the first differential in the same three rates as in §3.
* In this same quotient the third entry after removing
  $TX^2,TX,T$ is $m+3\beta/2$. Indeed for the cubic term of
  $2KD/H$ use $(2m-\beta)/4$ at drop three of $D/H$ and
  $m+\beta$ at drop three of $K$, then remove $2LX^2$.
  Thus the leading contribution to $A_F$ is
  $-(m+3\beta/2)/\epsilon$, with slope four under the change
  of §2.

The normalization $\kappa=1+O(\epsilon)$ does not affect these
bounded limits. In particular no unknown lower label is used.
By (12) we may further assume
$$
 C_*\ne0,\qquad d+2C_*/\alpha\ne0,\qquad
             r+3(z-b/v)+m_2\ne0 .                                  \tag{14}
$$
These exclusions are proper by the free entries $w,b$ respectively.

## 5. Separating the two scales of the real positions

Let the two actual positions be $\lambda,\mu$. The sum of the
two monic inputs at $\lambda$, up to constants, is
$$
  U_\lambda=2T+(r+\lambda)H+\sigma L
        +(x_F+\lambda x_G+u\sigma)X^2+(y_F+\lambda y_G+v\sigma)X,
     \qquad \sigma=-(A_F+\lambda A_G)/h .                           \tag{15}
$$
This follows from the direct coordinates of ZERO-WALL-44. Since
$h$ now stays away from zero, $\sigma=O(1+|\lambda|)$.

If $\lambda=o(|s|)$, then $U_\lambda/s\to-2X^2$.
Move both inputs of its product by
$$
               \frac{(\lambda-\mu)t_0 B_0}{s^3(1+|\mu|)}
$$
with $B_0\in\langle1,X,X^2,L\rangle$, $t_0$ any fixed real scalar.
Before interpolation compensate the sum of the original input
constants times this shift by the available old-space readout of
the moved product. This removes their contribution exactly even
if the constants are unbounded. The product at $\mu$ is unchanged.
By interpolation the change
in $G$ is the change of the moved product divided by
$\lambda-\mu$, say $J_0$, and that of $F$ is $-\mu J_0$.
Both changes have degree at most sixteen. The output therefore
changes by $(F-\mu G)J_0-\mu J_0^2$.
The quadratic term from moving the two inputs vanishes in the
limit since $|\lambda-\mu|/(s^4(1+|\mu|))\to0$, and
$\mu J_0^2\to0$ as well. The remaining term gives a whole
limiting line in the closed region. If $\mu$ were unbounded
the conormal would have to kill $X^2B_0$ for all $B_0$,
impossible with $B_0=X$. Consequently either both positions
stay bounded or both have $|s/\lambda|,|s/\mu|$ bounded.

For bounded positions we get instead
$$
             n((K-\mu)X^2 B_0)=0
$$
using the limiting values, and likewise for $\lambda$.
We have $n(K\mathcal V)=0$. In particular
$n(LX^2)=0,\ n(LX)=-\alpha,\ n(L^2)=0$.
The test with $B_0=X$ gives $\mu=\lambda=n(K X^3)$ at the limit.
With $B_0=L$ it gives $n(L^2 X^2)=0$ using $m=0$.
Also $n(HX^2)=0$ by $n(KH)=0$ and $\alpha\ne0$.
Expanding $HX^2$ with $h=\alpha v$ now yields
$$
        0=v(n(KX^3)-z)+b,\qquad
                \mu=\lambda=\lambda_*:=z-b/v .                      \tag{16}
$$

## 6. Bounded positions are impossible

At a position $\lambda$ the input difference has a real
representative $(R,S,I,J)$ on $(H,L,X^2,X)$.
It solves (2) of ZERO-WALL-44, which we write as
$$
 q(R,S,I,J)=q(r+\lambda,\sigma,X_\lambda,Y_\lambda)
          -4(M+\lambda N+\sigma C_0),
$$
where $X_\lambda=x_F+\lambda x_G+u\sigma$,
$Y_\lambda=y_F+\lambda y_G+v\sigma$, $C_0=(-1,a,b,0,0,0)$,
and
$$
        q(R,S,I,J)=(R^2,2RI,2RJ,2SI-uS^2,2SJ-vS^2,2IJ-hS^2).
$$
At the limiting position (16) put
$$
 \begin{aligned}
 p_*&=(r+\lambda_*)^2+4(\sigma-M_1-\lambda_*N_1),\\
 D_0&=r+3\lambda_*+m_2,\qquad Y_*=y_F+v\sigma,\\
 Z_0&=(r+\lambda_*)Y_*-2(M_3+\lambda_*N_3+\sigma b),
 \end{aligned}
$$
using limits. By (13), $R^2\to p_*$, $RI/s\to-2D_0$,
$RJ\to Z_0$. In particular $|I|\gtrsim|s|$ by (14) and
$J/I=O(1/s)$.

The leading values of $M_5/s,N_5/s$ vanish by reducing
$-U,P$ with (9),(10), as also checked by direct multiplication.
Thus the fifth entry gives
$S=O(1+|J|)+o(\sqrt{|s|})$. In particular $S=o(|I|)$.
The fourth entry gives $2SI-uS^2=O(s)$, so $S=O(1)$.
The sixth therefore yields
$$
            IJ/s\to -2Y_* ,
$$
since $m_6+\lambda_*dv=0$ by (13),(16).
Eliminate the lift by $(RI)(RJ)=R^2(IJ)$ to obtain
$$
                          D_0 Z_0=p_*Y_* .                          \tag{17}
$$
In (12), the left side is affine in $B_3$. On the right,
$\sigma$ has slope $-4/(\alpha v)$, so the quadratic
coefficient is $64/(\alpha^2 v)\ne0$. This is one further
proper algebraic condition, proving the exclusion.

## 7. Two positions on the other scale are impossible

Write $\xi=1/\lambda$ and $z_1=s\xi$ bounded. Scale the lift
and the input sum excluding $2T$ by $\xi$, retaining the names
$R,S,I,J$. Use
$$
 \begin{gathered}
 \sigma=-(A_G+\xi A_F)/h,\quad
 \bar a=x_G+\xi x_F,\quad \bar b=y_G+\xi y_F,\\
 R_0=1+\xi r,\quad U_1=\bar a+u\sigma,\quad V_1=\bar b+v\sigma .
 \end{gathered}
$$
The exact equations are
$$
 q(R,S,I,J)=q(R_0,\sigma,U_1,V_1)-4\xi(N+\xi M+\sigma C_0).
$$
After exchange $R\to1$, so $R,I,J$ are determined by the
first three equations taking the positive square root.
The fifth equation bounds $S$ because $v\ne0$.
At the limit, writing $\sigma_0=-C_*/\alpha$,
$$
       I=U_1-4z_1,\qquad J=V_1,\qquad
       U_1=C_*-2z_1+u\sigma_0,\quad V_1=v\sigma_0.
$$
Consequently, for $\nu=S-\sigma$, the fourth and fifth
equations at the limit are
$$
 \begin{aligned}
 0&=2(C_*-2z_1)\nu-u\nu^2-8z_1(\sigma_0+\nu)+4dz_1,\\
 0&=-v\nu^2.
 \end{aligned}                                                       \tag{18}
$$
By (14) these give $\nu=z_1=0$. For every nearby data set,
$\nu=z_1=0$ is an exact solution of these two equations after
the first three have been used. In the fourth solve for $\nu$
analytically as a function of $z_1$ near zero. Its limiting
derivative is $(4\sigma_0-2d)/C_*$, nonzero. The fifth equation
after substitution is divisible by $z_1$. The derivative of
the divided equation at the limit is
$-v((4\sigma_0-2d)/C_*)^2\ne0$.
These analytic assertions are uniform in the nearby data:
substitute $\xi=z_1/s$ throughout, using $N/s,M/s,x_F/s$
and the other bounded entries of §4 as parameters.
Thus there is at most one nonzero $z_1$ near this limit.
Both actual positions would require different nonzero $z_1$,
a contradiction.

This finishes the theorem. The analytic and conormal arguments
are classical. [ten_orbit44.py](ten_orbit44.py) with SymPy
checks the two initial scale pivots, the high division formulas
and low coefficients of §§3–4, and the nonzero quadratic
coefficient in §6. See the [replay](ten-orbit44-replay.txt).
[ten_orbit44_check.py](ten_orbit44_check.py) independently expands
the Laurent coefficients over the rationals at three specializations,
checking the seventeenth-row identity and variations of the
negative labels used in §§3–4.
See the [additional replay](ten-orbit44-check-replay.txt).
The theorem eliminates the nonquartet alternative (3).
It leaves (1) and (2) of LOW-READOUT-44 open.
