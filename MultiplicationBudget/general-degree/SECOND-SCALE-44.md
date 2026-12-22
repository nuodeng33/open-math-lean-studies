# The next root scale of an unbounded seven-product readout

Use the hypotheses and notation of
[LOW-READOUT-44](LOW-READOUT-44.md). In particular $H,L$ stay
bounded, $W=A T+B H+C_4 L+C_2X^2+C_1X+C_0$ diverges, and the
limiting point is general on a cubic-transverse smooth separating
boundary patch. All directions are understood along subsequences.

**Theorem.** Suppose only degree twelve or only degree eight
survives on the largest root scale. Then one has respectively
$$
\begin{array}{ll}
 \lambda\ne0:&
 |C_4/A|\to\infty,\quad B^2/(AC_4)\to0,\quad
 (C_0/A)^2/(C_4/A)^3\to0,\qquad
 (C_2/C_4,C_1/C_4)\to(u/2,v/2),\\
 \mu\ne0:&
 |C_0/B|\to\infty,\quad C_4^2/(BC_0)\to0 .
\end{array}                                                        \tag{1}
$$
In other words, in the first case the next scale has the
quartic term alone competing with the twelve, and in the second
it has the constant alone competing with the octic.

In particular [TEN-ORBIT-44](TEN-ORBIT-44.md) and (1)
leave two types for **any ordinary quartic direction**.

* Either the quartic survives on the largest root scale,
  $C_4>0$ eventually, $h\to0$ and its ordinary limiting
  nonconstant polynomial, divided by $C_4$, is $L$.
* Or the twelve survives there, $A>0$ eventually,
  $h-uv/2\to0$ and the normalized limiting nonconstant
  polynomial is $L+(uX^2+vX)/2$.

Indeed $|C_0|=O(|C_4|)$ in this direction and the old octic
coefficient is $o(|C_4|)$, so the second line of (1) is
impossible. The mixed type with both $d,f$ nonzero in
LOW-READOUT-44 (1) necessarily has ordinary constant direction.
The last assertion about $L$ in the first case follows from
(10)–(11) of that note with $f\ne0$ and the product.
The theorem does not decide whether either remaining type is
actually realized at a boundary.

## 1. Normalization and the four components

Let $j=12$ or $8$ be the surviving degree and $C_j=A$ or $B$
respectively. Choose
$$
 R=\max_{i<j}\left|\frac{C_i}{C_j}\right|^{1/(j-i)}
$$
over the listed coefficients, writing $C_8=B$ when relevant.
Then $R\to\infty$ by [OUTER-44](OUTER-44.md) and
[SMALL-44](SMALL-44.md), and $Rt\to0$ for the outer scale $t$
of LOW-READOUT-44. Put $x=X/R$, $\sigma=1/R$, use a subscript
$R$ to denote monic scaling of a monic polynomial, and set
$$
       z=L_R=x^4+l\sigma^2x^2+m\sigma^3 x,\quad
       I=\sigma^2 x^2,\quad J=\sigma^3 x,\quad N=\sigma^5 x^3 .
$$
In this section we take limits of all four coefficients over
$\mathbb R[z]$, keeping $1,I,J,N$ as a formal basis. Multiplication
at the limit has $I^2=J^2=0$ and $IJ=N$. For example
$I^2=\sigma^4(z-l I-m J)$, $J^2=\sigma^4 I$.
The same convention applies to Laurent expansions at infinity.
Denote $\Omega=uI+vJ$ and use the same letters for limiting
data. Then
$$
             H_R\to H_*=z^2+\Omega z+hN,\qquad
             T_R\to zH_*,\qquad Y_R\to H_*^4 z^3.                   \tag{2}
$$
Indeed $Y-H^4L^3$ has degree at most 40 with missing slot 39.
After scaling, terms of these degrees and below vanish in all
four components. At slot 40 use
$x^4=z-l I-m J$ before passing to the limit.

Here are two details justifying use of these coefficientwise
limits in analytic expansions.

* In the variable $x$ the monic bounded-root factors of the
  scaled product have total degree $j$. The other roots form
  the large groups listed in LOW-READOUT-44. To see the first
  assertion divide by $C_j R^j$ on a sufficiently large fixed
  circle. The normalized polynomial from the readout has
  degree $j$ in the limit, with bounded ordinary coefficients.
  Any higher readout term vanishes on this circle, and the
  scaled $Y$ contribution tends to zero. The large groups
  account for all the remaining roots. Normalize each factor
  by its outer constant after the monic scaling in $x$.
  Both normalized polynomials thus have bounded ordinary
  coefficients. For each, the coefficients at $x,x^2,x^3$
  are $O(\sigma^3),O(\sigma^2),O(\sigma)$ respectively.
  Otherwise, after substituting $x=X/R$ and taking off the
  constant, the norm could be unbounded relative to $R^{-4}$,
  contrary to the first conormal test of LOW-READOUT-44 §1.
  In particular the standard coefficients on $x^2,x$ in
  the scaled readout divided by $C_jR^j$ are
  $O(\sigma^2),O(\sigma^3)$ by multiplication. The product of
  the two outer constants is asymptotic to $-C_j/R^{44-j}$
  by the large groups and the monic low factors.
  It follows that the two coefficients $C_2,C_1$ cannot realize
  the defining maximum for $R$ eventually. The scaled readout
  has bounded coefficients also on $1,I,J,N$ because its only
  cubic contributions arise from $H,T$.
* Laurent coefficients and their projections in this basis
  can be computed by analytic operations on a fixed large
  circle, with uniform bounds. One way to see this is to group
  powers in residue classes modulo four in $x$ and factor
  $\sigma^2,\sigma^3,\sigma^5$ from the corresponding entries.
  Products have bounded structure constants. The change between
  $x^4$ and $z$ is given by the displayed relation above.
  Laurent expansions of monic quotients and monic roots can
  equivalently be computed by the usual binomial series at
  infinity using the four components. On a sufficiently large
  fixed circle the nonleading terms are small in a submultiplicative
  sum norm on these components, with $I,J,N$ assigned fixed
  weights, increasing the radius if necessary. More explicitly
  one can first expand with the basis over $x^4$. In that basis
  the deviations from a monic leading term are $O(x^{-1})$
  in the sum norm weighting a coefficient on $I,J,N$ by
  $|x|^2,|x|,|x|^3$ respectively. The multiplication constants
  are bounded by one for $\sigma\le1$. The conversion back for
  each needed coefficient is triangular with bounded entries.
  Thus all the convergent geometric estimates for the log
  expansions of BALANCE-44 §7 apply in this norm as well.
  A strictly positive polynomial projection may remove a
  constant, invisible in the residue tests used here.
  The ordinary residue divided by $\sigma^5$ is exactly the
  coefficient on $N z^{-1}$.

In particular, when a bounded four-component polynomial has a
limiting coefficient $D$ on $z$ and constants $\alpha,\beta$
on $I,J$, its nonconstant part at $x=X/R$, multiplied by
$R^4$, tends to $D L+\alpha X^2+\beta X$. The conormal line
test applies to these limits for the normalized factors.
When $D=0$ it forces $\alpha=\beta=0$.

## 2. The twelve at the largest scale

We are in case (2) of LOW-READOUT-44. Thus $h=uv/2$ at the
limit, with $uv\ne0$. Write
$$
 Z=z+\Omega/2,\qquad H_*=Z^2,\qquad
 S=W(Rx)/(A R^{12})\to H_*z+D H_*+E z+U I+VJ+M.
$$
Here $D,E,M$ are the normalized coefficients on degrees $8,4,0$
respectively. Some one of these three has absolute value one.
Four roots remaining at the $R$ scale or smaller are assigned to
$G$ and eight to $F$. Let $g,f$ be their monic polynomials in
$x$. The two sets of sixteen outer roots are the two groups
of $D_1=(Y_R/S)^{1/2}$ at opposite signed values of absolute
value $1/|\epsilon|$, where $|\epsilon|=R^{16}/\sqrt{A}\to0$.
On dividing the outer polynomials by their constants the expansions
are
$$
                      1\pm\epsilon [D_1]_{>0}+O(\epsilon^2).
$$
This is the ordinary one-group log expansion of
[OUTER-44 §1](OUTER-44.md), or the inner and outer logs for
$1\pm\epsilon D_1$. The estimates hold in the four components.
In particular the log drops $1,2,3,5$ at infinity of either monic
outer polynomial agree with those of $D_1$ up to $O(\epsilon)$
in the corresponding weighted coefficients. At drop one the
error is $O(\epsilon\sigma^5)$, by the residue observation of §1.

It follows that $g$ is bounded in the four components and
tends there to $Z+K$ for a scalar $K$. Indeed its cubic slot is
$O(\epsilon\sigma^5)$ by centering, and subtracting the log
drops of $D_1$ from those of $G_R$ gives the triple of
$H_R$ divided by two, up to these errors. The constant is bounded
by the bounded roots. Also $fg\to S$ in the four-component sense.
For instance the monic divisor $fg$ divides $S-\epsilon^2Y_R$.
At a monic divisor equal to $S$ the derivative of the degree-below-12
remainder in the divisor entries is minus the identity.
Equivalently use the already bounded outer polynomials divided
by their constants and solve for the low monic divisor by triangular
division starting at the constant of the normalized outer product.
The latter division is in increasing powers of $x$ with nonzero
constant. Thus all four components of $fg$ converge. Dividing
downward by the monic quartic $g$ gives boundedness of $f$ also.

In the limit write
$$
                  f=z^2+D' z+E'+(\Omega/2) z+U' I+V' J+H' N.
$$
The coefficient of $\Omega z/2$ follows by matching $fg=S$.
The conormal kills $Z$ times the old space in the evaluation
described at the end of §1, namely
$L+(uX^2+vX)/2$. The corresponding part of $f$ must therefore
satisfy
$$
           (U',V')=D'(u,v)/2 .
$$
But comparison of $zI,zJ$ in $fg=S$ gives
$(U',V')=D(u,v)/2$, since $D'+K=D$. Thus $K=0$, and comparing
$zN$ gives $H'=0$. Consequently the entire limiting pair is
$$
                 g=Z,\qquad f=(z+D)Z+E,\qquad M=0 .                 \tag{3}
$$

There is one more restriction. Apply the exact residue of $G/H$
to the first-order change of the normalized outer factor.
The term $g/H_R$ has zero residue identically because $g$ has
degree four. Drop the positive-power projection in the next
term, since terms of degree at most zero times $g/H_R$ cannot
affect the residue. Divide by $\epsilon\sigma^5$. We find that
the coefficient on $N z^{-1}$ must vanish in
$$
 \frac{g}{H_*}\sqrt{\frac{H_*^4 z^3}{fg}}
           = Z^2 z\left(1+\frac{D}{z}+\frac{E}{z Z}\right)^{-1/2}.
$$
Put $q=\Omega/(2z)$, with $q^2=uvN/(2z^2)$.
The expression is
$$
 z^3(1+q)^2\left(1-\frac{D}{2z}
       +\frac{3D^2}{8z^2}-\frac{E}{2z^2(1+q)}+\cdots\right).
$$
Only the two entries at $z^{-2}$ in parentheses can contribute,
and the second becomes linear in $q$. The coefficient obtained
is $3uv D^2/16$. Hence $D=0$, $|E|=1$ and
$(U,V)=E(u,v)/2$. In physical coefficients these are exactly
the first line of (1).

## 3. The octic at the largest scale

We are in case (1) of LOW-READOUT-44 with $d\ne0,f=0$.
Write $s^3=-B$ in the original coefficients,
$\epsilon=R^{12}/s$, $\delta=A R^4/B$ and
$\eta=\delta^3/\epsilon$. All three tend to zero since the
outer normalized coefficient on the twelve tends to zero.
Use
$$
 S=H_R+D z+U I+VJ+M,\qquad D=C_4/(BR^4),\quad M=C_0/(BR^8).
$$
We must have $\max(|D|,|M|)=1$ eventually by §1.
Here
$W(Rx)/(B R^8)=S+\delta T_R$.
All 24 roots assigned to $F$ are large on the $R$ scale and
$G$ receives the eight low roots and one group of twelve
large roots. The latter group is the real choice in
[BALANCE-44 §7](BALANCE-44.md).
The monic low octic tends to $S$ in the four components, by
the same division as in §2, or the analytic remainder identity
with monic divisor $S$ at $\delta=\epsilon=0$.

Suppose $D$ has a nonzero limit. The normalized $G$ gives
the conormal test at $D L+U X^2+V X$.
Write $\Theta=(U I+VJ)/D$ and identify pairs with their two
coefficients. From (5) of LOW-READOUT-44 we have
$$
             h=v\Theta_1+u\Theta_2-2\Theta_1\Theta_2.              \tag{4}
$$
Set
$$
         A_1=T_R/S,\quad B_1=(Y_R/S)^{1/3},\quad
               P=[B_1]_+,\qquad \tau=\delta/\epsilon,\quad
               \chi=\delta^2/\epsilon.
$$
Write $\mathcal T$ here for the **weighted two entries**
$[x^{-2}]/\sigma^2,[x^{-3}]/\sigma^3$. In the limit these are the entries on $I/z,J/z$.
The exact finite-scale identities for a Laurent series here are
$$
 [x^{-2}]/\sigma^2=[I/z],\qquad
 [x^{-3}]/\sigma^3=[J/z]-l\sigma^4[N/z] .
$$
Indeed $N/z$ starts with $\sigma^5 x^{-1}-l\sigma^7x^{-3}$.
The correction tends to zero by the bounds of §1. In (6) keep the
weighted $x$ entries until passing to the limit. See also the
[direct analytic lift](READOUT-AUDIT-44.md).
In the limit
$$
                 \mathcal T(A_1)=D(\Omega-\Theta),\qquad
                 \mathcal T(A_1^3/B_1)=-\Omega.                    \tag{5}
$$
Indeed at order zero the second quotient has the negative
logarithmic change of $H_R/L_R^2$. For the first use division
of $H_* z$ by $S$. The balances of BALANCE-44 §7 give
$$
 0=-2\delta\mathcal T(A_1)/3-5\eta\mathcal T(A_1^3/B_1)/81
             +\epsilon\mathcal T(B_1)
             +O(\delta^2+\epsilon^2+|\delta\eta|+\eta^2),           \tag{6}
$$
and for the outer-normalized first factor
$$
             1+2\delta z/3-\epsilon [B_1]_{>0}
                      +O(\delta^2+\epsilon^2+|\delta\eta|).
$$
The uniformity in §1 is important since the nonleading slots
in the original variable are now unbounded.

One other identity will be used when $\chi$ stays bounded.
From [SMALL-44 §3](SMALL-44.md) at slots $18,17,15$, the pair
on $zI,zJ$ in $P-T_R$ after removal of the $H_R$ pivot
has limit $\chi\Omega/18$, taking a subsequential limit of
$\chi$. To detail the transfer, in the degree-20 factor the
retained entries through slot 11 omitting 12 equal those of
$SP-\chi S z^2/9+o(1)$ by (4) there after division by
$\epsilon$. The linear $\delta$ term appears only at slot 12
or below 11. The leading outer log error is in $S$ times a
centered quartic, with those same missing entries. The remaining
errors divided by $\epsilon$ tend to zero by bounded $\chi$.
Quotient division for slots 18 and 17 therefore uses
$P^2+\chi P z^2/9$ exactly as there. All reductions at these
slots use only monic elimination and bounded multiplication
in the four components. In particular the two equations
are divided by $\sigma^2,\sigma^3$ in reading the pair,
not applied to unweighted limits.

Direct expansion gives the same pair as $D(\Omega-\Theta)/3$.
Indeed use
$$
 B_1=H_* z\left(1+\frac{D(z+\Theta)+M}{H_*}\right)^{-1/3}
$$
at the limit. The correction at order eight is
$-Dz(z+\Theta)/3$, and later ones have at most order four.
We obtain
$$
                     D(\Omega-\Theta)/3=\chi\Omega/18 .             \tag{7}
$$

If $|\tau|\to\infty$, the normalized first factor after removing
its constant and dividing by $\delta$ tends to $2z/3$.
Hence $n(L\mathcal V)=0$, giving $h=0$ and $uv\ne0$.
By the test from $G$, $\Theta=0$.
If $\chi$ were unbounded, divide (6) by $\eta$ to contradict
(5). Thus $\chi$ stays bounded. Equations (7) and (6) divided
in the latter case by $\delta$ now give respectively
$\chi=6D$ and $\chi=54D/5$, impossible.

If $\tau$ stays bounded then $\chi\to0$. Equation (7) gives
$\Theta=\Omega$. By (4) again $h=0$ and $uv\ne0$.
On dividing (6) by $\epsilon$ we get $\mathcal T(B_1)=0$.
But the limiting series with $H_*=z(z+\Omega)$ reads
$$
 \begin{aligned}
 B_1={}&z^2(z+\Omega)(1+D/z)^{-1/3}
            -\tfrac{M}{3} z(1+D/z)^{-4/3}\\
       &+\tfrac{2M^2}{9}(z+\Omega)^{-1}(1+D/z)^{-7/3}
            +\text{lower orders}.
 \end{aligned}
$$
The $I/z,J/z$ pair comes only from the first term and equals
$-14D^3\Omega/81$, a contradiction.
Thus $D\to0$ and $|M|\to1$, proving the second line of (1).

The two residue cancellations here are identities in the
four-component algebra. The [short check](second_scale44.py)
recomputes them by expanding in two ordinary variables through
bidegree $(1,1)$. See the [replay](second-scale44-replay.txt).
No claim is made for unbounded prefixes or bounded critical
limits.
