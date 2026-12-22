# A common real closure calculation for the B and C fifth products

Take monic centered pairs $(G,D)$ of degrees $(20,12)$ and
$(P,D)$ of degrees $(24,8)$, respectively. In the B case allow
**all** five-product programs. In the C case prescribe only the
degrees of the two inputs at the fifth gate, $12+12$.
The companion $16+8$ type is not part of C. In both cases the
two requested readouts must come from the same program and must
respect their degree caps before taking closure. Neither the
coefficients nor the intermediate degrees have extra bounds.

Here are exact closure tests, including at prefixes with vanishing
residue and with no bound on the movement of the last factors.
They use one scalar $b$ on a projective line. For B the test is
a pair of linear equations and a rank-one condition on a $3$ by
$2$ real matrix, with no factor sign test. In particular the infinite
position in this calculation has a real converse. In C one needs
a square condition as well. At infinity even that test disappears
on the specified singular stratum.

Together with [the two loci at 16 and 12](MEAN-PAIR.md), this
classifies the pairs needed in the three principal six-product
charts. The tests decide joint availability of proposed lower
readouts. They still require finding a decomposition of a
**prescribed** scalar polynomial. See §6 for their connection to
the full error question.

## 1. A common coordinate system without division by a moving determinant

Write $S=X^2$, $E=\langle 1,X,S,X^4\rangle$. Use
$$
 \begin{aligned}
 L&=X^4+dS+eX,\qquad L'=L+uS+vX,\qquad H=LL'+hX^3,\\
 \Omega&=\omega_1 LS+\omega_2 LX+\omega_3 X^3,\qquad T=HL-\Omega,\\
 U&=E+\langle H\rangle,\qquad V=U+\langle T\rangle.
 \end{aligned}                                                       \tag{1}
$$
The representative $H$ need not be the one multiplied in product
four. Its purpose is to fix a polynomial coordinate system. We have
$h=\operatorname{res}(H/L)$, the coefficient of $X^{-1}$ at infinity.
Whenever $h\ne0$ these are actual four-product spaces by
[SHARED-PREFIX §1](SHARED-PREFIX.md). Indeed the sixth and fifth rows
and then the cubic row of the octic can be set by two quartic
operands, and $T$ can be made by shifting that octic by an element
of $E$ before multiplying by $L$. The three-row matrix has
determinant $-h$. When $h=0$ we will only use limits. The spaces
in (1) are then still limits of honest ones by changing $h$.

The following classes are a basis of $U^2/V$:
$$
             \mathcal B=(H^2,HS,HX,LS,LX,X^3).
$$
Indeed $V\subset U^2$, the twelve displayed or old entries have
distinct leading degrees and $U^2$ has dimension at most twelve by
$H\in E^2$, $\dim E^2=8$. The square on
$U^+=\langle H,L,S,X\rangle$ modulo $V$ has these coordinates
$$
 q(a,B,c,f)=
 (a^2,2ac,2af,\,2Bc-u B^2,\,2Bf-v B^2,\,2cf-h B^2)
                 +2aB(0,0,0,\omega_1,\omega_2,\omega_3).            \tag{2}
$$
Use $HL\equiv\Omega$ and $L^2\equiv-uLS-vLX-hX^3$.
The identity used for both products is
$$
  TL'\equiv-hHX^3-\omega_3 X^7+Z\pmod V,\qquad
  Z=(1,-\omega_1,-\omega_2,0,\rho,-d\rho)_{\mathcal B},
  \quad\rho=h\omega_1-(d+u)\omega_3.                                 \tag{3}
$$
To check it multiply $HL-\Omega$ by $L'$. The terms from
$LS L'$ and $LX L'$ are $HS-hX^5$ and $HX-hX^4$. The ordinary
fifth power reduces to $LX-dX^3$ modulo $E$.

### Recovering the data

Use the additive logarithmic drops $[Z]=(Z_{n-2},Z_{n-3},
Z_{n-5}-Z_{n-2}Z_{n-3})$ for a centered monic polynomial of
degree $n$. A quartic triple has the form $(d,e,-de)$. The necessary
head test, and the recovered triples, are
$$
\begin{array}{c|c|c|c}
 & [H] & [L] & \text{head condition}\\\hline
 B&[G]-[D]&2[D]-[G]&\operatorname{res}(D^2/G)=0\\
 C&[D]&[P]/2-[D]&\operatorname{res}(\sqrt P/D)=0 .
\end{array}                                                         \tag{4}
$$
Indeed the residue says the indicated quartic triple is legitimate.
These equations fix $d,e,u,v,h$. In B the monic twelve $D$
is $T$ modulo $U$. Thus $HL-D$ in the span of $U,LS,LX,X^3$
gives all three entries of $\omega$. Membership follows from
the head tests since this span consists of all polynomials
of degree at most eight with zero seventh entry.

In C the octic $D$ is $H$ modulo $E$. Choose
$j=P_{20}-T_{10}^2-2T_8$. These two entries of $T$ do not
depend on $\Omega$. Now $P-T^2-jTH$ vanishes above 18, since
$T^2$ has the right rows at 22, 21, 19 and $TH$ misses 19.
Require its rows at 18, 17 and 15 to vanish. They determine
$\omega_1,\omega_2,\omega_3$ in that order with diagonal two.
These equations hold for any product of two monic twelves
modulo $V$, by expansion as in (7a) of
[PAIR-OBSTRUCTION](PAIR-OBSTRUCTION.md), using the representative
(1) instead of its reduced form.

For either test put
$$
 R=\begin{cases}
      G-TH&\text{in B},\\
      P-T^2-jTH&\text{in C}.
    \end{cases}
$$
For the first case (4) gives cap 16 with zero row 15 since
$[G]=[T]+[H]$. Thus in both cases write uniquely
$$
 R\equiv T(c_0S+f_0X)+rHX^3+sX^7+N\pmod V,\qquad
                  N=(N_1,\ldots,N_6)_{\mathcal B}.                   \tag{5}
$$
The sixteen columns including $V$ have distinct degrees
$0,\ldots,14,16$. This explains why the recovery is polynomial
even at $h=0$. Conversely, one may vary the eight coordinates in
(1), $c_0,f_0,r,s,N$, the six old entries, and in C the scalar
$j$, independently. Include the five entries of $D-T$ in B,
the four of $D-H$ in C. These give polynomial coordinates on
the single head hypersurface of each pair, directly by (1),
(4) and (5).

Here is why all approximants in the problem meet the necessary
conditions just used. Through three products the degree is at
most eight. In B both last products must be independent modulo
that space to reach 12 and 20. The fourth must give twelve,
the fifth then uses $12+8$. In C the requirement of $12+12$
and an octic forces the same first four degrees $2,4,8,12$.
The next coefficients on monic pivots are $a,2a,3a$ at 4, 8
and 12, and $5a$ or $6a$ at 20 or 24. Thus near the specified
pair both outputs can be centered by a common small input
translation after monic normalization.

The four-product spaces have form (1) by expanding the fourth
product with inputs of degrees eight and four. In particular
$[T]=[H]+[L]$. Changing a monic octic in that space by $E$
does not change its triple. Changing the twelve by $U$ and
the final product by $V$ likewise leaves all the relevant
triples unchanged since the terms that enter at drop four
miss the next row. This proves (4) and the use of (5) on
all actual approximants.

## 2. The complete B test

Assume (4) holds. For a finite trial $b\in\mathbb R$ require
$$
                  r=-h b,\qquad s=-\omega_3 b .                       \tag{6}
$$
Define
$$
 \begin{aligned}
 n&=N-bZ,\quad c=c_0+bu,\quad f=f_0+bv,\\
 A&=n_1,\qquad C=n_2-Ac,\qquad J=n_3-Af,\\
 x&=(c_0+\omega_1,f_0+\omega_2,r+\omega_3),\\
 y&=(n_4-bC,n_5-bJ,n_6-cJ-fC)-A b\,\omega .
 \end{aligned}                                                       \tag{7}
$$
**Criterion.** The B pair is in the joint real closure exactly
when at least one of the following alternatives holds.
* A finite trial passes (6) and $x\wedge y=0$.
* $h=\omega_3=0$ and $x\wedge (u,v,2uv)=0$.

Here a zero wedge includes zero vectors. In particular, when
$h=\omega_3=r=s=0$ a finite trial may require a common real
root of polynomials of degree at most three. This is only a
univariate test. If $h$ or $\omega_3$ is nonzero the finite
parameter is determined outright.

**Proof.** The actual products, modulo $V$, are
$$
             (T+A H+B L+C S+J X)(H+bL'+c_0 S+f_0 X).
$$
The entries at $HX^3,X^7$ give (6) by (3).
The first three entries in $\mathcal B$ force $A,C,J$.
Exactly the last three equations remain, and (2) by polarization
gives $y=B x$. Thus the finite condition is necessary at any
bounded $b$ limit.

When $x\ne0$ and the equations hold, $B$ is a real scalar.
When $x=0$, keep $b$ fixed and perturb $c_0,f_0,\omega_3$ to
make $x=y/k$ for any large positive integer $k$, changing
$s$ by (6). Keep $y$ itself fixed by adjusting the last three
entries of $N$, which enter with identity derivative. This gives
an actual equation with $B=k$. In either construction if $h=0$,
perturb $h$ after fixing all the finite factor coordinates, thereby
giving actual programs tending to the proposed product and readouts.
For diverging $k$ choose this last perturbation separately for
each $k$.

It remains to address $|b|\to\infty$. By (6), $h=\omega_3=0$
at the limit. Put $t=1/b$ and substitute
$h=-rt,\ \omega_3=-st$. Then $\widehat y=-t^3y$ is polynomial
in $t$ and the other data with value
$$
                         (u,v,2uv)
$$
at zero. Indeed $A$ starts with $-b$, while $C,J$ start
with $u b^2,v b^2$. This proves necessity.

Conversely if $(u,v)\ne0$, write $x=\lambda\widehat y$ at zero.
Continue these three equations for small nonzero $t$, with
$\lambda$ fixed. The derivative in $c_0,f_0,r$ at zero is the identity.
If $u=v=0$ and $x_3\ne0$, continue
$x_3\widehat y_i-x_i\widehat y_3=0$ for $i=1,2$ using
$u,v$. Their derivative is $x_3 I_2$ at zero. Both constructions
use the finite closure criterion at nonzero $t$. In the last case
$u=v=x_3=0$, first perturb $r$ at $t=0$ and then use closedness.
This proves both implications, including all simultaneous vanishing
of the coefficients of the linear equations.

## 3. The complete C test

Here the test concerns precisely the $12+12$ chart.
After (4), again try (6), now setting
$$
    Q=(j,b,c_0+bu,f_0+bv),\qquad K=q(Q)-4(N-bZ).
$$
The rule is that at least one of the following alternatives must hold.

* At some finite $b$ satisfying (6), one of the four square
  conditions below holds.
* $h=\omega_3=u=v=0$. This allows arbitrary remaining data.
  It is exactly the condition for a limit at infinite $b$.

The four finite square conditions for $K=(K_1,\ldots,K_6)$ are
1. $K=q(a,B,c,f)$ for a real vector.
2. Either $K_1=K_3=K_5=0$, or $K_1=K_2=K_4=0$.
3. $h=uv/2$, $(u,v)\ne0$, $K_1=0$ and $(K_2,K_3)$ proportional to $(u,v)$.
4. $h=u=v=0$ and $K_1\ge0$.

There is no positivity condition on the third alternative's
last three entries. This is the **moving** prefix closure.

The first condition at a fixed $b$ needs only quadratics.
For $K_1>0$ take $a=\sqrt{K_1}$ up to the common sign, then
$c=K_2/(2a)$ and $f=K_3/(2a)$. The last three rows are
quadratics in $B$. Equivalently set $B=a z$ so all coefficients
are rational in the data. If $K_1=0$ both $K_2,K_3$ must vanish.
The case $B=0$ gives arbitrary $K_6$ at $K_4=K_5=0$.
For $B\ne0$ seek a positive root $z=B^2$ of
$$
 (uv-2h)z^2+(vK_4+uK_5-2K_6)z+K_4K_5=0.
$$
The fourth and fifth entries then recover $c,f$.
When $b$ is free, split by $K_1$ and use polynomial gcd of
the indicated quadratics over the rational functions of $b$.
Split off zeros of the leading coefficients and pivots actually
used by this Euclidean algorithm and check each such real value
directly. Identically zero equations impose nothing. On the other
intervals existence of a common real root, or a positive root
when required, uses only linear and quadratic sign tests in one
real parameter. In particular these closure criteria require
no enumeration of complete real program branches.

### Bounded cross parameter

A normalized product is
$$
          (T+(Q_0+Z_0)/2)(T+(Q_0-Z_0)/2)
$$
modulo $V$, with $Q_0,Z_0\in U^+$. Equating the first cross rows
forces $Q_0$ to have entries $Q$. By (3), (6) and (5) the remaining
condition is exactly $K=q(Z_0)$. If $b$ stays bounded along a
sequence, pass to a limit. All recovered variables are bounded
so the square entries stay bounded. We analyze the square inputs.

Bounded inputs give condition 1. If $B$ stays bounded and,
say, $|c|\to\infty$, boundedness of rows two, four and six
forces $a,B,f\to0$. This is the first case of condition 2.
It is sufficient: take $c=m$ tending to infinity and
$(a,B,f)=(K_2,K_4,K_6)/(2m)$. Exchanging $c,f$ gives the
other case with the corresponding rows exchanged.

The remaining possibility is $|B|\to\infty$. Here $a$ is bounded
and, writing the moving values without indices,
$$
        c=uB/2-a\omega_1+K_4/(2B),\qquad
        f=vB/2-a\omega_2+K_5/(2B).
$$
Divide the last row by $B^2$ to obtain $h=uv/2$ at the limit.
If $(u,v)\ne0$ there, the second or third row bounds $aB$.
Passing to a limit gives exactly the proportionality in condition
3. For sufficiency with proportionality factor $\lambda$, take
$a=\lambda/B$, use the displayed $c,f$ and choose
$h=(2cf+2aB\omega_3-K_6)/B^2$. This tends to $uv/2$.

For condition 4 take $B\to+\infty$ and choose $a=\sqrt{K_1}$
if positive, $a=B^{-1/2}$ otherwise. Let
$c=K_2/(2a), f=K_3/(2a)$. Solve rows four, five and six
directly for $u,v,h$. They all tend to zero since
$c,f=O(\sqrt B)$. This proves the fourth sufficiency.

In every construction keep $b$ fixed, update $r,s$ by (6),
and take $N=bZ+(q(Q)-q(Z_0))/4$. These converge to the required
data. Restore the other coordinates of (5) and the old readouts.
If needed perturb $h$ away from zero for each fixed finite
realization before taking the diagonal limit. This is why finite
square limits can legitimately vary the incoming space.

## 4. The C limit at infinite cross parameter

On an actual sequence with $|b|\to\infty$, (6) first gives
$h=\omega_3=0$ at the limit. The first three entries of
$q(a,B,c,f)=K$ give
$$
     a^2=4b+O(1),\qquad c,f=O(\sqrt b).
$$
In particular $b\to+\infty$. The fourth entry yields
$$
   u(b^2+B^2)=2B(c+a\omega_1)+O(b).
$$
The fifth gives the corresponding identity for $v$.
Division by $b^2+B^2$ gives $u,v=O(b^{-1/2})$ uniformly
in $B$. This proves necessity.

Conversely take arbitrary data with $h=\omega_3=u=v=0$.
First suppose $r\ne0$. Put
$$
   b=t^{-2},\quad B=\lambda t^{-2},\quad
   h=-rt^2,\quad\omega_3=-st^2,\qquad
   u=tU_1,\quad v=tU_2.
$$
Keep all the other independent coordinates fixed, including
$r,s,N$. For $t>0$ small use the first three square entries
to set $a=\sqrt{K_1},c=K_2/(2a),f=K_3/(2a)$. Their rescalings
$ta,tc,tf$ extend real analytically with values
$2,-\omega_1,-\omega_2$ at zero. This uses (3), including
its two minus signs. Subtract the square from $K$ in the last
three rows and multiply them respectively by $t^3,t^3,t^2$.
The resulting functions extend analytically, with values
$$
     (1+\lambda^2)U_i-2\lambda\omega_i\quad(i=1,2),\qquad
       2U_1 U_2+r-2\omega_1\omega_2-r\lambda^2 .                     \tag{8}
$$
For example in the sixth row, $bZ_6$ stays bounded by (3).
The rescaled $q(Q)_6$ tends to $2U_1U_2+r$, while
$2aB\omega_3$ in the other square makes no contribution
after rescaling. At $(U_1,U_2,\lambda)=(\omega_1,\omega_2,1)$
the three expressions vanish, and the derivative in these three
variables has determinant $-8r$. This proves existence for
all sufficiently small positive $t$ by the real implicit
function theorem. Here $h\ne0$ along the constructed tail.
If $r=0$, first vary $r$ to nonzero values tending to zero
and choose arbitrarily large $b$ for each. No boundedness
of the product inputs or readout multipliers has been assumed.

## 5. A quantitative rank test on a regular prefix

For a [uniform bound](PAIR-B-BOUND.md), including the singular
prefix and the projective parameter at infinity, one can instead
use the wedge residual. Its square-root rate is sharp.

For B, on each compact subset of (4) with $|h|$ bounded away
from zero, set $b=-r/h$ and use (7). Write $j_B$ for the
joint distance using the same convention as [MEAN-PAIR](MEAN-PAIR.md)
and the two caps 20 and 12. Then
$$
     j_B(G,D)\asymp |s+\omega_3 b|+
                   \sigma_{\min}\!\begin{pmatrix} x&y\end{pmatrix},
                                                                        \tag{9}
$$
where $\sigma_{\min}$ is the smaller singular value of the $3$
by $2$ matrix. Indeed the right side vanishes at nearby actual
pairs after monic normalization and centering. The coordinate
maps are uniformly Lipschitz there, including at the coincident
singular values. For the reverse bound first set $s=-\omega_3 b$.
Replace the two columns by a nearest rank-at-most-one matrix using
a singular value decomposition. Keep $V,D$ fixed. Change $c_0,f_0,r$
to the chosen $x$, then set $b=-r/h$ and $s=-\omega_3 b$. The last
three entries of $N$ restore the chosen $y$ exactly.
All changes are bounded by a constant times the right side of
(9). When $x=0$ at the corrected data, approximate it with $x=y/k$
by the **same** three-coordinate rule. Thus the costs in (9) are
also comparable to the distance in just $G$ when one requires
the specified prefix $V$ and the specified twelve $D$ throughout.

In particular a B direction in a seven-product pencil can be
combined with one finite C direction over this prefix. In C
use [SIGNED-GLUING §2](SIGNED-GLUING.md) with a single position.
When its prefix moves by $O(\epsilon)$ the B data obtained
by copying the bounded independent coordinates move by the
same order. Reapply (9) at that prefix before constructing the
product, even if its former multipliers were unbounded. Thus
for weak $F,G$ the simultaneous six-product distance is bounded
on compact data by
$$
 C\left(j_B(G,D)+
         \min\{\sqrt{\epsilon},\epsilon/\sqrt{|\eta|}\}\right)
$$
where $D$ is any monic twelve in $V$,
$\epsilon=\rho_5(F+tG,H)$ at a bounded finite position,
$\eta=h-uv/2$ and the second term in the minimum is omitted
at zero $\eta$. One product of twelves supplies the finite
direction and one twelve times an octic supplies the twenty.
Restore $F$ by subtraction. Here (1) may use a representative
different from the one in SIGNED-GLUING, with the same space
and the same $h,\eta$. The change of representatives and its
inverse are smooth at $h\ne0$.

## 6. Returning to all the scalar charts

For the C pair all other five-product mechanisms would have to use
$16+8$ after the first three doublings by [FIVE-JOINT §1](FIVE-JOINT.md).
They impose $[P]=3[D]$. On the head locus of C this requires
$[H]=2[L]$ and hence $u=v=h=0$. Such histories can matter for
a pair with this special head or outside the C head locus. They
are not needed for the dominant six-product C chart. Everything
in §§3–4 classifies its indicated pair closure only.

Let $\mathcal I_B,\mathcal I_C$ denote the two joint closures
proved above. For each pair use the *recovered* six-dimensional
space $V$ of (1), even at $h=0$. Then on the raw coefficient space
the unscaled centered parts of the two scalar games have distance
formulas
$$
 \begin{aligned}
 e_B(Y)&=\inf_{(G,D)\in\mathcal I_B}
                       \operatorname{dist}(Y-GD,V),\\
 e_C(Y)&=\inf_{(P,D)\in\mathcal I_C}
                       \operatorname{dist}(Y-PD,V).
 \end{aligned}                                                       \tag{10}
$$
That is, the compared outputs here are monic centered, prior to
undoing the center and leading scale. To obtain the original
metric for arbitrary targets, take the infimum also over
$\lambda\ne0,\tau\in\mathbb R$ and measure distance to
$\lambda(GD)(X+\tau)+V(X+\tau)$ or the corresponding C space.
Do not translate the target and treat that translation as isometric.

For (10), all the true programs in [POLAR-LIFT §1](POLAR-LIFT.md)
are included, since the last readout on the fifth product can
be absorbed in the constant of one terminal operand. Conversely
the approximating pairs in the proofs have the indicated degree
pivots and their recovered bases converge, since recovery is
polynomial. Thus every element of the limiting $V$ can be added
by actual readouts before taking limits. The two infima in (10)
are unrestricted. In particular a sequence of pairs and its old
coefficients can all diverge while the scalar outputs converge.
The formulas apply the closures first only to finite pair data
and take the infima afterwards. Equivalently they compute the
distance to the closure of the full scalar chart.

Use the minimum with [the A formula](MEAN-PAIR.md#4-quantitative-version-and-the-scalar-readout)
**inside** the sphere maximum. The result for the dominant
histories is within constant factors of $E_6$ by
[SEVEN-COMPETITION §1](SEVEN-COMPETITION.md). Equation (7) of
[SIGNED-GLUING](SIGNED-GLUING.md) uses the very same C pair
problem on two different inputs after a sign is chosen. This
does not imply that small scalar errors in the minimum of (10)
and A force those two errors to be small for some common weak
seven-product inverse. In the other direction it is not justified
to drop one of the two tests and prescribe an arbitrary degree-32
target. Neither direction of that comparison is assumed.

[Symbolic checks](pair_charts.py) and [replay](pair-charts-replay.txt)
cover the two product expansions and both limits.
