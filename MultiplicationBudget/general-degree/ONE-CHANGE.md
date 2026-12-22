# One changed product at the transition from seven to eight

Use monic centered polynomials, the degree-44 real seven-product
chart of [CUBIC-LINE](CUBIC-LINE.md) and the degree-56 history numbered 39 in
[EIGHT-FLAGS](EIGHT-FLAGS.md). The approximate-cost question concerns the full
same-degree closures. This result describes a relaxation and
its exact cost in common register choices.

**Theorem.** Every monic centered real polynomial $N$ of degree 56
admits an exact identity
$$
                    N=D\widehat Y+\gamma P_1+\beta P_2'+w',
                       \qquad w'\in V .                              \tag{1}
$$
Here $D$ is a monic twelve in a real four-product space
$V=\langle1,X,X^2,X^4,H,T\rangle$, with $H,T$ of degrees eight
and twelve. The first five products give $V,P_1$ with $P_1$
a monic 24. Two choices of the sixth product give $P_2$ or $P_2'$,
both monic 24 with the same degree-twenty coefficient, different
from that of $P_1$. The true seventh product uses $P_2$ and
gives the lower factor $\widehat Y$ by readout. The true product
$P_2'$ is used only for the residue. **Only one product is
duplicated.** The inputs of that product can even agree through
degree three on one side and through degree five on the other.

This result holds with either choice of which of the original
parallel products is kept. One can require that the lower factor
and the unmodified quotient $\pi_D N$ are regular seven-product
outputs of their shared lower program, with an adjustment of its
readout in the original space. We specify the scope of regularity
in §3. In particular the same four-product space on the two sides
is a genuine requirement satisfied here. This strengthens the
separate feasibility in [DIVISION-WITH-RESIDUE](DIVISION-WITH-RESIDUE.md).

There is an obstruction to using the new product directly in
place of the old one. Even arbitrary changes of both last
seven-product operands over the altered space cannot preserve
the old lower output through degree 27. For the constructed
change, agreement through degree 35 is already impossible.
At a general original target, retaining $D$ and allowing the
entire lower program to change cannot absorb a nonzero cubic
displacement in history 39. In that last assertion the original
and proposed output may even be taken in the closure at the
same divisor. See §§4–5 for the precise generality and a local
distance statement. These assertions do not forbid changing
the divisor or the upper history.

## 1. An exact change in one marked product

Write
$$
 \begin{aligned}
  S&=X^2,\quad E=\langle 1,X,S,X^4\rangle,\qquad L=X^4+dS+eX,\\
  H&=X^8+uX^6+vX^5+b_4X^4+w_3X^3+b_2S+b_1X,\qquad T=HL,\\
  V&=E+\langle H,T\rangle,\qquad D=T+jH+f,\quad f\in E,\\
  h&=w_3-ue-vd+2de\ne0,\qquad k=(u-2d,v-2e).
 \end{aligned}
$$
Remove constants from both shifts relative to $D$ by an adjustment
in $V$. The chosen product has the form
$$
 P_2=(D+aH+pL+xS+yX)(D+bH+qL+rS+lX).
$$
Put
$$
 A=b/a,\quad z=q-Ap,\quad c_1=x-pk_1,\quad c_2=y-pk_2,
                         \qquad a b p z c_1 c_2\ne0.                \tag{2}
$$
For **any** prescribed nonzero real $m$, change the two operands
respectively by
$$
     U=-\frac{\eta}{z+\eta}(c_1S+c_2X),\qquad
     \eta L-AU,\qquad \eta\ne0,-z .
$$
The resulting genuine product can be made to satisfy
$$
                  P_2'-P_2=Dg+w_*+mX^3,\qquad
                 g=\eta L+(1-A)U\in E,\qquad w_*\in V.             \tag{3}
$$
In particular the entries through degree **17** of the product,
and the degree-twenty pivot difference, are undisturbed.

To check this assertion, after subtracting $Dg$ the two
contributions involving $HU$ cancel, and $a\eta HL\in V$.
The remaining expression is
$$
 \eta(pL+xS+yX)L+
       ((z+\eta)L+(r-Ax)S+(l-Ay)X)U-AU^2 .
$$
Reduce first by $H$, then by $E$. The sixth and fifth rows vanish
by the definition of $U$. On reduced rows use the functional
$R_3-e R_6-d R_5$, which has values $-h,0,0$ on $L^2,LS,LX$.
Thus with $t=\eta/(z+\eta)$ the required scalar equation is
$$
 m=-p h\eta-t((r-Ax)c_2+(l-Ay)c_1)-2A t^2 c_1 c_2 .                \tag{4}
$$
Its right hand side tends to the same signed infinity on the two
sides of its double pole. It tends to opposite infinities at the
two ends of the real line. On at least one interval it therefore
attains every real value. The value at $\eta=0$ is zero, so no
excluded point is needed.

## 2. Applying the change to an arbitrary target

For large positive $R$ apply the certified regular inverse of
CUBIC-LINE at $X^{56}+X^3$ to the normalized polynomial
$R^{-56}N(RX)+X^3$. Undoing the dilation gives
$$
            N+R^{53}X^3=D Y+\gamma P_1+\beta P_2+w,\qquad w\in V,
                                                                        \tag{5}
$$
where $Y=FG+w_Y$ with $w_Y\in V$ after absorbing higher readouts
in the constants of $F,G$. The monic factors have degrees 24 and
20 and use $W=V+\langle P_1,P_2\rangle$. The second product here
means the second of the two parallel products of the seven-product
history. The old readout of the seventh product at the very end
of the degree-56 chart is absorbed in the constant of $D$.

At the certified center we can take either ordering of the two
products with (2) and $\beta\ne0$, as checked below. These open
conditions persist near this target, and nonzero dilation preserves
them by assigning each coefficient its degree deficit. Use (3)
with $m=-R^{53}/\beta$. Then (1) holds with
$$
                       \widehat Y=Y-\beta g,\qquad
                       w'=w-\beta w_* .
$$
The change in the lower output lies in the already free $E$.
The preceding identity uses actual polynomials in the full
degrees, including all constants.

In addition, $\pi_D N$ itself is a readout from the very same
seven products. Indeed $\pi_D W\subset V$, since for any two
shifted twelves
$$
            \pi_D\big((D+C)(D+C')\big)=D+C+C'+\pi_D(CC')
$$
with $C,C'\in E+\langle H\rangle$. The last term is in $E$
by degree and centering. This also holds for the new $P_2'$.
Consequently no quotient readjustment in (5) requires calculating
it by an extra product.

## 3. Checks on the existing branch and regularity

Use the ordinary radius $2^{-29}$ box for SEED8 of
seven_cubic_reverse.py in CUBIC-LINE. Use its zero-based indices,
write $\sigma=\pm1$, $\xi=\sigma\sqrt{z_{23}}$, and choose the
mark with that sign as $P_2$. The coefficient $\beta$ of this
mark in (5) and the first operand coefficients in (2) are
$$
 \begin{aligned}
 \beta&=(z_{52}-z_{53}z_{41})/2+(z_{51}-z_{53}z_{40})/(4\xi),\\
 a&=z_8+z_{15}+\xi(1+z_{19})-z_{45},\\
 p&=z_9+z_{16}+\xi(z_{12}+z_{20})-z_{44},\\
 x&=z_{10}+z_{17}+\xi(z_{13}+z_{21})-z_{43}-pd,\\
 y&=z_{11}+z_{18}+\xi(z_{14}+z_{22})-z_{42}-pe .
 \end{aligned}
$$
For the second operand change the signs of indices $15,\ldots,22$.
Indeed $D=T+z_{45}H+z_{44}X^4+z_{43}S+z_{42}X+z_{53}$.
Dropping the constants in the shifts modifies only the readout in
$V$. The additional script one_change.py evaluates the guards by
interval arithmetic on this same box and verifies both signs.
It also checks that the two rows
$$
                  (ab,\ ar+bx)                                     \tag{6}
$$
of the two marks form an invertible matrix. The calculation reuses
the already certified center and does not search for new inverses.

For direct verification of both lower regularity claims,
start with $Y$ in coordinates (3) of CUBIC-LINE. Absorb the
higher two readouts of its old seventh product by constant
shifts, as in (5) there, up to the immaterial output constant.
Write
$$
         a_*=z_{52}-z_{53} z_{41},\qquad
         b_*=z_{51}-z_{53} z_{40}.
$$
These are the two coefficients of $A,B$ in the residual
after taking $D=T+J+z_{53}$. For the unmodified quotient,
the additional coefficients of $T,H$ in its readout are
respectively $a_*$ and $a_*(2z_8-z_{45})+b_*$. Indeed
$\pi_D A=T+(2z_8-z_{45})H\bmod E$ by expanding the two
quadratic products, and $\pi_D B=H\bmod E$. The remaining
correction from the old readout is constant. None of the four
free readouts on $E$ affects the derivative. The same script
verifies the two derivative matrices $J$ on the original
box by the maximum row-sum norm test
$\|\operatorname{mid}(J)^{-1}J-I\|_\infty<1$, using interval
evaluation. It also verifies the nonzero sixth octic entry at
the degree-44 center used in §5. Run with python-flint and
assertions enabled beside [the original checker](seven_cubic_reverse.py).

## 4. An obstruction valid without a generality assumption

Suppose more generally that $P_1$ is unchanged, the hypotheses
of §1 on $V,D,h$ hold, and the other mark changes by
$$
                   \delta=P_2'-P_2=Dg+v_*+mX^3,\qquad
                              g\in E,\quad v_*\in V .
$$
This includes changes beyond those in §1. Suppose the two
seven-product outputs over the two spaces agree through row 27.
Then **$\delta\in V$**. If $g$ has degree four, even agreement
through row 35 is impossible.

To prove this, use the first space $W$ and write the original
output up to its low readout as $FG$. The new monic factors must
have the form
$$
       G'=G+\mu\delta+v_1,\qquad F'=F+\xi G+\nu\delta+u_1,
              \qquad \mu\ne0,\qquad u_1,v_1\in V .
$$
Indeed the degree-twenty pivot is the difference of the two
monic products divided by its nonzero twentieth coefficient.
No change to any row above sixteen affects that coefficient.
The new $F'$ uses the new product plane, which gives the stated
general expression even if we ignore the relation between
$\xi$ and $\nu$. On rows $40,38,37,35$ the difference is
exactly $\xi G^2+\mu F\delta$. All other contributions have
degree at most 36, and at degree 36 are centered.

If $g$ is a quartic, $\delta$ has degree 16, and
$[\delta]=[D]+[g]$ with monic normalizations understood.
The agreement of the indicated four rows gives
$$
       [\delta]=2[G]-[F]=2[H],\qquad
                    [g]=[H]-[L] .
$$
Here $[F]=2[T]$, $[G]=[T]+[H]$ as in [SEVEN-ENDINGS](SEVEN-ENDINGS.md).
The polynomial $g$ cannot have the triple of $H/L$, since
that centered Laurent series of degree four has nonzero
residue $h$ and the triple determines the residue. This is
the first contradiction. For $g$ of degree at most two,
row 40 instead forces $\xi=0$ and rows 38,37 force $g$
constant. Absorb $Dg+v_*$ into the lower shifts.

It remains to treat $\delta=mX^3$ modulo $V$. Then agreement
through degree 27 gives zero in the rows 16 through 7 of
$$
 \frac F G(\mu mX^3+v_1)+(\nu mX^3+u_1)
                +\frac{(\mu mX^3+v_1)(\nu mX^3+u_1)}G .
$$
The ratio $F/G=L+c+O(X^{-2})$ by the same head identities.
Row 16 first removes the coefficient on $T$ in $v_1$.
The final fraction now has degree at most zero.
The product $(F/G)v_1$ has no row 7, since
$(F/G)H=T+cH+O(X^6)$ and the other products use $E$.
Nor does $u_1$ have that row. Row 7 is therefore $\mu m$,
forcing $m=0$. This proves the assertion, including changes in
all the permitted terminal operands and linear readouts.

## 5. Why changing both marks cannot keep the same divisor in general

Take a general original target $N_0$ with a genuine history-39
realization, with monic divisor $D$, and write
$Z=\pi_D N_0$. At this **same divisor** no nonzero
displacement $sX^3$ can be absorbed by history 39.
Here the assertion means that $N_0+sX^3$ cannot be another
output at that divisor, even allowing all other registers to
change. Limits of such programs with divisors converging to $D$
are included.

In fact $Z$ is general at a general 39 realization. In (5),
without the cubic displacement fixed, $Y$ ranges over the
dominant seven-product family and setting the outer readout
to zero gives $Z=Y$. Thus the rational map to $Z$ on the
irreducible 55-parameter chart is dominant. Any proper
exception on that chart is absent over a general $N_0$ by
generic finiteness. At $Z$ the coefficient $u$ of the octic
is determined by the divisor alone and the target,
$$
                       u=[Z]_2-3[D]_2 .
$$
Indeed $[Z]=4[H]+3[L]$ and $[D]=[H]+[L]$. This one coefficient
distinguishes all general unlabelled inverse sheets of the
seven-product problem. For clarity, their geometric monodromy
is $S_m$ by [TERMINAL-MONODROMY-44](TERMINAL-MONODROMY-44.md). Equality of any two such
coefficient functions on general sheets is invariant under
the monodromy, hence would force equality on all of them.
At the regular center $X^{44}+X^3$ the octic has nonzero sixth
coefficient. Multiplication of the inputs by a 41st root of
unity, with the degree adjustments, gives regular inverse
branches with different values of that coefficient and
unchanged output. These values persist over general nearby
complex targets. This excludes an identity. Equivalently,
at a general lower point the entire unlabelled solution
is recoverable from that one value.

Consequently the old six-product space $W$ is determined.
Moreover $X^3\notin\rho_D W$ generally. To see this, modulo
the residue of $V$ a product with data (2) is
$$
 abH^2+H\big((ar+bx)S+(al+by)X\big)+\Pi_6 .
$$
Here $HL$ is old, and the pure $E$ products reduce to
$\Pi_6$ by eliminating $H$. Reducing $H^2$ by $D$ gives
coefficient $h$ on $HX^3$ by dividing $H$ by $L+\ell$
with $\ell$ the $H$ coefficient of $D-T$. The remaining
term from this division is a product of two centered
quartics, hence in $\Pi_6$ modulo $H$. Thus (6) implies
that no nontrivial combination of the two mark residues
can reduce into $\Pi_6$ modulo the old residue. The old
residue is $E+\mathbb R H$ and does not contain $X^3$.
The open tests hold by §3 and hence on a general program.
Subtracting the two residues of $N_0$ and $N_0+sX^3$
gives the contradiction.

This argument also applies to limits. The outputs $\pi_{D_i}N_i$
tend to $Z$ if $D_i\to D$ and $N_i\to N_0+sX^3$. At a general
$Z$ the incidence of lower output with the ordinary register
spaces has finite fiber and admits only its ordinary branches
in the closure, by the dimension argument of [SYNTHESIS](SYNTHESIS.md) and
the same argument in DIVISION-WITH-RESIDUE §4. Hence the limit
uses that same $W$. The image $\rho_D W$ has rank seven by
(6), so the limiting residue is in this space as well.

There is also a quantitative consequence. For $N$ near $N_0$
and $D'$ near $D$, a history-39 output at $D'$ uses one of
the lower inverse sheets at $Z'=\pi_{D'}N$. It must be the
continuation of the old one, since $u$ distinguishes the
sheets. Let $W(Z')$ be its analytic old space. The map
$$
     (N,D')\longmapsto (I-\Pi_{\rho_{D'} W(Z')})\rho_{D'}N
$$
is analytic locally at the base point by constant rank, with
$\Pi$ denoting orthogonal projection. It vanishes at every
such genuine output. At $(N_0+sX^3,D)$ its norm equals
$|s|\operatorname{dist}(X^3,\rho_D W)$. A local Lipschitz
bound therefore gives a $c>0$ such that every sufficiently
close true pair $(N,D')$ satisfies
$$
          \|N-N_0-sX^3\|+\|D'-D\|\ \ge\ c|s|                       \tag{7}
$$
for sufficiently small $s$. All norms here are ordinary
coefficient norms. Pairs outside a fixed smaller neighborhood
satisfy the bound automatically after reducing the constants.

The argument excludes retention of the same divisor, including
branches with completely different marked products. It does not
exclude a moving divisor. In particular at a regular original
output there is a nearby genuine solution for small $s$ by
analytic inversion, and (7) forces the divisor to move at least
linearly. Neither the separate construction nor the one changed
product proves a comparison of the worst errors when divisors
can be reselected without restriction.

## 6. Audit

[The local replay](shared-division-replay.txt) starts from the original
SEED7 and SEED8 checks and runs [the additional interval tests](one_change.py).
The change in the degree-24 product is obtained by solving one
real rational equation on an interval with opposite endpoint limits.
Its free quartic correction is essential. The fixed-divisor
argument concerns all lower inverse sheets over a general quotient,
not an arbitrary change of divisor. It also uses the rank-seven
test at the limit, so it does not assume bounded coefficients on
a moving set of generators.
