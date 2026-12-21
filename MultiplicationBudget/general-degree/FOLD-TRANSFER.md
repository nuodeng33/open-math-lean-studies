# Transferring critical data between 32 and 44

Use the centered monic [six-product C and seven-product charts](CUBIC-LINE.md).
We compare genuine real programs at critical points, using the **same**
four-product prefix and one of the two actual fifth products.
The targets are allowed to differ. A conormal is a nonzero left
kernel vector of the coefficient differential, acting on coefficient
changes. At a fold transverse to the cubic normalize its cubic
entry to one. "Through $j$" means equality on $\Pi_j$, including
the $j$-th coefficient.

**Theorem.** At a general real source point of the [horizontal critical
divisor at 44](CRITICAL-WALLS.md#3-the-unique-horizontal-divisor)
one can transfer either real marking to degree 32 as follows.

| Data retained in C | Matched conormal | First forced mismatch |
|---|---:|---:|
| Prefix, marked inputs and projective functional on the product space in §1 | through 13 | 14 |
| Prefix and marked inputs | through 14 | 15 |

For any prescribed final old readout in C the solution of the stationary
equations with these data is unique. It is an ordinary fold for
general readout. The construction is by linear equations. In the
second row the same calculation gives a birational parameterization
of the ordered C critical divisor by prefix, marked inputs, the
eight free low normal entries and two final readouts, modulo the
four free output coefficients.

The direction of the locally missing side can be chosen independently
for the two markings, even among lower targets **simultaneously**
regular in A, B and C at other inputs. See [the sign and cusp
theorem](FOLD-SIDES.md). Conversely, every general C fold has
real upper folds keeping its marked projective functional, including
upper targets with other regular real programs. In that direction
we do not assert matching all 13 low rows for every real input.
The low matching maps are submersive locally at general data.

Thus we obtain transfers of genuine stationary data in both
directions. A proof of propagation of an **open gap** must still
address the other inverse points and their limits.

## 1. The normal on the space of products

Take
$$
 E=\langle1,X,X^2,X^4\rangle,\quad
 L=X^4+dX^2+eX,\quad T=HL,\quad V_8=E+\langle H\rangle,\quad
 V=V_8+\langle T\rangle ,
$$
where $H$ is centered monic of degree eight with constant zero.
Use $+$ on a space to remove constants. Require
$h=\operatorname{res}(H/L)\ne0$ with residue at $X^{-1}$.
By [the product-space calculation](PENCIL-44.md) we have
$$
 S=V^2\cap\Pi_{20}=\Pi_6+H\Pi_6+\langle H^2,HT\rangle,
 \qquad \dim S=16,\qquad V^2=S+\langle T^2\rangle .
$$
Superscript 2 denotes the linear span of products. Write
$Y=FG+w$, where $F,G$ have degrees 24 and 20 and $w\in V$.
The two actual products of monic twelves at the fifth and sixth gates
are $P_i=A_i B_i$, with $A_i,B_i\in T+V_8^+$.
Modulo $V$,
$$
           P_i=F+\ell_i G,\qquad \ell_{1,2}=-z_{24}\pm2t,\quad
                            0<t=\sqrt{\kappa}.
$$
Extend the upper conormal $k$ through degree 48 by setting its
entries at $43,45,46,47$ to zero and using $k(Y)=k(F^2)=0$ to
fix entries 44 and 48.

The variations in $F,G$ and the readout give
$k(V)=k(FV)=k(GV)=k(G^2)=0$. In particular $k(FG)=0$ after
extension. For $i\ne j$ set
$$
       \mu_i(U)=k((F-\ell_jG)U),\qquad S=V^2\cap\Pi_{20}.
$$
Then $\mu_i$ annihilates $V$, both marked products and $G$.
The product identities use the extension at degree 48. For $U\in S$ only the extension to 44 is needed.

Hold the prefix fixed and vary either operand of $P_i$ by an arbitrary
element of $V_8^+$ with $P_j$ fixed. These are genuine source
variations in the ordered chart. Indeed the half sum and half
difference of each input pair recover the polar data using the
nonzero spacing, itself recovered by the degree-20 difference of the
marked products. Differentiating both marked identities gives
$$
 \delta G=\delta P_i/(\ell_i-\ell_j)\bmod(V+\langle G\rangle),
 \qquad \delta F=-\ell_j\delta G\bmod(V+\langle G\rangle).
$$
The derivatives of the positions need not vanish. It follows that
$\mu_i(\delta P_i)=0$. This gives the eight derivative annihilations.
The directions with the constant and T follow from the old space and
$\mu_i(P_i)=0$.

For $P=P_i=AB$ define
$$
         B_P=V+A V_8^++B V_8^+\subset S,\qquad
         J_P=\{\psi\in S^*:\psi(B_P)=0\}.
$$
At general data $\dim B_P=14$, $X^3,X^5$ complement it, and
$G\notin B_P$. Thus the line $\mathbb R\mu_i$ in $J_P$ is
exactly the annihilator of $G$ in this two-dimensional space.
The line can be read from just the prefix and the **two** marks.
Indeed $G$ modulo $V$ is a nonzero multiple of $P_j-P_i$.
The required rank and nonzero restrictions are verified in §6.

## 2. A linear lower inverse with a marked normal

For either marking suppress i and use the lower ordered C coordinates
$$
                 Z=(P+u)D+w',\qquad D\in H+E,\quad u\in V^+,
                 \quad w'\in V .
$$
Look for a conormal $\nu$ in rows $0,\ldots,30$ with
$$
 \nu_{\le13}=k_{\le13},\qquad \nu(P)=0,\qquad
                    \nu(DU)=a\mu(U)\quad(U\in S).
$$
Here $\nu(V)=0$ follows already from the common low entries.

The three conditions $k(DE^+)=0$ determine $D-H$ apart from its
constant, by a nonsingular three by three matrix. Then
$k(DX^j)=a\mu(X^j)$ at $j=3,5$ determine the constant and a.
Both marking choices give the same three nonconstant corrections.
The next equation forces
$$
                 k_{14}-\nu_{14}=k(DX^6)-a\mu(X^6).
$$
Thus extension of the common portion through degree 14 fails
generically. This refers to the listed conormal matching conditions.

The independent DS rows above 13 have pivots
$14,16,\ldots,22,24,28$. After reducing P by DH, its quotient is
in $\langle H,X^6,\ldots,1\rangle$ because it is a centered monic
octic. Consequently the only new pivot needed to fix $\nu_{\le22}$
is the degree-15 coefficient of the remainder. It is the common
scalar
$$
 \operatorname{res}\frac{P}{DH}
       =-\operatorname{res}\frac{(D-H)L^2}{H}=-\sigma .
$$
To see this, write $P=(HL+U)(HL+U')$ with $U,U'\in V_8^+$.
The term $UU'/(DH)$ has degree at most zero and no residue.
Terms $LU/D$ have zero residue by replacing H by D modulo E,
then using the same centered degree-zero observation. The remaining
term $HL^2/D=L^2-(D-H)L^2/D$ gives the formula, since changing D
to H in the last denominator costs only a term of degree at most
zero with no residue. In particular the scalar does not depend on
the constant correction. It is nonzero in the witness. Thus the
space of remaining choices is affine of dimension six, with changes
supported at degrees at least 23.

After applying $\nu$, the eight lower marked-input derivatives vanish by §1, the five inner correction
derivatives by $\mu(V)=0$, the six terminal readout derivatives
by $\nu(V)=0$, and the constant derivative of D by $\nu(P)=0$.
The remaining equations are the eight prefix derivatives and the
three nonconstant D derivatives. They are affine in the six free
conormal entries and the five inner coordinates jointly. Any product
between changes of these two variable groups vanishes since the
derivatives of $Du$ have degree at most 20. A chosen $w'$ only
enters the constant terms, with degree at most 12. The witness proves
a generically invertible eleven by eleven matrix.

Here and below the conclusion for every $w'$ concerns the unique
stationary pair of source data and normalized conormal. The rank
and fold tests are additional open conditions. The witness verifies
them at $w'=T+H$ for both markings.

## 3. Matching the extra coefficient and parameterizing C

Write $P=(M+N)(M-N)$ using the mean and half-difference of the two inputs.
For any C conormal the functional
$\psi(U)=\nu(DU)$ annihilates $B_P$. Indeed the marked input
differentials give the last two sets of columns. The inner correction
directions give $D V^+$, and $\nu(D)=0$ follows from $D\in V$.
These are necessary conditions. Thus the remaining choice
of $\psi$ has two coordinates. The earlier matched value
$\psi=a\mu_i$ amounts to also imposing $\psi(G)=0$, since
$\mu_i(G)=0$ and generically $G\notin B_P$.

For the unrestrained problem use any basis of $B_P^\perp$ in $S^*$.
The six equations
$$
          k(DX^j)=\psi(X^j),\qquad j=4,2,1,3,5,6
$$
are linear in the four entries of $D-H$ and the two basis coefficients.
Their determinant is generically nonzero. All equations for the
remaining entries of $\nu$ follow exactly as in §2,
using $\psi$ in place of $a\mu_i$. The row at 14 now agrees by the
sixth equation, and the entry at 15 is determined by $\nu(P)=0$
with pivot $-\sigma$. In particular it does not depend on $w'$.
The final eleven by eleven solve is again generically nonsingular.
Because every step is forced by the conormal conditions, the
nonzero degree-15 discrepancies below rule out all further matching
with these marked data, including after changing $w'$.

**Intrinsic coordinates.**

The construction needs only the 15 entries $\lambda=k_{\le14}$.
Starting with an arbitrary generic prefix and marked fifth product,
choose any general $\lambda$ with $\lambda(V)=0$ and $\lambda_3=1$.
Replace k by $\lambda$ in the six equations, using the dual basis
of $X^3,X^5$ modulo $B_P$. This uses neither an upper program nor
a choice of G. Use the same recovery and a general terminal readout.
The independent nonvanishing checks apply on a nonempty open set
of this rational parameter space by the very same witness.

Modulo E this gives
$$
                8+8+(15-6-1)+2=26
$$
parameters. The first two groups are the prefix and the marked inputs,
the third gives the normalized low conormal, and the last two are
the terminal T,H readouts. At a corank-one critical point the inverse
map reads off the first two groups and the readouts, then takes
the normalized left kernel of the differential. In particular this
is a birational chart of the critical source meeting the given open
conditions. Using the irreducibility of the ordered C critical source
in [J44AB](../degree32/function-field-abc/J44AB/README.md) gives the generic divisor in those ordered coordinates.
The change between the raw ordered chart and these coordinates is
invertible on the nonzero prefix guard. Indeed, from the prefix
space and the reduced twelve, the positive quotient by the octic
recovers L, then multiplication by L modulo $V_8$ recovers the three
free octic entries with determinant $\pm h$. For the last gates,
writing $D=H+e$, shift N by a constant to make it a multiple of D
plus $E^+$ and absorb the square change into $V_8$. Shift M by
half the inner T coefficient to absorb that T term. Decompose the
outer readout into M, D and E, moving the D term to the inner
constant. These triangular changes reverse by removing the two
constants and using the T and D coefficients in the opposite order.

To see necessity of the row-15 obstruction even with a different
readout, the first six equations are forced at **any** lower
stationary point with the same prefix, the specified marked
input pair and the prescribed conormal through 14. They fix $D$
and $\psi$. Reduction of $P$ modulo $DH$ then fixes $\nu_{15}$
before the final eleven equations use $w'$.

## 4. A reverse real construction retaining the marked functional

Take a general real C fold with its marked factors $A,B$ and
$\psi(U)=\nu(DU)$ on $S$. We keep its ray up to nonzero real
multiples, writing $[\psi]\in\mathbb P(J_P)$. Among the available
second products $Q=(A+u)(B+v)$ with $u,v\in V_8^+$ the necessary
constraint is
$$
               \psi(Q-P)=\psi(uv)=0.                               \tag{1}
$$
It is one **bilinear** equation. Its matrix generically has rank
three. The difference $A-B$ is in its radical by the definition
of $J_P$ and a rank-three witness is in §6. In particular the
equation is irreducible, with a dense rational open set obtained
by fixing $u$ and solving one linear equation for $v$.

Here is the genericity argument. Over a general first mark the
rational map $Q\mapsto[\psi]$ taking the annihilator of
$B_P+\langle Q-P\rangle$ dominates the projective line. The
two bilinear forms from a basis of $J_P$ are independent. Indeed
a functional on $S$ annihilating their arguments $V_8^+ V_8^+$
as well as $B_P$ also annihilates $TV_8^+$, and these spaces
span $S$. The converse parameterization of the incidence by
a general $[\psi]$ and (1) therefore has dense real choices
of $Q$. We may require $Q-P\notin B_P$ and $[X^{20}]\,(Q-P)\ne0$,
open conditions witnessed in §6. The required generality of the
C functional also follows directly from the first construction.
Prescribe a general $[\psi]\in\mathbb P(J_P)$ and seven free
entries of a normalized conormal on $\Pi_{13}$ annihilating $V$.
Use a representative of $[\psi]$ in place of $\mu$ in §2.
This gives a second birational chart of the same C critical
source. The inverse recovers the projective functional as
$[\nu(D\,\cdot)]$ and the other seven entries directly. The witness
again verifies the open conditions.

Thus we may take a general ordered upper pair with precisely the
required projective functional. The remaining seven-product data
before the last readout can be chosen generally. Use readout
$rH+sT$ in addition to the four free coefficients. By
[the readout determinant](CRITICAL-WALLS.md#3-the-unique-horizontal-divisor)
its critical equation has the form
$$
               a(s)r^2+b(s)r+c(s)=0
$$
with $a$ affine of nonzero slope. For every sufficiently large
$|r|$ it has a real analytic solution $s$ tending to the root of
$a$, by dividing by $r^2$. On a general readout plane the excluded
points of the horizontal critical curve are finite, so this gives
ordinary real folds with the required functional at all sufficiently
large $|r|$. This use of a general plane is justified by first
choosing a general pair of marks as above. In particular the
statement holds off a proper algebraic exception in the joint
lower data, since on the rational parameterization of (1) any
further proper polynomial exclusions can be avoided generically
in the extra variables.

**These upper folds have actual regular competitors.** Dilate by
$R=|r|^{1/36}$, using $R^{-44}Y(RX)$. Since $s$ stays bounded,
the two limits are $X^{44}\pm X^8$. The
[integer and reverse interval checks](octic_competition.py)
at those two polynomials give actual regular inverses with
$H_6<-1/2$. By local inversion they work for the normalized
targets on both tails. Their restored octic coefficient grows
in magnitude like $R^2$, whereas the original $H$ is fixed.
Thus even the third spaces are distinct. In particular every
general C fold transfers this part of its data to the **interior**
of the actual seven-product image, including an open neighborhood
on the locally missing side of the selected seven-product fold.

## 5. The matched normal entries really vary

On the horizontal divisor fix a general prefix and ordered pair of
marks. Vary upper coordinates 24 through 38 only. These are 15
entries, excluding the four free outputs. Staying on the fold
costs one equation. The normalized $k$ varies in rank
$$
                7,\quad 8,\quad 14
       \qquad\text{through entries }13,\quad14,\quad21
$$
respectively. Indeed with $J$ the full upper differential the
linearized equations at a fold are
$$
        \delta k\,J+k\,D^2\Phi[\delta z,\cdot]=0,\qquad
                  \delta k_3=0.                                   \tag{2}
$$
Multiplication on the right by the kernel vector shows precisely
the tangent condition for remaining on the critical divisor.
At fixed prefix the upper bounds for the first two ranks come
from $k(V)=0$, $k_3=1$, and the last is the domain dimension.
All are attained at the witness. For the first two projections
the varying normal entries can therefore be prescribed on a real
neighborhood, while holding the two marks fixed. In the first
construction the additional projective coordinate is supplied
by varying the second mark as in §4. Together with free lower
readouts and a moving first mark and prefix this gives local
submersions to the C critical source in both constructions.
It proves no global real surjectivity of these submersions.

## 6. Exact verification

Run the scripts in [the replay](fold-transfer-replay.txt) with
assertions enabled. [The first check](fold_transfer.py) uses
the expanded polynomial chart. The [second](fold_direct.py)
uses signed spacing and two actual products, computing the
full coefficient derivatives independently over $\mathbb F_{1009}$.
Use seed 1 of `newpoint(43)` with $\kappa=4$ and the increment
839 in slot 38, giving slot 324. In the squared-spacing
coordinates the determinant along the increment is
$962+261s+640s^2$. It has the specified simple root, with
upper rank 42 and nonzero kernel second derivative. The signed
chart uses determinant $821+35s+542s^2$ because $2t=4$ at the sample.
The differing formulas yield the same normalized $k$ and the
same lower data.

| Quantity modulo 1009 | First mark | Second mark |
|---|---:|---:|
| Position | 725 | 717 |
| Three nonconstant corrections of $D$ | 246,731,307 | 246,731,307 |
| Common $\sigma$ | 666 | 666 |
| Five-row determinant | 823 | 780 |
| Six-row determinant | 835 | 673 |
| Constant in $D$, five then six rows | 712,444 | 123,676 |
| Eleven-row determinant with five initial rows | 929 | 994 |
| Eleven-row determinant with six initial rows | 504 | 330 |
| $k_{14},\nu_{14}$ with five rows | 692,891 | 692,179 |
| $k_{15},\nu_{15}$ with six rows | 209,712 | 209,560 |

The normalizations for the six-row test use the basis in
`fold_direct.py`. Its second basis vector evaluates to one on
$G$. The first script also checks (2) by adjoining the fifteen
second-derivative columns to the transpose with the cubic
column removed. The matrix has rank 43. The nullspace projects
to the asserted three ranks.

The simple determinant root lifts to characteristic zero by
Hensel's lemma with the other entries fixed. Nonzero tests
persist there. It is on the horizontal component since the
readout derivative is nonzero. [Absolute irreducibility over
the field of fixed coordinates](CRITICAL-WALLS.md#3-the-unique-horizontal-divisor)
applies even after adjoining the signed spacing. This proves
the generic assertions, including for both labels. The ordinary
real locus with positive squared spacing is Zariski dense there
by the real readout branches of §4 for unrestricted general marks.

For the octic centers of §4, the script uses the same forward
and reverse routines as [the cubic test](CUBIC-LINE.md), changing
the two residual rows. The forward maximum-norm boxes have radius
$2^{-40}$ and bounds $2^{-145},1/4$ on preconditioned correction
and derivative defect. The reverse check expands the actual
two real products, with radius $2^{-64}$ and bounds
$2^{-145},2^{-18}$. Both use squared spacing greater than three.
Only these real interval checks prove the two particular
neighborhoods, independently of the finite-field genericity tests.
