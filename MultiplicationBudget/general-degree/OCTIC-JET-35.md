# Two singular weights and a primitive octic entry for every other weight

Use the C chart and the squares of [SQUARE-35](SQUARE-35.md) and [OCTIC-RECOVERY-35](OCTIC-RECOVERY-35.md).
For each fixed real or complex scalar $s$ consider the map
$$
       F_s=[Z(S/X^8)^{-s}]_{\ge3},\qquad Z=S(A+P)+Q,               \tag{1}
$$
in monic centered degree 32. The fractional power here and below
is the formal binomial expansion of a series starting with 1.
All maps involve only finitely many terms and are polynomial in
the coefficients and $s$. The 28 target coordinates are the
entries at $30,\ldots,3$. The logarithmic version of this map
is SQUARE-35 (6).

Use the 28 input coordinates
$$
\begin{gathered}
 H=X^8+uX^6+vX^5+H_4X^4+wX^3+H_2X^2+H_1X,\qquad
 L=X^4+dX^2+eX,\quad T=HL,\\
 S=H+\sigma,\quad \sigma\in E=\langle1,X,X^2,X^4\rangle,\qquad
 A=(T+a)(T+b),\quad a,b\in\langle H,X^4,X^2,X\rangle,\\
 P\in\langle T,H,X^4,X^2,X\rangle,\qquad Q\in\langle T,H,X^4\rangle .
\end{gathered}
$$
These are the usual centered C coordinates after ignoring the
three low readouts. Let $V=\langle E,H,T\rangle$ and
$V_5=V+\langle A\rangle$.

**Theorem.** The generic ranks are
$$
     26 \ (s=1),\qquad 27 \ (s=3),\qquad
     28 \ (\text{every other }s).
$$
For any fixed $s\ne1,3$, let $K$ be the rational function field
of the 28 outputs, over a characteristic-zero constant field
containing $s$. On every geometric generic inverse
$$
              K(u)=K(v)=K(S)=K(V)=K(V_5).                          \tag{2}
$$
These fields give all input coordinates up to exchange of the
two fifth inputs. The extension to the ordered input field has
degree two. Also the derivative of $u$ with respect to the last
output coefficient, holding all others fixed, is generically
nonzero. Thus the last coefficient cannot simply be omitted
from inverse recovery. The assertions apply separately at each
weight. The exceptional algebraic subsets in the source or
target are not required to be independent of $s$.

In particular take the degree-44 comparison
$$
                Y=[\sqrt{Z^3/S}]_+ .
$$
Then $[Y]_{\ge15}$ and $F_{1/3}$ are related by the invertible
triangular change
$$
       F_{1/3}=[X^{32}(Y/X^{44})^{2/3}]_{\ge3}.
$$
Its last derivative in row 15 is $2/3$. Consequently the
upper map to $Y_{\ge15}$ is dominant and generically finite,
with the primitive coordinates in (2). On the inverse branches
$u$ varies nontrivially with $Y_{15}$ alone. This statement
about the comparison does not assert that $Y$ is a genuine
seven-product output or that a common fifth space works in
such a realization. For the degree-56 comparison the analogous
variable upper cutoff is 27, since
$F_{1/2}=[X^{32}(N/X^{56})^{1/2}]_{\ge3}$ whenever
$N=Z^2/S+O(X^{26})$. The two cutoffs concern different maps.

## 1. One derivative calculation for the whole family

Write $\widehat S=S/X^8$. The differential in (1) is the
projection to rows $30,\ldots,3$ of
$\widehat S^{-s}(\delta Z-sZ\,\delta S/S)$.
Multiplication by $S\widehat S^s$ followed by projection to
$38,\ldots,11$ gives an invertible triangular change of rows.
In these rows take the square matrix with columns
$$
                    S\,\delta Z-sZ\,\delta S.                     \tag{3}
$$
Order the source coordinates by the six octic entries in
decreasing degree, then $d,e$, then the entries of $a,b$,
then those of $\sigma,P,Q$ in decreasing degree.

The exact check [octic_jet35.py](octic_jet35.py) uses SymPy
with assertions enabled. Use
$$
 \begin{gathered}
 H=X^8+X^6+2X^5-X^3+X^2,\qquad
 L=X^4+X^2-X,\quad S=H+2L+3X^2+X+2,\\
 b=(-2,0,1,-1),\qquad Q=(1,3,1),\\
 (a,P)=((1,1,1,0),(2,-1,0,1,-1))
       \quad\text{or}\quad ((2,-1,1,0),(1,3,2,-1,1)).
 \end{gathered}
$$
Vectors refer to the ordered bases above. For each of the
following tests take the determinant polynomial in $s$ at
both samples. The last column gives the monic gcd of these
two polynomials.
$$
\begin{array}{c|l|c}
  &\text{change in (3)}&\gcd\\\hline
 0&\text{none}&(s-3)(s-1)^2\\
 1&u\text{ column replaced by }S X^5&(s-3)(s-1)^3\\
 2&v\text{ column replaced by }S(X^6+3X^3)&(s-3)(s-1)^3\\
 3&u,v\text{ columns replaced by }S X^6,S X^3&(s-3)(s-1)^4\\
 4&u\text{ column replaced by }S X^3&(s-3)(s-1)^3
\end{array}
$$
Interpolation at $0,\ldots,7$ is exact because the varying
columns of (3) have rank at most seven, the dimension of
$\delta S$. The script also checks by rational root counting
that no first-sample polynomial vanishes on $[0,1/2]$,
and checks $s=1/3$ directly. At $s=1,3$ it exhibits minors
of orders 26 and 27, respectively, with determinants
$-4313088$ and $4937833619498571583488$.
See the [replay](octic-jet35-replay.txt).

For each fixed $s\ne1,3$, test 0 gives dominance and generic
finiteness. The other tests use Cramer's rule. In a target
direction $[\widehat S^{-s}D]_{\ge3}$ the last column to
insert is $SD$ in the transformed rows. Test 4 thus gives
the asserted nonzero derivative, since
$[\widehat S^{-s}X^3]_{\ge3}=X^3$.
A possibly different sample for each test is enough since
the source is irreducible. At all weights in $[0,1/2]$
the first sample alone works. This is uniform regularity
on one real source branch, without a global properness claim.

## 2. Recovering the octic

For clarity write $D_p$ for directional derivative on an
algebraic inverse branch with coefficients of the direction
$p$ frozen. As in [INVERSE-JET](INVERSE-JET.md) §1, the field of an inverse
coordinate is closed under each output derivation by separability.
The operation is on algebraic functions, not on the numerical
coordinate of an isolated point.

The three logarithmic drops at $2,3,5$ give
$$
             [F_s]=(3-s)[S]+2[L].
$$
Thus at known $u,v$ the quantities $d,e,w$ are known, and
$$
     w=uv+\frac{[F_s]_{\log,5}+2de}{3-s},\quad
     w_v=u-d,\qquad w_u=v-e.                                      \tag{4}
$$
Here the partial derivatives hold the output fixed.
Both $u,v$ have zero derivative in the effective directions
$D\in V+SV$, i.e. in $[\widehat S^{-s}D]_{\ge3}$,
by varying $P,Q$ with the earlier data fixed.
The three omitted $Q$ directions are immaterial. In
particular the $X^4$ direction is free.

Take $D=S$, so the actual direction is
$[X^8\widehat S^{1-s}]_{\ge3}$. Modulo $X^4$ it is
$$
 X^8+(1-s)\big(u X^6+v X^5+(w-suv)X^3\big).
$$
Given $u$, the equation that this direction kills $u$ is
affine in $v$ by (4). The coefficient of $v$, apart from the
factor $1-s$, is precisely the derivative in the direction
$$
        [\widehat S^{-s}(X^5+(u-d)X^3)]_{\ge3}.
$$
The corresponding formula with $u,v$ interchanged uses
$X^6+(v-e)X^3$ modulo the free fourth entry.
At the samples $u=d$ and $v-e=3$. Tests 1 and 2 therefore
show these coefficients are generically nonzero.
This proves $K(u)=K(v)$.

Now use $D=SX,SX^2$. The equations that both directions
kill both $u,v$ are affine linear in $S_4,S_2,S_1$.
In fact for any $\Delta$ on $X^4,X^2,X$, the changes in the
directions are exactly
$$
            (1-s)[\widehat S^{-s}X^i\Delta]_{\ge3},
                    \qquad i=1,2 .
$$
All higher terms in the binomial expansion have order at
most two. The constant of $S$ is invisible.
On the effective directions $X^6,X^5,X^3$ the two derivative
rows have rank two by test 3. Their kernel contains
$R=r_6X^6+r_5X^5+r_3X^3$ of OCTIC-RECOVERY-35 (6), since
$R\in V+SV$. Generically $r_6r_5\ne0$ (both samples give
$(-5,7,4)$). But $X\Delta$ has zero sixth entry and
$X^2\Delta$ has zero fifth entry, modulo the free entries.
They can both be in that kernel only for $\Delta=0$.
This recovers all three unknowns over $K(u)$.

To get $S_0$ form
$$
                J=[F_s\widehat S^s/S]_+ .
$$
It is $[Z/S]_+$ at an actual inverse. The recovery of $V$
by OCTIC-RECOVERY-35 (8) is independent of the constant
because changing it affects $J$ only in degrees at most 16
with missing degree 15. Thus the constant-free representative
$H$ with $HL\in V$ is known, using $h\ne0$.
As in (17) there, $\mathrm{res}(J/H)$ is affine in the
trial constant, with slope
$$
                 (s-1)\mathrm{res}(T^2/(HS)).
$$
Differentiate the displayed expression for $J$. The second
derivative has zero residue by centering, and the first
derivative can be evaluated at the true constant, where
$J\equiv A\bmod V$. The residue in the slope is 19 at
both samples. This gives $S_0$ over $K(u)$, and then
$V,V_5$ are known by (8) there. The converse inclusions in
(2) follow from the fact that $u$ is intrinsic to any of
these spaces or to $S$.

The monic product representing $J\bmod V$ is unique up to
the two ordered inputs on the generic incidence. Indeed the
cross part gives their sum modulo constants. The difference
has its first coordinate determined up to sign, then both
lower linear entries are fixed, and the fourth and fifth
square coordinates recover the quartic entry uniquely when
$\Delta\ne0$ in the notation of [PENCIL-44](PENCIL-44.md) §3. These guards
hold for generic inputs and are nonempty already at the
first sample. The chosen representatives have zero constants.
Finally the eight coordinates of $P,Q$ are uniquely recovered
from $Z-SA\bmod\Pi_2$ by the independent columns of
SQUARE-35 §2. The two orderings are genuinely different and
the order exchange preserves the map. This proves degree
two over (2). A real value of a primitive coordinate may still
give only a conjugate pair of fifth inputs. The real square
test is indispensable.

## 3. The two exceptional ranks

At $s=3$, the three logarithmic drops equal $2[L]$.
In particular the fifth drop is minus one half the product
of the second and third logarithmic drops. This specifies an
irreducible hypersurface. The nonzero order-27 minor of §1
gives equality of the **Zariski closure** with that hypersurface,
and local relative real interior. It does not prove that
every real point of the hypersurface occurs.

At $s=1$ one has
$$
         F_1=X^8(A+P)+[X^8Q/S]_{\ge3}.
$$
Its seventh coefficient vanishes and $U=[F_1/X^8]_+$
belongs to $A+V$. The latter family of centered monic
twenty-fours has at most $8+8+6=22$ parameters. Thus the
rank is at most $22+4=26$, attained by the sample. The
last four entries at $6,5,4,3$ are genuinely free over
**each** fixed $V,A,U$ with $h\ne0$.

To verify this, write $Q=\gamma T+q_H H+q_4X^4$ and take
an arbitrary $\gamma\ne0$. Put $\epsilon=(U-A)(0)$ and
$$
 P=(U-A)-\epsilon-\gamma L,\qquad q_H=\epsilon+\gamma\sigma_4 .
$$
Then
$$
 Q-S(\gamma L+\epsilon)
       =q_4X^4-\gamma(\sigma L-\sigma_4 H)-\epsilon\sigma.
$$
The right side has degree at most six. Its entries at
$6,5,3$ are the invertible linear image of
$-\gamma(\sigma_4,\sigma_2,\sigma_1)$ by the matrix of
OCTIC-RECOVERY-35 (9). The fourth entry has an additional
unit pivot $q_4$. Division by $S$ and multiplication by $X^8$
is triangular in these four entries, with the changes
determined only by $S_6,S_5$ which are already fixed.
Therefore every real prescription is attained, with
$\gamma$ and $\sigma_0$ arbitrary. Conversely on
$\gamma\ne0$ these are exactly the two free parameters at
fixed $V,A,U$. This explains the loss of **two**, not just
one, dimensions and describes the general two-dimensional
fiber up to the finitely many fifth-stage data and input
orders. Finiteness of these data follows from equality in
the 22-parameter bound forced by rank 26.

All rank and field assertions here are generic conclusions
for the displayed source. In particular at $s=1/3$ neither
a statement about a prescribed exceptional fiber nor one
about the existence of a positive real inverse follows
from the algebraic field computation.
