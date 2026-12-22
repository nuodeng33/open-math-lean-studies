# A change from eight to nine real positions with no exact mark

For centered monic $Y=X^{44}+\sum_{i=0}^{42}Y_iX^i$ let
$M_Y=\max(1,\max_i|Y_i|)$. For a weak factorization $Y=FG+W$
let $(k,e)$ count distinct real positions correctable by $HX$ and
those already exact, as in [POSITION-COUNTS](POSITION-COUNTS.md).
The weak problem only requires that $F,G$ lie in the **span** of
products from the four-product space. This does not give a
seven-product program until there are two distinct exact positions.

**Theorem.** For every such real target and every prescribed octic
coefficient $u=H_6$ with $|u|\ge 2^{312}M_Y$, all nineteen possibilities
$$
  (k,0)\quad (0\le k\le9),\qquad (k,1)\quad (1\le k\le9)
$$
occur for **each** sign of $h=\operatorname{res}(H/L)$. These give
at least 38 different weak data at this same $u$. For $u<0$ the ten
zero-mark cases and the case $(2,1)$ can even be chosen with the same
first three products and the same quartic $L$ at each chosen sign.
Their fourth spaces are pairwise distinct.

On the negative tail there is also a regular real curve of weak
data over the fixed $Y,u$ along which $k$ changes from eight to nine
while $e=0$ throughout. All nine algebraic roots of the position
polynomial remain real and simple. One new input difference enters
from infinity. This illustrates the real sign test in
[RAY-ESCAPE-7 §10](RAY-ESCAPE-7.md).

For a general target there are at most finitely many genuine
programs in the normalized coordinates of [SEVEN-FLAG](SEVEN-FLAG.md).
Thus past a possibly larger target-dependent threshold there cannot
be two exact positions at that $u$. On the other hand in the two
open neighborhoods in POSITION-COUNTS, the **same target** exhibits
all 27 possibilities with $0\le e\le\min(2,k)$ and $0\le k\le9$
as one varies the weak data. The fixed-$u$ statement above only
concerns $e\le1$.

## 1. Upper rows and the position polynomial

Write
$$
\begin{gathered}
 Q=X^4,\quad S=X^2,\qquad
 H=X^8+uX^6+vX^5+wX^3+h_4Q+h_2S+h_1X,\qquad
 L=Q+dS+e_0X,\quad T=HL,\\
 E=\langle Q,S,X,1\rangle,\quad V=(T,H,Q,S,X,1),
 \quad U=(H,L,S,X),\\
 U_1=u-2d,\quad V_1=v-2e_0,\quad
 h=w-ue_0-vd+2de_0,\qquad j=U_1V_1-2h .
\end{gathered}
$$
The three leading identities of [SEVEN-CIRCLE](SEVEN-CIRCLE.md) are
$$
  4u+3d=Y_{42},\qquad 4v+3e_0=Y_{41},\qquad
  4(w-uv)-3de_0=Y_{39}-Y_{42}Y_{41}.
$$
Thus for fixed $Y,u,v$, the coefficients $w,d,e_0$ are fixed too.
Every such $H$ differs from $X^8+uX^6+vX^5+wX^3$ by an element of
$E$. Use one three-product program for this common space as in
[SEVEN-FLAG §2](SEVEN-FLAG.md), then freely choose the representative
$H$ and form $HL$.

When $h\ne0$, different $h_4$ give different fourth spaces. Indeed
if two choices differ by $D=r_4Q+r_2S+r_1X$, equality of the spaces
requires $DL-r_4H\in E$. Rows six and five force
$r_2=(u-d)r_4,\ r_1=(v-e_0)r_4$. Row three now gives $-hr_4=0$.

Use the six lower classes $\mathcal B=(H^2,HS,HX,LS,LX,X^3)$
of [PENCIL-44](PENCIL-44.md). In the weak model write
$$
 F=T^2+TP+[M]+f,\quad G=TR+[N]+g,\quad
 P,R\in\langle U\rangle,\quad R_H=1,\quad f,g,W\in\langle V\rangle .
$$
Brackets mean coordinates in $\mathcal B$. Write $q$ for the square
map of [ONE-SPECTRUM](ONE-SPECTRUM.md) with its structure constants
there equal to $U_1,V_1,h$ here, and set
$$
 (p,a,b,c,d_1,e_1)=q(P+\ell R)-4(M+\ell N).
$$
The script excludes a position at infinity by the five-column test
of ONE-SPECTRUM for $R,N$. At finite positions let $D,A,B,\mathcal W$
denote $\mathcal D,A,B,W$ of that note. With the sign convention
$F+\ell G=\text{product}+\mu HX\bmod V$, the required square
entry is $b+4\mu$. At a real root of $D$ with $paA\ne0$ a real lift
exists exactly for $p>0$ and it is exact exactly when $\mathcal W=0$.

## 2. The crossing over a fixed target

First normalize to $\|Y-X^{44}\|_\infty\le2^{-300}$ and $u=-3/4$.
Use $v$ as the remaining head parameter, with 43 additional variables
$z$. Let $\Phi$ be the 43 lower output rows. Solve
$$
      \Phi(v,z)=Y_{\le42},\qquad p(\ell)=d_1(\ell)=0
$$
in the 45 variables $v,z,\ell$. Let $J$ be the derivative of $\Phi$
in $z$, and $J_*$ the derivative of the displayed system in that order.
The certificate below gives both determinants nonzero, nine distinct
simple real roots of $D$, and a distinguished root $\ell_*$ at the
common zero. At $X^{44}$ these values are approximately
$v_*=0.4313841197,\ \ell_*=0.2733524826$. The other eight roots
have $p>0$. All nine have $aA\mathcal W\ne0$, and the distinguished
one has $b\ne0$. The ordinary prefix conditions $U_1V_1hj\ne0$
and simplicity of the two roots of $p$ also hold.

In the fixed-$Y$ solution $z=z(v)$ follow the distinguished root
of $D$ as $\ell(v)$. The polynomial identity
$D|_{p=0}=a^4j d_1$ shows that at the crossing
$dD=a^4j\, d(d_1)+C\,dp$ for some scalar $C$. By implicit
differentiation,
$$
 \frac{d}{dv}p(\ell(v),v)\bigg|_{v_*}
 =-\frac{a^4 j\det J_*}{\det J\,D_\ell}\in(1.59,1.60).
$$
Indeed after eliminating $z$ the determinant of $(p,d_1)$ in
$(v,\ell)$ equals $-\det J_*/\det J$, the minus sign coming
from moving the first column past 43 others.

At the crossing $r^2=p=0$ is incompatible with $2rx=a\ne0$.
Just below it this root has $p<0$. Just above, take
$$
 r=\sqrt p,\qquad s=-rB/A,\qquad x=a/(2r),\qquad
 y=(e_1+hs^2)/(2x),\qquad \mu=(2ry-b)/4 .
$$
In particular $|x|$ grows like a nonzero constant times
$(v-v_*)^{-1/2}$ and $\mu$ tends to $-b(\ell_*)/4\ne0$. The other
eight lifts persist with nonzero corrections. Thus the new position
is not an exact one. This is an actual change at constant target
without a collision of roots of $D$.

## 3. Coexistence and the certificates

All the tests below use interval arithmetic with assertions enabled
and initial numerators over $10^{15}$. The weak coordinates starting
at index zero are
$$
\begin{array}{c|l}
0,\ldots,7 & u,v,w,h_4,h_2,h_1,d,e_0\\
8,\ldots,13 & W\text{ in }V\\
14,\ldots,17 & P\text{ in }U\\
18,\ldots,20 & R-H\text{ in }(L,S,X)\\
21,\ldots,32 & M,N\text{ in }\mathcal B\\
33,\ldots,44 & f,g\text{ in }V .
\end{array}
$$
Append $\ell$ for the crossing only. In every test eight Newton steps
propose a center $z_0$. For each square system $f_*$ with target
$X^{44}$, one fixed matrix $C$ for that box and radius $\rho$, the
bounds are
$$
 \|Cf_*(z_0)\|_\infty<\rho/16,\qquad
 \|I-CDf_*\|_\infty<1/4,\qquad \|C\|_\infty<2^b .
$$
The first and second tests include the full indicated range of
uncertain head inputs. A target variation of radius $\epsilon$
adds at most $2^b\epsilon$ to the first bound. In each row below
$\rho/16+2^b\epsilon+\rho/4<\rho$. This proves existence, uniqueness
in the indicated box and regularity for every allowed input. The
disk and nonvanishing tests of ONE-SPECTRUM are on whole parameter
boxes, with the $p=0$ exception treated in §2. In all unmarked
cases $\mathcal W$ is nonzero on every disk.

| System | Dimension | $\rho$ | $b$ | $\epsilon$ |
| --- | ---: | ---: | ---: | ---: |
| Crossing | 45 | $2^{-270}$ | 25 | $2^{-300}$ |
| Other negative-head data | 43 | $2^{-180}$ | 25 | $2^{-300}$ |
| Positive-head data | 43 | $2^{-220}$ | 30 | $2^{-300}$ |
| Shared three products, one mark | 43 | $2^{-280}$ | 25 | $2^{-310}$ |
| Shared three products, no marks | 43 | $2^{-180}$ | 25 | $2^{-310}$ |

The [first script](weak_wall.py) at 600 bits uses the
[crossing data](weak-wall-seeds.json) and [positive data](weak-positive-seeds.json).
The last negative-head entry is the crossing. The other nine entries
fix $u=-3/4$ and accept **every** $v$ in the enclosing interval
for $v_*$ enlarged by $2^{-255}$ on both sides. They give
$k=0,\ldots,7,9$, all with $h<0$ and distinct $h_4$, also distinct
from the crossing. Just below $v_*$ all ten counts occur on ordinary
pencils at the same pair $u,v$ by §2. The positive data fix their
own $0<u<2$ and $v$, giving every $k=0,\ldots,9$ with $h>0$.
See the [replay](weak-wall-replay.txt).

The [second script](shared_positions.py) at 650 bits uses
[eleven entries](shared-positions.json). The last entry is
a single-mark system in the coordinate order of ONE-SPECTRUM
with $d=1$. It has $(k,e)=(2,1)$ and $h<0$. The boxes for *both*
of its outputs $H_6,H_5$ are passed as inputs to ten other weak
solves with $(k,e)=(0,0),\ldots,(9,0)$. Their first two seed
coordinates are ignored. This proves common **exact** heads even
though the head values need not be rational. All eleven intervals
for $h_4$ are disjoint. At the monomial the common head is
approximately $(-0.75,0.42549547)$. See the
[replay](shared-positions-replay.txt). These eleven choices share
the three gates and $L$ by §1.

An [independent check](weak_wall_check.py) repeats the five rows at
940 bits. It forms both weak factors by direct multiplication and
reads $d_1$ from degree five after subtracting the octic multiple from
the square of the lower input sum. Four-step differences are exact
since each separate input has degree at most four. This check projects
the product classes at $-1,0,1$ in the seventeen-column basis and uses
Sylvester determinants and real Sturm–Tarski queries from the independent
[one-mark check](onespectrum_check.py). At the crossing, divide $D$
by the known linear factor $\ell-\ell_*$ before counting signs of
$p$ on the remaining eight roots. For the slope solve the fixed-target
tangent equations with $dv=1$ and evaluate the resulting two-row
determinant directly. See the [second replay](weak-wall-check-replay.txt).

## 4. Arbitrary targets and prescribed heads

For the first three rows of the table take the normalized positive
or negative head $u_*$ of the chosen row and $s=\sqrt{u_*/u}$.
Then $s^{44}Y(X/s)$ is within $M_Ys^2\le 2^{-311}$ of $X^{44}$.
Restore the original scale as in ONE-SPECTRUM. This preserves $k,e$,
signs and the crossing, with the derivative inequality of §2 stated
in normalized coordinates. The two signs of $h$ are obtained by
also solving for $Y(-X)$ and reflecting all polynomials back.

For the last two rows the fixed coordinate in the single-mark solve
is $d_*=1$. Take $d=(Y_{42}-4u)/3$, strictly positive on the negative
tail, and $s=d^{-1/2}$. The normalized target is within
$M_Y/d\le 2^{-310}$ of $X^{44}$. The upper row gives exactly the
desired $H_6=u$ after undoing dilation. For either tail
$|d|\ge 2^{207}M_Y$, so ONE-SPECTRUM also supplies all nine counts
with one exact mark at the prescribed $u$ and either sign of $h$.
This proves the theorem.
