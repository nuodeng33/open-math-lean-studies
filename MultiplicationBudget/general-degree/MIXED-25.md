# Two exact real signs in history 25

Work on the centered monic slice of degree 56. Number histories as in
[the full table](eight-flags-replay.txt). In history 25 the
new pivots are $2,4,8,12,16,28,24,56$. In particular the two
products for the middle pair use *different* input degrees 16
and 12. Let $W$ be the resulting nine-dimensional space through
the seventh product, before the last multiplication.

**Theorem.** Over a general target, the space $W$ together with the target determines
the first five spaces, the unordered pair of middle product
directions and the unordered pair of final inputs modulo constants.
Use only spaces $W$ of actual complex solutions in this statement.
At a real $W$ over a real target, the two necessary and sufficient
signs for a real program with this $W$ are

* positivity of the discriminant of the cubic (4), determined
  by $W$ and using only rows 24 down to 11 of the two upper
  representatives, and
* positivity of $\Delta$ in (7), using only rows 52 and 48 of the
  target once $W$ is given.

In particular real implementation of the remaining lower
coefficients introduces no further sign condition. There are two
independent label exchanges in this description. The criterion
does not assert that a real $W$ with the required signs exists
over every general real target.

## 1. Recovery of the lower spaces

Write $S=X^2$, $Q=X^4$, $E=\langle1,X,S,Q\rangle$,
$E^+=\langle X,S,Q\rangle$. This choice is forced by centering.
If the monic second pivot were $Q+tX^3$ modulo $\Pi_2$, the
successive pivots at 8, 12, 16 and 28 would have next coefficients
$2t,3t,4t,7t$. The final coefficient at 55 would be $14t$.

The next three products give
$$
\begin{aligned}
 H&=X^8+uX^6+vX^5+wX^3+\langle X^4,X^2,X\rangle,\\
 T&=HL,\qquad L=Q+dS+eX,\\
 P&=(T+\rho H+e_0)M,\qquad M=Q+fS+gX,\qquad e_0\in E^+ .
\end{aligned}                                                       \tag{1}
$$
Set $V=E+\langle H,T,P\rangle=W\cap\Pi_{16}$.
The monic representatives of degrees $8,12,16$ are visible in the
degree filtration. Put $h_L=w-ue-vd+2de$ and $h_M=w-ug-vf+2fg$.
Use the open conditions
$$
                    h_L h_M(f-d)\ne0.
$$
They hold generically. For a provisional octic $H_0$ and a monic
twelve $T_0$ the positive polynomial part of $T_0/H_0$ is $L$.
Correct $H_0$ by $E^+$ so that $HL$ lies in $V$ and remove its
constant. This correction is a nonsingular three-row system on
6, 5 and 3 with determinant equal to $h_L$ up to sign. Indeed
one uses $L E^+$ modulo $E,H_0$. The octic is always a real
product plus an $E$ readout by the elementary octic construction
in [CUBIC-LINE](CUBIC-LINE.md).

From any monic sixteen in $V$, its coefficients at 14 and 13
determine $f,g$ by subtracting $TQ$. Its remaining class modulo
$E,H,T$ after subtracting $TM$ is $\rho H(M-L)+M e_0$.
The coefficient at 10 determines $\rho$ because $f-d\ne0$.
The same three-row system, with $M$ in place of $L$, determines
$e_0$. This recovers (1) rationally. No square root is needed.
All identities are automatically consistent for a genuine complex
flag.

## 2. A cubic and the two true positions

The following fourteen elements are independent modulo $V$:
$$
 T^2,\ PH,\ PQ,\ PS,\ PX,\ TH,\ TS,\ TX,\ H^2,\
             HS,\ HX,\ X^6,\ X^5,\ X^3 .                           \tag{2}
$$
For the verification, $T^2,PH$ have successive pivots 24 and
22 by $f-d\ne0$. Above degree 14 the first-order cancellation of
$P(Q+(u-f)S+(v-g)X)-TH$ removes 20, 18 and 17 and leaves
coefficient $-h_M$ at 15 after ignoring the old pivot 16.
Indeed the degree-seven coefficient of
$(L+\rho)M(Q+(u-f)S+(v-g)X)-HL$ is $-h_M$ after the
degrees above eight have canceled. Next $TS,TX$ have pivots 14,13.
The difference $H^2-P$ after those two reductions has coefficient
$h_L$ at 11. This follows from subtracting the degree-two and
degree-one multiples of $L$ from $H-(L+\rho)M$. The other five
pivots are 10, 9, 6, 5, 3. Thus the first nine coordinates in (2)
are recoverable through row 11. Adding $PT$ and $P^2$ gives a
basis of $V^2$ together with $V$ and (2), by $HL=T$,
$TM=P-\rho HM-e_0M$ and the description of $E^2$.

Choose a monic 28 and 24 in $W$, denoted by $A,B$.
For any scalar $\lambda$ the candidate $A+\lambda B-PT$ is in the
span of (2) modulo $V$. Write $x,z,F,j,G,i$ for its coordinates
on
$$
          T^2,\ PH,\ PE^+,\ TH,\ T\langle S,X\rangle,\ H^2
$$
respectively, where $F\in E^+$ and $G\in\langle S,X\rangle$.
These are affine functions of the position $\lambda$.
The putative product is
$$
          (P+xT+yH+E_1)(T+zH+F),\qquad E_1\in E^+ .                \tag{3}
$$
It must have $y=j-xz$, $i=yz$, and $E_1+x F=G+q M$
for some scalar $q$. In particular
$$
                         C(\lambda)=xz^2-jz+i=0.                  \tag{4}
$$

One can remove the extra root rationally. Write $U$ for the
$HE^+$ coefficient modulo $\langle L\rangle$, in the last five
coordinates of (2). Let $\nu$ be any nonzero linear form on
$E^+$ with kernel $\langle L,M\rangle$. Then
$$
                C_1(\lambda)=\nu(U-z(G-xF)-yF)=0 .                 \tag{5}
$$
This follows by expanding (3) and using $TM=P-\rho HM-e_0M$.
Both (4) and (5) vanish at each genuine product position. At such
a position the full $HE^+$ equation modulo $\langle L\rangle$ gives
$$
       U-z(G-xF)-yF=q(z-\rho)M\pmod{\langle L\rangle}.
$$
The scalar $q$ and hence (3) are unique on the open set $z\ne\rho$.

To verify genericity of the gcd assertion, temporarily use the two
original positions as 0 and 1 by an affine parameter change.
Interpolate the input coefficients $x,z,y,E_1,F$ separately
between their two values and let $a,b,c$ denote the changes of
$x,z,y$. Use $\Delta E_1,\Delta F$ for the other two changes.
Then
$$
                 C(\lambda)=b\lambda(1-\lambda)(c-a z(\lambda)).
$$
Indeed interpolation of $xz$ adds $ab\lambda(1-\lambda)$
to the product of the interpolants, and similarly for $yz$.
Generically $ab\ne0$, the two positions are distinct from the
third, and the leading degree-24 difference is nonzero.
At the third root $\lambda_*$, (5) equals
$$
         b\lambda_*(1-\lambda_*)\nu(\Delta E_1-a F(\lambda_*)).
$$
This is nonzero generically because the two $E_1$'s are freely
chosen. Thus the monic gcd of (4) and (5) is a separable quadratic.
The two geometric roots give the genuine positions and the third
root of (4) is spurious.

For real $W$, (4) is real and its remaining linear factor after the
gcd is real. Therefore the two required positions are real precisely
when $\operatorname{disc} C>0$. Both factors (3) at each position
are then real by the rational recovery. Equivalently one can use
the discriminant of the quadratic gcd, differing by a nonzero real
square. A pivot of degree 24 from a different input-degree choice
is not counted as a position of this history.

## 3. The last gate

Move constants of the last two inputs to the final readout.
Absorb the two readout coefficients of $A,B$ back by constant
changes in the inputs. This is invertible since their $B$
coefficients are distinct generically. Equivalently write the
output as
$$
        N=(A+\alpha B+U_0)^2-\Delta(B+V_0)^2+w_0,
   \qquad U_0,V_0\in V,\quad w_0\in V.                             \tag{6}
$$
The two coefficients $\alpha,\Delta$ are fixed by
$$
 \alpha=\tfrac12[X^{52}]\,(N-A^2),\qquad
 \Delta=[X^{48}]\,((A+\alpha B)^2-N).                                \tag{7}
$$
The terms involving the lower inputs have degree at most 44 here.
When using (6), the constants of $U_0,V_0$ are kept.
Alternatively one can impose zero constants on these two inputs
and permit a general $W$ readout.

Write $V^+=\langle P,T,H,Q,S,X\rangle$.
Modulo $V^2$ equation (6) leaves the linear map
$$
 (U',V')\longmapsto 2(A+\alpha B)U'-2\Delta B V',
                    \qquad (U',V')\in V^+\times V^+ .             \tag{8}
$$
Indeed $W\subset V^2$. The map is injective generically for
$\Delta\ne0$. Here is one rational rank test proving the generic
statement. Use
$$
 L=Q,\quad M=Q+S+X,\quad H=X^8+X^3,\quad
     T=HL,\qquad P=(T+H+X)M.
$$
Let $A=(P+T+2H+3Q+4S+5X)(T+6H+7Q+8S+9X)$ and
$4B+A=(P+9T+8H+4Q+3S+X)(T+2H+7Q+S+8X)$.
For columns $P,T,H,Q,S,X,1$, then (2), then $PT,P^2$,
then $A V^+$ and $B V^+$ in their displayed orders,
the 35-row determinant on
$$
      0,\ldots,6,\quad 8,\ldots,18,\quad
       20,21,22,23,24,25,26,27,28,29,30,32,34,36,38,40,44
$$
is 900. See [the exact calculation](mixed_rank.py).
This gives the claimed rank on the family of genuine product flags,
including generic real flags. Replacing $A,B$ by any other monic
representatives does not change injectivity modulo $V^2$.

Use (8) to recover the nonconstant parts, then use the $A,B$
coordinates of the remaining residual to recover the constants
uniquely. The rest is a $V$ readout. Thus, at a real complex-solution
flag, $\Delta>0$ is necessary and sufficient for real last inputs.
Equivalently, if given merely a candidate flag, one must also check
the original coefficient identities in (1), (3), (6) exactly.

## 4. Scope of the real criterion

Every exclusion above removes a proper algebraic set in the
irreducible parameter chart of this history. Its effective dimension
is the target dimension by [EIGHT-FLAGS](EIGHT-FLAGS.md) and the
saturation count. Consequently, outside a proper algebraic set of
targets, the assertions apply simultaneously to every actual
complex flag in this history. In particular the search for a
genuine inverse above a real flag has no hidden low-degree sign
choices. The sign of a different real flag over the same target is
not controlled by this result. For a sharper recovery using only the top coefficient
of the final remainder, see [MIXED-SCALAR](MIXED-SCALAR.md).
[The real comparison](MIXED-SIGNS.md) gives both signs independently,
with simultaneous real competitors from a different history.

## 5. In fact the terminal remainder alone determines the flag

Use the convention (6), so that the two actual monic last inputs
$F_+,F_-$ include their constants and the remainder $w_0$ belongs
to $V$. Write
$$
 A=(F_++F_-)/2,\quad
 B=(F_+-F_-)/[X^{24}]\,(F_+-F_-),\qquad
 \Delta=\tfrac14\big([X^{24}]\,(F_+-F_-)\big)^2 .
$$
Thus $N=A^2-\Delta B^2+w_0$. For a general target and **each**
actual complex solution in this history, $N,w_0$ determine
$A,B,\Delta$ and all of $W$ rationally. In particular one can use
the two signs of §§2–3 over the real remainder, without having to
specify any of the register spaces first.

First the split of $N-w_0$ into two centered monic degree-28 factors
is unique up to order. To see this keep the chart parameters other
than the constant of $F_+$ fixed at general values. The polynomial
$F_+$ without its constant is generically Morse with distinct finite
critical values. These open conditions hold already at $X^{28}+X$,
obtained by using the pure powers through degree 28, using the
two products $PT$ and $(P+T)T$ to attain the 28 and 24 directions,
then adding $X$ to the first. The roots of $F_+$ have symmetric
group on varying its constant. Indeed the polynomial cover is
connected and the simple finite branch points give transpositions
generating the monodromy. All the roots of $F_-$ stay fixed.
Any mixed selection of 28 roots with zero sum would give,
by a transposition of one chosen and one unchosen root of
$F_+$, an equality of distinct roots. This excludes every
alternative centered factor over the generic point and hence
over general targets. The unordered pair gives the three asserted
rational polynomials or scalars by invariance. In particular they
are real when $N,w_0$ are real, even before the sign of $\Delta$
is tested.

Suppose $[X^{16}]w_0\ne0$ as is generic. Set
$P_0=w_0/[X^{16}]w_0$. This is another representative of the
degree-16 class. For a monic polynomial $J$ write $[J]$ for its
logarithmic drops $2,3,5$, that is the entries
$J_{n-2},J_{n-3},J_{n-5}-J_{n-2}J_{n-3}$ for $n=\deg J$.
All polynomials to which this notation is applied are centered.
The three entries are additive on products. The leading rows give
$$
 [T]=[A]-[P_0],\qquad [M]=2[P_0]-[A].
$$
This uses that the terms added at drop four are missing their
next coefficient. In particular $f,g$ in the quartic $M$ are
known immediately.

Write $x',z'$ for the $T^2,P_0H$ coefficients of $B$, so
$x'+z'=1$. Modulo a term of order at most 20 with no row 19 one
has $B=H^2L(x'L+z'M)$. Thus for
$(a,b,c)=[B]-2[T]$ one has
$$
 a=z'(f-d),\quad b=z'(g-e),\quad c=-ea-db-ab .
$$
It follows that
$$
 z'=\frac{2ab}{c+fb+ga+ab},\qquad
 d=f-a/z',\quad e=g-b/z',                                         \tag{8}
$$
Equivalently
$\operatorname{res}(A/B)=-2x'z'(f-d)(g-e)$, since $A/B$ differs
from $LM/(x'L+z'M)$ by a constant plus terms of order at most
$-2$. Use the generic open conditions $abz'\ne0$.

Now write $x,z$ for the two corresponding coefficients of
$A-P_0T$. All polynomial parts are at infinity.
Set $K=[A/(P_0L)]_{>0}$ and
$$
 \psi_L=X^4+(K_6-d)S+(K_5-e)X,\qquad
 \psi_M=X^4+(K_6-f)S+(K_5-g)X.
$$
Then
$$
 H=K-x\psi_M-z\psi_L,\qquad
           x h_M+z h_L=[X^{19}]\,(A-P_0 K L).                        \tag{9}
$$
Indeed divide $A=P_0T+xT^2+zP_0H+\cdots$ by $P_0 L$ to get the
first identity. Here $H^2L/P_0=H/M+O(1)$. For the second, the
19th coefficient of $T^2-P_0L\psi_M$ is $h_M$ and that of
$P_0(H-L\psi_L)$ is $h_L$. This uses $P_0=HLM+O(X^{12})$
with the order-12 correction missing its next row.
Both residues $h_M,h_L$ may be computed with $K$ in place of $H$.

This leaves one trial parameter $x$. To recover it put
$$
 R_A=A-P_0 T-xT^2-zP_0H,\qquad
 R_B=B-x'T^2-z'P_0 H,\qquad T=HL.
$$
For each of $Z=A,B$ let
$$
 E_Z=[R_Z/P_0]_{>0},\quad I=[TH/P_0]_{>0},\quad
 j_Z=\frac{[X^{15}]\,(R_Z-P_0 E_Z)}{[X^{15}]\,(TH-P_0 I)},\qquad
 F_Z=E_Z-j_Z I .
$$
The denominator is nonzero by $h_M\ne0$. At the true point the
two $F_Z$ are exactly the three-component coefficients on $P_0E^+$
in (2). The other terms in the expansion after this subtraction
give
$$
            \operatorname{res}\frac{A-P_0 F_A}{H}=0,\qquad
            \operatorname{res}\frac{B-P_0 F_B}{H}=0.                \tag{10}
$$
Indeed the terms not divisible by $H$ have degree at most six.
Changing $P$ by lower representatives leaves this conclusion
unchanged, since $P_0$ is a sum of multiples of $H$ and
an element of $E^2$ and $\operatorname{res}(P_0/H)=0$.

The two left sides of (10) are polynomials in $x$ of degrees
at most four and three. In fact $I$ is independent of $x$,
and $F_A,F_B$ have degrees at most two and one, respectively.
The higher powers of $x$ in $R_A,R_B$ are confined to rows at
most 16 and miss row 15. To see the residue bound, each occurrence
of the variation of $H$ in $1/H$ costs at least four drops,
with the next drop absent. Thus a numerator of degree 28, 24
or 20 with missing next coefficient allows at most four, three
or two such occurrences respectively in the residue.

Generically the gcd has degree one. The exact modular check
[mixed_quot.py](mixed_quot.py) uses
$$
\begin{aligned}
 L&=Q+3S+2X,\quad M=Q+S+4X,\\
 H&=X^8+2X^6+X^5+4Q+2X^3+3S+7X,\qquad
 T=HL,\quad P=(T+H+X)M .
\end{aligned}
$$
Use the two middle products of §3 with these new registers, denoting
them by $A_0,A_0+4B_0$. In the ordered basis
$(P,T,H,Q,S,X,1)$ set
$$
\begin{aligned}
 A&=A_0+3B_0+(2,3,5,7,11,13,17),\\
 B&=B_0+(3,2,4,1,5,35,0),\qquad P_0=P+(0,7,3,1,19,2,4).
\end{aligned}
$$
These are actual flag data. Modulo 1009 the polynomials (10) are
$$
 519x^4+546x^3+784x^2+988x,\qquad
 29x^3+98x^2+924x .
$$
Both have the full allowed degree and their gcd is $x$.
The shared true root and a nonzero Sylvester minor then give
the generic linear gcd. Its unique root recovers $H$ by (9)
and therefore $W=E+\langle H,T,P_0,B,A\rangle$.

This proves the assertion for the terminal remainder. In applications
one still needs a real remainder arising from a complex solution.
An arbitrary polynomial of degree at most sixteen is not such a
remainder.
