# The real mark obstruction at the geometric mean of 32 and 56

The [squared C comparison](SQUARE-35.md) singles out $Z^2/S$ as
a degree-56 head associated to the genuine six-product C output
$Z$ and its monic octic $S$. The natural intermediate head is
$$
                    Y_*=\big[\,\sqrt{Z^3/S}\,\big]_+ ,
$$
of degree 44. The tests here ask for the **same fifth space** at
six and seven products. In contrast the [joint theorem](GEOMETRIC-JOINT.md)
allows the prefix to vary with a prescribed middle target and
succeeds through row 18 for every real middle block.

**Results on general real C data.**

* At the fixed fifth space the two upper scalar choices for
  $Y_*$ are exactly $b=\pm q/2$, where $q$ is the top coefficient
  of the fifth input half-difference. The first-square minimum
  on either resulting seven-product pencil is strictly positive.
* Even so, there is a nonempty open family where **no** seven-product
  continuation of that space can match $Y_*$ through row 28.
  Another open family admits such continuations. On the latter,
  for each allowed root one can change row 27 by an explicit
  amount and prescribe every entry at 26 through 18 arbitrarily.
  On general data the available corrections at row 27 never
  include zero, even over the complex numbers.
* The real test consists of two quartics. It permits unbounded
  positions and includes the test for a direct degree-20 product.
  The coefficients of $S-H$ in the quadratic and linear slots
  cannot in general be dropped. Doing so can incorrectly turn
  the quartic into a cubic, which would always have a real root.

These are full-dimensional statements on the prescribed C
**programs**. They do not exclude a different fifth space over
the same middle output, or prove any implication about
[typical-cost gaps](TYPICAL-COST.md).

## 1. The two scalar roots

All polynomials are centered monic at their heads.
Use $E=\langle1,X,X^2,X^4\rangle$,
$L=X^4+dX^2+eX$, $T=HL$, $V=\langle E,H,T\rangle$.
Write
$$
\begin{gathered}
 S=H+sL+tX^2+yX+s_0,\qquad
 U=H_6-2d,\quad J=H_5-2e,\quad h=\operatorname{res}(H/L)\ne0,\\
 M\in T+\langle H,E\rangle,\qquad
 D=qS+fL+mX^2+nX,\quad q\ne0,\\
 P=M^2-D^2,\qquad Z=S(P+v)+w,\qquad v,w\in V .
\end{gathered}                                                       \tag{1}
$$
Constants in the difference can be dropped by a change of $v$.
Put $\Lambda=\sqrt{Z/S}$, so the prescribed $Y_*$ equals
$S\Lambda^3$ up to negative powers. Let $Y$ agree with $Y_*$
in degrees at least 28 and set $\delta=Y_{27}-(Y_*)_{27}$.
The letter $\delta$ denotes this correction here, not a
first-square minimum.

Use the [Catalan inverse](FIFTH-MARK.md) defined by $C(P+bC)=Y$
with $C$ monic of order 20. The required condition
$\operatorname{res}(C/S)=0$ is the same as the one with $H$:
the space decomposition $V^2=\Pi_6+H\Pi_6+
H^2\langle1,L,L^2\rangle$ has no residue on division by either
octic. Alternatively expand the residues as follows:
$$
 \operatorname{res}\frac{Y}{SP}=-q^2h/2,\qquad
 \operatorname{res}\frac{Y^2}{SP^3}=0,\qquad
 \operatorname{res}\frac{Y^3}{SP^5}=h .                            \tag{2}
$$
For the first, $Y/(SP)=\Lambda(1+(v+w/S)/P)+O(X^{-5})$.
The term $\Lambda(v+w/S)/P$ has order at most zero with no
residue. In
$\Lambda=M+(v+w/S-D^2)/(2M)+\cdots$
all omitted terms have order at most $-4$. The only residue
is from $-q^2 S^2/(2M)$ since $S E/M$ has order at most zero
and no slot $-1$. The residue of $S^2/M$ is $h$, by the first
three logarithmic drops. The second formula reduces to $S$
up to order $-4$ and the third again uses the logarithmic drops.
The next term in the Catalan series has order zero and no
residue, and all further terms are smaller than order $-1$.
Thus (2) gives $b=\pm q/2$.

## 2. Reading the entire pencil modulo the old space

Use the ordered three low coordinates $LX^2,LX,X^3$ modulo $V$.
With either scalar root,
$$
 \begin{aligned}
 [C]_+&\equiv SM-b S^2+\Gamma+\delta X^3 \pmod V,\\
 \Gamma&=-q\big(m LX^2+n LX+(Un+Jm)X^3\big)\\
       &\hspace{1cm}-5b^3\big(U LX^2+J LX+(h+2UJ)X^3\big).
 \end{aligned}                                                       \tag{3}
$$
Changing $Y$ first at 27 adds precisely $\delta X^3$ modulo
$\Pi_2$. For the other terms one may first replace $P$ by
$\Lambda^2$ in the equation, and then restore $v+w/S$.
More explicitly, in the Catalan expansion with
$P=\Lambda^2-B$, $B=v+w/S$, the correction linear in $B$
to the first term is $SB/\Lambda$ and to the second term
is $-3b S^2 B/\Lambda^2$. Both polynomial parts belong to $V$:
for the former use $B=\alpha T+\beta H+E+O(X^4)$ with the
order-four correction centered, and
$T/\Lambda=1+O(X^{-4})$ with missing next correction.
The latter has order four or lower with no cubic.
All other changes have order at most zero.
The terms to keep are consequently
$$
     S\Lambda-bS^2+2b^2 S^3/\Lambda-5b^3 S^4/\Lambda^2
                       \quad\bmod V
$$
after taking polynomial parts. The term with $14b^4$ has order
four with no cubic term. In the first and third terms the
combined contribution of $S^3/M$ vanishes since $4b^2=q^2$.
Terms quadratic in $D^2$ in the square root, or involving its
first correction in the reciprocal root, have order at most
four and no cubic. The remaining terms besides $SM-bS^2$
are therefore
$$
       -q\big[(S/L)(D-qS)\big]_+-5b^3\big[(S/L)^2\big]_+
                       \quad\bmod V .
$$
Now $S/L=L+UX^2+JX+\mathrm{const}+h/X+O(X^{-2})$.
Using $L^2\equiv-ULX^2-JLX-hX^3$ gives exactly (3).
In particular the contribution from $fL$ is old.

## 3. The quartic and the one missing scalar

Let $k=(m,n),\ K_0=(U,J)$ and express
$$
               (t,y)=\alpha k+\beta K_0,\qquad g=s-\beta
$$
on the open set where the two vectors are independent.
For a trial finite second position $\lambda\ne0$ put
$$
 \begin{gathered}
 p=q^2+b\lambda+\lambda^2/4=(\lambda/2+b)^2+3q^2/4,\qquad
 D_0=q+\alpha p,\qquad L_0=f(1+\alpha q)+q\lambda/2,\\
 R_0=f(b+\lambda/4)+qp/2,\qquad pL_0-q f D_0=\lambda R_0 .
 \end{gathered}
$$
The position test on general data is
$$
 \begin{aligned}
 \mathcal F_b(\lambda)
   &=\frac{pL_0^2-f^2D_0^2}{\lambda}
        +2g R_0 D_0+5b^3 D_0^2=0,\\
 \delta&=q(Un+Jm)+10b^3 UJ
             +\frac{2mn(b+\lambda/4)}p+\frac{2h\beta R_0}{D_0}.
 \end{aligned}                                                       \tag{4}
$$
The numerator in the first fraction vanishes at zero, so
$\mathcal F_b$ is polynomial. Its fourth coefficient is
$\alpha(g q+5b^3\alpha)/16$.

To prove (4), choose the second mean $M+\lambda S/2$.
The square of the new half-difference must equal
$$
       D^2+(p-q^2)S^2-\lambda(\Gamma+\delta X^3)\pmod V .
$$
The first three coordinates on $H^2,HX^2,HX$ force this
half-difference, up to sign and constant, to be
$$
              \sqrt p S+r L+\frac q{\sqrt p}(mX^2+nX).
$$
Indeed $p$ is strictly positive, so no real zero of the first
square was divided out. Let $a=r\sqrt p-qf$. The first two low
rows are the single vector equation
$$
 (2qr/\sqrt p-2f-q\lambda)k+2a(t,y)
       -(r^2-f^2+2sa+5b^3\lambda)K_0=0 .
$$
In particular the $SL$ term contributes
$2a\,((t,y)-sK_0)$ here. It is generally nonzero.
Solving in the two-vector basis gives $r=\sqrt p L_0/D_0$,
$a=\lambda R_0/D_0$ and the first line of (4).
The last low row is
$$
  2mn(q^2/p-1)-h(r^2-f^2+2sa)
             =\lambda(q(Un+Jm)+5b^3(h+2UJ)-\delta).
$$
Substituting the preceding solutions gives the second line.
This proves necessity and sufficiency. The direct position at
infinity would require $\Gamma+\delta X^3$ to be in the class
of a multiple of $SL$: one factor is a twelve, the other is
$S$ up to constants by the high $T$-coordinates, and the
$H^2,HX^2,HX$ coordinates fix the remaining entries except
the multiplier on $L$. The first two low rows then force
$gq+5b^3\alpha=0$, excluded at a general point.

The guards used here can all be taken simultaneously for both
$b$. Namely require full degree, simple quartic roots, coprimality
with $\lambda pD_0$, and coprimality with the numerator of the
second line of (4) after clearing $pD_0^2$. These are nonempty
open algebraic conditions by the exact examples in §5.
Thus $\delta=0$ never works on these general data. In particular
the ordered calculation has not missed a solution by dividing
by an accidental zero.

## 4. Quantifiers for the last two products

In fact the two-position test just used is exhaustive even if
the requested seven-product continuation is only required to
match through row 28. At the fifth space the pivots are
$0,1,2,4,8,12,24$. A new product above 24 can introduce
$25,26,28,32,36,48$. Of these only 32 and 36 can contribute
to degree 44: a repeat at 48 cancels to at most 36, and a
higher degree with no earlier matching pivot cannot be removed.
The cases 32 and 36 give the serial head
$$
                  (P+v_0) S' T'+aP+v_1,
      \quad S'\in H+E,\quad T'\in T+\langle H,E\rangle,\quad
                v_0,v_1\in V
$$
through row 28, after constants are absorbed. In particular
an additive old term at the sixth product times the last
operand has degree at most 24 after the possible $P$ term
is absorbed into the other factor. Such a head would give
$\operatorname{res}(Y/(SP))=0$: the leading $S'T'/S$
has zero residue by $T=HL$, and the correction from $v_0$
starts at order zero with no next coefficient. This contradicts
(2).

For a new direction at or below 24, a 22 is impossible.
The only new degree needed for a sum of 44 is 20. It comes
from a direct product of orders 12 and 8 or a second 24
reduced by $P$. The latter is the finite-position problem.
In either case the matching condition on the monic twenty
$G$ has the form $Y=(P+bG+u)G+w'$ through the required rows,
with $u\in V$ and $\deg w'\le24$. The
[division in FIFTH-MARK §2](FIFTH-MARK.md) shows that $G$
agrees modulo $V$ and $\Pi_3$ with $[C]_+$ for matching through
28. Indeed changing the output first at 27 changes $C$ first
at three and lower changes at most in $\Pi_2\subset V$.
At matching through 27 the equality is modulo $V$ alone.
This proves the necessity of the quartic even when all lower
coefficients may be chosen freely.

Conversely a real quartic root with the prescribed $\delta$
gives a true second mark. The two positions provide $P$ and
$[C]_+$ modulo the old terms. The
[six-row linear solve](FIFTH-MARK.md#3-the-second-mark-and-seven-linear-residue-equations)
can be used for any remaining prescribed rows 26 down to 18:
the matrix reads only the first fourteen drops of the series
$C/(P+2bC)$, so is unchanged by those choices, or even by the
change at 27. Its determinant is nonzero on the same general
data by §5. This gives genuine real evaluations, not just
a test on high formal series. No condition on the coefficient
at 17 was used.

The quartic and the fifth-scalar tests have been stated for
actual C data. Their exceptional proper algebraic sets also have
nondominant image in the C target, since the normalized C chart
is generically finite. In particular for a general $Z$ the
failure with $\delta=0$ applies to every C inverse, each with
its own $S$ and the corresponding geometric target. For a
degree-56 output matching $Z^2/S$ through 27, the entries of
$\sqrt{ZN}$ and $Y_*$ agree through 15, which more than suffices
for the obstruction at 27.

## 5. Open examples with all other choices allowed

Put
$$
 L=X^4+X^2+X,\quad H=X^8+3X^6+4X^5+X^3,\quad
 M=T+2S+3L+X^2-X,\qquad m=1,\ n=3 .
$$
Use (1) with $s=\beta=f=0,\ q=1,\ S=H+\alpha(X^2+3X)+3$,
$v=2T-X,\ w=3T-X^2$. Then $h=-4,\ U=1,\ J=2$.
At $b=\sigma/2$ with $\sigma=\pm1$, substitute
$\lambda=2\sigma x$. The quartic test reduces up to a
nonzero scalar factor to
$$
                x p+\tfrac54(1+\alpha p)^2=0,\qquad
                           p=1+x+x^2.
$$
For $\alpha=1$ this is strictly positive on the entire line
because $x+p=(1+x)^2$. Its degree-four homogenization is
also positive at infinity. Thus a whole open neighborhood
has no real second position on either branch, regardless
of row 27 and every lower coefficient. The direct and serial
cases were excluded above. For $\alpha=-1/2$ the polynomial
is negative at $x=-1$, positive at zero and tends to positive
infinity at the negative end. In particular real continuation
after correcting row 27 holds on a nonempty open set as well.

[Exact script](geometric_44.py) checks the expansions of the
actual square root and both Catalan choices by rational polynomial
arithmetic. The counts of real roots are zero and two per sign
at these examples. The six-row determinants are $-12$ and $6$.
For all roots simultaneously the script checks the second
square by multiplying by $pD_0^2$ and working in the quartic
quotient. It also checks a third example with nonzero $s,\beta,f$.
See [the replay](geometric-joint-replay.txt).

This obstruction can coexist with ordinary, independent real
evaluations at all three levels. Take $Z$ from a general point
of the first open family, take $N$ by (4) of
[the joint construction](GEOMETRIC-JOINT.md) and use the same
$Y_*$ entries through row 28. With arbitrary other rows except
the cubic, a sufficiently large cubic is attainable by
[CUBIC-LINE](CUBIC-LINE.md). This program cannot be required to
use the specified fifth space. Neither success nor failure at
this one space determines any extra typical cost.
