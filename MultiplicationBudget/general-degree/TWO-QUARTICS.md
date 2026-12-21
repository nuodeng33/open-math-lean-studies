# Two quartics, an odd projection and the real sign at six products

For the six-product A history, hold fixed only the **two quartics**
used at products four and five. We can discard the remaining choices
on a general successful input by rational recovery. Before the last
four compatibility tests, the fiber is controlled by an odd-degree
projection of a curve of genus one. The sign that selects an odd
number of *real* completions is explicit and does not depend on the
low target.

Let $Y$ be monic and centered of degree 32. Put
$$
 \begin{gathered}
 E=\langle1,X,X^2,X^4\rangle,\quad E^+=E\cap X\mathbb R[X],\qquad
 L=X^4+dX^2+eX,\quad \phi=X^4+aX^2+bX,\\
 S=[\sqrt Y]_+,\quad R=Y-S^2,\quad \rho=R_{15},\qquad
 P=[S/\phi]_+,\quad D=[P/\phi]_+,\quad H=[S/(L\phi)]_+,\\
 \ell=\mathrm{res}(H/L),\qquad h=\mathrm{res}(H/\phi),\qquad
 j=\mathrm{res}(D/\phi)=\mathrm{res}(S/\phi^3),\quad Q=\ell j-h^2,\\
 \alpha=a-d,\quad\beta=b-e,\quad x=S_{14}-4a,\quad y=S_{13}-4b,\quad
 J=\alpha y-\beta x.
 \end{gathered}
$$
Brackets take polynomial part at infinity. The residue takes the
coefficient of $X^{-1}$, with no minus sign. Subscripts are ordinary
coefficients. Throughout, general means off a proper algebraic set.

**Theorem.**

1. For general joint data $(Y,L,\phi)$ there are exactly **nine**
   complex completions through row 9 in the normalized coordinates
   below. Each gives one mean, a squared half-difference scale and
   a monic half-difference, before choosing the free octic and E
   readout. We identify exchange of the two final factors. The
   number of real completions with positive scale is **odd if
   $\alpha\beta j>0$ and even if $\alpha\beta j<0$**. In particular
   for a general target and general fifth quartic, either of the
   permitted open quadrants of the fourth quartic supplies real
   solutions through row 9 off a proper algebraic set. Row 8 can
   then be supplied by readout. Even parity does not imply an
   empty real fiber.
2. For a general $Y$, **at every successful A inverse**, its four
   real entries $(d,e,a,b)$ determine all the remaining normalized
   data rationally, including the squared scale. Two polynomials
   of degrees at most 9 and 7 in one variable have a linear gcd
   there. Thus there is a four-real-parameter test for the whole
   A history. One must match the *same* solution at rows
   $7,6,5,3$ and retain positivity. These four conditions are
   not disposed of by the odd count.

This changes the base of the [five-parameter calculation](CONDITIONED-TAIL.md).
The high quadric of [SEPTIC-15 §4](../degree32/function-field-abc/SEPTIC-15/README.md)
fixes the scale and the fifth quartic instead. Its discriminant
will reappear here as the cubic of a double cover. The genus-one
curve in this note does not describe the critical Jacobian on a
readout plane.

## 1. Exact realization

Use $\mathcal K=E+\langle H\rangle$ and
$\mathcal B=\Pi_6+\langle H\rangle$, where $\Pi_i$ denotes degree
at most $i$. On $\ell h\alpha\ne0$ the following equations give
actual A programs, and recover every general A inverse:
$$
 \begin{split}
 Y&=M^2-kA^2+r,\qquad k>0,\quad r\in\mathcal K,\quad M-S\in\mathcal B,\\
 A&=P+(zH+wD)/k+gX^4+e_2X^2+e_1X+e_0 .                         \tag{1}
 \end{split}
$$
The scale is the square of the leading coefficient of the
half-difference. For complex calculations take $k\ne0$.

Indeed use the [ordered A chart](POLAR-LIFT.md#1-ordered-charts).
Let $\widehat H$ be the actual third representative, $T=\widehat H L$
and $\widehat{\mathcal K}=E+\langle\widehat H\rangle$. The mean has
the form
$$
 M=(T+u\widehat H+E_*)\phi+\omega T+v_*,
 \qquad E_*\in E^+,\quad v_*\in\widehat{\mathcal K}.
$$
The monic half-difference is in $T+\widehat{\mathcal K}$. Move
the final readout $\tau T$ into the constant of the half-difference.
Explicitly, replace $A_0$ by $A_0-\tau/(2k)$ and the residual
$\tau T+r_*$ by $r_*+\tau(T-A_0)+\tau^2/(4k)\in\widehat{\mathcal K}$. The formal square root then gives
$\deg(M-S)\le8$ and $(M-S)_7=0$ by centering. Dividing by $L\phi$
shows $\widehat H-H\in E$. Here the contributions of $u\widehat H/L$
and $\omega\widehat H/\phi$ in the quotient have no cubic entry.
In particular $\widehat{\mathcal K}=\mathcal K$. Also
$$
                  P\equiv T+\omega D\pmod{\mathcal K}.           \tag{2}
$$
For this, $P-T$ has degree at most eight with slot 7 missing.
Consequently $[T/\phi]_+\equiv [P/\phi]_+\bmod E$.
Apply polynomial division by $\phi$ to the mean to get (2).
The coefficient $w=-k\omega$ is unique because $H_6-D_6=\alpha$.

Conversely, given (1), set
$$
 \omega=-w/k,\qquad
 u=\frac{\mathrm{res}(S/(L\phi))-\omega h}{\ell},\qquad
 \widehat H=H-u[H/L]_+-\omega[H/\phi]_+,\qquad T=\widehat H L .
$$
The constant of $\widehat H$ is immaterial. The difference
$S-((T+u\widehat H)\phi+\omega T)$ belongs to $\mathcal B$:
on dividing by $L\phi$ only a constant can remain in polynomial
part and the residue is zero. Adding E to the octic changes
neither of its two residues. Now
$\mathcal B=\mathcal K\oplus\phi E^+$ by the
[three-row determinant](SHARED-PREFIX.md#exact-four-product-spaces-including-the-singular-prefix)
with $\phi$ in place of $L$. This constructs the mean, and (2)
gives $A\in T+\mathcal K$. The first two gates give $X^2,X^4$.
For the third, write $H_6=A_6,H_5=A_5,H_3=A_3$. Take
$(X^4+tX^2+sX)(X^4+(A_6-t)X^2+(A_5-s)X)$ and solve
$t A_5+(A_6-2t)s=A_3$ with $2t\ne A_6$. This supplies $\widehat H$
modulo E. Products four and five give $T$ and the displayed product
in $M$. The last product is $(M+\sqrt k A)(M-\sqrt k A)$.

## 2. The cubic and the affine coordinate

Let
$$
 c=\mathrm{res}(P/\phi),\quad m=\mathrm{res}(S/\phi),\qquad
 n=\mathrm{res}(R/P)=\mathrm{res}(\phi R/S).
$$
The rows through 16 force
$$
 B=\tfrac12[A^2/S]_+,\qquad M=S+kB-k^2/8,\qquad r=Y-M^2+kA^2 .
$$
This is the polynomial part of $\sqrt{Y+kA^2}$, as is seen by
expanding at infinity. Here $B_8=1/2$, $B_7=0$. The three $e_i$
do not affect $B$ and adding $gX^4$ adds just $g$ to $B$.

Row 15 is
$$
                 2hz+2jw+\rho+kc=0 .                            \tag{3}
$$
Indeed $P/S=1/\phi+O(X^{-17})$. The square of $A-P$ divided
by $S$ has zero residue by centering. This gives (3) from
$r_{15}=\rho+k\mathrm{res}(A^2/S)$. Use it to eliminate $z$.
For each $g$ solve rows 14, 13, 12, successively for $e_2,e_1,e_0$,
with pivot $2k$ every time.

**Row 11.** The next constraint is
$$
 F=k r_{11}=\ell z^2+2hzw+jw^2+kn-k^2m-jk^3/4=0.
$$
To check this, $r_{11}=\mathrm{res}(r/P)$. In the term $A^2/P$
only $(zH+wD)^2/(k^2P)$ contributes. The three residues of
$H^2/P,HD/P,D^2/P$ are $\ell,h,j$. For the first use
$P-HL$ of degree at most eight missing slot 7. For the others
use $P-D\phi$ of degree at most three. Next
$S/P=\phi+(S-P\phi)/P$ gives
$2\mathrm{res}(SB/P)=m$, since $2B$ is monic of degree eight.
Finally $B-D/2$ has degree at most four with no cubic entry,
so $\mathrm{res}(B^2/P)=j/4$. The remaining cross terms have
zero residue by degree. With (3) this becomes
$$
 4jF=4Qz^2+\Delta(k),\qquad
 \Delta(k)=(\rho+kc)^2+4jkn-4jk^2m-j^2k^3.                       \tag{4}
$$
For fixed $Y,\phi$, varying $L$ only changes the multiplier of
$z^2$. When $jQ\ne0$ and $\Delta$ has simple roots, (4) is a
double cover of the projective line branched at the three roots
and infinity. Its smooth completion has genus one.

**Row 10.** In the three rows $i=10,9,7$ the change from $g=0$
is exactly
$$
             r_i(g)=r_i(0)+2gz d_i,\qquad
             d_i=(H\phi-P)_i,\quad (d_{10},d_9)=(\alpha,\beta).
                                                                    \tag{5}
$$
Indeed $M$ changes by $kg$. The three triangular solves show
that $A$ changes by $g(\phi-(z+w)/k)$, since the linear terms
in the three rows must vanish and quadratic changes start at
degree eight. Insert this difference into $r$. The quadratic
part misses slot 7. In the linear part, $P\phi-S,D\phi-P$ have
degree at most three and $\phi E\subset\mathcal B$. This proves
(5). Take $g=-r_{10}(0)/(2z\alpha)$ when $z\ne0$.

## 3. A sign law, including escape to infinity

Set
$$
     f_i=k^2 r_i(0),\qquad \chi=\alpha f_9-\beta f_{10}.
$$
As a function on (4), $\chi/k^2$ is unaffected by the row-10 solve.
It has three poles in general. At the two points over $k=0$ the
orders are two. At infinity the order is five. We prove the leading
coefficients, since ignoring either end gives a wrong parity test.

Write $v=z+w,\ U=\alpha z,\ V=\beta z,\ L_0=-jv-(kc+\rho)/2$.
Direct division gives
$$
      h-j=\alpha y+\beta x+2\alpha\beta,\qquad
      \ell+j-2h=2\alpha\beta,\qquad
      Q=2j\alpha\beta-(h-j)^2 .                                    \tag{6}
$$
In the following calculation put $N=kA$ and
$W=N-kS/\phi-vS/\phi^2$. Modulo negative powers,
$$
 W=(UX^2+VX+t)\phi+L_0 X^3+t_2X^2+t_1X+t_0
$$
for suitable coefficients. This uses (3) and
$\mathrm{res}(W/\phi)=L_0$. Let $[f]_p^-=\mathrm{res}(X^p f)$
in this section only, and
$\mathcal D(f)=\alpha[f]_2^--\beta[f]_1^-$.
The projection eliminating $g$ has this form **on** (4):
$$
 \begin{split}
 \chi={}& k^2\mathcal D(\phi R/S)-k^3\mathcal D(S/\phi)
       -k^4\mathcal D(S/\phi^3)/4-vk\mathcal D(R/S)
       -vk^2\mathcal D(S/\phi^2)-kv^2\mathcal D(S/\phi^3)\\
       &-(v^3+3k^3v/4)J+
       k\big(-((x+a)\beta+(y+b)\alpha)U^2-\beta V^2+2\alpha U L_0\big).
                                                                    \tag{7}
 \end{split}
$$

Here are details of the identity. In the residues for $p=1,2$
we may replace $2k(\sqrt{Y+N^2/k}-S)$ by
$$
        C=k R/S+N^2/S-N^4/(4k S^3)
$$
even after multiplication by $\phi$. The next pure term has degree
$-8$ before multiplication, and all omitted mixed terms are lower.
On (4) we have $[C]_p^-=0$ and $[\phi C]_p^-=k r_{11-p}$ by
the rows already solved. Write
$M_p=[S/\phi^4]_p^-$, so $(M_1,M_2)=(x,y)$, and put
$(U_1,U_2)=(U,V)$. Substitution of $N=kS/\phi+vS/\phi^2+W$ gives
$$
 \begin{aligned}
 2k[W/\phi]_p^-={}&-k[R/S]_p^--k^2[S/\phi^2]_p^-
              -2kv[S/\phi^3]_p^- -v^2 M_p-2vU_p+k^3M_p/4,\\
 [\phi C]_p^-={}& k[\phi R/S]_p^--k^2[S/\phi]_p^-
       +(v^2-k^3/4)[S/\phi^3]_p^-+2v[W/\phi]_p^-\\
       &+[\phi W^2/S]_p^--k^2(vM_p+U_p).
 \end{aligned}
$$
In the first line the terms involving $W^2/S$ vanish by degree.
In both lines use $[N]_p^-=0$ to remove the negative tail of $W$
in the term linear in $N-kS/\phi$. Finally
$$
 \begin{aligned}
 [\phi W^2/S]_1^-&=V^2+2Ut-(x+a)U^2,\\
 [\phi W^2/S]_2^-&=2Vt-2(x+a)UV-(y+b)U^2+2UL_0 .
 \end{aligned}
$$
Take $k$ times the combination with coefficients $(-\beta,\alpha)$.
The terms in $t$ and the vector $(U,V)$ cancel, proving (7).

At $k=0$, (7) reads $\chi=-Jv^3$. If $v_+,v_-$ are the two
values from the cubic, (3), (4) and (6) give
$$
        v_+v_-=\frac{\rho^2\alpha\beta}{2jQ}.                     \tag{8}
$$
At infinity use a uniformizer $k^{-1/2}$. In the Laurent series
$v=\theta k^{3/2}+O(k)$, where
$\theta^2=(j-h)^2/(4Q)$. The unique term of order nine in (7) is
$$
          \chi=-J\theta(\theta^2+3/4)\,k^{9/2}+O(k^4).           \tag{9}
$$
We exclude zeros of $\rho\alpha\beta jh\ell QJ(h-j)$ and
$(j-h)^2+3Q$, and multiple roots of $\Delta$. The script below
exhibits ordinary data with all these properties.

As $Y_9$ varies with higher coefficients fixed, $\chi/k^2$ changes
by $\alpha$ times that variation. The other data in (3), (4) and
the row-10 solve are unchanged. By (8), (9) this is a level-set
problem for a function of degree $2+2+5=9$ on the smooth completed
curve. Away from finitely many levels, the nine points are simple,
are off $z=0$, and give exactly the nine completions in part 1.
There are no additional solutions with leading half-difference
zero for general data through row 9: in a genuine chart such a
half-difference would have degree at most eight, and the possible
$T$ readout has degree twelve. The square-root remainder would
then have $\rho=0$ by centering.

To count the positive-scale points, use just the real part over
$k>0$. At a simple root of $\Delta$ the two sheets meet, so no
endpoint there should be counted. Each compact circle contributes
an even number at a regular level. Each open arc contributes an
odd number precisely when the function tends to opposite infinities
at its two ends.

* For $Q>0$, the outer interval beyond the largest positive root
  gives an arc joining the two sides of the pole at infinity.
  Its count is odd by (9). There are no points over zero and
  $\alpha\beta j>0$ follows from (6).
* For $Q<0$, the interval between zero and the first positive root
  gives the open arc joining the two points at zero. There is
  no real tail at infinity. By (8), the signs differ exactly for
  $\alpha\beta j>0$.

This proves the parity formula. Even at an exceptional level, on an
arc with opposite ends the intermediate value argument gives a point
of the projected curve. At $z=0$ this assertion alone would not
justify the row-10 solve.

## 4. The remaining recovery from four real numbers

Form
$$
 \begin{aligned}
 r_0+r_1w&=\operatorname{rem}_{w,F}(\alpha f_9-d_9 f_{10}),\\
 s_0+s_1w&=\operatorname{rem}_{w,F}(\alpha f_7-d_7 f_{10}).
 \end{aligned}
$$
Here $r_i,s_i$ in the next formulas denote polynomials in $k$,
separate from the coefficients of the earlier residual. Write
$F=F_2w^2+F_1w+F_0$. We have
$F_2=jQ/h^2\ne0,\ \deg F_1\le1,\ \deg F_0\le3$. Compute
$$
 C_9=F_2 r_0^2-F_1 r_0r_1+F_0 r_1^2,\qquad C_7=r_0s_1-r_1s_0.
$$
Every successful point on this chart gives a common root.

For the degree bounds, start at $g=0$. Put $A_*=P+(zH+wD)/k$.
In $B$ only slots $4,2,1,0$ can depend on $z/k,w/k$.
The first three are affine in these ratios, and slot zero is at
most quadratic. Insert
$$
     r=R+k(A^2-2SB)+k^2(S/4-B^2)+k^3B/4-k^4/64 .
$$
In rows $14,13,12$ the squared $B$ has at most affine dependence
on the ratios. The first two solves multiply only the corresponding
$e_i$ by $2k$, and the last has also $2kP_{10}e_2$.
Thus $k^2 e_i$ have total degree at most three in $(k,w)$ and
$w$-degree at most two. At $10,9,7$ there is no product of two
$e_i$ and no contribution of $B_0$ to $B^2$ (slot 7 is missing).
Hence $f_i$ have total degree at most four and $w$-degree at most
three. We also need the following restriction on the terms of
total degree four. In rows 14 and 13 the coefficients of $B^2$
are independent of both ratios, so the homogeneous cubic parts
of $k^2e_2,k^2e_1$ involve only $k$. At row 12 the corresponding
part of $k^2e_0$ is at most linear in $w$. At $10,9,7$, this last
coefficient is multiplied in $A^2$ only by twice the corresponding
coefficient of $P$, and the other two are multiplied by at most
affine expressions in the ratios. Again $B^2$ is at most affine
there, since no two of the varying slots can add to one of those
three rows. Hence the homogeneous degree-four part of $f_i$ is at
most linear in $w$. In particular $k^2w^2,kw^3$ cannot occur.
Now $w^2$ reduces to a constant term of degree at most three
and a linear coefficient of degree at most one in $k$, and
$w^3$ gives the respective bounds four and three. This proves
$$
   \deg r_0,\deg s_0\le4,\qquad\deg r_1,\deg s_1\le3,
   \qquad \deg C_9\le9,\quad\deg C_7\le7 .
$$

For the general gcd claim it suffices to give **one actual source**
where both degrees are attained, the gcd is linear and $r_1$ is
nonzero at its root. The degree conditions and nonvanishing of
the first subresultant are open conditions on the irreducible
31-dimensional normalized A source. Use
$$
 \begin{aligned}
 L&=X^4+2X^2+3X,\quad \phi=X^4+11X^2+5X,\\
 H_0&=X^8+5X^6+7X^5+2X^4+13X^3+X^2+8X,\qquad T_0=H_0L,\\
 M&=(T_0+8H_0+2X^4+9X^2+7X)\phi+9T_0+5H_0+6X^2+17,\\
 A&=T_0+4H_0+7X^4+6X^2+13X+15,\qquad Y=M^2-9A^2+8H_0.
 \end{aligned}
$$
Then $(\ell,h,j,Q)=(-4,21,82,-769)$, and the monic gcd is
$k-9$ with $w=-81,\ z=-36,\ g=451/2$. These statements and the
remaining guards are exact checks in [two_quartics.py](two_quartics.py).
The source has the full target dimension by the chart and dominance
in [POLAR-LIFT](POLAR-LIFT.md) and [SYNTHESIS](SYNTHESIS.md).
Each removed proper source subset thus has image in a proper algebraic
subset of the target. This proves the quantifier in part 2.

Use the linear gcd, then $w=-r_0/r_1$, (3), (5) and (1).
Always check positivity, all divisions, and the original residual
$r\in\mathcal K$. The determinant and norm alone can have extraneous
roots. A passing reconstruction is sufficient even on an exceptional
target. In deciding density one must still take the union over
quartics and over all three possible endings before taking closure.
No bound on inverse parameters has been imposed.

Run `python -B two_quartics.py` with SymPy. The [replay](two-quartics-replay.txt)
checks the identities, pole coefficients, real root counts, the
linear gcd, and the reconstructed products. Changing the coefficient
of $X^3$ by one then rejects that same recovered shape. The check
concerns a fixed shape and gives no open gap.
