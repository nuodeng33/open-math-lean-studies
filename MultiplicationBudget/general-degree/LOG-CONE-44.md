# A global real degree −2 and complete weak inverse ends at 44

Use the centered monic chart of [HIGH-PAIR-44 §6](HIGH-PAIR-44.md).
A weak solution is $Y=FG+E'$ with monic factors of degrees 24 and 20,
$F,G\in V^2$ and $E'\in V$, where $V^2$ denotes the span of pairwise
products. Here $V=\langle 1,X,X^2,L,H,HL\rangle$ and
$E=\langle 1,X,X^2,L\rangle$. The two real product positions in
this pencil will be imposed separately. We use $[\,]_+$ for the
polynomial part at infinity and $\mathrm{res}$ for the $X^{-1}$
coefficient. No prior weak inverse is assumed. Generality here means outside a proper algebraic exception,
and the leading coefficient is one with row 43 zero.

**Theorem.** For every general real $Y$, a three-variable system
formed from rows 44 down through 19 has signed real count $-2$.
In particular it has at least two distinct regular real solutions.
Each gives a genuine real analytic two-parameter end of the full
weak inverse surface **with every target row fixed**, including
the cubic. The four-product space, the whole normalized pencil
modulo it and the low targets stay bounded along the end.
The final two factors themselves have unbounded old shifts.
Section 6 extends the construction to a whole curve, with both
signs of the first square discriminant. The [signed count of
markings](LOG-MARK-44.md) and [second real position](LOG-PAIR-44.md)
use that extension.

When the constant shift grows at most linearly in the octic shift,
the [cube-root calculation](CUBE-ENDS-44.md) instead applies under
its compactness assumptions.

## 1. The three equations

Use $L=X^4+dX^2+eX$, $W=L+c$, with real $d,e,c$.
The three upper constraints of HIGH-PAIR-44 §6 give
$$
 u=(Y_{42}-3d)/4,\quad v=(Y_{41}-3e)/4,\quad
 w=uv+(Y_{39}-Y_{42}Y_{41}+3de)/4 .
$$
Set
$$
 \begin{gathered}
 U=u-2d,\quad D=v-2e,\quad h=w-ue-vd+2de,\quad
 Z=(Y/L^3)^{1/4},\quad S=\sqrt{Y/W},\\
 R_k=\mathrm{res}(Z L^k),\quad
 \eta=R_0/h,\quad \Phi=\mathrm{res}(WS).
 \end{gathered}
$$
Require $h\ne0$. Work with monic formal roots and let
$$
 \begin{split}
 f_1&=\eta^2-\eta c+3c^2/8+2R_1/h,\\
 f_2&=-\eta^3+\eta^2 c-\eta c^2/8-c^3/8+2R_2/h .
 \end{split}                                                        \tag{1}
$$
The map under consideration is $(d,e,c)\mapsto(f_1,f_2,\Phi)$,
in this order. We first explain its algebraic origin, then prove
the signed count in §§2–4 and the full weak tails in §5.

Use
$$
 \psi=X^4+(u-d)X^2+(v-e)X,\quad
 H=[Z]_{>0}-\eta\psi,\qquad T=HL .
$$
This $H$ is centered with the prescribed $u,v,w$. One has
$$
   \mathrm{res}(S/H)=h f_1,\qquad
   \mathrm{res}(WS/H)=h f_2+(\eta+c/2)h f_1 .                       \tag{2}
$$
Indeed $D'=Z-H-\eta H/L$ has order at most zero with zero residue,
since $[H/L]_{>0}=\psi$. Expand
$$
 S/H=HL(1+\eta/L+D'/H)^2(1+c/L)^{-1/2}.
$$
The pure first terms contribute $h(\eta^2-\eta c+3c^2/8)$,
the terms linear in $D'$ give $2R_1$, and the square of $D'$
contributes nothing. For $WS/H$ the expansion with leading
$HL^2$ and exponent $1/2$ instead gives
$$
 h(c^3/16-\eta c^2/4+\eta^2 c/2)+2R_2+(2\eta+c)R_1 .
$$
Here the squared term starts at order zero with missing next
slot. This proves (2). Also $S-H^2(L+n)$ has degree at most
12 with correction missing 11, where $n=2\eta-c/2$.
This is the head $r=A=B=0$, $a_0=3c/2-2\eta$ of HIGH-PAIR-44 §6.
On $f_1=0$ we have $\delta=0$ by (19) of HIGH-PAIR-44.

Regularity qualifications can be made once for the data. The
curve $f_1=f_2=0$ is smooth on $h\ne0$ at a general target,
and its intersections with $\Phi=0$ are all regular.
Indeed the rows $Y_{31},Y_{27},Y_{19}$ enter the three expressions
triangularly with nonzero diagonal $1/(2h),1/(2h),1/2$.
Use generic smoothness of the incidence projected to the data,
also for the first two equations alone. The same dimension count
removes $a_0=0$ at the three-equation intersections, since it
involves $Y_{35}$ with nonzero slope at fixed $d,e,c$.
Require $Y_{41}\ne0$ and write
$$
 h=\tfrac{77}{16}(d-Y_{42}/11)(e-Y_{41}/11)+h_* .
$$
Require $h_*\ne0$. Then $UD$ is a **constant nonzero number**
on $h=0$, because $U=(Y_{42}-11d)/4,D=(Y_{41}-11e)/4$.
The simultaneous zeros of $h,R_0$ are transverse and have $R_1\ne0$
generically, by the independent slopes in $Y_{35},Y_{31}$.
No real-root enumeration of the actual target is required.

## 2. All unbounded quartic ends of the curve

The first equation requires
$$
            \xi=4R_1/h+2\eta^2/3\le0.                              \tag{3}
$$
We classify every sequence of real curve points escaping bounded
$d,e$. Take subsequences as needed. If $|e|\gg |d|^{3/2}$ in the
sense of an unbounded ratio, then
$R_0\sim\binom{-3/4}3 e^3$, $R_1=O(|e|^{13/3})$ and
$h=o(|e|^{5/3})$. Thus $h^2\xi$ is positive, impossible.
If $|d|\to\infty$ with $e$ bounded and tending to $\bar e$,
the leading terms are
$$
 \begin{split}
  h/d &\longrightarrow 7(11\bar e-Y_{41})/16,\\
  R_k/d^{3+2k}&\longrightarrow
       \tfrac14\binom{k-3/4}{3+2k}(Y_{41}-(15+4k)\bar e),
                       \qquad k=0,1.
 \end{split}
$$
These follow by choosing the single weight-three contribution in
the coefficient extraction. When $11\bar e\ne Y_{41}$, putting
$r'=Y_{41}/(11\bar e-Y_{41})$ gives
$\xi/d^4\to(8r'^2+24r'+27)/768>0$. At equality $R_0/d^3$
is nonzero and $h^2\xi/d^6$ has positive limit instead.

It remains that both magnitudes grow, with $m=e^2/d^3$ bounded.
The normalized residues $R_k/(h d^{2+2k})$ differ by $o(1)$
from $A_0,A_1,A_2$ given by
$$
 A_0=(15-4m)/32,\quad A_1=3(40m-19)/2048,\quad
 A_2=5(672m^2-2660m+437)/458752 .
$$
Indeed the required coefficient in
$(1+dX^{-2}+eX^{-3})^{k-3/4}$ is at drop $9+4k$.
The terms of the normalized $Y^{1/4}$ other than its leading
coefficient give $o(1)$, including at $m=0$ since $|e|\to\infty$.
Now $\xi/d^4=(8m^2+120m+27)/768+o(1)$. Thus $m$ is negative and
bounded away from zero, and $c/d^2$ is bounded by (1).
Use the coordinates
$$
    d=-t^2,\quad e=-\sigma\sqrt{-m}\,t^3,\quad c=C t^4,\qquad
                        \sigma=\mathrm{sgn}(h),\quad t>0 .
$$
At $1/t=0$, $f_1/t^8,f_2/t^{12}$ become precisely (1) with
$\eta,c,R_1/h,R_2/h$ replaced by $A_0,C,A_1,A_2$.
Call the resulting functions $E_1,E_2$. Also
$\Phi/(\sigma\sqrt{-m}\,t^{25})$ tends to
$$
 P(m,C)=
       \sum_{2i+3j+4k=25}
       \binom{1/2}{i+j+k}\frac{(i+j+k)!}{i!j!k!}
                                     m^{(j-1)/2} C^k .
$$
In fact $j$ is odd and $d^{11}e=\sigma\sqrt{-m}\,t^{25}$.

Exactly four real zeros of $E_1,E_2$ occur. The signs are
as follows, with $J=\det\partial(E_1,E_2)/\partial(m,C)$.

|Interval for $1000m$|$\mathrm{sgn}(J)$|$\mathrm{sgn}(P)$|
|---|---|---|
|$(-7119,-7118)$|+|+|
|$(-2658,-2657)$|−|−|
|$(-290,-289)$|+|−|
|$(-272,-271)$|−|−|

For an exact check use [log_cone.py](log_cone.py). The primitive resultant in $m$ is
$$
12544m^6+94080m^5+225008m^4+2225440m^3+
6608952m^2+3197880m+424521 .
$$
Real-root counting gives just four simple roots isolated as above.
The remainder on dividing the cubic by the quadratic in $C$
is linear with nonzero leading coefficient there. Substitution
of its rational root and numerator and denominator root counts in
the intervals give the sign table. This calculation is on fixed
universal leading coefficients, independent of all target rows.

All normalized expressions extend analytically at $1/t=0$ there.
The simple two-variable derivative proves that each limiting
point contributes exactly one end for each sign $\sigma$ and no
other unbounded quartic ends occur. The sign of the coordinate
Jacobian from $(t,m,C)$ to $(d,e,c)$ is $-\sigma$.
On an end where $\Phi$ tends to positive infinity its derivative
along the increasing $t$ direction of the solved curve is positive.
Thus the sign of the three-variable determinant on that end is
$-\sigma\,\mathrm{sgn}(J)$. At $\sigma=+1$ just the first end
goes to positive infinity and contributes $-1$. At $\sigma=-1$
the last three do and the sum is again $-1$.

## 3. The remaining ends at finite quartic and $h=0$

For bounded $d,e$ away from $h=0$, equation (1) bounds $c$.
At $h\to0$ the first equation forces $R_0\to0$, by positive
definiteness of $F(\eta,c)=\eta^2-\eta c+3c^2/8$.
Thus take one of the finitely many points $h=R_0=0$. At this
point $R_1\ne0$, so $F(\eta,c)$ has size comparable to $1/|h|$.
The second equation forces the limiting projective direction
of $(\eta,c)$ to obey
$$
 G(v)=v^3-v^2+v/8+1/8=0,\qquad v=\eta/c .
$$
The direction $c=0$ in this projective statement is impossible
because the leading cubic there is $\eta^3$. The cubic has just
one real root, simple with positive derivative, by its negative
discriminant. In particular $|c|\to\infty$ and $h c^2$ tends
to a nonzero limit.

Take $x=h,y=R_0$ as local coordinates and put
$$
        x=\lambda/c^2,\qquad y=v\lambda/c .
$$
The equations $f_1/c^2,f_2/c^3$ become
$$
               F(v,1)+2R_1/\lambda=0,\qquad
                   -G(v)+2 R_2/(\lambda c)=0 .
$$
At $1/c=0$ the derivative in $\lambda,v$ is invertible, and
$\lambda=-2R_1/F(v,1)$. Thus exactly two ends, one for each
sign of $c$, occur at each such point. The leading coefficient
of $\Phi$ in $c$ is
$$
  \binom{1/2}5\,\mathrm{res}(\sqrt Y/L^{9/2})
           =2\binom{1/2}5 (h+UD) .
$$
The sixth power contributes nothing by centering, and the last
identity follows from the three logarithmic drops of $Z^2/L^3$.
Consequently one end goes to positive infinity, the other to
negative infinity. Along either solved branch the derivative of
$\Phi$ in $c$ has sign $\mathrm{sgn}(UD)$ near the end.

For the contribution of the positive end write
$J_0=\det\partial(h,R_0)/\partial(d,e)$ at the point in question.
In coordinates $\lambda,v,c$ the three-variable determinant has
sign $\mathrm{sgn}(R_1 c\, UD)$ by the simple derivative above,
including the factors $c^2,c^3$. The change to $x,y,c$ has
determinant $\lambda/c^3$. Thus the contribution in $d,e,c$ is
$$
                     -\mathrm{sgn}(UD)\,\mathrm{sgn}(J_0).
$$
The sum is zero. In detail write $p=d-Y_{42}/11$ and
$e-Y_{41}/11=b/p$, $b\ne0$, on $h=0$. Let $g(p)$ be the
restriction of $R_0$ to this hyperbola. At a root,
$J_0=-(77/16)p\,g'(p)$. The signs of $g$ at the two ends of
the positive half-line are opposite to the signs at the
corresponding ends of the negative half-line, since
$g(p)\sim\binom{-3/4}3 b^3 p^{-3}$ at zero and
$g(p)$ is asymptotic to a nonzero multiple of $Y_{41} p^3$
at infinity. Thus the two sums of $\mathrm{sgn}\,g'$ with
$p$ increasing agree, whereas the extra factor $p$ reverses
one of them. As $UD$ has constant sign on the hyperbola,
the asserted cancellation follows.

## 4. The real degree

Orient the smooth curve $f_1=f_2=0,h\ne0$ by
$\nabla f_1\times\nabla f_2$. Sections 2 and 3 prove that $\Phi$
is proper on this curve. Its degree equals the signed count at
any regular value. For sufficiently large positive values the
sum comes entirely from the ends just found and is $-2$.
In particular the count at zero is $-2$, proving the assertion
about real regular solutions. This use of degree is restricted
to the one-dimensional curve. No properness of the original
seven-product map is assumed.

## 5. Lifting every regular triple to complete weak inverses

Let $\widehat G$ be centered monic of degree 20. At varying
$d,e,c$, assign its rows $18,17,16,15$ from $S$, and put
$\widehat F=[Y/\widehat G]_+$. Then
$[Y/\widehat G^2]_+=W$. For a freely chosen large constant $b$,
take
$$
 G=\widehat G+b,\qquad F=[Y/G]_+=\widehat F-bW .
$$
The equality is exact by monic division, since all subsequent
terms have negative order. In particular the $V^2$ requirements
on the two factors are unchanged. The output residual is
$$
 Y-FG=Y-\widehat F\widehat G
               -b(\widehat F-W\widehat G)+b^2W .
$$
Write $N=\widehat F-W\widehat G$, of degree at most 18.
Set $\epsilon=1/b$, and let $\pi$ reduce a polynomial of degree
at most 18 modulo $V$ to the 13 nonpivot slots. The required
weak equations can be taken as
$$
 \begin{gathered}
 \pi(N-\epsilon[Y-\widehat F\widehat G]_{\le18})=0,\qquad
     \mathrm{res}(Y/\widehat G)=0,\\
 \widehat F\text{ has its three required high reductions at }
                   18,17,15,\qquad
 \mathrm{res}(\widehat G/H)=\mathrm{res}(\widehat F/H)=0 .
 \end{gathered}                                                     \tag{5}
$$
Indeed the residue in the first line is the top residual row
19. At $\epsilon\ne0$ the first line gives exactly $Y-FG\in V$,
while the second gives membership in $V^2$ by [PENCIL-44](PENCIL-44.md).

Use variables $d,e,c$, the three lower octic slots at $4,2,1$,
and the thirteen coefficients of $\widehat G$ in degrees $0$
through 14 except 8 and 0. Set $\widehat G_8=S_8+s$ with $s$
an arbitrary bounded parameter, and $\widehat G_0=S_0$.
At $\epsilon=0$ all nineteen equations have a regular real
solution above each regular triple from §4. Here is a block
elimination proof, valid for every finite $s$.

* At fixed $H,d,e,c$ the projection of $N$ has invertible
  derivative in the thirteen free coefficients of $\widehat G$.
  In fact the derivative in $D$ is
  $-[(Y/\widehat G^2)D]_+-WD$. It has the leading action $-2W D$
  and the error has order at most $\deg D-2$.
  Rows from 18 down to 7 at nonpivots solve triangularly for
  degrees $14,13,12,11,10,9,7,6,5,3$ of the change.
  At the three remaining rows $6,5,3$ the columns on
  $X^4,X^2,X$ are $-2$ times multiplication by $L$ reduced
  by $H$, since all other terms there are in $E$.
  The latter determinant is $-h$ in the order $X^4,X^2,X$.
  The solution is
  $$
       \widehat G=[S]_++B,\qquad
           B=sH-\frac{\mathrm{res}(S)}h\psi.                       \tag{6}
  $$
  To check it, put $D'=S-\widehat G$. Then
  $Y/\widehat G=W\widehat G+2WD'+W(D')^2/\widehat G$.
  The last term has order at most zero with missing next slot.
  Since $L\psi\equiv-hX^3\bmod V$ and $WH\in V$,
  (6) gives $N\in V$. The same triangular solves show uniqueness.

* After this substitution
  $\widehat F=[WS]_+-W B+\text{constant}$, with $WB\in V^2$.
  The three high reductions on $[WS]_+$ determine precisely
  $H=[Z]_{>0}-\eta\psi$. For verification first write
  $Z=H+\eta H/L+D'$ as in §1. The series $WS$ then
  agrees with $H^2(L^2+aL)$ modulo degree at most 16 with slot
  15 of the error missing, where $a=2\eta+c/2$.
  Here $D'$ is of order zero with zero residue.
  For the derivative of the three reductions, vary $\Delta H$
  on $X^4,X^2,X$. In
  $[WS]_+-H^2(L^2+aL)$ the leading change is
  $-2H L^2\Delta H-\Delta a H^2L$ modulo degree at most 16
  with slot 15 missing. The change of $a$ removes degree 20.
  Dividing by $HL$ converts the tested rows to $6,5,3$,
  since a bounded degree-16 error with slot 15 absent gives
  order four with slot three absent. This yields the same
  invertible projected multiplication by $-2L$ as above.
  In particular no nonlinear choice of $H$ is needed.

* The last two residues are precisely (2), because $B\in V$
  and $WB\in V^2$. The first-line residue in (5) equals
  $2\mathrm{res}(WS)=2\Phi$ by the expansion in the first
  step. The remaining three equations are therefore an invertible
  triangular combination of the ones in §4. Their derivative
  is invertible.

Apply the analytic implicit function theorem at any finite $s$
and at $\epsilon=0$. For both signs of $\epsilon$ sufficiently
small and nonzero this supplies actual weak inverses. They retain
the full given target. The free parameters can vary over an
interval in $s$ and a punctured interval in $\epsilon$.
Regularity of the eliminated system holds at all these solutions.
The two parameters can be read off using their definitions
from $G$ and the recovered $c=[F/G]_0$, so these are actual
surface patches. Distinct limiting triples stay separated.
The limiting pencil is
$$
   G\equiv [S]_+\pmod V,\qquad
   F\equiv [WS]_++\frac{\mathrm{res}(S)}hW\psi\pmod V .
$$
The dependence on $s$ disappears here. In particular the
limiting classes satisfy $F\equiv W\widehat G\bmod V$ with
$\widehat G$ from (6), and the two computed limits of the
residue levels have not supplied two real product directions.
This last test is separate.

All real-degree claims above concern general $Y$. For a first
application the part of generality involving the three-equation
system uses only rows down through 19. Lower target entries can
then be arbitrary in the lifting argument. No assertion is made
that a regular triple in §4 is a regular seven-product inverse.

## 6. Every point of the real curve, with either sign of the discriminant

There is a stronger use of §§2–4. For **every** real $\lambda$
the function $2\Phi-\lambda h a_0$ on the same oriented curve has
degree $-2$. Indeed $h a_0$ is $O(t^9)$ at the unbounded
quartics in §2, and $O(1/c)$ at the ends of §3, both strictly
lower than the respective orders of $\Phi$. This is a proper
homotopy on every bounded interval of $\lambda$. Consequently
every regular $\lambda$ in this sense gives at least two regular
real solutions of
$$
               f_1=f_2=0,\qquad 2\Phi-\lambda h a_0=0 .            \tag{7}
$$
At a general target $a_0$ never vanishes at such a solution, since
$\Phi$ would have to vanish also, excluded in §1. If $\lambda\ne0$
then $\Phi\ne0$ as well.

More intrinsically, **every real point of the curve** $f_1=f_2=0$
where $\Phi a_0\ne0$ gives an end of the full weak inverse surface.
The limiting classes of $F,G$ are those in §5. The same limiting
point is approached with **both signs of $\delta$** and the same
sign of $h$. All coefficient equations hold including the cubic.
The construction varies analytically in the curve point locally,
and on compact subarcs avoiding the exclusions it holds uniformly.

### Exact cancellation of the singular terms

In §5 take the $s=0$ convention for $\widehat G_8$.
Put $s=1/u'$, $b=s^3/\lambda$, and
$$
       G=\widehat G+sH+b,\qquad
       J=Y/\widehat G^2,\quad P=[JH]_+,\quad
       F=\widehat F-sP-bW+s^2 .
$$
Here $u'$ denotes a scalar, distinct from the octic slot $u$.
The formula for $F$ is again $[Y/G]_+$, since
$YH^2/\widehat G^3$ has polynomial part one. The condition
$F\in V^2$ stays exactly that on $\widehat F$, because
$P\in T+cH+\Pi_6$. Put
$$
 N=\widehat F-W\widehat G,\quad B=\widehat G-HP,\quad
 C=\widehat F H-\widehat G P,\quad D_0=Y-\widehat F\widehat G .
$$
Their orders are at most $18,16,19,19$ respectively.
The slots $18,17,15$ of $B$ are zero. Modulo $V$ the exact
condition $Y-FG=0$ reads
$$
          N+\lambda u' B+\lambda u'^2 C-\lambda u'^3D_0
                                          -P/u'=0\pmod V .         \tag{8}
$$
The omitted terms are old because $WH\in V$.

For a polynomial $A$ let $A^-$ delete row 19 and all higher
rows. For polynomials of degree at most 18 define
$$
        \mathcal L(A)=[HA/\widehat G]_+,\qquad
        \ell(A)=\mathrm{res}(HA/\widehat G) .
$$
The class of $\mathcal L(A)$ modulo $V$ depends only on
$A_{18},A_{17},A_{15}$. Indeed $H/\widehat G$ starts at
$X^{-12}$ and has zero next slot. Thus $\mathcal L$ and $\ell$
both vanish on $V$ modulo old terms or as scalars, respectively.
Also $\ell(P)=0$. As $J-W=N/\widehat G+O(X^{-21})$,
$$
               P\equiv\mathcal L(N)\pmod V,\qquad
                  \mathrm{res}(JH)=\ell(N).
$$
Use the three rows $18,17,15$ in (8) to replace $P/u'$ modulo
$V$. Use its row 19, namely
$\mathrm{res}(JH)=u'\,\mathrm{res}(Y/\widehat G)$, and the
other rows to replace $\ell(N)$. The resulting equivalent
equations for $u'\lambda\ne0$ are regular at zero.
$$
 \begin{aligned}
 0={}&\pi\!\left(N+\lambda u' B+\lambda u'^2 C^-
             -\lambda u'^3 D_0^-+\lambda u'\mathcal L(C^-)
                                  -\lambda u'^2\mathcal L(D_0^-)\right),\\
 0={}&\mathrm{res}(Y/\widehat G)+\lambda\ell(B)
                      +\lambda u'\ell(C^-)-\lambda u'^2\ell(D_0^-).
 \end{aligned}                                                     \tag{9}
$$
For the converse, the added $\mathcal L$ terms have order at
most six, so the three rows used in the first substitution are
unchanged. The remaining scalar equation restores exactly row 19.
All operations use only the displayed high constraints, with
no division by a location discriminant.

At $u'=0$ the first equation again gives (6) at $s=0$.
The high reductions and the two residues remain those of §5.
We have $J-W=O(X^{-12})$ there, and $P-WH$ has degree at most
zero. Consequently
$$
 \ell(B)=-\mathrm{res}(H^2P/\widehat G)
       =-\mathrm{res}(W H^3/\widehat G)=-h(c-n)=-h a_0 .
$$
For the second equality the constant discrepancy gives no
residue by degree. For the third use
$\widehat G/H^2=L+n+O(X^{-4})$ with missing correction slot
$-5$. Thus the last equation in (9) is precisely the last one in
(7). At every regular solution with fixed nonzero $\lambda$ the
same nineteen-variable implicit function argument applies.
Alternatively solve for $\lambda$ itself since the final derivative
at fixed curve point is $-h a_0\ne0$. This gives the stated
two-parameter families in a curve coordinate and $u'$.
The curve is smooth by §1, and all limiting solves are unique on
their indicated coordinate neighborhoods.

### The sign on the two sides

Write $R=H+r\psi-AX^2-B'X$ for the distinguished octic of
HIGH-PAIR-44, with $B'=J_{-3}$ and $A=J_{-2}$.
Rows $18,17,15$ of $N$ in (9) are $O(u'^2)$. Therefore
$A,B',J_{-5},r$ are $O(u'^2)$, using
$J-W=N/\widehat G+O(X^{-21})$ and the missing next slot.
These high invariants are unchanged by the two old shifts.
The residue $\mathrm{res}(JR)$ is also unchanged, as in
HIGH-PAIR-44 §3. Hence
$$
 -h\delta/4=\mathrm{res}(JR)
       =\mathrm{res}(JH)+O(u'^2)
       =u'\mathrm{res}(Y/\widehat G)+O(u'^2).
$$
In particular
$$
                       \delta=-8u'\Phi/h+O(u'^2) .                \tag{10}
$$
Here the displayed coefficient uses the limiting data. Moreover
$P\bmod V=O(u'^2)$, so the shift $-P/u'$ disappears modulo $V$
in the limit. This verifies the common limiting classes.
The sign statement is about the minimum first square coordinate.
A finite position with positive first coordinate still must solve
the other square conditions.
