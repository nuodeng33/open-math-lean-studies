# A geometric continuation is not dominant at row 17

Use [FIFTH-MARK](FIFTH-MARK.md), [CATALAN-TAIL](CATALAN-TAIL.md)
and the notation and elementary tests of
[SINGLE-29-44](SINGLE-29-44.md). All statements are in the
centered monic real model.

**Global projection theorem.** Prescribe a monic centered
degree-32 block $Z_{\ge5}$, with 26 free real entries. Seek
a real six-product C continuation with eighth-degree factor
$S$ agreeing with this block. From the same five-product space
ask for a seven-product continuation agreeing through row 17
with
$$
                          Y=[\sqrt{Z^3/S}]_+.                       \tag{1}
$$
Only $Z_{\ge5}$ is needed for the asked-for block of $Y$.
The set of degree-32 blocks admitting such joint continuations
has real dimension **exactly 25**. Its closure is contained in
a proper algebraic subset. The restriction includes both orders
of the last products and all serial continuations of the fifth
space. It concerns the geometric linkage with the *same* fifth
space and the given C ending. There is no exclusion for
unrelated degree-44 or degree-32 inverses. With agreement at
44 requested only through 18 and the same $Z_{\ge5}$ given,
the joint image contains a nonempty real open set. Section 7
proves both sharpness assertions. Section 8 gives the same sharp
dimension 25 for the degree-44 projection, and distinguishes a
weaker matching requirement. Compare [the universal projection
through 18](GEOMETRIC-JOINT.md).

**At a fixed regular state.** Once there is a true second
product position, the defect at row 17 has a free affine pivot
independent of the entire marking test. A second pivot controls
row 16. With one additional open guard five independent
terminal coefficients of the C output give an affine bijection
to the five defects at $17,16,15,14,13$. Thus one can choose
these parameters to remove all five defects. Such compensation
changes the degree-32 block, so there is no conflict with the
global projection theorem. Section 6 gives an exact real
joint example through row 13.

## 1. The geometric head

Use
$$
\begin{gathered}
 L=X^4+dX^2+eX,\quad
 H=X^8+uX^6+vX^5+\cdots,\quad T=HL,\quad
 U=u-2d,\quad J=v-2e,\quad h=\operatorname{res}(H/L),\\
 E=\langle1,L,X^2,X\rangle,\quad V_8=E+\langle H\rangle,
 \qquad V=V_8+\langle T\rangle,\\
 S=H+rL+gX^2+jX+s_0,\quad
 M\in T+V_8,\quad D=qS+fL+mX^2+nX,\quad P=M^2-D^2,\\
 Z=S(P+V_1)+V_2,\qquad V_1,V_2\in V,\qquad
 W=V_1+V_2/S,\qquad A_*=\sqrt{P+W}.
\end{gathered}
$$
In (1) we may use the exact C output on the preceding line,
since a change below row 5 changes (1) only below 17.
Thus $Y=[S A_*^3]_+$. Through the orders tested here the
discarded negative powers are immaterial. The first five
products form the space $V+\langle P\rangle$ with the first
mark $P=(M+D)(M-D)$. We fix the scalar in $M$ to zero.
Shifting the scalar of $D$ to use the displayed formula
changes $P$ by an old readout, absorbed in $V_1$.

First assume $h\ne0$. The two roots in FIFTH-MARK (6) are
$$
       b=\pm q/2,\qquad r_0=-q^2 h/2,\qquad r_1=0.                 \tag{2}
$$
For $C(P+bC)=Y$, the degree-20 inverse class is
$$
 \begin{split}
  [C]_+&\equiv SM-b S^2+\Gamma\bmod V,\\
  \Gamma&=-q\{mLX^2+nLX+(Un+Jm)X^3\}\\
        &\phantom{=}-5b^3\{ULX^2+JLX+(h+2UJ)X^3\}.                \tag{3}
 \end{split}
$$
Here and below the equalities of classes hold at either root.
For verification expand the Catalan expression for $C$.
Up to terms in $E$ and negative powers the required part is
$$
 SM-bS^2+(2b^2-q^2/2)S^3/M
       -qS^2(fL+mX^2+nX)/M -5b^3 S^4/M^2
       +\tfrac32 S W/M .
$$
The last term has old polynomial part: on the $T$ term of
$W$ use $ST/M=S+O(X^4)$ with cubic missing in the error.
The other terms of $W$ give degree at most four with cubic
missing. The next Catalan term has this same degree bound,
as do the neglected binomial terms reaching positive degrees.
Also $S^2L/M$ agrees with $S$ up to such an error.
Taking the residue over $H$ leaves
$(2b^2-q^2/2)h$ by the logarithmic drops, proving (2).
Finally $S^2/M=S/L+O(1)$ with zero effect of the error
in the two low columns, and $S^4/M^2$ agrees with
$(S/L)^2$ up to the same old degree-four error.
This gives (3) by reduction. In particular the whole mark
test is independent of $V_1,V_2$.

Set
$$
 R=\frac C{P+2bC},\qquad
 \mathcal J=1/R=L+c+A X^{-2}+B X^{-3}+\cdots .
$$
The cross term in (3) gives
$$
 A=Ur-g,\qquad B=Jr-j,\qquad
 \mathcal J_{-5}=rh-(u-d)B-(v-e)A .
$$
Indeed $[\mathcal J S]_+\in V$ by CATALAN-TAIL §2, or
one can check these three rows in the displayed expansions.
In the notation of SINGLE-29-44, $K_1=b$. Consequently the
six-by-six determinant of FIFTH-MARK is
$$
             h^2 A(q^2-b^2)=3h^2 A q^2/4.                         \tag{4}
$$
Call the state regular if $h A q\ne0$.

## 2. Independent defects at 17 and 16

At a regular state fix either sign in (2) admitting a true
second mark, allowing a true degree-20 product at infinity.
Use the unique six-row solve of FIFTH-MARK §§3,5. Thus for
the solved $u'\in V$ of $T$ coefficient $x$ put
$$
             G=[C-u'R]_+,\qquad F=P+bG+u'+x^2 .
$$
Then $FG$ agrees through row 18 with $Y$ and the remaining
defects outside the old readouts are unique. Write $E_i$ for
the coefficient at $i$ of $Y-FG$ at $17,\ldots,13$.
The readout in $V$ does not affect these slots.

Consider arbitrary finite changes
$$
       \Delta V_1=t_2X^2+t_1X,\qquad
       \Delta V_2=s_4X^4+s_2X^2+s_1X .
$$
Throughout this variation the mark, both roots and the matrix
in (4) are unchanged. The exact change through row 13 is
$$
   \Delta Y=\tfrac32(S A_*\,\Delta V_1+A_*\,\Delta V_2)
                                                  +O(X^{12}).       \tag{5}
$$
Indeed the first neglected quadratic has degree at most zero.
The change in $C$ has degree at most $-2$ and the change of $R$
at most $-26$. For the first seven negative entries use
$$
 \begin{split}
  \Delta C
    &=\tfrac32 R\,\Delta V_1
      +\tfrac32 b(t_2 X^{-6}+t_1 X^{-7})+O(X^{-8}),\\
  R(L+c)&=1-A X^{-6}-B X^{-7}+O(X^{-8}).
 \end{split}
$$
For the first formula, divide (5) before truncation by
$P+b(C+C_{\rm new})$, using the actual quadratic error bound
just given. For the $\Delta V_1$ term this replaces the factor
by $R(P+bC)/(P+W)$ through the required orders.
Use $R C/P=X^{-8}+O(X^{-10})$ and $\deg(W/P)\le-12$.
The term involving $\Delta V_2$ starts at most at $-8$ in $C$.

By uniqueness of the first six equations it follows that
$$
 \begin{gathered}
 \Delta u'=\tfrac32\{\Delta V_1-(b/A)t_2(L+c)\},\qquad
 \Delta x=0,\qquad \Delta G=\tfrac32(b/A)t_2,\\
 \Delta(Y-FG)=\tfrac32
  \bigl\{(S A_*-G)\Delta V_1+A_*\Delta V_2
        -(b/A)t_2(F-(L+c-b)G)\bigr\}+O(X^{12}).                   \tag{6}
 \end{gathered}
$$
Here $\Delta F\Delta G$ has degree at most four. These are
finite-change identities, so all the defect responses in
the five rows are affine.

In particular
$$
       \Delta E_{17}=\tfrac32 b(t_1-Bt_2/A).
$$
For $t_2=0$ the changes of $E_{17},E_{16}$ are precisely
$(3b t_1/2,3s_4/2)$. This follows also from
$S A_*-G=bS^2+O(X^{12})$ and the centering of $S,A_*$.
Thus even after fixing the state, $S$, a genuine second
position and every other terminal coefficient, row 17 imposes
one independent equation. The simultaneous two defects impose
two. For a given fixed $Z$ the varying $t_1$ is not a free
repair of that same block: it changes row 9 of $Z$.

## 3. Five triangular compensations

Assume additionally
$$
    \sigma=\operatorname{res}((S-H)L^2/H)=JA+UB-rh\ne0.             \tag{7}
$$
This expression follows by using
$L^2/H=1-U X^{-2}-J X^{-3}+\cdots$ and expanding the fifth
drop, or directly by multiplying $S-H$.
With $t_1=(B/A)t_2$, so that $E_{17}$ stays fixed, the
change of $E_{15}$ is exactly
$$
                      \Delta E_{15}=\frac{3b\sigma}{2A} t_2 .
$$
Indeed write $D_0=F-(L+c-b)G$. Its entries at $18,17,15$
are $A,B,\mathcal J_{-5}+(2v+e)A+(2u+d)B$.
Here $F/G=\mathcal J-b+O(X^{-8})$ by the quotient equations.
In (6) the $t_2$ derivative at 15 after the $t_1$ adjustment
and removal of $3b/(2A)$ is
$$
          2vA+2uB-\mathcal J_{-5}-(2v+e)A-(2u+d)B
                         =JA+UB-rh .
$$
No change $s_i$ affects row 15 because $A_*$ is centered of
degree twelve. Having set 17 and 15, use $s_4$ to set 16
and $s_2,s_1$ to set 14 and 13. These last three pivots are
$3/2$. This proves the affine bijection with five defects.
Neither (2) nor the independence at 17 uses (7).


## 4. Dimension over the prescribed block $Z_{\ge5}$

Here are the independent coordinates before imposing the
second mark or lower-tail equations. They cover the entire
specified C family after normalization.

| Variables | Number |
|---|---:|
| $H,L$ | 8 |
| The four nonconstant corrections of $M$ and $q,f,m,n$ | 8 |
| The four coefficients of $S-H$ | 4 |
| $V_1$ on $T,H,L,X^2,X$ | 5 |
| $V_2$ on $T,H$ | 2 |

In total there are 27 real parameters. A constant term in
$V_1$ is absorbed into $V_2$ since $S\in V$, and the terms
of $V_2$ on $E$ have no effect at the requested cut. The
coefficients are unrestricted before the tests, with no need
for uniqueness of the map from these parameters to the
prescribed degree-32 block.

On $h q\ne0$, equation (2) gives $r_0\ne0$, excluding serial
histories as in SINGLE-29-44 §4. Each true second mark imposes
at least one algebraic condition on the first twenty parameters,
independently of the last seven. For clarity we prove this
even on the hypersurface $A=0$.

Use the coordinates $(p,2w,2y,c_1,c_2,c_3)$ of
SINGLE-29-44 (3). In the basis with first entry $H$, write
$$
 \begin{split}
 \mathcal Q(a,f,m,n)&=(a^2,am,an,2fm-Uf^2,2fn-Jf^2,2mn-hf^2),\\
 R_s&=\mathcal Q(1,r,g,j),\qquad
 D_s=\mathcal Q(q,qr+f,qg+m,qj+n),\\
 B_s&=(0,0,0,\ qm+5b^3U,\ qn+5b^3J,\
                      q(Un+Jm)+5b^3(h+2UJ)).
 \end{split}
$$
The six entries with the middle pair halved are exactly
$$
     (p,w,y,c_1,c_2,c_3)
             =D_s+\lambda(bR_s+B_s)+\lambda^2 R_s/4 .              \tag{8}
$$
This follows from (3), so not one of $V_1,V_2$ is needed.
Take these two univariate polynomials
$$
 \begin{split}
 f_4&=\bigl(4(Jw-Uy)(c_1y-c_2w)-p(Jc_1-Uc_2)^2\bigr)/\lambda,\\
 l&=hy,\qquad n_*=p(hc_2-Jc_3)+2Jwy,\\
 f_6&=(8wy l^2-h n_*^2-4p c_3l^2)/\lambda .
 \end{split}                                                       \tag{9}
$$
They are the cubic and quartic square obstructions of
SINGLE-29-44 §5, with no row changes allowed, so one may
use $c_2,c_3$ directly in the quartic. Both are polynomials
of degrees at most four and six. A genuine finite nonzero
mark requires a common root. An infinite position requires
both leading coefficients at the stated bounds to vanish,
by the same tangent test. Thus the homogeneous resultant at
degrees four and six vanishes in either case.

This resultant is nonzero as a polynomial for each choice
$b=\pm q/2$, even after imposing $A=0$. Indeed set
$$
    (U,J,h,q,f,m,n,r,g,j)=(1,2,1,2,1,1,3,1,1,3).
$$
These values can be taken with $L=X^4$ by choosing the three
independent head entries of $H$. Then $A=0$. The two polynomials
have the full degrees and the respective resultants for
$b=1,-1$ are
$$
              425489005574305359705/4,\qquad 44235398001857409 .
$$
See §6 for the exact replay. The locus $A=0$ is an irreducible
graph since $A=Ur-g$. This proves that the mark condition
lowers the dimension by at least one both on the unrestricted
parameters and on that graph.

Consequently for $h q\ne0,\ A=0$ the image has dimension
at most $27-2=25$ already. For $h A q\ne0$ the mark condition
and the additional equality $E_{17}=0$ in §2 give the same
upper bound, since the second condition uniquely determines
the $X$ coefficient of $V_1$ with no effect on (9). The
argument is taken separately for the two choices of root.
There is no assumption that a mark can be recovered uniquely,
nor a need to count its number of lifts at a singular state.

## 5. The two remaining exceptional sets

### Vanishing $h$

When $h=0$, write
$\psi=X^4+(u-d)X^2+(v-e)X$. Then $L\psi-H\in E$.
Replacing $H$ by $H+\tau\psi$ preserves both $V_8$ and
$V$ since the new $T$ differs from $T$ by $\tau L\psi$.
All data $S,M,D,P$ may be kept as polynomials in the new
coordinates, with $V_1,V_2$ likewise unchanged or reduced
again at the ignored rows. This is a one-parameter redundancy
inside the codimension-one locus $h=0$. Equivalently one
can set the quartic coefficient of $H$ to zero. Thus even
before imposing any further condition the block image has
dimension at most 25.

### Vanishing $q$ with $h\ne0$

Put $R_0=S/M$ only in this subsection and write
$\operatorname{neg}_5$ for negative slots $-1$ through $-5$.
On this hypersurface the following extra condition is necessary
for **all** the continuations under discussion:
$$
           \operatorname{neg}_5(R_0 D^2)\in
                         \operatorname{neg}_5(R_0 V).               \tag{10}
$$
The proof below for the serial histories assumes
$S-H\notin\mathbb R$. The omitted set itself has an additional
three equations and is harmless for the bound.

Indeed $D\in E$ now, and (2) gives just $b=0$. Let
$C=Y/P$ and $R=C/P$. Expansion of $S(P+W)^{3/2}/P$ gives
$$
 C=SM-\tfrac12 R_0 D^2+\tfrac32 R_0 V_1
                         +\tfrac32 V_2/M
                         +\tfrac38 a^2 R_0+O(X^{-8}),              \tag{11}
$$
where $a$ is the coefficient of $T$ in $V_1$. For the quadratic
term use $S W^2/P^{3/2}=a^2 R_0+O(X^{-8})$, since $W=aT+O(X^8)$.
The linear replacement of $S/\sqrt P$ by $R_0$ has error
$O(X^{-20})$ before multiplying by $W$. Also for any $v'\in V$
the quotient $v'/M$ is a constant plus a scalar multiple of
$R_0$ up to $O(X^{-8})$, by subtracting a multiple of $M$
and using $H-S\in E$. Hence the only term on the right of
(11) potentially outside the span in (10) in the five
negative slots is the one involving $D^2$.

For the parallel continuations the necessary negative entries
of $C$ lie in $\operatorname{neg}_5(RV)$ by FIFTH-MARK (8).
This space is contained in $\operatorname{neg}_5(R_0V)$.
In fact
$$
                 R=R_0+\tfrac32 a R_0/T+O(X^{-20}),
$$
since $D^2/M^2=O(X^{-16})$, and multiplication by $V$ gives
only an extra scalar multiple of $R_0$ at these orders.
This proves (10) in the parallel case.

In the serial cases, as in SINGLE-29-44 §4, divide the actual
output by $P$. Its form is
$$
 C= S' M' + v' S'M'/P + w' V'/P + a' + O(X^{-8}),                  \tag{12}
$$
where $S'\in H+E$, $M'\in T+V_8$, $V'$ is either $S'$ or
$M'$, $v',w'\in V$, and $a'$ is a scalar. Agreement through
17 suffices because division by $P$ puts every unknown row
at order at most $-8$.

The polynomial part of the second summand is old: on the
$T$ column use $S'M'T/P=S'+O(X^4)$ with the cubic missing,
and on the lower columns use the same centering. The third
summand has degree at most zero. Thus (3) implies
$S'M'\equiv SM\bmod V$. Comparing the four cross entries of
the basis of $V^2/V$ gives $S'=S+\gamma$ with scalar $\gamma$.
Comparing $H^2,HX^2,HX$ next forces $M'-M$ to be a multiple
of $L$ up to a constant. But $SL\notin V$ for nonconstant
$S-H$ since the projected multiplication by $L$ on
$\langle L,X^2,X\rangle$ has nonzero determinant up to the
factor $h$. Thus $M'=M+\eta$. The terms besides $SM$ in (11)
have degree at most eight, so row 12 of (12) forces
$\gamma=0$.

It follows that $v'S'M'/P=R_0 v'$ up to a scalar multiple
of $R_0$ and $O(X^{-8})$. The possible extra multiple comes
from $\eta S v'/P$. If $V'=S$, the third summand likewise
gives a multiple of $R_0$ at the required orders. If
$V'=M+\eta$, it gives $w'/M+O(X^{-8})$, already treated
after (11). This proves (10) also in the serial cases.

Finally the right-hand space in (10) has dimension at most
four. Two independent kernel columns are $M$ and $L+c_0$,
where $[M/S]_+=L+c_0$. Indeed $M/S$ has zero residue so that
$R_0(L+c_0)=1+O(X^{-6})$. The rank of the augmented matrix
in (10) therefore has to be at most four. This is one or
more additional algebraic restrictions even on $q=0$.
To see this take
$$
 L=X^4,\quad H=X^8+X^3,\quad S=H+X^2,\quad M=T,\quad D=L+X .
$$
Here $R_0=X^{-4}+X^{-10}+O(X^{-15})$. The original columns
span the first four negative slots and have zero fifth entry,
whereas $R_0D^2$ has fifth entry 2. Thus an order-five minor
is nonzero on the irreducible hyperplane $q=0$, as needed.

This completes the dimension bound in every case. The maps from
the polynomial parameters to the truncated blocks are algebraic,
so the same bound holds for the Zariski closure of the resulting
block set. In particular the conclusion is a failure of
dominance over general prescribed $Z_{\ge5}$, not merely the
failure of a chosen inverse.

## 6. A real compensated example and reproduction

Take
$$
 \begin{gathered}
 L=X^4,\quad H=X^8+X^3,\quad S=H+L+X^2,\quad M=T,\qquad
 D=2S-6L+X^2+3X,\\
          P=T^2-D^2,\qquad b=1,\qquad \lambda=-2 .
 \end{gathered}
$$
Here $A=-1,B=0,\sigma=-1$ and the determinant (4) is $-3$.
The other product at $\lambda=-2$ has mean $T-S$ and
half difference
$$
             \sqrt3\,(S-4L+2X^2/3+2X).
$$
Indeed the difference of their squares agrees with
$P-2(S T-S^2-2LX^2-6LX-5X^3)$ modulo $V$, as checked
by direct expansion. This mark works throughout the following
terminal changes.

At zero terminal coefficients the defect column in order
$17,\ldots,13$ equals
$$
            (145,2009/3,329/2,193/2,-877/6)^t.
$$
Use only $V_1=t_2X^2+t_1X$, $V_2=s_4X^4+s_2X^2+s_1X$.
The response matrix in that order is
$$
  \frac12\begin{pmatrix}
       0&3&0&0&0\\
       -6&0&3&0&0\\
       3&0&0&0&0\\
       6&0&0&3&0\\
       3&0&0&0&3
  \end{pmatrix}.
$$
Thus the choice
$$
 (t_2,t_1,s_4,s_2,s_1)=
       (-329/3,-290/3,-5992/9,155,1864/9)
$$
gives a real joint example with $Y$ matched through 13.

Run [geometric_tail.py](geometric_tail.py) with Python, SymPy
and assertions enabled. See the [local replay](geometric-tail-replay.txt).
The script uses exact square-root recursion, triangular division,
the six linear equations and the resulting actual product.
It checks the mark with the real radical, the defect column,
all five response columns, the compensated example, the two
resultants in §4, the rank obstruction in §5, and the last
symbolic simplification in §3.

## 7. Sharpness by a regular real projection

Use the compensated example of §6 with $b=q/2$. Add the
position $\lambda$ and one variable $a$ to the 27 parameters
of §4. Here $a$ denotes the product of the octic and quartic
entries of the half difference in the $H,L,X^2,X$ basis.
On $p>0$ the three marker equations in these coordinates are
$$
     2aw-Ua^2-pc_1,\qquad
     2ay-Ja^2-pc_2,\qquad
     2wy-ha^2-pc_3,                                                  \tag{13}
$$
set equal to zero. Use (8) for the entries. These are
equivalent to the real square test by dividing
$(a,w,y)$ by $\sqrt p$ after taking the octic entry
to be $\sqrt p$. A nonzero finite position suffices.

Use the ordered variables
$$
\begin{split}
 &(d,e,u,v,H_4,H_3,H_2,H_1),\
       (M_H,M_L,M_2,M_1),\
       (q,f,m,n),\
       (r,g,j,s_0),\\
 &((V_1)_T,(V_1)_H,(V_1)_L,(V_1)_2,(V_1)_1),\
       ((V_2)_T,(V_2)_H),\quad
       (\lambda,a).
\end{split}
$$
Subscripts on $M,V_1,V_2$ refer to basis coordinates, with
$M=T+M_HH+M_LL+M_2X^2+M_1X$. The output list is
$Z_{30},Z_{29},\ldots,Z_5$ followed by (13). At §6 the two
extra coordinates are $(-2,-9)$, $p=3$, and all three
marker equations vanish. The exact determinant of this
29 by 29 derivative is
$$
                        22197203278823424 .
$$
See [geom_jac.py](geom_jac.py) and the
[replay](geom-jac-replay.txt). The script takes the coefficient
of a first variation in each parameter separately by
polynomial differentiation over the rationals.

The inverse function theorem now allows all 26 entries of
$Z_{\ge5}$ to vary in a full neighborhood with the marker
equations kept zero, and identifies these entries with local
coordinates on the true marked incidence. All guards in §§2–3
remain nonzero after shrinking the neighborhood. In particular
the linear solve matches through row 18. A change of the
$X$ coefficient of $V_1$ is a tangent direction on this
incidence and has nonzero derivative on $E_{17}$.
Since $E_{17}=0$ at the compensated point, its zero set on the
incidence projects to a smooth 25-dimensional submanifold of
the prescribed block space. With §§4–5 this proves the exact
dimension statement.

One obtains some further sharp dimensions on the **regular**
locus with $\sigma\ne0$ in (7). The table keeps precisely the
part of $Z$ needed for the requested rows of (1), except for
the first line which uses the original 26-entry block.
$$
 \begin{array}{c|c|c}
 \text{prescribed block}&\text{rows matched in (1)}
                              &\text{image dimension on this locus}\\ \hline
 Z_{\ge5}&Y_{\ge18}&26\\
 Z_{\ge5}&Y_{\ge17}&25\\
 Z_{\ge4}&Y_{\ge16}&25\\
 Z_{\ge3}&Y_{\ge15}&24\\
 Z_{\ge2}&Y_{\ge14}&24\\
 Z_{\ge1}&Y_{\ge13}&24
 \end{array}
$$
For the upper bounds use the 27 parameters and add $(V_2)_4$
when prescribing through 4, nothing further at 3, and one
more parameter each at 2 and 1. Subtract one for the mark
constraint of §4 and one for each defect by the independent
affine pivots of §§2–3. For the matching lower bounds, the
immersion just proved stays an immersion after adding each
of the extra parameters since these vary the corresponding
target slots directly. The five independent directions in
§§2–3 are tangent to the marking equations, and each subset
of successive constraints has its required independent pivots
among the variables already present at that cut. At the
compensated point all five are solved simultaneously. This
proves sharpness throughout the table. Only the first two
lines here claim sharpness after adjoining all exceptional
strata.


## 8. Reversing the prescribed side, and relaxing exactly one row

The same dimension loss holds when it is $Y_{\ge17}$ that
is prescribed and the C output must agree through 5 with
$[(Y^2 S)^{1/3}]_+$. Indeed this is the inverse transformation
to (1) at the two specified cuts, using monic series.
The 25-dimensional upper bound of §§4–5 still applies.
The images are now evaluated in $Y_{\ge17}$ instead of
$Z_{\ge5}$, but all 27 input coordinates and restrictions
are unchanged. In the case $h=0$ the redundancy of §5
preserves $S$ itself.

For sharpness use the differential of the geometric target
$$
           dY=\tfrac32 A_*\bigl(dZ-Z\,dS/(3S)\bigr)                \tag{14}
$$
through the needed rows. Replace the first 26 rows of the
matrix of §7 by the coefficients of the expression **inside**
the parentheses from 30 down to 5. The determinant is
$$
                        5545665034119544832/2187 .
$$
The remaining factor on these rows in (14) is lower triangular
with diagonal $3/2$, so the geometric $Y$ entries too are
local coordinates on the true marked incidence. Applying
$E_{17}=0$ again yields dimension exactly 25.

A different conclusion holds if $Y_{\ge17}$ is prescribed
but one asks for $Z$ only through row **6**. The joint image
then contains a full open set of $Y_{\ge17}$ near the same
example. At this cut the actual degree-44 output must match
the geometric one from $Z$ only through 18, and its own row 17
can differ from that geometric value. Test the map replacing
the final geometric entry by $[FG]_{17}$.

For the additional derivative, take the column of the inverse
of the matrix just computed corresponding to the entry at 5
in the parentheses. This is tangent to the three marker
equations. It gives zero changes through row 18 of (14)
and change $3/2$ at row 17. In this direction the derivative
of the **actual** entry $[FG]_{17}$ is
$$
                        -182245005891/661094788804 .
$$
For reproduction, differentiate $C(P+bC)=Y$ and
$R=C/(P+2bC)$. Write $N$ for the seven-row matrix with columns
the first seven negative entries of $R$ times each basis element
of $V$, including variation of those basis elements in $dN$.
With $N_6$ its first six rows and $z$ the coordinates of $u'$,
use
$$
   dz=N_6^{-1}\big((dC)_{-1:-6}-(dN_6)z\big),\qquad
   dE_{17}=(dC)_{-7}-(dN_7)z-N_7 dz ,
$$
where $N_7$ is the seventh row. Subtract this derivative from
$3/2$. Both this computation and the determinant from (14)
are included in [geom_jac.py](geom_jac.py). The nonzero last
derivative proves the asserted full rank. Changing row 17
does not alter the reverse geometric target through 6.
Thus the unequal cuts here really do give a local full
prescription. This last result is local and does not give
all real targets at the unequal cuts.

## 9. Independent differentiation of the two actual outputs

One can avoid both the marker equations and Laurent inversion in
the lower bounds for these projections. Use (3) of
[GEOMETRIC-JOINT](GEOMETRIC-JOINT.md) with $d$ restored, and multiply
the square of the second half difference by three (so the actual half
difference uses $\sqrt3$). This keeps all polynomial coordinates
rational. Include the three fixed low readouts of §6 in $Z$.
Write $Y$ for the **actual** degree-44 product. The first
twenty-two linkage equations are the entries of
$$
                        Z^3-SY^2
$$
at drops 4 through 26 excluding 5, from degree 96. Drops
$1,2,3,5$ are automatic. At the point of §6 append either
$Z_{30},\ldots,Z_5$ or $Y_{42},\ldots,Y_{17}$ to these equations.
The resulting 48-by-48 determinants, in the order in
[the direct script](geometric_direct.py), are respectively
$$
      837916366510639823192064,\qquad -666316616447706431530991616 .
$$
The script differentiates the displayed products by packing the
constant and linear terms in disjoint coefficient ranges. The
largest degree without the perturbation is 96, below the offset 144.
The derivative of the final linkage entry at drop 27 with respect
to the last slot, holding the other 47 values fixed, is respectively
$$
        665937674001/225801628406,\qquad
               -782591459398/60748335297 .
$$
It follows directly that the additional equation cuts each local
projection by one dimension. The [independent replay](geom-jac-replay.txt)
uses Python and python-flint.
