# Real two-position inverses along moving hyperplanes at 44

Use [LOG-CONE-44](LOG-CONE-44.md) and [LOG-MARK-44](LOG-MARK-44.md). This note fixes a general real
**upper target through row 19**. Its lower coefficients, including
the cubic, remain free. Each of the at least four real limiting
markings found there gives a plane in the three coordinates
$(Y_{18},Y_{17},Y_{15})$. These planes are pairwise nonparallel
at general upper data. On each plane omit at most three lines. Then

* Every target on the rest of the plane, with **arbitrary** remaining
  lower entries, is in the same-degree closure of genuine programs.
* Locally on **both sides** of this plane the full target has a
  regular genuine inverse. In particular every point just specified
  is interior to the closure. The second marked position tends to
  infinity as these inverses approach the plane.
* The relative sides of a pair of planes can be chosen independently.

These neighborhoods need not cover the space between them.
Section 7 also gives a statement at fixed data through row 23.

## 1. Notation for the ends

Use $u'$ of LOG-CONE-44 §6, writing it as $z$ here, and denote
$s^3/b$ there by $\tau$. At a real limiting marked point
$$
               \tau_0=2\Phi/(h a_0)\ne0 .
$$
The relative position variable in LOG-MARK-44 is $\lambda$.
Keep $q=(i,j)$, $p=(x,y)$, $k=(U,D)$ and $q_3=Di+Uj$
of that note at the limiting mark. There $k,q$ are independent
by the general guards. Write
$$
         w_*=q-q_3 k/h,\qquad
         L_*=(u+2d,v+2e)+\frac{h(-w_{*,1},w_{*,2})}{\det(k,q)} .                   \tag{1}
$$
Here $u,v$ are the octic entries. For any series $M$ let
$\mathcal T(M)=(M_{-2},M_{-3},M_{-5})$. At the limiting foot
define
$$
 \begin{aligned}
  (A_2,A_3,A_5)&=\mathcal T(2WS-\tau_0 WH^3/S),\\
  \rho&=(A_5+(u-d)A_3+(v-e)A_2)/h,\\
  \mathfrak l&=\frac h{\det(k,q)}
                    \det(\rho k-(A_2,A_3),w_*).
 \end{aligned}                                                       \tag{2}
$$
The asserted plane is $\mathfrak l=0$.
It has the normalized form
$$
           \mathfrak l=Y_{15}-(L_*)_1Y_{17}-(L_*)_2Y_{18}
                                  +\text{upper-data constant}.       \tag{3}
$$
Indeed the three inputs change $2WS$ by the corresponding monomial
divided by $S$ through the three slots. The coefficient of $X^{18}$
of $S$ is $2u+d$ and that of $X^{17}$ is $2v+e$.
The other term of (2) uses only higher data. The limiting marked
point uses only rows through 23 and $\tau_0$ only through 19.
In particular (3) is independent of $Y_{16}$ and all rows below 15.

In the varying pencil use $Q=H+rL+g X^2+j'X$ for the cross
coefficient of the degree-20 class as in [HIGH-PAIR-44 §6](HIGH-PAIR-44.md).
Thus $g=U r-J_{-2},\ j'=D r-J_{-3}$.
Use $\nu=(g,j')$. The lower coordinate triple of this class
on $(LX^2,LX,X^3)$ is now denoted $(q,q_3)$, using the
corresponding varying values. The relation $q_3=Di+Uj$ is
needed only at the limiting point. In the following calculations
$w_*=q-q_3 k/h$ and $L_*$ are evaluated with the varying data.

## 2. Exact third-order expression

Use $\widehat G,\widehat F,J,P,N,B,C,D_0$ of LOG-CONE-44 §6.
The three specified negative slots of $J$ are **exactly**
$$
  \mathcal T(J)=\tau z^3 \Psi,\qquad
  \Psi=\mathcal T\left(\frac{Y}{\widehat G}
     +\tau\frac{HB}{\widehat G}
     +\tau z\frac{HC}{\widehat G}
     -\tau z^2\frac{HD_0}{\widehat G}\right).                       \tag{4}
$$
To prove this first divide the full equation (8) there by
$\widehat G$ and take the three slots.
The terms $P/\widehat G$, $B/\widehat G$ and $V/\widehat G$
are invisible, since $B$ has order at most 16 and misses 15.
The result is
$\mathcal T(J)=\tau z^3\mathcal T(Y/\widehat G)
                   -\tau z^2\mathcal T(JH)$.
Next multiply (8) by $H/\widehat G$ before taking slots.
Both $VH/\widehat G$ and $PH/\widehat G$ contribute zero,
by the logarithmic drops and $P\in T+cH+\Pi_6$.
The term $NH/\widehat G$ gives $\mathcal T(JH)$.
Substitution proves (4).

At zero the first term in $\Psi$ is $\mathcal T(2WS)$, by
$Y/\widehat G=W\widehat G+2W(S-\widehat G)
                          +W(S-\widehat G)^2/\widehat G$.
The last term of this identity has order at most $-8$ there.
Also $P=WH$ there, and replacing $\widehat G$ by $S$ in
$H^2P/\widehat G$ does not change the slots. Thus $\Psi(0)$ is
the triple of (2). More generally let $\mathfrak l(z)$ be the
last two lines of (2) with $\Psi$ replacing the first line and
all coefficients evaluated on the varying marked family.
It follows from HIGH-PAIR-44 (17) that
$$
        \nu=O(z^3),\quad r=O(z^3),\qquad
        h\det(\nu,w_*)=\tau z^3\det(k,q)\mathfrak l(z).              \tag{5}
$$
The old changes $sH+b$ do not change the class or the three
specified entries of $J$. All analytic calculations can therefore
be done without the unbounded factors themselves.

## 3. Resolving the real position at infinity

We give a direct real solution of the square equations. This also
handles targets whose higher-order coefficients would be awkward
in a resultant test. In [MARKED-CURVE §1](MARKED-CURVE.md) write
the varying classes as
$$
  F=T^2+T P_0+M,\qquad G=T Q+N_0\pmod V
$$
in the ordered cross basis $(H,L,X^2,X)$ and the six lower
coordinates $(H^2,HX^2,HX,LX^2,LX,X^3)$. Here $P_0$ is unrelated
to the polynomial $P$ of §2 and $Q=(1,r,\nu_1,\nu_2)$.
Let $\mathcal Q$ denote the six-coordinate square map
$$
 \mathcal Q(A,B,C,D')=(A^2,2AC,2AD',2BC-UB^2,
                         2BD'-DB^2,2CD'-hB^2).
$$
Let $\mu$ be its symmetric bilinear polarization. With reciprocal
position $t'=1/\ell_2$, multiply the square equation by $t'^2$ and
normalize the input difference by the factor $t'$. We need
$$
 \mathcal Q(A,B,C,D')=\mathcal Q(Q)+t'(2\mu(P_0,Q)-4N_0)
                               +t'^2(\mathcal Q(P_0)-4M).           \tag{6}
$$
The first three rows determine $A$ near $+1$ by a real square
root and then $(C,D')=\nu+O(t')$, all real analytic. The last
three entries of $2\mu(P_0,Q)-4N_0$ equal $-4(q,q_3)+O(z^3)$
by (5). These are varying data, with analytic errors throughout.

Write $r=z^3r_3(z)$ and $\nu=z^3\nu_3(z)$. Use two new real
unknowns $a,b$, independent of the finite marking parameters, by
setting
$$
                    B=r+z^3 b,\qquad t'=z^6ab .
$$
In the remaining three rows subtract the right side of (6) from
the left and divide by $z^6 b$. The quotient extends analytically,
including at $b=0$, and has equations
$$
 \begin{aligned}
  0&=2\nu_3-(2r_3+b)k+4a q+O(z^3),\\
  0&=-(2r_3+b)h+4a q_3+O(z^3).
 \end{aligned}                                                      \tag{7}
$$
Indeed $B^2-r^2=z^6 b(2r_3+b)$, the change of the mixed term
$2B(C,D')$ is $2z^6 b\nu_3+O(z^3 t')$, and
$CD'-\nu_1\nu_2=O(z^3 t')$. The terms containing $t'$ are
divisible by $z^6 b$ without any condition on the sign of $a b$.

The last equation solves for $b$ since $h\ne0$. The other two become
$2\nu_3+4a w_*+O(z^3)=0$. One component solves for $a$, since
$\det(k,w_*)=\det(k,q)\ne0$. Take the determinant with $w_*$ for
the remaining scalar equation. By (5), after multiplication by a
nonvanishing analytic factor, this equation is
$$
                       \mathfrak l(z)+O(z^3)=0.                    \tag{8}
$$
Its value at zero is exactly the plane equation. On that plane
write $\nu_3(0)=\alpha w_*$. The limiting solutions are
$$
           a=-\alpha/2,\qquad b=-2(r_3(0)+\alpha q_3/h).
$$
Here $\alpha$ and $r_3(0)$ are independent affine coordinates on
the plane. Indeed the changes in $(Y_{18},Y_{17},Y_{15})$ first
change $(A_2,A_3,A_5)$ triangularly with unit diagonal, then the
change to $(r_3(0),\nu_3(0))$ is invertible by (4), (5) and
$h\tau_0\ne0$. Thus the conditions that $a$ or $b$ vanishes at
zero remove only two lines. This derivation gives actual real
products whenever the recovered $t'$ is nonzero. No conclusion
about the reachability of $G$ as a single product at $t'=0$ is
required.

## 4. The first derivative on the plane

All calculations in this section are through first order in $z$.
Use
$$
 \epsilon=\tau z,\qquad c^\flat=c-\epsilon,\quad
 W^\flat=L+c^\flat,\quad S^\flat=\sqrt{Y/W^\flat}.
$$
The first jet of $(d,e,c^\flat)$ lies on the original curve
$\mathcal C$ of LOG-MARK-44. Denote this jet there by the
moving foot. The pencil classes have the particularly simple
first-order variation
$$
    G\equiv G^\flat-\tfrac{\epsilon}{2}H^2,\qquad
    F\equiv F^\flat+\tfrac{\epsilon}{2} W^\flat H^2
                        \pmod{V,\ O(z^2)} .                         \tag{9}
$$
Here $G^\flat,F^\flat$ are precisely the limiting representatives
of LOG-MARK-44 at the moving foot. The notation allows old
readouts with the current $V$.

To prove this first observe that $P\bmod V=O(z^3)$ by (4).
Thus (8) of LOG-CONE-44, with $P=WH+O(z)$, gives
$$
           \widehat F-W^\flat\widehat G
                             \equiv\epsilon W^\flat H^2\pmod{V,O(z^2)}.
$$
The polynomial part of
$W^\flat(S^\flat-\widehat G)^2/\widehat G$ lies in $E$ through
first order. The difference is of order at most four at zero
and at most sixteen in its first derivative, so the product
has order at most four.
More precisely the derivative term has order at most
$4+4+16-20=4$ and its third slot is zero by centering.
Thus its polynomial part belongs to $E$ through first order,
which is all that is needed. Expanding $Y/\widehat G$ now gives
$$
  [W^\flat(S^\flat-\widehat G-\epsilon H^2/2)]_+
                                  \equiv0\pmod{V,O(z^2)} .
$$
The triangular multiplication by $W^\flat$ in LOG-CONE-44 §5
recovers $\widehat G$ modulo $\langle H,1\rangle$ as in (9).
In detail the slots above 12 first force the polynomial argument
to have order at most eight, then slots $11,10,9,7$ leave
$H+E$ directions there, and $6,5,3$ give the correction
$-\mathrm{res}(S^\flat)\psi/h$. The old shifts change neither
of the first-order classes, since $P\bmod V=O(z^3)$.
Also by HIGH-PAIR-44 (20) and (4),
$H=[Z]_{>0}-\eta\psi+O(z^3)$. The two zero residues of the
actual operands divided by $H$ give (2) of LOG-CONE-44 through
first order at the moving foot. This proves the assertion about
$\mathcal C$ and (9).

In particular $k,q,q_3,L_*$ vary through first order exactly
as on the original curve, since adding a multiple of $H^2$ to
the degree-20 class affects only its first lower coordinate.
The first derivative $\dot{\mathfrak l}$ at zero is affine in
the three target rows in (3) and has slopes
$$
                  (0,-\dot L_{*,1},-\dot L_{*,2})                 \tag{10}
$$
in order $15,17,18$. Indeed the first jets of the weak classes
and marked equations in LOG-CONE-44 (9) depend only on rows down
through 19. In (4) terms involving $D_0$ start at $z^2$
and $C$ uses only rows through 20 plus the recovered variables.
The first term $Y/\widehat G$ therefore supplies all dependence
of $\Psi$ on the three rows through first order. Its slopes use
only the leading coefficient and entries 18 and 17 of
$\widehat G$. These equal those of $S$ throughout, and hence
give (10). The same inspection shows that no row below 15
enters the first derivative.

### The moving foot has nonzero speed

Keep the foot fixed for the moment in (9). The infinitesimal
change of the trial class at fixed $\lambda=\ell+a_0$ is
$\epsilon(TH+(c-\ell)H^2)/2$. In the enforced two operands
of LOG-MARK-44 §1, the changes in their $H$ entries per unit
$\epsilon$ are
$$
            r_1=a_0/\lambda-1/2,\qquad r_2=1-a_0/\lambda .
$$
Their sum is $1/2$ and the change in their product is
$(c-\ell)/2$. If $m=q/\lambda$ denotes the two lower shift
coefficients of that section, the change at fixed $a,\lambda$
is
$$
                \dot m=-(r_2p+(r_2-r_1)m)/\lambda .
$$
This follows by matching the two $HX^2,HX$ entries.
The resulting vector and scalar residual derivatives in (3)
of LOG-MARK-44 are respectively
$$
           a\dot m,\qquad (p_1+2m_1)\dot m_2+
                                      (p_2+2m_2)\dot m_1 .
$$
The scalar derivative after solving the vector residual is
generically nonzero on the limiting mark incidence. Indeed in
its independent coordinates one can set $a=0$, leaving a simple
local vector solve whenever $\det(q,p)\ne0$ and $\lambda\ne0$.
The vector change vanishes and the scalar one need not vanish.
Take $q=(0,1),p=(1,0),\lambda=a_0=1$ to get $1/2$.
This checks a rational identity on the unrestricted mark
incidence before imposing generality on the target.
The free $B_1,B_2,B_3$ solve the marking equations independently
and the free upper shape parameters permit $a_0=1$.
This incidence is irreducible by the triangular coordinates
of LOG-MARK-44 §2 and the substitution from (3) there.
Thus the nonzero condition holds at every lifted limiting mark
of a general target. Since the scalar residual is transverse
along $\mathcal C$ and $\tau_0\ne0$, its total derivative can
vanish on the true marked family only by moving the foot at
nonzero speed.

### The plane normal is not stationary along the curve

Let $Y_{\rm top}=(Y_{42},Y_{41})$ and
$\widetilde L=L_*-4Y_{\rm top}/11$. The opposite signs in (1)
give
$$
 \widetilde L=-5k/11+h(-w_{*,1},w_{*,2})/\det(k,q),\qquad
 D\widetilde L_1+U\widetilde L_2=h_*-3UD/11 .
$$
Here $h=7UD/11+h_*$ as in LOG-CONE-44. If $L_*$ were stationary
on the curve, a tangent with $k'=(U',D')$ would have to satisfy
$$
  D'\widetilde L_1+U'\widetilde L_2+
                          3(D U'+U D')/11=0 .                    \tag{11}
$$
This identity fails generically. Use $f_{1,c}=a_0/2\ne0$
to eliminate $c$ locally. The tangent $k'$ can be taken
proportional to $(\overline f_{2,e},-\overline f_{2,d})$,
where the bar denotes the substituted function.
Hold the foot fixed and vary $i,j$ by $Y_{30},Y_{29}$,
recalculating $Y_{27}$ to retain $f_2=0$.
The two entries of this tangent, as affine functions of $i,j$,
have leading parts proportional to $(i,-j)$ with the same
nonzero multiplier. Indeed
$\partial_d R_2=5\mathrm{res}(Z L X^2)/4$ and
$\partial_e R_2=5\mathrm{res}(Z L X)/4$, while none of $R_0,R_1$
sees these variations. In the derivative of $f_2$ the two
relevant slopes are $5/(4h)$ in $j,i$, respectively.
For $q=(i,0)$ the leading part of (11) for a tangent
normalized in this way with leading term $(i,0)$ is
$9D i/11$, since $\widetilde L_2=6D/11$ there.
This is not identically zero. All these variations are
available before setting the three free low values $B_1,B_2,B_3$
on the mark incidence. This proves (11) is excluded generally.
Together with nonzero speed it proves $\dot L_*\ne0$ in (10).

## 5. Genuine programs on both sides

At a fixed limiting marking, the two affine conditions
$\mathfrak l=0,\dot{\mathfrak l}=0$ cut a line by (10).
Off that line the analytic equation (8) has a simple zero at
$z=0$. The implicit function theorem solves for $z$ in the full
target space. Its zero set is precisely the moving plane, and $z$
has opposite signs on the two nearby sides. Away from the two
additional lines in §3 the recovered $ab$ is nonzero at the
initial point and remains nonzero in a neighborhood. Off the
plane, $t'=z^6 ab\ne0$ there. Equation (6) gives real inputs for
the second position by dividing the normalized difference by
$t'$. The first position remains bounded, so the two positions
are distinct after shrinking the neighborhood.

Here is the actual reconstruction. Form the two marked products,
which agree with $F+\ell_iG$ modulo $V$. Their difference divided
by $\ell_2-\ell_1$, followed by a correction in $V$, supplies $G$.
A second linear combination gives $F$. The final product $FG$
and the old correction $Y-FG\in V$ give $Y$. The first four
products exist real analytically by [SEVEN-FLAG §2](SEVEN-FLAG.md).
In that construction one may keep the quadratic coefficients in
the two octic operands separated by one. The final prefix product
is $HL$. Thus the whole reconstruction is a local analytic right
inverse at every such point off the plane. This proves full rank
by differentiation, even when the target has other singular
programs. Input translation and output scaling restore the two
normalized coefficients if required.

Even on the two extra lines, provided $\dot{\mathfrak l}\ne0$,
the construction solves (8) analytically. Its factors $a,b$ are
nonzero on a dense open subset of a sufficiently small connected
neighborhood, by their independent affine restrictions on the
plane. Thus this entire neighborhood belongs to the closure,
though for a pointwise guarantee of actual programs off the plane
we retain all three exclusions.

## 6. Distinct feet give independent planes

For a general upper target all the planes (3) obtained from
distinct limiting marked feet have distinct normals, even when
restricted to just this three-coordinate slice. We include the
dimension argument to separate this assertion from an assumption
of independent choices on different components.

Withhold the four rows $(Y_{28},Y_{26},Y_{25},Y_{23})$ and fix
the other high data generally. These four rows change neither
$\mathcal C$ nor $p,q,k,h,L_*$ on it. In particular $Y_{28}$
is absent from $R_2$ by the missing first drop. The normal
map $L_*$ is nonconstant on every component by (11) and its
proof, since the failure of that test is a proper condition on
the full one-dimensional-fiber incidence. The points on any
exceptional component over unusual high data may be discarded
by genericity. After removing finitely many points, the pairs
of distinct feet with the same $L_*$ thus have dimension at
most one. All of these counts may be taken algebraically.

Two feet can also be assumed to have different $(d,e)$ when
both are marked. Indeed the locus where two distinct $c$ have
$f_1=f_2=0$ has dimension at most zero over fixed other high
data. To check the bound, the sum of the two $c$ is fixed by
$\eta$ and their product is set using $R_1$. The divided
difference of the two $f_2$ equations is an additional nontrivial
condition. At $\eta=0$ with two nonzero opposite roots it is
nonzero. Finally $R_2$ is prescribed by one $f_2$. This gives
the required codimension by the same three independent target
pivots as above. No such isolated foot is marked for a general
choice of the withheld data, since marking is one more condition.

At a fixed ordinary foot, the image of (3) of LOG-MARK-44 in
the three entries $(b,B_3)$ is an irreducible surface after
complex closure. Indeed it is parametrized by $a,\lambda$,
$\lambda\ne0$, with generically full two-dimensional rank.
This surface has no direction of translation invariance.
For a fixed direction to be tangent everywhere, first let
$\lambda$ tend to infinity at fixed $a$. The limiting tangent
planes are spanned by $(q,q_3)$ and $(a k-p,ah)$.
The three vectors $(q,q_3),(p,0),(k,h)$ are independent
generically, so any common direction is parallel to $(q,q_3)$.
At a finite pair where the projection to the first two
coordinates is regular, a variation with this direction requires
zero change of $a$, since the projected $\lambda$ derivative is
parallel to $q$. But then the last coordinate would require
$$
        -q_3+(xj+yi)/\lambda^2+4ij/\lambda^3
                               =-q_3(1-a/\lambda^2)
$$
identically. This is impossible. The required independence is
a proper guard on the free entries of the curve incidence as in
LOG-MARK-44 §2, so the exceptional feet can again be discarded.

The affine map from the four withheld rows to the three entries
has rank three and a kernel line with normalized first three
entries $(1,3u+d,3v+e)$. For the latter calculation use
$\delta S=\delta Y/(2WS)$, so twice the change on entries
$4,2,1$ is
$$
       \delta Y_{28},\quad
       \delta Y_{26}-(2u+2d)\delta Y_{28},\quad
       \delta Y_{25}-(2v+2e)\delta Y_{28}.
$$
Then multiply by $L$ modulo $H$ as in (2). Finally $\delta Y_{23}$
freely sets the last entry by the residue correction.
The kernel lines for two different $(d,e)$ are distinct by
the top equations. The two pullback hypersurfaces in the four
withheld rows must therefore be distinct. Each has exactly
its kernel line as translation directions by the preceding
argument. They are irreducible cylinders, hence intersect in
dimension at most two. Allowing a one-dimensional family of
candidate pairs with equal normals gives dimension at most
three, insufficient to cover the four withheld rows.
This proves distinctness of the plane normals.

Consequently any selected pair of limiting marked ends admits
**all four relative sign patterns** of their two forms
$\mathfrak l$ by choice of the three target rows. On each plane
the intersections with the other planes and the exceptional lines
are proper. No conclusion that a fixed choice of the three rows
must be near one of the planes is made.

## 7. Full quantifiers for the two sides and for lower target slots

The hyperplane itself makes sense already at fixed general
$Y_{\ge23}$. Every real limiting marked foot from LOG-MARK-44
uses just this block. Vary all lower target slots simultaneously.
Then $\Phi$ and hence $\tau_0=2\Phi/(h a_0)$ are affine in
$Y_{19},\ldots,Y_{22}$. The triple $\mathcal T(2WS)$ is affine
in $Y_{15},\ldots,Y_{22}$ because the product of any two such
variations first enters at drop 44, beyond the needed drops.
The series $\mathcal T(WH^3/S)$ uses only the upper entries
through 31. Thus (3) is a **whole affine hyperplane** in the
22nd and lower slots, with coefficient one at row 15 and no
dependence on row 16 or the rows below 15. It is contained
entirely in the same-degree closure. To see this also at the
exceptional lines and at $\Phi=0$, approach them inside this
plane by points passing the guards. One may first perturb
$Y_{19}$ to avoid $\Phi=0$ and then vary $Y_{17},Y_{18}$
off the lines, always resetting $Y_{15}$ by the affine equation.

For the stronger local statement fix general $Y_{\ge19}$, choose
one of its limiting real marked feet, and a pair $Y_{17},Y_{18}$
off the projections of the three excluded lines on its plane.
These projections are proper affine lines because $Y_{15}$ is
a graph coordinate there. Neither the lines nor the plane depend
on $Y_{16}$ or any row below 15. Prescribe $Y_{15}$ on the plane.

**For every** choice of all the remaining coefficients, the
resulting target has a full open neighborhood on which every
point off the continuing hypersurface has a regular actual real
program. The continuing hypersurface is obtained by following
the simple limiting marked foot as the upper data move, and
using its equation (3) on the new target. At the hypersurface
all points of the neighborhood are interior to the closure.
The neighborhood may depend on the remaining coefficients.
It may be taken uniform on compact subsets of those coefficients
by a finite subcover. There is no assertion of a uniform
thickness over an unbounded set, or of a finite program right
on the hypersurface.

In particular the affine hyperplanes and their regular sides
give unconditional exclusions for a possible [open typical-cost
gap](TYPICAL-COST.md). The [quotient application](QUOTIENT-PLANES.md)
uses their motion under relative translation.
