# Higher-order crossing and the nearest-point problem at the determinant

Use the real, same-degree setting of [ONE-MINOR-56](ONE-MINOR-56.md).
All determinants here are computed from the **output**. On the
monic centered slice put
$$
 T=[Y^{1/4}]_+,\quad S=[\sqrt T]_+,\quad A=T-S^2,\quad
 W=[\sqrt Y]_+,\quad C=[(Y-W^2)/(2T)]_+,\qquad K=[C/S]_+ .
$$
Thus $a=A_6,\ b=A_5,\ c=K_6=C_{13},\ d=K_5=C_{12}$.
Consider three minors with the same first column,
$$
       H=ad-bc,\qquad
       G=c A_4-aK_4,\qquad J=c A_3-aK_3.                           \tag{1}
$$
For example $K_4=C_{11}-S_5c$ and $K_3=C_{10}-S_5d-S_4c$.
The two latter minors vanish together with the first when
the two rows agree proportionally through four entries
and $a\ne0$.

**Results.** At a point of $H=0$, take the ordinary high data
of §1 below. They do **not** require $G$ or $J$ to be nonzero.
On a neighborhood, there is a constant $c_0>0$ such that
$$
   |H|\le c_0\big(|G|^{5/4}+|J|^{5/3}\big)
      \quad\Longrightarrow\quad
       Y\in\overline{\mathcal S}_{48}.                             \tag{2}
$$
In a sufficiently small neighborhood the covered targets
with $H\ne0$ have genuine programs. Thus a possible joint
gap approaching this part of the determinant satisfies
simultaneously
$$
            |G|\le C_0|H|^{4/5},\qquad
            |J|\le C_0|H|^{3/5}.                                    \tag{3}
$$
The estimates are also uniform when the two coordinates
$G,J$ range without bound, in the sense of §5.

**No point of this part of $H=0$, including $G=J=0$,
can be a nearest output to any target at positive distance.**
This works in the full coefficient metric with all upper and
lower coefficients allowed to change, and for the full union
including nondominant histories. It also holds at any rank-zero
point of the first determinant without the ordinary hypotheses.
It is stronger than excluding only general smooth points
of a wall.

The result is local in the other upper data. It does not
assert that (3) is sufficient for any miss. Section 6 gives
the exact next term and an obstruction to trying to settle
the whole low plane using only this particular set of paths.

## 1. Choice of ordinary data and paths

Use the notation of ONE-MINOR-56 with
$p=(W-T^2)_{13}, q=(W-T^2)_{12}$,
$\beta=q/p-b/a$, and $v,w$ the sixth and fifth entries
of $C\bmod S$. Assume $apc\beta\ne0$. Keep the scalar
$F=(w-bv/a)/(c\beta)$ away from the finite endpoint and
critical values used in ONE-MINOR-56 §4 and
[ONE-ANGULAR-56 §1](ONE-ANGULAR-56.md), using the nine
certified shapes there. It suffices to work on ordinary
analytic charts with four sign choices as follows.
The physical parameter $e$ has prescribed sign
$\sigma=\operatorname{sgn}s$ on each one. The finite
collection must supply both signs of $\sigma/\rho$ and
both signs of $1/\rho$, which may use different paths.

These conditions hold for a dense open set of the remaining
data by the two scalar solves and the shape tables in those
notes. They are independent of $K_4,K_3$. For example one
may take $v\ne0$ and avoid all finitely many exceptional
values of $w$ at fixed other inputs. Near these data the
coordinates $H,G,J$ replace $K_5,K_4,K_3$ by a triangular
change with nonzero determinant. We use the entries of
$S,A,W-T^2,K,C\bmod S,Y-W^2-2TC$ as the underlying
independent coordinates, omitting fixed leading entries.

In particular the base parameters of a path can be taken
to be all 54 tangential coordinates on $H=0$. The map
at $e=0$ is the identity on this base. At small nonzero
$e$ of the indicated sign the analytic extension used
below is the output of true, finite programs.

## 2. A common comparison of four consecutive entries

We work first with the center on $H=0$ held fixed. For this
section $Y$ denotes the moving output and $T,S,A,W,C,K$
are computed from it. Write $S_0$ for the center seven,
$Z=S_0-1/(2r)$ and $D^{\circ}=U_0/r+1/(4r^2)$ in the notation
of ONE-MINOR-56 §3. Lift $D^{\circ}$ by the rule (4) of
ONE-ANGULAR-56 that preserves its third and fourth rows. Denote
the lift by $D$ and the moving seven by $M_e$. Thus
$$
 \begin{aligned}
 \delta&=D_4-eD_3,\quad D_i=D^{\circ}_i\ (0\le i\le4),\\
 D_5&=-e\delta/\rho,\quad D_6=p_0 eD_5,\quad
 D_7=2o e^2D_5,\quad D_8=o e^3 D_5,\\
 M_e&=M+\alpha e X^8+\gamma e^2 X^9-\gamma e^3 X^{10}.
 \end{aligned}                                                       \tag{4}
$$
The shape quantities $\rho,p_0,o,\alpha,\gamma$ are analytic
in $e$, with $\rho\ne0$. Here $\gamma$ denotes the shape called
$\beta_0$ there. The choice of lift changes only allowed old
readouts in the common prefix. It leaves the limiting equations
unchanged. All remaining statements use this lift.

In the following formulas $P$ is the mean and the half-difference
is $LZ+L^{-1}I$. Put $h=h_0$ as in ONE-MINOR-56 §3. The
analytic output has the form
$$
 \begin{aligned}
 \tau&=e^5/s,\quad R=Z^2+M_e/r-D+\tau h,\qquad \deg h\le6,\\
 P&=R^2+k(M_e^2-R)+P_{\rm low},\\
 I&=\theta R M_e+\xi M_e^2+z R+I_{\rm low},\\
 Y&=P^2-2Z I+h-\tau I^2 .
 \end{aligned}                                                       \tag{5}
$$
Here $z$ is the scalar readout. Both low polynomials have
degree at most 20, with entries of order $O(e^{i-12})$ at
$i\ge12$, by the actual two corrections in (3) of that note.
One does not set any high row of an approximant to zero by hand.

**Comparison.** Define $D'_i=D_i-S_iD_7-S_{i-1}D_8$.
For $i=3,4,5,6$,
$$
    K_i+\theta r(A_i+D'_i)=O(e^{\min(i,5)}).                       \tag{6}
$$
All estimates are locally uniform in the controls.

Here is a proof using ordinary degrees and Laurent series.
First omit $\tau$ in both occurrences in (5), keeping all
other analytic terms. This changes the canonical quantities
by $O(e^5)$. For these auxiliary expressions,
$$
 W=P-\theta Q,\qquad Q=[ZM_e/R]_+,\qquad
 T=R+\tfrac12[(W-R^2)/R]_+,\qquad S=[\sqrt R]_+ .                   \tag{7}
$$
Indeed the perturbation of $P^2$ has degree at most 31.
Terms of order two and higher in the root expansion have
negative degree. The part of $ZI$ other than $\theta ZRM_e$
has degree at most 27. Replacing $P$ by $R^2$ in the denominator
of its polynomial correction is exact on taking polynomial
parts, because $\deg(P-R^2)\le20$. The same bound on
$W-R^2$ proves the next identity since $40-42<0$. Finally
$\deg(T-R)\le6$.

Say that a Laurent expression has weight at most $b_0$ if at
order $e^j$ its degree in $X$ is at most $b_0+j$. These
bounds add in products. Division by a monic polynomial
of degree $n$ subtracts $n$ from the upper bound, by
long division at infinity. Polynomial parts respect the
bounds. Products of terms of maximal weight can be tracked
by multiplying their terms $e^jX^{b_0+j}$.
Here $M_e,R,D$ have weights at most $7,14,4$, and
$P-R^2,I-\theta R M_e$ have weights at most 14.
Consequently $Q,T-R$ have weight at most zero, and
$j=S-Z$ has degree at most three and weight at most zero.
For the last assertion use $R-Z^2=M_e/r-D$, of degree
at most ten and weight at most seven.

By (5) and (7),
$$
           Q=r(2j+D_7+D_8X).
$$
In fact $[Z^3/R]_+=S-3j$ since $3Sj^2-j^3$ and
$(S-3j)(R-S^2)$ have degree at most 13. Also
$[ZD/R]_+=D_7+D_8X$ since $Z,R$ are centered. Now
$$
 \frac{QR-ZM_e}{S}
   =r\left(-(R-S^2)-D+3j^2+(D_7+D_8X)S
    +\frac{3j(R-S^2)-j^3+jD+(D_7+D_8X)(R-S^2)}{S}\right).           \tag{8}
$$
The last fraction has negative weight. Use
$K=[(Y-W^2)/(2TS)]_+$. In this expression the terms of
positive weight are exactly those of
$\theta(QR-ZM_e)/S$. For example, $Z(I-\theta R M_e)/(TS)$
has weight at most zero, and replacing $R/T$ by one in
the leading term costs negative weight. The terms with
$Q(P-R^2)$ and $Q^2$ also have negative weight.
Substituting $A$ for $R-S^2$ in (8) costs weight zero.
Thus the left side of (6) in the auxiliary calculation has
order at least $i$. Restoration of $\tau$ proves (6).

## 3. An equation in the output coordinates

Substitute (6) into (1). The first and the combined next
two minors satisfy
$$
 \begin{aligned}
 H&=\theta r(bD'_6-aD'_5)+O(e^5),\\
 G-eJ&=\theta r\{a(D'_4-eD'_3)-(A_4-eA_3)D'_6\}+O(e^4).
 \end{aligned}
$$
By (4) the expressions before the errors have the form
$e f\delta$ and $g\delta$ with analytic $f,g$ and
$$
            f(0)=\theta r a(0)/\rho(0),\qquad
            g(0)=\theta r a(0)\ne0 .
$$
Eliminating $\delta$ gives the common equation
$$
       \boxed{\ H=e\,u(e)(G-eJ)+e^5 V(e),\qquad
                              u(0)=1/\rho(0)\ }                    \tag{9}
$$
with $u=f/g$ and $V$ analytic. In particular the error is
$O(e^2|G-eJ|+|e|^5)$ when one replaces $u(e)$ by $u(0)$.
The variables on the right are the minors of the *same moving
output*. Replacing them by the two minors at the unadjusted
point would not justify the cancellation.

## 4. Two signs and exclusion of exterior balls

For any one of the selected paths first solve for the 54
tangential output coordinates, including the prescribed
$G,J$. This is possible analytically for every small $e$
by the identity at zero. Formula (9) remains true, with
coefficients after this implicit solve. Work near a point
with $G=J=0$. Put
$$
   l=\max\{|G|^{1/4},|J|^{1/3}\},\quad
   G'=G/l^4,\qquad J'=J/l^3 .
$$
When $l=0$ the desired conclusion in (2) is just $H=0$.
Otherwise use $e=\sigma t l$ for small $t\ge0$. The normal
coordinate after division by $l^5$ is
$$
        u(\sigma t l)(\sigma t G'-t^2 J')+\sigma t^5 V(\sigma t l).
                                                                    \tag{10}
$$
At any fixed normalized pair with $G'\ne0$ choose two paths
with opposite signs of $\sigma/\rho$ and take a sufficiently
small common positive $t$. For $G'=0$ we have $|J'|=1$.
Take two paths with opposite signs of $1/\rho$. In either
case the two values in (10) at $l=0$ have strict opposite
signs, with a positive margin. Continuity and a finite
subcover of $\max(|G'|,|J'|)=1$ give a common positive
margin for all small $l$ and all nearby remaining data.
Following the selected paths from zero gives every
intermediate value of $H$, at nonzero $e$ for nonzero $H$.
Since
$$
       l^5\le |G|^{5/4}+|J|^{5/3}\le2l^5,
$$
this proves (2) after decreasing the constant. The same
argument without dividing by $l^5$ gives interior at any
point of $H=0$ with $(G,J)\ne(0,0)$, by using the first
nonvanishing coefficient of (9).

For the nearest-point assertion work in a full coefficient
neighborhood with leading coefficient nonzero. The leading
coefficient and the translation to the center are two extra
free smooth coordinates. They and the original coordinates
on the centered monic slice give a local smooth diffeomorphism.
Thus (2) is a statement in valid local coordinates for the
whole problem, without requiring the change to be an isometry.

Suppose a positive-radius exterior ball has a contact $z_0$
here, and write $n$ for its nonzero radius vector pointing
from $z_0$ to its center. Every covered point $z$ satisfies
$$
                2\langle n,z-z_0\rangle\le\|z-z_0\|^2.              \tag{11}
$$
The entire smooth hypersurface $H=0$ is covered, so $n$
annihilates its tangent space at $z_0$. When $G=J=0$,
change just the two coordinates $G$ and $H$ by
$t$ and $\pm(c_0/2)|t|^{5/4}$ respectively. These nearby
points are covered by (2). The pairing of $n$ with the
coordinate derivative in $H$ is nonzero. With the favorable
sign the left side of (11) is a positive constant times
$|t|^{5/4}+o(|t|^{5/4})$, whereas the right side is
$O(t^2)$. This is impossible. The case $(G,J)\ne(0,0)$
already follows from interior.

At $a=b=c=d=0$, the four entries in the first determinant
are independent smooth coordinates even though $H$ is
singular. Each coordinate line separately, and each line
in the other coordinates, lies in the covered locus.
Using the two signs of every such variation in (11) makes
$n=0$. This proves the separate rank-zero assertion without
any of the conditions of §1.

Consequently a true closest contact on $H=0$ at a positive
[worst error](WORST-CONTACT.md) must have rank one and fail
at least one of the ordinary-data qualifications of §1.
This also holds for any closed competitor containing the
closed history 48, even when the approximating sequences
for its nearest outputs are unbounded. The proof uses
only (11) on actual covered subsets. It does not assume
a finite nearest program or smoothness of the full boundary.

## 5. Uniformity in the whole two-dimensional plane

There is a useful noncompact version. Keep the other 52
triangular coordinates in a sufficiently small neighborhood
of fixed ordinary values for the sign charts of §1. Then
for some $c_1>0$ the following suffices for the 48 closure,
uniformly for all $G,J\in\mathbb R$:
$$
            |H|\le c_1\min(1,|G|^{5/4}+|J|^{5/3}).                 \tag{12}
$$
For $H\ne0$ the programs are genuine. The 52 coordinates
exclude $H,G,J$. The assertion is local in those 52
coordinates.

Indeed $H$ fixes $K_5$ at given $a,b,c$. Changing $G,J$
does nothing except change $K_4,K_3$. These are exactly
the shifts by $2TS V$ for $V=V_4 X^4+V_3 X^3$ in
ONE-ANGULAR-56. The remaining coordinates are unchanged.
That theorem gives the uniform exterior threshold, using
a base with any fixed bounded $K_4,K_3$ in its ordinary
range. The ordinary scalar and sign data do not involve
$K_4,K_3$. On the remaining bounded box apply (2) near
the origin and the interior result on a closed annulus,
taking a finite subcover. This proves (12). In particular
the two-dimensional Lebesgue measure of the possibly
missing set in the entire $(G,J)$ plane is
$O(|H|^{7/5})$ for small $|H|$, since $4/5+3/5=7/5$.

At bounded $G,J$ one can additionally let all entries at
degrees three through six vary without bound in the
**joint** test. Indeed the estimates on the compact
untested box apply uniformly by the same finite-cover
argument, and [SIXTH-PATHS](SIXTH-PATHS.md) and
[LOW-PLANE-56](LOW-PLANE-56.md) handle its exterior.
Together with [QUARTIC-COMPETITION](QUARTIC-COMPETITION.md),
this excludes overlap for all those blocks in the indicated
band, without selecting any horizontal history.

### The unbounded part also tolerates arbitrary rows three through six

In (12) we can let **all six coordinates** $G,J,Y_6,Y_5,Y_4,Y_3$
vary at once for the joint tilted conclusion, reducing $c_1$
if needed. Keep the remaining data near the chosen ordinary
values. The entries in $\Pi_2$ are immaterial. In particular
the area bound applies even to the projection which allows
the four low coefficients to vary, before taking the worst
case over them.

Here are the extra details at infinity. Use the notation
$V,V_i,R$ for the shift polynomial, its entries and its size
**as in ONE-ANGULAR-56** in this paragraph. Take just the terms
$V_4,V_3$ there. We claim that in addition to that shift one
may add an arbitrary $B\in\Pi_6$ of norm at most $K_0 R^5$
for any fixed $K_0$, adjusting the neighborhood and constants.
For this part use the formulas (6)–(13) of ONE-ANGULAR-56
with its $B_*=0$. Include a new independent small polynomial
$\nu=e^5 B$ by adding $\nu/s$ to $R^\flat$ before forming
$T^\star,S^\star,F_*,G_*,h_*,R_e$. The extra old readout
after the last product is then exactly $B$, since
$L^2=s/e^5$. Subtract $B$ in the corrected output (11).
It does not enter either of the two canonical roots used there.

The analytic bounds of that proof persist. Indeed the extra
term in $R^\flat$ has degree at most six. The polynomial
part of its square root at $e=0$ is unchanged, as are all
entries of $R^\flat$ used in the first-order root calculation
above degree six. In $F_*$ the new multiple from $R^\flat$
has degree at most $6+1+4=11$ and order at least $-2$.
The hatted limiting prefix is still independent of the
controls at zero in the small variables. In (13) both error
lines at $e=0$ have the same degree bounds. In particular
$c,d$ in the last step of that proof do not change since
the two determining entries of $R^\#$ are above degree six.
Instead of (14) there the exact normal at $e=0$ is now
$$
          -a(\eta_4-\eta_3)/\rho + (d\nu_6-c\nu_5)/s .
$$
Restore $e=\sigma t/R$ along the paths in that proof. On the
compact set of normalized coefficients of $B/R^5$ the extra
term is $O(t^5)$, so the first- and second-order sign choices
and the finite-subcover argument are unchanged. This proves
the claimed larger box, with actual programs at $H\ne0$.

To remove the box altogether, all coefficients from 7 up
are $O(R^2)$ through degree 25 and bounded above it, for
$R\ge1$. By SIXTH-PATHS any target outside its uniform
exterior must have $|Y_6|=O(R^{100/31})$. Indeed for
$7\le j\le25$ one has $56-j\ge31$. Applying LOW-PLANE-56
next leaves
$$
                |Y_i|=O(R^{2(56-i)/31})\qquad (i=3,4,5).
$$
All four exponents are strictly below five. The base target
before restoring these four coefficients is itself $O(R^2)$
on them. The required adjustment therefore lies inside the
larger box, with a uniform constant. This proves the assertion.

## 6. The first unresolved transverse coefficient

The coefficient $V(0)$ of (9) can be calculated without
differentiating the implicit high solve. In this section
write the quantities on the right sides at $e=0$. Let
$I_0=I(0)$, $W=W(0)$ and put
$$
 \begin{aligned}
    B_*&=\frac{3\theta}{4r}+\frac{\theta r k}2-\xi,\\
    C_*&=\gamma\left(-2\gamma+
                          \frac{\gamma-4\alpha+2}{\rho}\right),\\
    E_*&=I_0^2\bmod W .
 \end{aligned}
$$
At fixed tangential data with $G=J=0$ the output has
$$
 H=e^5\left(a B_* C_*+
       \frac{d h_6-c h_5+(b(E_*)_{27}-a(E_*)_{26})/2}{s}\right)
                  +O(e^6).                                         \tag{13}
$$
These data satisfy $H=0$ at the center. No bound on the sign
of (13) is implicit in (2).

For the calculation retain first the auxiliary expressions
omitting $\tau$ as in §2. If $z$ records terms of the form
$e^iX^i$, put
$$
            D_*(z)=1+\alpha z+\gamma z^2-\gamma z^3 .
$$
The maximal-weight terms in $M_e,R,S$ are respectively
$X^7 D_*(eX),X^{14},X^7$. Those in $j$ and $T-R$ at weight
zero are $D_*/(2r)$ and $k(D_*^2-1)/2$ by (5) and (7).
In particular the constant in $j$ must be kept. In
$K_i+\theta r(A_i+D'_i)$ the contribution of $3\theta r j^2$
in (8) at order $e^i$ is $3\theta [z^i]D_*^2/(4r)$.
The replacement of $R-S^2$ by $A$ adds
$\theta r k [z^i]D_*^2/2$ for $i>0$.
Finally the term $-Z(I-\theta R M_e)/(TS)$ contributes
$-\xi[z^i]D_*^2$ there. All other omitted terms in §2
have negative weight or affect just the constant. Hence in
the auxiliary calculation the errors of (6) have leading
coefficients $B_*[z^i]D_*^2$ at orders $i=3,4,5$, and the
sixth error starts at six. Elimination as in §3 gives
$$
           a B_*\big([z^5]D_*^2+
                   ([z^4]D_*^2-[z^3]D_*^2)/\rho\big)
                         =aB_* C_* .
$$
Indeed the factor $e u(e)$ in (9) has leading term $e/\rho$.

For the omitted $\tau$ contribution it suffices to
differentiate (5) in $\tau$ at $e=0$, keeping other data
fixed. This direct variation does not vary the shapes.
Write primes for this derivative. We have
$$
 \begin{aligned}
 P'&=(2T-k)h,\qquad I'=(\theta M+z)h,\\
 Y'&=2(W+\theta)P'-2Z I'-I_0^2,\\
 W'&=P'-\tfrac12[I_0^2/W]_+ .
 \end{aligned}
$$
Here $z$ once again denotes the scalar in (5).
The fourth root varies by $h$ plus a constant, and $S'=0$.
In $(Y'-2W W'-2C T')$ the only terms reaching degrees
27 and 26 are those of $-E_*$. Therefore
$A'_6=h_6,\ A'_5=h_5,\ C'_{13}=-(E_*)_{27}/2$ and
$C'_{12}=-(E_*)_{26}/2$. This accounts for the second term
in (13). Changes of $G,J$ at order five do not affect the
result since they have a prefactor $e$ in (9). The argument
is uniform in the center controls, which proves (13) also
after the tangential solve.

**Why a finite list of these directions alone cannot settle
the problem.** At a base point with $G=J=0$, keep all data
other than $Y_5$ fixed, with $c\ne0$. For each of the
finitely many ordinary paths under consideration the first
term in (13), $s$, $I_0$ and $h_6$ stay fixed, and $h_5$
changes by the full change in $Y_5$. Indeed $h$ is a
remainder by the monic seven $Z$ after the higher division
in ONE-MINOR-56 §3. The quotient is independent of this
change. The scalar solves in that note are likewise fixed.
On the physical side $e^5/s>0$. Thus on either sufficiently
distant fifth-coordinate tail all these paths have the same
strict sign of displacement at the fixed tangential data,
opposite between the two tails. Local uniqueness of the
tangential solve excludes the other side from sufficiently
small neighborhoods of these particular lifts. Nevertheless
the same targets and their neighbors are covered by genuine
regular programs in 56 by LOW-PLANE-56. This gives an
independent reason to distinguish the obstruction of a
finite set of lifts from a genuine open gap.

[det_contact_56.py](det_contact_56.py) uses the Laurent
container of [angular_laurent.py](angular_laurent.py).
It forms the output, re-extracts the three canonical roots
and both quotients, and checks the orders and fifth-order
combination over the rationals for nine choices of analytic
coefficient arrays, including changing shapes. These test
the algebra of (5) with arbitrary admissible orders. Real
shape existence is supplied by the separate interval tests
above. See [the computation record](det-contact-56-replay.txt).
