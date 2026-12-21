# Heights, orientations and paired real ends on branch II

Use [CUBE-ENDS-44](CUBE-ENDS-44.md) and [MARK-CUTS-44](MARK-CUTS-44.md). We take branch II
$\chi=0$, mostly at $z\ne0$, and put $\epsilon=1/s$.
All target rows are fixed. The boundary curve and label
calculations are algebraic. The analytic statements hold on
a general real target. Define the normalized height
$$
          E_{\rm nor}=\operatorname{sgn}(h)\,E_{\rm MARK\text{-}CUTS}.
$$
There is **no factor of two** in this definition.

At a finite ordinary limiting mark the two heights differ by
two in absolute value, and the outgoing orientations agree.
At an ordinary mark going to infinity the two heights agree
and the outgoing orientations are opposite. In particular
$E_{\rm nor}=-2$ is possible even at the infinite type with
positive actual $\delta$. Section 6 gives rational data with
a full-rank upper differential. On a connected regular piece
of branch II the signed sums at all ordinary ends telescope.
For both signs taken together the potential is half the square
of one signed quartic count. For just one sign of $\delta$,
one must also account for a moving cut at a zero of row 19.
The [large flags](CUBE-MACRO-44.md) and [dominant constant](CUBE-CONSTANT-44.md)
calculations show that the net paired sum over the regular pieces is zero.
These statements are about this boundary only.

## 1. One limiting quartic and the finite mark test

Notation from CUBE-ENDS-44 is retained, except for the following
short names:
$$
 \begin{gathered}
 i=K_6,\quad j=K_5,\quad p=(i,j),\quad k=(U,D),\quad
 g=ij,\quad d_*=\det(k,p),\\
 A=iX^2+jX,\qquad K'=P-SW=K+2zW,\quad
       \nu=rk-p,\qquad rh=Di+Uj.
 \end{gathered}
$$
Thus $S\equiv H+rL+\nu_1 X^2+\nu_2 X\bmod\mathbb R$.
Use $P$ instead of $T$ for the monic degree-12 representative
of $V$. This changes neither the marking orientation nor the
position. The change of the six lower square coordinates of
each class on changing the representative is triangular and
the input difference is unchanged. The limiting pencil is
$$
    G\equiv PS,\qquad F\equiv P^2+zPL+zHA+B\pmod V,\qquad
    B=vL+z\big(WK'-HA+[(K')^2/S]_+\big).                           \tag{1}
$$
Indeed $[P^2/S]_+=PW+WK'+[(K')^2/S]_+$ and
$[vP/S]_+\equiv vL$. The polynomial $B$ has order at most
eight with slot seven zero by $\chi=0$. Use low coordinates
$(LX^2,LX,X^3)$ modulo $V$. When $d_*\ne0$, define
$(b_1,b_2,b_3)$ by
$$
    B\equiv b_1 L^2+b_2 LA+b_3 X^3,\qquad
    B_{\rm low}=(-b_1 k+b_2p,-hb_1+b_3).
$$
The identities $L^2\equiv(-k,-h)$ and
$K'\equiv A\psi\equiv LA+rhX^3$ will be used below.

Put
$$
 B_2=b_2-zr,\qquad B_3=b_3+2gz-zr^2h,\qquad
 c_*=B_3-rh B_2=b_3-rh b_2+2gz .
$$
For $\lambda\ne0$ all products at that position are recovered
by adding $tL+(z/\lambda)A$ to $P$ and subtracting it from
$P+\lambda S+zL$, up to constants and exchange. In fact the
first square is $\lambda^2$ and the two next rows force the
listed entries on $X^2,X$. At zero, a mark would require
$zp=0$. With $m=z/\lambda$, the remaining three equations are
$$
   R_1=b_1-zt+t^2=0,\qquad
   R_2=B_2-z^2/\lambda+(\lambda+2z/\lambda)t=0,\qquad
   R_3=B_3+2g z^2/\lambda^2+rh\lambda t=0 .                      \tag{2}
$$
For example multiply $tL+mA$ by
$\lambda(r\psi-A)+(z-t)L-mA$ and use
$A^2\equiv2gX^3,\ L\psi\equiv-hX^3$.

The three equations above use local $R_i$ symbols unrelated
to the polynomial called $R_1$ in [REAL-MARK-WINDING](REAL-MARK-WINDING.md).
Eliminate $t$ from the last two equations. The actual quintic
$X_{\rm cut}$ of MARK-CUTS-44 at this limit is
$$
 \begin{split}
 f(\lambda)&=c_*\lambda^4+rh z^2\lambda^3+
               2z(B_3+gz)\lambda^2+4gz^3,\\
 X_{\rm cut}(\lambda)&=(8d_*/h)f(\lambda).
 \end{split}                                                       \tag{3}
$$
Indeed the two-vector $w$ of that note is
$2r\lambda^2 k-2(\lambda^2+2z)p$. After the first three
square entries are solved, the last triple of the target square
minus the trial square is
$4(R_1 k-R_2p,hR_1-R_3)$. Project off the last coordinate
by subtracting $k/h$ times it, and take the determinant against
$w$, with the multiplier $\lambda^2$. This gives (3) since
$f=\lambda^2((\lambda^2+2z)R_3-rh\lambda^2 R_2)$.
At an ordinary real root take
$$
              t=-(B_3+2gz^2/\lambda^2)/(rh\lambda).
$$
Then $R_2=R_3=0$ and $\operatorname{sgn}Y_*=\operatorname{sgn}R_1$
by the last square residual or REAL-MARK-WINDING §4.
Define the signed count at ordinary points of branch II by
$$
 \mathcal A=-\operatorname{sgn}(d_*)
       \sum_{\lambda\text{ real},\ f(\lambda)=0}
                 \operatorname{sgn}(f'(\lambda)R_1(\lambda)).       \tag{4}
$$
This even integer has absolute value at most four. The full
limiting pencil always has the square at infinity. Formula
(4) counts only the remaining four roots of the first equation,
without imposing that any one of them be a real mark.

## 2. The extra large root and the infinite marking

For low triples in the basis of (1) use
$$
                 N(b)=(b_1,b_3-rh b_2).
$$
Set
$$
  R_m=((zK'+v)K')\bmod S,\qquad
  (a_R,c_R)=N((R_m)_{\rm low}),\qquad
  \Omega=a_R c_*-b_1 c_R .
$$
Here $R_m$ has order at most six by the residue equation.
The name $N((R_m)_{\rm low})$ means first converting the low
triple to the $L^2,LA,X^3$ basis. On the nearby weak surface
use the moving monic $P$ of CUBE-ENDS-44 §2. At the limit
$$
 \begin{split}
  &G-PS\equiv\epsilon(R_m-SA_{\rm old})+O(\epsilon^2)\pmod V,\\
  &F-P^2-zPL\equiv zHA+B+O(\epsilon)\pmod V,
 \end{split}                                                       \tag{5}
$$
where the first-order coefficient is taken at the limiting point,
and $A_{\rm old}$ is the polynomial called $A$ in (3) of
CUBE-ENDS-44. The first line follows from $C=SA_{\rm old}-R_m$
and the last equation of that note's (5).
In particular the first deviation from $PS$ has normal coordinates
$(a_R,c_R)$ to the degree-20 product locus.

Here is a direct check of the normal coordinates.
A product through $PS$ has tangent classes $S\cdot(E+\langle H\rangle)$
after fixing the $P$ cross coefficient. Remove the first three lower rows using the
multipliers on $H,X^2,X$. The $L$ multiplier then gives
$SL\equiv-LA-rhX^3$, a vector in the
kernel of $N$. This is exactly the kernel since $p\ne0$.
For $zHA+B$ first subtract $zSA$ to clear the two high
mixed rows. The result in low coordinates is
$B-zr A\psi+zA^2$, hence its image under $N$ is $(b_1,c_*)$.

In the chart $\zeta=1/\lambda$ the ordinary marking equation
of MARKED-CURVE §1 is
$$
  M_G+\zeta M_F=\mu(C_1,S+\zeta(P_1-C_1)),
$$
where $P_1$ is the $P$ cross coefficient of $F$, and $M_F,M_G$
are the two lower six-vectors. Thus at a limiting infinite mark
$C_1=0$ and the linear normal test for the varying pencil is
$$
       \epsilon (a_R,c_R)+\zeta(b_1,c_*)
                 +O((|\epsilon|+|\zeta|)^2)=0 .                    \tag{6}
$$
The four eliminations of $C_1$ have injective linear map because
$p\ne0$. If $(b_1,c_*)\ne0$, any mark approaching infinity has
$\zeta=O(\epsilon)$. Taking $\zeta=\epsilon\alpha$ and solving after
division by $\epsilon$ shows that a simple zero of $\Omega$ with
$(a_R,c_R)\ne0$ gives precisely one such real marking end for each
sign of $\epsilon$. This uses the full target. The limiting
position is infinite, with $\epsilon\lambda\to- c_*/c_R$ on
the ordinary guards.

The first equation of the cut provides an additional real root
for each nearby ordinary pencil, regardless of whether it is
marked. More precisely in the reciprocal variable and normalized
by $\zeta^6$ it takes the form
$$
   \zeta^6 X_{\rm cut}(1/\zeta)=
        (8d_*/h)\zeta\left(\epsilon c_R+\zeta c_*+
                        O((|\epsilon|+|\zeta|)^2)\right).
$$
This follows by the determinant calculation of §1 applied
linearly to (5), since $-SA_{\rm old}$ is tangent. On the
nontrivial root the sign of the second cut component is the
sign of $\zeta(\epsilon a_R+\zeta b_1+O((|\epsilon|+|\zeta|)^2))$.
Indeed after solving the first three square entries one uses
the $L$ multiplier to kill the component along $p$ in the
projected low vector. The other component vanishes by the
first cut equation, and the last residual has the sign factor
$4h$ as in §1. This is valid since $\nu=r k-p\ne0$ on the
ordinary guards. When $c_* c_R\Omega\ne0$ this root has
$\zeta=-\epsilon c_R/c_*+O(\epsilon^2)$, and returning to
increasing $\lambda$ reverses the derivative sign. Its contribution
to the normalized height is consequently
$$
                     \mathcal B_\epsilon
                       =\operatorname{sgn}(\epsilon d_*\Omega).
                                                                    \tag{7}
$$
In particular on a weak pencil near the boundary off the
marking events, the normalized signed count of **all** allowed
roots is $\mathcal A+\mathcal B_\epsilon$.
All five roots here stay in $p_{\rm square}>0$ when real, even for
negative minimum on the nearby surface: the finite limiting roots
avoid zero while the extra root goes to infinity. The first
position factor, when present, is removed for MARK-CUTS-44
heights and contributes no extra sign at any other root.


## 3. Oriented heights and a single potential

Use an increasing coordinate $x$ on a real branch II arc.
Let the orientation of the weak surface on it be
$$
                \sigma_0\,\operatorname{sgn}(\epsilon)\,
                              dx\wedge d\epsilon ,
$$
where $\sigma_0=\pm1$ is constant on the arc. The parity assertion
is proved below. Either choice of global weak orientation is
allowed if used consistently. Choose the sign of $x$ so that
$\sigma_0=1$ if desired. At an ordinary crossing let brackets
mean the jump as $x$ increases, and the subscript mid the
arithmetic mean of the two one-sided values.

* **Finite first mark.** A finite true mark gives a jump
  $[\mathcal A]=2\eta$, $\eta=\pm1$. The two ends have heights
  $\mathcal A_{\rm mid}+\mathcal B_\epsilon$. Their outgoing
  signs along the marked curves (positive towards $|\epsilon|=0$)
  are both $\sigma_0\eta$.
* **Infinite first mark.** A simple zero of $\Omega$ gives
  $[\mathcal B_\epsilon]=2\eta_\infty$, $\eta_\infty=\pm1$.
  Both ends have height $\mathcal A$. Their outgoing signs are
  $\sigma_0\eta_\infty$ and are therefore opposite.

For the first rule, a real root of $X_{\rm cut}$ is simple at
the mark, with the other cut entry having simple zero along
that root. The analytic implicit function theorem gives one
real mark on each side, and dividing by the known mark leaves
the other three limiting contributions and (7). For the
second rule the same argument uses (6), removing the large
root. To check orientation, at fixed small nonzero $\epsilon$
the sign of the Jacobian of the six marking equations on
$(x,\lambda,\text{difference})$ is half the jump of the
normalized signed count. This follows by the two scalar cut
pivots of REAL-MARK-WINDING §4: at a simple first-component
root the sign is the negative of the product of its derivative
and the derivative of the second component along the root,
times $\operatorname{sgn}h$. This works also for the large
root at finite $\epsilon$. Moving $d\epsilon$ to the end in
$(x,\epsilon,\lambda,\text{difference})$ costs a minus sign.
The oriented parameter $\epsilon$ along the marking curve
therefore has sign $-\sigma_0\operatorname{sgn}(\epsilon)$
times that Jacobian sign. Motion towards the end has
$\epsilon$ sign $-\operatorname{sgn}(\epsilon)$, giving the two
outgoing signs asserted above.

Here is the parity of the weak orientation. It suffices to
compare determinants up to continuous nonvanishing factors
through $\epsilon=0$. Enlarge the weak source by the missing
$X^7$ of $F$ and impose $\mathrm{res}(F/H)=0$ as an equation.
For fixed prefix use the chart of CUBE-ENDS-44 §2:
$S,P,Z,A_{\rm old},s$ with two fixed linear coordinates in
$Z$ on $S,1$. The determinant to $(F,G)$ is $s$ times a
unit. Indeed the three nonconstant entries of $S-H$ are read
from the $T$ cross coefficient of $G$. At fixed $P$ use
$G=(P+s)S+Z$: the ten free entries of $Z$ and the $s$ column
on $S$ leave the changed constant of $S$ with pivot $s+O(1)$.
At fixed $G$, variations of $P$ therefore give bounded
variation of $s$ and $O(1/s)$ variation of the constant in $S$.
Now use
$$
       F=[PG/S]_+-2sP+s^2+A_{\rm old}.
$$
In rows $20,16,14,13$ the changes of $P$ on
$H,L,X^2,X$ give a triangular matrix with diagonal one up to
$O(1/s)$. This follows from the leading coefficient one
of $G/S$ and the order bound on the constant change in $S$:
the term $PG/S^2$ has bounded entries in rows at least 12
since the $sP/S$ part has order four. The constant in $P$
changes $s$ at rate $-1+O(1/s)$, giving row 12 pivot
$3+O(1/s)$. Indeed keeping $P+s$ fixed leaves only a bounded
constant change in the frame of $Z$, absorbed by $O(1/s)$
changes. The remaining twelve rows solve $A_{\rm old}$
directly. This proves the determinant claim.
In the weak equations the eight rows outside $\mathcal U$ and
six rows in $\mathcal U/V$ of CUBE-ENDS-44 acquire total power
$8+2\cdot6=20$ in $\epsilon$. Row operations using the fixed
high equations are triangular, and $ds/d\epsilon=-1/\epsilon^2$.
Thus only the factor $s$ changes orientation across the end.
The other limiting pivots are nonsingular on a regular arc.

It follows that the contribution of each end of a **fixed**
$\epsilon$ sign, defined as outgoing sign times normalized height,
is the jump of a single function:
$$
   \boxed{\quad \sigma_0\left[\frac{(\mathcal A+
                            \mathcal B_\epsilon)^2}{4}\right].\quad} \tag{8}
$$
Indeed at a finite crossing $\mathcal B_\epsilon$ stays fixed,
while at an infinite crossing $\mathcal A$ stays fixed.
Summing over the two signs gives
$\sigma_0[\mathcal A^2/2]$. The square alone loses the
difference between the two one-sided heights, which is why
it is important first to check the orientation of the two ends.

### Cutting by the sign of the quadratic minimum

Write $D_{19}=[X^{19}]\,(Y-\bar F\bar G)$ at the boundary.
CUBE-ENDS-44 (10) gives $\delta=-4\epsilon D_{19}/h$
to first order, with nonzero $D_{19}$ at an ordinary event.
For a desired sign $\rho=\pm1$ put
$$
  B^{(\rho)}=-\rho\operatorname{sgn}(D_{19} d_*\Omega/h),\qquad
  P^{(\rho)}=(\mathcal A+B^{(\rho)})^2/4 .
$$
Then on an oriented regular compact interval $[l,r']$ with
ordinary endpoints the total of the outgoing normalized
heights for that sign of $\delta$ is
$$
 \sigma_0\left\{P^{(\rho)}(r')-P^{(\rho)}(l)
       +\rho\sum_{D_{19}=0}\mathcal A\,
            \operatorname{sgn}(\dot D_{19}\,d_*\Omega/h)\right\}.   \tag{9}
$$
The dot is differentiation in $x$. At a zero of $D_{19}$
there is no marking event on a general target but the side
selection switches; the displayed correction subtracts the
jump of $P^{(\rho)}$ there. Such zeros are transverse when
present by the constant independent slope one in $Y_{19}$.
The two signs' corrections cancel. On a compact component
without boundary exceptions the paired sum is zero. Formula
(9) does **not** say that either sign separately has zero sum.
To use the unnormalized heights of MARK-CUTS-44 multiply
by $\operatorname{sgn}(h)$, constant on the component.


## 4. Genericity and absence of hidden jumps on the regular part

The following calculations justify summing (8) without inserting
an event at every pole of the chosen coordinates. Work on the
total incidence of branch II with $h z J\ne0$. It has one
more dimension than the target. All counts of codimension two
below can thus be discarded on a general target. Use generic
smoothness over characteristic zero for the transverse events
of codimension one. We detail the available coordinates since
the signs of (4) are not unconstrained signs on an individual
fixed target.

Use the free variables $d,e,U,D,h,H_4,H_2,H_1,i,j$, the constant
of $S$, the constant of $W$, and $z$, with $r=(Di+Uj)/h$.
Take
$$
      K'=A\psi+e_K,\qquad M_*=zK'+v=z A\psi+m_E ,
                \qquad e_K,m_E\in E .
$$
Set $m_E(0)=z e_K(0)$ for the gauge in CUBE-ENDS-44.
The condition
$\mathrm{res}(M_*K'/S)=0$ determines one entry of $e_K$
with $m_E$ fixed, since its slopes on $(X^2,X)$ are $z(j,i)$.
In particular $m_E$ modulo constants is free. The polynomial
$B$ in (1) changes by $L\,\delta m_E$ modulo $V$:
changing $K'$ by an element of $E$ with $M_*$ fixed has no
effect on the low triple because the residue-free high terms
cancel and the quotient of the change of $(K')^2$ by $S$
has order at most two. Hence all three low entries of $B$
are independent, including at $d_*=0$. The entries of
$A_{\rm old}$ and the output below 20 remain free.
These coordinates are equivalent to the boundary incidence
by the reconstruction. In particular $p\ne0$ on general targets.

### The infinity equation across changes of basis

Set $v_*=(i,j,rh)$ as a vector in the ordinary three low
coordinates. The product $d_*\Omega$ extends without denominators
as
$$
       \mathcal D=\det[v_*,(R_m)_{\rm low},U_F],\qquad
 U_F=B_{\rm low}-zr(p,rh)+2zg(0,0,1).                             \tag{10}
$$
Indeed in the basis $((k,h),v_*,(0,0,1))$ of determinant
$d_*$ the last two columns have respective first and third
coordinates $(-a_R,c_R)$ and $(-b_1,c_*)$. The normal
rank loss $U_F\parallel v_*$ has codimension two by freedom
of $B_{\rm low}$.

Keep $M_*$ fixed and vary $K'$ by $L$. This respects the
residue constraint because $\chi=0$. It changes $R_m$ by
$M_*L\bmod S$, whose low class is
$$
                       B_{\rm low}-z(c+r)(p,rh).
$$
For this formula use $HA\equiv-rA\psi+A^2\bmod(S,E)$
and $[(K')^2/S]_+\equiv A^2\bmod E$. Here $c$ is the constant
of $W$. Consequently $\partial_{e_{K,L}}\mathcal D
=2zg d_* b_1$. This extends to $d_*=0$ by
$d_* b_1=-\det((B_{{\rm low},1},B_{{\rm low},2}),p)$.
The determinant test thus varies freely generically on that
divisor as well, and a simultaneous zero is absent.

For completeness the two other exceptional cases of this
slope do not force $\mathcal D=0$. One can instead vary $K'$
by $D_*=iX^2-jX$, also preserving the residue constraint.
Its slope in (10) is obtained by replacing the middle column
by $M_*D_*\bmod S$. If $i=0$ and $j\ne0$ the leading quadratic
in the $X^2$ coordinate of $m_E$ has nonzero coefficient
$-j^2$, by the columns $v_*,-j(0,0,1),(1,0,0)$.
The $j=0$ case uses the $X$ coordinate analogously. If $b_1=0$
with $g d_*\ne0$, vary $m_E$ by $\psi$ to stay on this
divisor. The quadratic coefficient in the $D_*$ slope uses
the two varying columns $(i,-j,*)$ and $(0,0,-h)$, so is
nonzero. Thus all these simultaneous exceptional events have
codimension at least two.

On the ordinary open chart the equation $\mathcal D=0$ solves
for $e_{K,L}$. We may exclude $(a_R,c_R)=0$ there. Indeed the
two preserving directions $L,D_*$ give independent normal
columns generically, with the determinant witness in §6.
The independence condition depends on $M_*$ and the upper
shape data, not on $e_{K,L}$. Thus the extra zero has smaller
dimension. The same free slope lets us exclude $c_*=0$ or
any ordinary finite marking at a zero of $\mathcal D$.
This proves the ordinary infinite-end hypotheses and
transversality. At a finite marking $c_R$ can also be assumed
nonzero: its slope along $L$ is $b_3-rh b_2$, not identically
zero on (2) by substitution.

### The finite events

On $d_*\ne0$ each finite mark solves directly for all three
$b_i$ by (2). The map from $(t,\lambda)$ to $(b_2,b_3)$
has generically full rank, since its determinant in (2) is
nonzero generically. For example the coefficient of $rh$
in the determinant of the last two rows with respect to
$t,\lambda$ is $t(\lambda+2z/\lambda)
-\lambda(t+(z^2-2zt)/\lambda^2)$, not identically zero.
This is exactly the regular root condition in (3) for
$rh\lambda\ne0$. Generic smoothness gives simple transverse
events with $\dot R_1\ne0$ following the root on the
boundary. Conditions $b_1=0$, $c_*=0$, $g=0$, $r=0$, and
$d_*=0$ can all be excluded there. In the last case one still
prescribes the three ordinary low entries of $B$ in terms of
$t,\lambda$ directly by multiplication of the operands before
changing basis. All these extra conditions cut the dimension
again.

Two different finite positions cannot occur simultaneously
on a general limiting pencil. Equal $b_1$ gives $t'=t$ or
$t'=z-t$. The equality of $b_2$ is a nontrivial equation
in the remaining variables in either case, independent of
$rh$ and $g$. The last equality determines $rh$ when
$t\lambda\ne t'\lambda'$. Otherwise $g\ne0$ gives
$\lambda'=\pm\lambda$, and the minus choice requires $t'=-t$,
which is impossible for $z\ne0$ except the already excluded
$t=t'=0$. This gives the needed extra dimension loss for
distinct marks.

Away from finite marks, a multiple root of (3) at a nonzero
finite position with no second-component zero has unchanged
signed count by the univariate degree on a short interval.
For a root escaping to infinity at $c_*=0$ one has
$f'\sim-rh z^2\lambda^2$ and $R_1\to b_1\ne0$,
so no jump. At $r=0$ one uses the original polynomial pair in
REAL-MARK-WINDING. Its only extra issue at a nonzero finite
position would be $w=0$, requiring $\lambda^2=-2z$ there;
a simultaneous zero would impose another condition on
$B_{\rm low}$.
At a zero of $g$ the possible root at $\lambda=0$ has
$w=-4zp$ with one nonzero entry. The correction
$(1+\lambda^2)R_1$ of REAL-MARK-WINDING is then nonzero
generically by freedom of $B_{\rm low}$ and $d_*\ne0$.
Here $R_1$ means the polynomial in that reference.
When $d_*=0$ and $p$ is parallel to $k$, the value of $Y_*$
there is nonzero since generically $UD\ne2h$ and $g\ne0$.
The signed count therefore continues at these roots by ordinary
local degree. Throughout this calculation even $\lambda=0$
may be included in the *limiting* count because the limiting
square is $\lambda^2$ and no common zero lies at zero on the
stated generic events. The actual endpoint formulas (4),(7)
were taken only at ordinary finite or infinite marking events,
where the limiting first-component roots avoid zero.
This proves absence of the claimed spurious jumps.


## 5. Two apparent cuts with zero paired boundary term

At a joint point with branch I, $z=0$, $\chi=B_*=0$. Use
$\chi=0$ to follow branch II through this point for the
*limiting* calculation only. We do not infer that the actual
finite surface separates into two families at the node.
By the residue constraint $v=t_0 L+w_0(iX^2-jX)$ there.
Then
$$
 b_1=t_0-2g w_0/d_*,\quad b_2=-rh w_0/d_*,
 \quad b_3=-2hg w_0/d_*,\quad c_*=h(r^2 h-2g)w_0/d_* .
$$
The generic guards on these finitely many points follow from
the two independent entries $t_0,w_0$, free $k,p,h$, and
the independence results of CUBE-ENDS-44 §4.
For the two roots with larger magnitude
$\lambda^2\sim4g z/(r^2h-2g)$. For the two smaller ones
$\lambda^2\sim d_* z^2/(h w_0)$. Indeed use first
$\lambda=\sqrt{|z|}\,v$ and then $\lambda=zv$ in (3);
both pairs of indicated nonzero limiting roots are simple.
In the larger real pair $|t|\to\infty$, so $R_1>0$ for both.
In the smaller real pair use
$t=(z^2-B_2\lambda)/(\lambda^2+2z)$; the limits of $R_1$
both equal $b_1-g b_2^2/(2b_3)$, generically nonzero by
$t_0$. The two derivative signs in each real pair are opposite.
Thus $\mathcal A=0$ on both sides. In particular the potentials
for a fixed sign of $\epsilon$ and for a fixed sign of $\delta$
both take the same limiting value $1/4$.

At an ordinary finite flag approaching a zero of $J$ on
$\chi=0$ the value of $B_*$ is nonzero, so $|z|\to\infty$.
The guard $d_*\ne0$ at such a flag is generic because $J$
can be adjusted by $K_1,K_2$. Since $K'=K+2zW$ and
$v=(Q^\sharp-z^2 L)/2$ modulo constants, (1) yields
$$
                    b_1=\tfrac32 z^2+O(z).
$$
Indeed $W^2\equiv L^2$; the only non-old entry of
$[(K')^2/S]_+$ is the cubic $2g$, independent of the
constant in $S$ and of the added $2zW$. Hence
$R_1\ge b_1-z^2/4>0$. All the real derivative signs of a
quartic sum to zero, so again $\mathcal A=0$. This is a
statement about the limiting branch as its coordinates run
out of the bounded-ratio chart. It does not classify other
escape rates of the original weak solution surface.

In particular summing (8) over both signs on the regular
intervals ending at either of these two types has zero
boundary term there. The results do not presume compactness
of the whole branch at unbounded flags or at $h=0$.

## 6. A transverse infinite mark of height $-2$ with either outgoing sign

Use
$$
 \begin{gathered}
 L=W=X^4,\quad (U,D,h,i,j,r,z)=(0,1,1,1,1,1,1),\\
 H=X^8+X^5+X^3,\qquad S=H+X^4-X^2,\qquad
 \psi=L+X,\qquad A=X^2+X,\\
 K'=A\psi-(3925/96)L-5X^2,\qquad
 v=(4327/96)L+6X^2+6X,\quad P=SW+K',\\
 A_{\rm old}=S-2X^4+3X^2-4X+5 .
 \end{gathered}
$$
Build the two barred factors as in CUBE-ENDS-44 (3) and set
the target through degree 20 equal to their product through
that degree. Direct substitution gives
$$
 J=-12,\qquad (b_1,b_2,b_3)=(3/16,1,-2),\qquad
 N(R_m)=(-10965/512,3655/32)=-(3655/32)(3/16,-1).
$$
Thus $c_*=-1$, $\Omega=0$, and
$\zeta/\epsilon\to3655/32$ at the mark.
The finite polynomial is $f=-\lambda^4+\lambda^3+4$.
Its only two real roots are respectively in $(-5/4,-6/5)$
and $(17/10,9/5)$, with derivative signs $+,-$.
At them $t=1/(\lambda^2+2)$, and
$3/16-t+t^2$ is respectively negative and positive.
Since $d_*=-1$, (4) is exactly $-2$. There is no finite
limiting mark at this foot.

The accompanying [cube_height.py](cube_height.py) certifies the orientation
polynomials by symbolic arithmetic, the two signs at the
quartic roots by rational real-root isolation, and the
following nonsingularity over the rationals. On the absolute
infinite incidence of §4, choose the 23 coordinates
$$
 d,e,U,D,h,H_4,H_2,H_1,i,j,S(0),c,z,
       m_4,m_2,m_1,e_{K,0},e_{K,1},A_8,A_4,A_2,A_1,A_0,
$$
where $m_E=m_4 L+m_2 X^2+m_1 X+z e_{K,0}$,
$e_K=e_{K,4}L+e_{K,2}X^2+e_{K,1}X+e_{K,0}$, and
$A_{\rm old}=A_8 S+A_4 X^4+A_2X^2+A_1X+A_0$.
Use the residue constraint to solve for $e_{K,2}$ and
then $\Omega=0$ to solve for $e_{K,4}$ as in §4.
The determinant of the map to $(Y_{20},\ldots,Y_{42})$
in that order is
$$
                -316217837809033673355/8192 .
$$
This proves the full transverse condition for the example:
all 23 upper entries vary independently while retaining this
infinite event. The check uses exact first-order arithmetic in
each variable and does not infer regularity from the presence
of a root alone. See [cube-height-replay.txt](cube-height-replay.txt).

The free $Y_{19}$ can now be chosen on either side of
$[\bar F\bar G]_{19}$. At the same limiting event both signs
of $\epsilon$ give the height $-2$, and choosing either sign
of $D_{19}$ selects which outgoing sign occurs on the
$\delta>0$ side. Both choices persist on open sets of complete
targets, and all lower rows may be arbitrary in the analytic
lifting at this event. Thus a sign exclusion of height $-2$
at these ends, or a universal choice of only one outgoing
orientation on the positive side, would be false.
There is no conclusion here that a given full target has, or
fails to have, an actual two-position solution.


## 7. A sharp bound and a formula without quartic root isolation

In fact the normalized height is never $4$ or $-4$ at any of
the ordinary branch II ends above. At an infinite first mark
both heights are in $\{-2,0,2\}$ and agree. At a finite first
mark one height is zero and the other is $2$ or $-2$.

To prove this at ordinary points put $m=z/\lambda$ and use
$$
 \begin{split}
 \mathcal F(m)&=4g m^4+2(B_3+gz)m^2+rh z^2m+c_* z,\\
 f(\lambda)&=\lambda^4\mathcal F(m)/z,\qquad
             f'(\lambda)=-\lambda^2\mathcal F'(m)
                                        \quad(f=0).
 \end{split}
$$
At a root of $\mathcal F$ the equation $R_3=0$ gives
$t=-(B_3+2gm^2)m/(rh z)$. Using $\mathcal F=0$ again yields
$$
       t-z/2=(2gm^2+c_*)/(2rh m).
$$
Consequently $R_1<0$ selects exactly the roots whose $m^2$
satisfies the strict quadratic inequality
$$
           (2g m^2+c_*)^2+(rh)^2(4b_1-z^2)m^2<0 .                 \tag{11}
$$
On $g c_* rh\ne0$ this set of radii is empty or a single
open interval $l<|m|<r'$ with positive endpoints.
At an ordinary point no root lies on its boundary.
For $a>0$ off the root radii the elementary one-dimensional
degree is
$$
 \sum_{|m|<a,\ \mathcal F(m)=0}\operatorname{sgn}\mathcal F'(m)
       =\frac{\operatorname{sgn}\mathcal F(a)
             -\operatorname{sgn}\mathcal F(-a)}2
       =\operatorname{sgn}(rh)\,
                  \mathbf1_{\{\mathcal F(a)\mathcal F(-a)<0\}}.
$$
The last equality uses the sole odd term $rh z^2m$.
Since the signed sum over all real roots is zero, (4) becomes
$$
  \mathcal A=2\operatorname{sgn}(d_*rh)
   \left(\mathbf1_{\{\mathcal F(l)\mathcal F(-l)<0\}}
        -\mathbf1_{\{\mathcal F(r')\mathcal F(-r')<0\}}\right),     \tag{12}
$$
or zero if the interval is empty. In particular
$\mathcal A\in\{-2,0,2\}$ and the bound is attained in §6.
At a finite mark the jump is two in absolute value so its
midpoint is $1$ or $-1$. Now (7) gives the stated two heights.

One may thus replace the potential in (8), up to the common
additive constant $1/4$, by twice the indicator of
$\mathcal A=2\mathcal B_\epsilon$. For both signs together
it reduces to twice the indicator of $\mathcal A\ne0$.
This last indicator is detected by the signs at just two
radii from (11). These simplifications do not remove the
$D_{19}$ cut in (9).


## 8. Finite limiting flags at $h=0$

Suppose the six coordinates $(d,e,R_4,R_2,R_1,R_0)$
of CUBE-ENDS-44 stay bounded as $h\to0$ on branch II.
Pass to a converging subsequence. The four cube-root equations
and $\chi=0$ are regular polynomial tests in these coordinates,
also at $h=0$. Indeed
$$
       \chi=K_3+(e-v_5)i+(d-u)j
$$
does not divide by $h$. In the varying-target incidence $h=0$
has an independent upper pivot, the four negative slots use
$Y_{31},Y_{30},Y_{29},Y_{27}$ and $\chi$ has the pivot $K_3$.
The six conditions give at most finitely many points over a
general target. At every such point we can assume
$$
               (Di+Uj)d_* J Q_{-1}\ne0.
$$
In fact $k,p$ are free, $J$ has a pivot on $K_1,K_2$ when
$p\ne0$, and $Q_{-1}$ is an independent later entry.

It follows that $|r|\to\infty$ and
$z\sim Q_{-1}r/(2J)$ by the formula for $B_*$ in
CUBE-ENDS-44. The large terms involving $r$ or $1/h$
do not spoil the bound on $b_1$ in §5. In the term $vL$ the
extra $-Q_{-1}L\psi/(2h)$ is equivalent to $Q_{-1}X^3/2$.
In $WK'-HA$, write
$$
   WK'-HA=WK-RA+2zW^2+r\psi A-A^2+R_0 A .
$$
The $r\psi A$ term has only the $LA$ and $X^3$ directions.
$WK-RA$ has no seventh entry, has degree at most eight and
stays bounded. Reducing its eighth entry by $H$ uses only the
bounded $u,v_5,w_3$ on the three tested low coordinates, even
though the lower entries of $H$ can diverge. The change from
these coordinates to $b_1$ divides only by $d_*$. The cubic
entry of $[(K')^2/S]_+$ remains $2g$. Hence
$b_1=\tfrac32 z^2+O(|z|)$ again and (4) vanishes.
This is an end calculation for the **limiting** branch II.
It does not classify all weak solutions with $h\to0$.

Consequently, on taking both $\epsilon$ signs, a nonzero net
boundary contribution from the regular intervals of branch II
would require an unbounded sequence of the six flag coordinates
above. Formula (9) retains its own additional cut.

## 9. A common quadric for LOG and the cube-root branch

For $h\ne0$ fix $d,e$ and the target, and set
$$
  Z=(Y/L^3)^{1/4},\quad \eta=\mathrm{res}(Z)/h,\quad
  H^\circ=[Z]_{>0}-\eta\psi,\quad
  \xi=4\mathrm{res}(LZ)/h+2\eta^2/3.
$$
These are the coefficients of [LOG-CONE-44](LOG-CONE-44.md).
For an arbitrary octic $R$ with the given upper drops, not
necessarily satisfying the four cube-root conditions, one has
$$
 \begin{split}
    R-H^\circ&\equiv \tfrac34(r\psi-iX^2-jX)\pmod{\mathbb R},\\
    M_{-1}&=\tfrac13 h\xi+\tfrac18(2ij-hr^2),\qquad
                 \chi=-3\,d(M_{-1})[L] .                          \tag{13}
 \end{split}
$$
Here $M,P,W,K,r,i,j,\chi$ use the definitions of CUBE-ENDS-44
for this octic. For the derivative, vary the four low entries
along $L$ at fixed $d,e$.

Indeed $Z=H^\circ+\eta H^\circ/L+D'$ with $D'$ of order
at most zero and with zero residue. At $R=H^\circ$ expand
$$
   M=LH^\circ(1+\eta/L+D'/H^\circ)^{4/3}.
$$
The only terms of nonzero possible residue give
$4\mathrm{res}(LZ)/3+2\eta^2 h/9$.
The positive part belongs to $LH^\circ+\mathbb R H^\circ+E$;
thus $i=j=r=0$ here. Change $R$ by $B\in E$.
The change in the positive part of $M$ is $-LB/3$ modulo $E$:
the next correction of degree four has no cubic slot and
all the lower terms are old. Hence the low entries of $K$
modulo $E+\langle H^\circ\rangle$ change by $-4LB/3$.
Since $L\psi\equiv-hX^3$, this proves the first line of (13).
The linear term in the residue vanishes at the center,
since $M/H^\circ$ pairs to zero against $E$ there.
The quadratic term is
$2\mathrm{res}(LB^2/H^\circ)/9$. The cubic term has order
at most zero and no residue by centering, and higher terms
are too small. For $B=\alpha\psi+xX^2+yX+\mathrm{const}$,
$\mathrm{res}(LB^2/H^\circ)=2xy-h\alpha^2$ by direct division.
This proves the residue formula. Its differential in the
direction $L$ is $-\mathrm{res}(L M/R)/3=-\chi/3$.

In particular at $M_{-1}=\chi=0$,
$$
      \tfrac83\xi=\frac{(Di+Uj)^2}{h^2}-\frac{2ij}{h}.
$$
The quadratic on the right has determinant $(2UD-h)/h^3$.
Where this is positive the real form is positive definite.
Thus branch II on this region needs $\xi>0$ for a general
target and lies on an ellipse at each fixed $d,e$.

For the action $\Phi=\mathrm{res}(Y^{1/3}R^{2/3})$ one has
$\Phi=\Phi|_{R_0=0}+(2/3)R_0 M_{-1}$, by (13).
Consequently, in that ellipse region the remaining stationary
conditions may equivalently be imposed by setting the derivative
of $\Phi|_{R_0=0}$ along the ellipse to zero and its derivative
in direction $L$ to zero. These are independent tangent directions
on the surface $M_{-1}=0$ in the three nonconstant low coordinates:
the former annihilates $\chi$, and the latter has nonzero
$\chi$ derivative by the determinant guard. The normal derivative
then fixes $R_0$ uniquely. This reduction alone does not bound
the escaping ellipse parameters.
