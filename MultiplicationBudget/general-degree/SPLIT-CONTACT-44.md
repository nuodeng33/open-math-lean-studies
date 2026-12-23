# What a double real split can do at the eighth-power limit

This continues [DOUBLE-FOUR-44](DOUBLE-FOUR-44.md). We allow
**zero split discriminants**, including two vanishing discriminants
and merging positions. Under boundedness of the coefficients
specified below, even these degenerations are insufficient for
generic ordinary directions. A nonempty limiting solution set
survives. Its first-order labels are restricted to two explicitly
parametrized surfaces and three planes.

## 1. Precise scope

Use (1) through (4) of that note with $\mu=\epsilon\mu_*$,
fixed real $A,B,C,\mu_*$ and the errors $O(|\epsilon|^i)$
in slots $4i+j$, $i\ge1$. Write $z\ne0$ for the limiting cubic
in the constant block and
$$
   e_j=\lim [4+j]Y_*/\epsilon,\qquad j=1,2,3 .
$$
Subsequences with convergent labels suffice. For the physical
center $Q^{11}+D Q^8$ one may use $U=X$, $Z=Q/\lambda$,
$\lambda^8=|\eta/D|$, $\lambda>0$ and
$\epsilon=\lambda/\sqrt[3]D$, where $\eta=[X^3]\big(Y\bmod Q\big)$.
Then $\mu_*=\sqrt[3]D$ and $z=\pm1$. This includes $Q=X^4$ in
this particular scaling. In the separate normalization $U^4=Z$
we give the corresponding result in §6.

Keep the bounded coordinates of §1 of DOUBLE-FOUR-44. Replace
the lower bound on the two discriminants by the requirement
that the two arms in that chart be real. At a repeated factor
use their actual product $P Q'$ in place of (3). Assume the
two interpolated values $N_0,N_1$ are bounded **before**
reduction of $U^4$. This last hypothesis holds, for example,
for bounded arms at finite positions separated by a fixed
positive distance. We do not bound the positions or impose
such separation in the proof. The hypothesis leaves open
divergence of the interpolated values even when parts can be
absorbed in the old readouts.

**Scope of the boundedness assumption.**
[The interpolation bound](BOUNDED-INTERPOLANTS-44.md) proves it
automatically for $\mu\to\mu_0\ne0$ or $B\to B_0\ne0$, and in
the fixed physical table with $B=0,\ \mu=\epsilon\mu_*\ne0$ when
$C\ne0$ or $A>0$. When $A<0,B=C=0,\ \mu=\epsilon\mu_*$ with
fixed $\mu_*\ne0$, [the missing case](EVEN-DOUBLE-44.md)
forces the first plane in (1) even if the interpolants diverge.
Thus the same necessary label test holds without this extra bound
in those regimes. At $A=B=C=0,\ \mu=\epsilon\mu_*$ with
$\mu_*\ne0$, the [unreduced square term](ORDINARY-X4-44.md)
may diverge, but it changes only a bounded old readout after
reduction. Thus [all physical quartics](SEVEN-DOUBLE-REVIEW-44.md)
are covered in the original coordinates under the other given
bounds. At $Q=X^4$ one can also use §6 with $U^4=Z$, testing
the other bounds in that normalization.

**Theorem.** Along any such sequence, after a subsequence,
one of the following necessary conditions holds.

* The third label belongs to
  $$
                     e_3\in\{-z,-(1+\sqrt3)z,-(1-\sqrt3)z\}.    \tag{1}
  $$
* There are $c\ne0$ and $a_0\in\mathbb R$, and one of
  $W=U$ or $W=U^2$ (the second requires $B\ne0$), as follows.
  Work modulo constants in $\mathbb R[U]/(U^4-AU^2-BU-C)$.
  Set $L=f+cW$ and $\delta=(\sqrt3-1)c$. For $W=U$, take
  $f=z/c^3$ and $R=0$. For $W=U^2$, take
  $$
       f=z/(Bc^3)-Ac/2,\qquad
       R=\mu_*\left(\frac{c^4}{2}(W^2-AW-C)+\frac zB W\right).
  $$
  In either case the three labels satisfy
  $$
       e_1 U+e_2 U^2+e_3 U^3
          \equiv \tfrac12 L^3(a_0+\delta W)+R \pmod 1.             \tag{2}
  $$
  Up to exchange, the two product positions necessarily tend to
  $$
                  1-\frac{\sqrt3}{2},\qquad
                    6+\frac{5\sqrt3}{2}.                         \tag{3}
  $$
  Exactly the first limiting discriminant vanishes.

For fixed $z$ the images in (2) are smooth two-parameter images
on $c\ne0$ and therefore have three-dimensional measure zero.
The same holds for the planes (1). In physical centered monic
coordinates with a nonzero cubic remainder direction, the three
coefficients of $QX,QX^2,QX^3$ are independent of that remainder.
Thus the conditions exclude almost every ordinary direction
**in this bounded chart**. No nonattainability result for all
seven-product programs is implied.

## 2. Keeping the cubic equations at a repeated factor

Write $C_i,E_i$ in the notation of the preceding paper, with
mixed pairs $(x,y),(p,q)$ at endpoint zero. The two mixed
directions have sizes $\|(x,p)\|,\|(y,q)\|$. Denote the larger
by $u$ and the smaller by $u'$. Write $W$ for the larger basis
term, $V$ for the other one, passing to a subsequence if needed.
Write $c_\epsilon,d_\epsilon$ for the coefficients of $W$ in
$C_0,E_0$, and $c,d$ for their limits. Use
$$
 M_i=[Z U]N_i\, U+[Z U^2]N_i\, U^2,\qquad D_i=[U^3]N_i
 \quad(i=0,1),\quad n=\max_i\|M_i\|,\quad
 n'=\max_i|[V]M_i|.
$$
The entries here are from the univariate products of the linear
forms in (3) of DOUBLE-FOUR-44, before reducing the table. Let
$\rho=|\epsilon|$, $w=\max(u,n,\rho)$ and $D'=\max_i|D_i|$.

For an affine expression at a position $\theta$, subscripts below
indicate coefficients of $Z,W,V$. Use $\widehat N_\theta$ for
the affine interpolant of $N_0,N_1$, and put
$$
 \chi=E_\theta-\sigma C_\theta/2,\qquad
 J=\widehat N_\theta-C_\theta^2/4 .
$$
At either actual position
$$
 \begin{split}
 \Delta J_{ZV}&=-2\chi_Z\chi_V,\qquad
 \chi_W J_{ZV}=\chi_Z J_{WV},\\
 J_{ZW}J_{ZV}&=2J_{ZZ}J_{WV}.                                    \tag{4}
 \end{split}
$$
Indeed $\chi$ is a scalar multiple of $P-Q'$ and
$J=-(P-Q')^2/4$. These identities use no division. The same
applies to the cubic equation (8) of the preceding paper after
clearing the discriminant. In the first two identities the apparent fourth-degree terms
cancel identically, leaving polynomials of degree at most three.
All identities at infinity below use
the degree of the cleared polynomial, with the mixed entries
of the affine interpolant homogenized to degree one.

The first estimate is
$$
                   D'+uu'\ \lesssim\ \rho w^2+\rho^{9/4}.        \tag{5}
$$
If $u$ has nonzero limit and $n'\to0$, then in addition
$$
                              D'+u'=o(\rho).                      \tag{6}
$$
We include details because the two positions need not stay
separated. Keep $N_i$ as independent bounded coefficients
in the smooth twelve-row elimination of DOUBLE-FOUR-44 §2.
At zero scale (7) there is linear in $(D_0,D_1)$ and bilinear
in the two mixed directions. Append its equation (8) at just
one actual position, homogenized on the projective line. This
augmented vector bounds $D'+uu'$ from below up to a constant.
Otherwise normalize the two directions separately to unit
length and divide $D_i$ by $uu'$. The two linear pivot rows
bound these new $D_i$. A convergent subsequence would give
a zero with both directions nonzero. The position cubic of
that note excludes this even at **nonnegative** limiting
discriminant, including a root at infinity. If $uu'=0$ the
linear rows already give the bound. The argument is uniform
near the compact allowed limiting positions.

For clarity, the Taylor estimates used with this linear bound
are as follows.

* The auxiliary mixed entries $C_1,E_1$ are $-C_0,E_0-C_0$
  in the mixed coordinates at zero scale. With independent
  $M_i,D_i$, the errors are
  $O(\rho(u+n+D')+\rho^2)$, and in the transverse coordinate
  $O(\rho(u'+n'+D')+\rho^2)$. This follows from the transverse
  vanishing in §4 of DOUBLE-FOUR-44. When $D_i=0$, putting the
  transverse entries of $M_i$ equal to zero is exactly the same
  specialization of the slot calculation there.
* In the four cubic rows the first derivative in scale is
  $O((u+n)^2+D')$. At $D_i=0$ it vanishes on both enlarged
  axes, with $M_i$ included in the corresponding pairs. At
  $u=n=D'=0$ the cubic rows still start at order four by
  the small-data calculation of that note. The Taylor remainder
  is therefore $O(\rho^2(u+n+D')+\rho^3)$, in addition to the
  row error $O(\rho^{9/4})$ justified there. These bounds are
  uniform with $N_i$ bounded and independent, since no quotient
  by a split occurs in the twelve-row elimination.
* The appended position identity has the same estimates by
  substitution of the first bullet. Its entries are homogeneous
  polynomials of bounded degree in the normalized position.
  Each mixed product uses both directions. The term $O(\rho D')$
  on the right can be absorbed in the linear bound.

This proves (5). If $u$ stays away from zero and $n'\to0$,
(5) gives $u',D'\to0$. The first derivatives just described
then tend to zero by their vanishing on the axis. This proves
(6). In particular every limit is confined to one axis.

We will also use a basic test for the two positions. If polynomials
of bounded degree vanish at both positions and have a nonzero
coefficientwise projective limit, then the limit vanishes at both
limiting positions **with multiplicity**. For a merged pair this
follows by taking the divided difference in a finite local coordinate
on the projective line. Products in (4) are especially useful in
this test.

## 3. A nonzero limiting mixed direction

Suppose first $c\ne0$. At zero scale rows 22 and 15 if $W=U$,
or rows 21 and 15 if $W=U^2$, force
$$
      [V]\big(M_0+M_1\big)=0,\qquad c[V]\big(M_1-M_0\big)=0 .
$$
The first is the transverse component of the $Z^5$ block.
In the second the only cubic in the $Z^3$ block comes from
the two mixed products with $cW$. Hence $n'\to0$, so (6)
applies. The same two equations, using the $o(\rho)$ bound
on $u',D'$ and boundedness of the other entries, give
$n'=O(\rho)$.

For $W=U^2$ we must have $B\ne0$. Otherwise the two constant
blocks have no $U$ coefficients by (11) of DOUBLE-FOUR-44, and
the remaining terms are even in $U$, so $z=0$. Thus at zero
scale $1,W,W^2,W^3$ are independent, and the constant blocks
$\phi_0,\phi_1$ of the factors lie in the span of the first
three. For $W=U^2$ this uses $U=(W^2-AW-C)/B$ at zero scale.
The two factors have the form
$$
 Z^4+a_i Z^3+(f_i+(-1)^i cW)Z^2+(g_i+m_i W)Z+\phi_i .
$$
The coefficient of $Z^7$ gives $a_0+a_1=0$. The coefficients
of $W^2 Z^4$ and $W^3 Z^2$ give
$[W^2]\phi_0=[W^2]\phi_1=c^2/2$. Then $W^3 Z$ gives
$m_0+m_1=0$. Successive use of $W Z^5$ and $W^2 Z^3$ forces
$a_0=a_1=m_0=m_1=0$. The pure $Z^5$ and mixed $WZ^3$ give
$g_0=g_1=0$. The $Z^3$ readout is zero.
Now $f_0+f_1=0$ by $Z^6$. Put $L=f_0+cW$. The full $Z^4$
equation gives $\phi_0+\phi_1=L^2$, while $L(\phi_1-\phi_0)$
must be constant by $Z^2$. This polynomial has degree at most
three in $W$, so $\phi_0=\phi_1=L^2/2$. Write $f=f_0$.
The cubic of $L^4/4$ gives exactly the value of $f$ in §1.

It remains to check $c=0,d\ne0$ under a nonzero limiting mixed
direction. In this case $\chi_W$ tends to $d$ at every finite
position. The second identity of (4) gives
$n'\lesssim u'+D'+\rho(n'+D')+\rho^2$ for two bounded positions,
even when they merge. Indeed solve it for the value of the
affine transverse coefficient of $\widehat N_\theta$. The right
side is a smooth function of $\theta$ bounded with its first
derivative by the displayed size, by the first bullet of §2.
Use its divided difference when the positions approach each
other. At an infinite position the first identity in (4)
works instead, since the normalized discriminant there is
strict. If both positions tend to infinity one may use the
strict-split result directly. Hence $n'\to0$, then (6) gives
$n'=o(\rho)$. The first-order row 15 of DOUBLE-FOUR-44 §5 and
the transverse projection in $Z^4$ force both transverse
constant entries to vanish. This rules out $z\ne0$.
Thus only the case $c\ne0$ above needs the next order.

## 4. The two positions and the two-parameter label surface

We compute the part odd in $Z$ at first order, collecting
coefficients in $1,W,W^2,W^3$. Place all pure multiples of $Z$
in the free readout. For $W=U^2$ use, at the moving table,
$$
 U=(W^2-AW-C-\mu Z)/B,\qquad
 W^4=2AW^3+(2C-A^2+2\mu Z)W^2
          +(B^2-2A(C+\mu Z))W-(C+\mu Z)^2 .
$$
For $W=U$ use the original table. In both cases the only
first-order correction from variation of the table in the main
product comes from $L^4/4$. In particular a term $\mu Z$ in
the free basis is a legitimate change of a pure $Z$ coefficient.

Put $J=-d/3$, $v_0=(3c-2d)/4$. The coefficient on $Z^3$
odd in each factor has mixed part of order $\epsilon$ and the
coefficient on $Z$ has transverse part of order $\epsilon$, by
(6) and $n'=O(\rho)$. We first justify using first-order
coefficients also for the other odd entries. Their unknowns are
the two pure $Z^3$ coefficients, the two pure $Z$ coefficients,
the two $WZ$ coefficients and the readout on $T$. The equations
from the pure $Z^7$ slot, the first two entries of $Z^5$, the
first three of $Z^3$, and $W^3 Z$ have nonsingular derivative
in these seven entries at the limit. For a vector in its kernel
write the sums and differences of the odd changes as
$S_3 Z^3+S_1 Z$ and $D_3 Z^3+D_1 Z$. Here $S_3,D_3$ are
scalars and $S_1,D_1$ have degree at most one in $W$.
The homogeneous equations give $S_3=0$, $S_1=LD_3$,
$-LD_1+r=0$ and $[W^3]\big(L^2 S_1/2\big)=0$. Since $c\ne0$,
all entries vanish. The [independent row check](split_rows44.py)
gives determinant $-c^5/2$ in its stated order. With these seven
changes set to zero, the
even parts alone have no odd coefficients in the selected rows
at zero scale. Their table corrections are $O(\rho)$. Thus the
seven entries are $O(\rho)$ by local inversion with the even
parts held as parameters. This reasoning needs only an
$O(\rho)$ bound on the right side in the selected rows.

Pass to limits of the odd coefficients divided by $\epsilon$.
Use $S_i,D_i$ now for the sums and the **first factor minus
the second** at $Z^i$ for $i=3,1$, allowing all the forced
mixed terms. The $Z^5$ coefficients at first order are $1,-1$.
By (4) of DOUBLE-FOUR-44 the two $W Z^3$ coefficients are
$2v_0+J+d$ and $2v_0-J+d-c$. Hence
$$
 S_3=2L,\qquad D_3=a_0+(c-2d/3)W .
$$
Here the pure component of $S_3$ follows from $Z^7$ and $a_0$
now names the free scalar in (2). The odd equations in $Z^5$
and $Z^3$ read
$$
                 S_1=LD_3,\qquad
                 (L^2/2)S_3-LD_1+r=0 .
$$
All polynomials in the second equation have degree at most
three in $W$. It follows that $D_1=L^2$ and $r=0$.
The mixed $Z$ coefficient is therefore $L^3D_3/2$, plus the
table correction. For $W=U^2$ the derivative of $L^4/4$
adds $\mu_* c^4(W^2-AW-C)/2$. The target constant cubic
$zU^3=z(W^3-AW^2-CW-\mu ZW)/B$ moves the further term
$\mu_* z W/B$ to the same side. For $W=U$ the analogous
correction is pure. This proves the form of (2) before fixing $d$.

Write $\omega=d/c$ and $b_*=[V]W^2$, so $b_*=1$ or $B$.
At every affine position write $m(\theta)$ for the limit of
$[ZV]\widehat N_\theta/\epsilon$. The preceding equations fix
both endpoints. In detail, the $W^2 Z$ coefficient at first
order of the affine combination of factors is
$$
 \frac12 c(c-2d/3)+(1-2\theta)c^2/2
   =(1-2\theta)c v_0+J(d-\theta c)+m(\theta)/b_* .
$$
The terms on the right come from $C_\theta H$, the mixed
product in $\epsilon T E_\theta$, and the transverse entry
of the interpolated lower product. All other transverse
entries are $o(\rho)$ by (6) and the transverse vanishing in
DOUBLE-FOUR-44 §4. Equivalently,
$$
     \frac{12m(\theta)}{b_* c^2}
           =4\omega^2+2\omega+3+(6-16\omega)\theta.               \tag{7}
$$
This is a nonzero homogeneous linear form in the projective
position. The first two identities of (4) divided by $\epsilon$
show that the two polynomials
$$
  (1-8\theta+4\theta^2)m(\theta),\qquad
  \left(\omega-\theta-(1-2\theta)^2/2\right)m(\theta)
$$
must have both limiting positions as common roots with
multiplicity. The two roots cannot both come from $m$.
At a root of the discriminant the second parenthesis becomes
$\omega-3\theta$. Hence $\omega=3(1\pm\sqrt3/2)$ and the other
root is $6\mp5\sqrt3/2$ by (7). The discriminant there is
$172\mp100\sqrt3$, negative for the upper choice and positive
for the lower choice. This gives (3) and
$c-2d/3=(\sqrt3-1)c$. The two positions are distinct.

## 5. Both mixed pairs tend to zero

Assume $u\to0$. We show that this forces the planes in (1).
First, $n\to0$ as well. Indeed take limits. The two factors
are monic quartics in $Z$ with pure coefficients at $Z^3,Z^2$,
mixed parts $M_i$ at $Z$, and constant blocks $\phi_i$ of
degree at most two in $U$. The cubic entries $D_i$ tend to zero
by (5). The mixed part at $Z^5$ gives $M_0+M_1=0$. The cubic
at $Z^2$ gives $[U^3]M_0^2=0$. Thus $M_0$ is a multiple of
$U$ or $U^2$. If nonzero, the mixed part at $Z^4$ and the cubic
at $Z$ imply both the sum and the difference of the constant
blocks lie in $\langle1,M_0\rangle$. This contradicts $z\ne0$.

With $M_i=0$ in the limit, the mixed $Z^4$ block makes the mixed
constant terms opposite. Their product must supply $z$. The mixed
$Z^3,Z^2,Z$ equations now require equal pure coefficients on the
two sides at each of $Z^3,Z^2,Z$. The pure $Z^7,Z^6,Z^5$ rows
force these coefficients to vanish. The pure $Z^4$ equation
makes the constants opposite as well. Thus the limiting factors are
$$
     Z^4+\phi,\qquad Z^4-\phi,\qquad
     \phi=d_0+x_0U+y_0U^2,\qquad -2x_0y_0=z\ne0 .                \tag{8}
$$

### Rates at this limit

Rescale the two mixed pairs and the $M_i$ by
$w=\max(u,n,\rho)$, and take limits along a subsequence.
Use a superscript $*$ for these limits and
$\zeta=\lim\epsilon/w$. From (5), $D_i=o(w^2)$ and $uu'=o(w^2)$,
so at this scale at most one axis is present in $C_0,E_0$.
The mixed leading equations of DOUBLE-FOUR-44 §2 give
$C_1^*=-C_0^*$, $E_1^*=E_0^*-C_0^*$ for their mixed entries.
In the actual factors the mixed $Z$ coefficients divided by $w$
tend to
$$
 \widetilde M_i=M_i^*-\alpha_i^{\rm lim} E_0^*/3 .
$$
Indeed $\alpha_i T$ in (4) of DOUBLE-FOUR-44 contributes
$\alpha_i(jU+bU^2)$, and $(b,j)/w$ tends to $-E_0^*/3$
in the mixed coordinates. All other corrections are $o(w)$
by the first-order transverse estimates applied to both pairs.
Here $\alpha_i^{\rm lim}$ denotes the limiting readout coefficient
and $E_0^*$ denotes only its mixed entries.
The $Z^5$ mixed equation yields
$$
           \widetilde M_0+\widetilde M_1=2\zeta(x_0 U+y_0 U^2).                   \tag{9}
$$
The cubic component of $Z^2$ gives
$[U^3]\phi C_0^*=0$ in mixed coordinates, forcing $C_0^*=0$
by (8) and the single-axis property. The cubic of $Z$ gives
$$
 [U^3]\phi(\widetilde M_1-\widetilde M_0)=\zeta e_3 .                              \tag{10}
$$
For these three projections, the mixed entries at $Z^3$ in the
two factors are $o(w)$ by (2) and (4) of DOUBLE-FOUR-44. The
cubic parts of the constant blocks are $o(w)$ by (5), (2) and
the vanishing of $k$ at the zero mixed pairs. Products of two
vanishing mixed terms are $o(w)$, and the pure coefficients at
$Z^3,Z^2,Z$ tend to zero. These facts give (9) and (10) directly
without differentiating a sequence of solutions.

In fact $E_0^*=0$. Suppose its active coefficient is nonzero.
The transverse entries of $C_i,E_i$ are then $o(w)$. At finite
positions $\chi_W/w$ tends to a nonzero constant while $\chi_V/w$
tends to zero. The middle identity of (4), with
$J_{WV}=o(w^2)$, gives $[V]M_i^*=0$, including the case of
merging positions by the divided difference argument of §3.
At infinity use the first identity instead. The correction
from $E_0^*$ is confined to the active axis, so
$[V]\widetilde M_i=0$ as well. By (9), $\zeta=0$ and by (10)
both $\widetilde M_i$ vanish.

Now $u$ is comparable to $w$ and $w/\rho\to\infty$. Formula
(5) gives $u'=o(\rho)$ and $D'=o(\rho w)$.
The transverse auxiliary entries of $C_1,E_1$ are $o(\rho)$
by the first bullet of §2, since $n\to0$. Applying the same
identities once more gives $n'=o(\rho)$. Indeed
$J_{WV}=o(\rho w)$ and $\chi_W/w$ stays bounded away from
zero near the finite limiting positions. In the transverse
component of the $Z^5$ equation one can now divide by $\epsilon$.
The constant part gives twice the nonzero transverse coefficient
of $\phi$, as in (9). Every other contribution vanishes.
For example the transverse $Z^2$ mixed terms are $o(\rho)$,
those at $Z^3$ are $o(\rho)$, and each $M_i$ has transverse
component $o(\rho)$. The transverse correction from $\alpha_iT$
is also $o(\rho)$ by the divided row at 38 or 37. A reduction from $Z^4$ to a mixed term
at $Z^5$ would require $U$ degree at least five, hence a cubic
entry of size $o(\rho)$ in one of those blocks. This contradiction
proves $E_0^*=0$. Consequently $\widetilde M_i=M_i^*$ for the
rest of the proof.

### Two positions, including the merged case

We have $u=o(w)$, $D'=o(w^2)$. Write
$\mathcal M(\theta)=(1-\theta)M_0^*+\theta M_1^*$.
At a finite limiting position the last identity of (4) gives
$$
              [U]\mathcal M(\theta)\,[U^2]\mathcal M(\theta)=0 .
$$
Here boundedness of $J_{ZZ}$ is used. At infinity the first
identity of (4) and its version with $W,V$ exchanged force
both entries of the homogenized $\mathcal M$ to vanish there.
In fact the two position polynomials given by the first
identity after division by $w$ tend to
$(1-8\theta+4\theta^2)$ times the respective affine entries of
$\mathcal M$. Thus a repeated limiting position must also
annihilate both entries, because the discriminant has simple
roots.

If $\zeta=0$, (9) and (10) imply either both $M_i^*=0$ or
the vector $M_0^*=-M_1^*$ has two nonzero entries. The first
contradicts the definition of $w$ and the second would require
both positions at $1/2$, where the discriminant is negative.
Hence $\zeta\ne0$. A zero of the whole vector $\mathcal M$
makes it proportional as a function of position to
$x_0 U+y_0 U^2$, by (9). Every other admissible position
would then have to be the same zero. A repeated zero position
must be a discriminant root, since the affine entries cannot
vanish to order two. This also rules out infinity.

Set
$$
     M_1^*-M_0^*=\zeta(a x_0U+b y_0U^2).
$$
At two distinct positions the two affine entries must each
vanish at a different discriminant root. Thus
$\{a,b\}=\{1+\sqrt3,1-\sqrt3\}$ by (9).
At a repeated position $a=b=1+\sqrt3$ or $a=b=1-\sqrt3$.
Substitution in (10) gives exactly (1).

## 6. Other normalization and checks

If $U^4=Z$ as in the separate $Q=X^4$ scaling of
DOUBLE-FOUR-44, use its weaker exponent $i-3/4$ above, with
the actual slot 7 error $O(\rho)$. The proof of the flat case
needs only the finite limit $e_3$ among the first three labels.
In the nonzero case $W=U$ is required. Section 4 first forces
all three mixed entries of the $Z$ block to be $O(\rho)$.
Thus if either of the ratios at slots 5 and 6 diverges, only
(1) can hold. Otherwise the same conclusion (2) with $W=U$
applies along a convergent subsequence. The reduction $U^4=Z$
in the limiting product adds just a pure $Z$ term.

The [exact calculations](split_contact44.py) check the position
and discriminant formulas, the change of coordinate to $U^2$,
and the final alternatives in the flat case. They supplement the
[slot checks](double_four44.py) of the preceding note. Run
`python -B split_contact44.py` with assertions enabled.
See the [replay](split-contact44-replay.txt). Run
`python -B split_rows44.py` for the
[additional checks](split-rows44-replay.txt) of both transverse
rows, the flat derivative and the odd subsystem.
[The label test](SPLIT-LABEL-44.md) eliminates the free scalar
from (2) and treats the pure cubic line.

The conclusions are necessary conditions, including at the
explicit real positions in (3). Neither sufficiency on the listed
label surfaces nor a global seventh-product obstruction has
been proved.
