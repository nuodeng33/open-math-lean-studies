# Removing the residue guard for bounded seven-product approaches

Use the 39-dimensional centered monic problem and $K$ of
[WALL-FIELDS-44](WALL-FIELDS-44.md). Write
$$
                 \Delta=Y_{39}-10Y_{42}Y_{41}/11 .
$$
A general boundary point again discards sets of dimension at most
37. There is no assumption that a real gap exists.

**Theorem.** At a general boundary point with $\Delta\ne0$, no
sequence of ordinary programs with bounded $H,L,F,G$ can have
$h\to0$. In particular every such bounded sequence has, after
extraction, one of the six candidate limits of WALL-FIELDS-44.
There is no bound required on the two product positions, their
input differences, means, or old-space shifts.

**Consequence.** If an open gap exists, one can examine genuine
separating boundary patches with $\Delta\ne0$. Either at least
one of these has a dimension-38 part with one of the six limits,
or every ordinary approach to the general points of all such
patches has unbounded $H,L,F,G$ as a joint list. In the first case
the symmetry restriction of [WALL-FIELDS-44 §8](WALL-FIELDS-44.md)
applies to the whole closed image. Indeed fix all active rows
except the cubic. The gap projects onto an open set, while
[the cubic tails](CUBIC-LINE.md) are attained at both ends
of every line. The projected set can be restricted to
$\Delta\ne0$. Endpoints of nonempty gap intervals project onto
this open set, so a part of dimension 38 is required.
All dimension restrictions on which endpoints admit a bounded
approach are semialgebraic by taking a joint graph closure.
The result does not treat arbitrary unbounded prefixes or terminal
factors. It does not imply density.

## 1. Coordinates valid up to the rank drop

Put $S=X^2$, $L=X^4+lS+mX$ and
$$
 \begin{aligned}
 H&=L^2+uLS+vLX+hX^3+cL+\alpha S+\beta X,\quad T=HL,\\
 V&=(T,H,L,S,X,1),\qquad D=L+uS+vX,\\
 F&=T(T+rH+xS+yX)+A HX^3+[M]+f,\\
 G&=T(H+aS+bX)+B HX^3+[N]+g,\qquad Y=FG+w.
 \end{aligned}                                                      \tag{1}
$$
As before, brackets stand for the six classes
$(H^2,HS,HX,LS,LX,X^3)$, $f,g$ are on $V$, $w$ on $(T,H)$
and the four free rows are understood. These 41 weak coordinates
remain bounded under the hypothesis. Indeed the basis for the
factors in (1) has distinct pivots even at $h=0$, with $HX^3$
at the eleventh slot. All ordinary factors are in this span by
$$
                   TD=H^2-hHX^3-cT-\alpha HS-\beta HX .
$$
At a limit with $h=0$ the top relation
$h=7uv/11+h_*$ of WALL-FIELDS-44 gives $uv\ne0$ because
$h_*=\Delta/4$. Here and below dimension counts are on the
40-dimensional list after imposing $h=0$.

The case $A=B=0$ can be discarded. In that case the factors
belong to $V^2$, with the $HX^3$ direction omitted. Replacing
$H$ by $H+tD$ does not change $V$ at $h=0$, by $DL\in V$.
The leading-coefficient conventions in (1) simply recover new
coordinates of the same factors by triangular reduction in
$V^2$. The readout is unchanged modulo the free rows. This
one-dimensional redundancy bounds the image dimension by
$40-2-1=37$.

At a finite position $\lambda$ write $\sigma$ for its cross
coefficient on $L$ in the original product representation.
By the eleventh slot it satisfies
$$
                       h\sigma=-(A+\lambda B).
$$
Using $D$ as above, a real lift $z=(r',s',x',y')$ must solve
$$
 q(z)=q(r+\lambda,\sigma,x+\lambda a+u\sigma,
                    y+\lambda b+v\sigma)
                 -4(M+\lambda N+\sigma C_0),\quad
 C_0=(-1,\alpha,\beta,0,0,0).                                      \tag{2}
$$
Here and throughout
$$
 q(t,s,i,k)=(t^2,2ti,2tk,2si-us^2,2sk-vs^2,2ik-hs^2).
$$
Equations (1) and (2) are used before taking limits, so no
artificial weak solution at the rank drop is assumed to give a
program. For $h\ne0$, two distinct positions with real lifts do
give one by the product formula.

**Finite-position boundedness.** If $\lambda$ stays bounded
then $\sigma$ stays bounded as $h\to0$. Otherwise the first
entry of (2) gives $\sigma\to+\infty$, $|r'|\sim2\sqrt\sigma$,
and the second entry gives $x'=O(\sqrt\sigma)$. But
$2s'x'-u(s')^2=u\sigma^2+O(\sigma)$ would imply
$|u|(\sigma^2+(s')^2)=O(\sigma+|s'|\sqrt\sigma)$, impossible
since $u$ stays away from zero. Thus a finite limit requires
$B\ne0$ there and $\lambda\to\ell=-A/B$. All finite positions
have the same limit.

## 2. Two finite positions

Take $B\ne0$, put $A=-\ell B$ and use
$\lambda=\ell-h\sigma/B$ in (2). Its right side is a quadratic
in $\sigma$ with converging coefficients. At $h=0$ it is
$$
 U+\sigma W+\sigma^2 q(0,1,u,v),\quad
 W=(4,\,2(r+\ell)u-4\alpha,\,2(r+\ell)v-4\beta,\,
              2x_0,\,2y_0,\,2u y_0+2v x_0),
 \quad (x_0,y_0)=(x+\ell a,y+\ell b).
$$
Thus $U$ is free through $M$, and $W$ has precisely the restrictions
$W_1=4$ and $W_6=vW_4+uW_5$ by varying $\alpha,\beta,x,y$.
The entries use one-based indices. For controlling both positions
put
$$
 \mathcal L(Z)=Z_6-vZ_4-uZ_5,\qquad
 \mathcal L(q(r',s',x',y'))=2(x'-us')(y'-vs')\quad(h=0).
$$

**Different limiting $\sigma$ values.** When both lifts remain
finite we have a rational limiting chart H1. Choose $z_1,z_2$ and
$\sigma_1$ with the single restriction
$\mathcal L(q(z_1))=\mathcal L(q(z_2))$.
Then $\sigma_2=\sigma_1-((r'_1)^2-(r'_2)^2)/4$.
Interpolation gives $W$ and $U$ and recovers the ten free entries.
The product equality is irreducible and linear in $y'_2$ on
$x'_2-us'_2\ne0$, after the displayed linear coordinate changes.
All other parts cost an extra condition. The list has dimension
$40-10+8=38$. An unbounded lift can only be X or S from
[the finite input analysis](WALL-FIELDS-44.md), since $uv-2h$
stays away from zero. Its square value has just three coordinates
free, including the sixth. Thus the displayed restriction still
costs one and we lose at least one further dimension. Two escapes
would both give first coordinate zero, contradicting distinctness.

**The same limiting $\sigma$.** We have the 40 entries with one
extra scalar $\sigma$, and can discard codimension at least four.
The limiting square $Z$ and the four adjustable derivative entries
are independent by the preceding parametrization. Here $Z'_1=4$,
where a prime is differentiation in $\sigma$.

* For a common finite lift with $r'\ne0$ the derivative of $q$
  has full column rank except at $x'=us',y'=vs'$. That exception
  has image dimension at most two and hence costs four. At full
  rank the derivative of the quadratic must lie in the image of
  $Dq$ by divided differences and a local inverse. Within that
  image, prescribing the derivative of the first coordinate and
  of $\mathcal L$ costs two independent equations, by $r'\ne0$
  and the same exclusion. Thus there are at most two derivative
  choices in dimension terms. This costs two beyond the two
  already imposed by $Z=q(z)$.
* Two different finite lifts at $r'\ne0$ can be signed to have
  identical $r',x',y'$. They have distinct second entries
  $s'_1,s'_2$ and
  $(x',y')=(u,v)(s'_1+s'_2)/2$ by (2). Conversely these formulas
  give exactly the ambiguity at $h=0$. We call this chart H2.
  Its dimension is $40-6+4=38$, using the free entries
  $\sigma,r',s'_1,s'_2$ to recover $M$. Discard $s'_1+s'_2=0$.
* At $r'=0$ one has $Z_1=Z_2=Z_3=0$. We may discard also
  $v Z_4-uZ_5=0$. Then both finite lifts have $s'\ne0$.
  For either varying lift, the inverse matrix with columns
  $(u,v),(Z_4,Z_5)$ applied to $(Z_2,Z_3)$ gives
  $(r's',r'/s')$. Both entries tend to zero, and between
  the positions their differences are $O(|\sigma_1-\sigma_2|)$.
  Their product would give $Z'_1=0$, impossible.
* For two X escapes $Z_1=Z_2=Z_4=0$. Away from the additional
  condition $Z_3=0$, (3) of WALL-FIELDS-44 with the coordinates
  exchanged expresses $Z_2$ smoothly in $Z_1,Z_3,Z_5,Z_6$.
  This gives one more restriction on the derivative, since its
  second entry is free. Two S escapes work the same way.
  Different escapes, or an escape and a finite lift, already
  cost at least four conditions on $Z$.

The two surviving charts use the full equations (2) at both
positions near $h=0$. The signed parameter is $h$ itself.
For H2 at nearby $h\ne0$ the two $\sigma$ values must be
different. Otherwise the nonzero $r'$ forces matching $x',y'$
after exchange, and the last entry gives $(s'_1)^2=(s'_2)^2$.
This contradicts the choices at H2. In H1 distinctness is open.
The derivative test in §6 therefore crosses both limit families.

## 3. A position at infinity with an unbounded normalized cross coefficient

Let $\xi=1/\lambda\to0$. In this and the next two sections
$\sigma$ and the lift are rescaled from (2) by $\xi$. Put
$$
 \begin{gathered}
 h\sigma=-(B+\xi A),\qquad R=1+\xi r,\quad
 \bar a=a+\xi x,\quad\bar b=b+\xi y,\quad m_i=N_i+\xi M_i,\\
 q(r',s',x',y')=q(R,\sigma,u\sigma+\bar a,v\sigma+\bar b)
                              -4\xi(m+\sigma C_0).                 \tag{3}
 \end{gathered}
$$
The vector $m$ in (3) is independent of the quartic entry $m$
in (1). We now suppose $|\sigma|\to\infty$ and put
$$
      \epsilon=1/\sigma,\quad w=\xi/\epsilon,\quad
      U=u+\epsilon\bar a,\quad V=v+\epsilon\bar b .
$$
Here $V$ in scalar formulas denotes a coefficient, no longer a basis.

**First bounds.** Choose $r'\ge0$. Equation (3) gives
$r'\epsilon x'\to u$, $r'\epsilon y'\to v$ in the sense of
differences tending to zero. Indeed $w\epsilon=\xi\to0$.
In particular $r'>0$ eventually. The fourth entry multiplied by
$\epsilon^2$ gives
$$
 |u|(1+(\epsilon s')^2)
 \ \le\ O(|\epsilon s'|/r')+O(|\epsilon|).
$$
This bounds $r'$ and $r'\epsilon s'$. Multiplying the last entry
by $\epsilon^2(r')^2$ gives $2uv=2uv(r')^2+o(1)$ because
$h\to0$. Thus $r'\to1$. The first entry forces $w\to0$,
and the fourth then gives $\epsilon s'\to1$.

Write $d=\epsilon s'-1$ and
$$
 r'=R+wt,\qquad \epsilon x'=U+w C,\qquad\epsilon y'=V+w E .
$$
The exact equations are
$$
\begin{aligned}
 t(2R+wt)&=4(1-\epsilon m_1),\\
 C&=-\frac{Ut+2\epsilon(\alpha+\epsilon m_2)}{R+wt},\qquad
 E=-\frac{Vt+2\epsilon(\beta+\epsilon m_3)}{R+wt},\\
 0&=2\epsilon\bar a d-u d^2+2(1+d)w C+4w\epsilon^3m_4,\\
 0&=2\epsilon\bar b d-v d^2+2(1+d)w E+4w\epsilon^3m_5,\\
 0&=2w(UE+VC+w CE)-h d(2+d)+4w\epsilon^3 m_6 .
\end{aligned}                                                      \tag{4}
$$
In particular $t\to2$, $C+2u,E+2v\to0$. The last equation gives
$d\ne0$ and $Z_*=w/(hd)\to-1/(4uv)$. The next two facts are
important, writing $L_*=va-ub$.
$$
           d=O(\epsilon),\qquad L_*=O(h).                          \tag{5}
$$
Indeed $h/\epsilon=-(B+\xi A)$ is bounded, so division of the
fourth-entry equation by $d$ proves the first. For the second use
$v C-u E=O(\epsilon)$ and take $v$ times the fourth-entry
equation minus $u$ times the fifth. Divide by $\epsilon d$ and
use $\xi=w\epsilon=O(h\epsilon^2)$.

**At most one such position.** Put $D=d/\epsilon$,
$w=h\epsilon D Z_*$, $\xi=h\epsilon^2 D Z_*$.
In (4) use the first equation, the fourth-entry equation divided
by $\epsilon d$, and the last divided by $hd$. Replace $h/\epsilon$
in the divided equations by $-(B+\xi A)$. They extend analytically
with independent small $\epsilon,h$. At zero their solution has
$$
       t=2,\quad Z_*=-1/(4uv),\qquad D=2a/u-B/(uv).
$$
The three equations in that order of solving have nonzero triangular
pivots $2,-8uv,-u$. The implicit functions are therefore unique
near these values, including when the limiting $D$ vanishes.
If $B$ has nonzero limit, the remaining identity
$$
        h+B\epsilon+h A\epsilon^3 D Z_*=0                           \tag{6}
$$
determines $\epsilon$ uniquely. When $B\to0$, the same equation
first gives $B\ne0$ eventually and $h/B\to0$. Divide by $B$ and
use $h/B$ as a small parameter to obtain uniqueness again.
All uses of the implicit functions fix the weak data at a given
member of the sequence. Two different positions in that pencil
cannot both have this asymptotic behavior.

**One finite position.** If $B$ has nonzero limit then every
infinite position is of this kind. The other one must be finite.
At $h=0$ we have $L_*=0$. The remaining finite test costs at
least one more condition since (2) fixes all six $M$ entries
from one scalar and a lift with four coordinates. A divergent
finite-position lift has only three square coordinates free and
can be discarded. The remaining 38 dimensions give chart H3.

For its continuation use $\epsilon$ in place of $h$ and keep
$A=-\ell B$. Set
$$
    d=\epsilon D,\qquad w=\epsilon^2 Z,\quad
    \xi=\epsilon^3 Z,\qquad h=-\epsilon(B+\xi A).
$$
Keep the first equation in (4), substitute $C,E$ and divide
its last three equations by $\epsilon^2$. All four equations
extend regularly. At zero use $a=uk$, $b=vk$,
$t=2$, $D=2k-B/(uv)$ and $Z=BD/(4uv)$. The extra vanishing
$D=0$ costs another condition. Thus for small $\epsilon\ne0$
of either sign the reconstructed position has $\xi\ne0$ and is
distinct from the finite position. The rest of the chart is
exactly (2) for that finite position.

## 4. Infinite positions with bounded normalized cross coefficient

The remaining possibility has $B=0$ at the limit, so $A\ne0$
and both positions are infinite. At least one has bounded
$\sigma$ by §3. Write
$$
 \xi=-(B+h\sigma)/A,\quad U=u\sigma+\bar a,\quad V=v\sigma+\bar b,\qquad
 r'=R+\xi t,\quad s'=\sigma+\nu,\quad x'=U+\xi C,\quad y'=V+\xi E .
$$
Indeed $r'\to1$ after exchange, and the first three entries of (3)
give bounded $t,C,E$. The fourth bounds $\nu$. The exact equations are
$$
\begin{aligned}
 t(2R+\xi t)&=4(\sigma-m_1),\\
 C&=-\frac{Ut+2(\alpha\sigma+m_2)}{R+\xi t},\qquad
 E=-\frac{Vt+2(\beta\sigma+m_3)}{R+\xi t},\\
 0&=\nu(2\bar a-u\nu)+2\xi((\sigma+\nu)C+2m_4),\\
 0&=\nu(2\bar b-v\nu)+2\xi((\sigma+\nu)E+2m_5),\\
 0&=-h\nu(2\sigma+\nu)+2\xi(U E+V C+\xi CE+2m_6).
\end{aligned}                                                      \tag{7}
$$
Discard $a=b=0$, two additional conditions besides $h=B=0$.
There are two possibilities at the limit. Either $\nu=0$ or
$a=uk,\ b=vk,\ \nu=2k\ne0$. In the formulas below $C,E$ with
subscript zero are the limiting polynomials
$$
 C_0(\sigma)=-2\big((u\sigma+a)(\sigma-N_1)+\alpha\sigma+N_2\big),
 \qquad
 E_0(\sigma)=-2\big((v\sigma+b)(\sigma-N_1)+\beta\sigma+N_3\big).
$$
The scalar $C_0(\sigma)$ is separate from the correction list in
(2). Put
$$
 Q(\sigma)=(u\sigma+a)E_0(\sigma)+(v\sigma+b)C_0(\sigma)+2N_6.
$$

**The limit $\nu=0$.** Near it solve for $t,\nu$ analytically from
the first and one of the two equations for $\nu(2\bar a-u\nu)$,
$\nu(2\bar b-v\nu)$ with nonzero limiting derivative.
Then $\nu$ is divisible by $\xi$ as a local analytic function
by the equation used. After division by $\xi$ and elimination,
the limiting conditions are
$$
 Q(\sigma)=P(\sigma)=0,\qquad
 P=b(\sigma C_0+2N_4)-a(\sigma E_0+2N_5).
$$
Each fixed root imposes two independent equations by $N_6$ and
$bN_4-aN_5$. Allowing one root still costs one condition.
Thus any further condition $L_*=0$ or $ub+va=0$ suffices for
exclusion. These include coexistence with an unbounded $\sigma$
or the other bounded branch.

For two bounded positions of this same kind the $\sigma$ values
are distinct before taking limits, since $h\ne0$. A common limiting
value must be a root of both polynomials with both derivatives
zero, by the two analytic equations after solving for $t,\nu$
and dividing as above. At distinct roots subtract their equations,
at a common root use derivatives instead. Besides the two constants
already used, the resulting two conditions on $N_2,N_3$ have
rows proportional to $(b,-a)$ and $(v,u)$, independent because
$ub+va\ne0$. Thus four conditions hold with at most two root
parameters. This exhausts the case.

## 5. The other bounded branch at infinity

We now have $h=B=L_*=0$ at the limit and $a=uk$, $b=vk$
with $k\ne0$. Thus only one further condition is needed for
exclusion. Here $\nu\to2k$. Solve for $t,\nu$ analytically using
the first equation and the equation involving $\bar a$ in (7).
The latter has limiting derivative $-2uk\ne0$ in $\nu$.
Take $v$ times that equation minus $u$ times its counterpart
involving $\bar b$, and divide by two. This gives
$$
    \nu L_*+\xi\big(\nu(vx-uy)+(\sigma+\nu)(v C-u E)
                                     +2(v m_4-u m_5)\big)=0.
$$
Denote the limiting bracket by
$$
     P_*(\sigma)=2k(vx-uy)+(\sigma+2k)(v C_0-u E_0)+2(vN_4-uN_5).
$$
Conditions prescribing $Q,P_*$ at one argument fix $N_6,vN_4-uN_5$.
At two different arguments, or with derivatives also prescribed
at one, they have rank four since the additional rows on $N_2,N_3$
are proportional to $(v,u)$ and $(v,-u)$.

If the other position has unbounded $\sigma$, then by (5)–(6)
$h/B\to0$ and $L_*/B\to0$. Dividing the last two conditions
by $\xi$ on the bounded branch forces $P_*=Q=0$ there. Two
conditions with one free argument suffice for exclusion.

For two bounded positions first suppose $|B/h|\to\infty$.
Then $L_*/B$ stays bounded by the bracket equation. Pass to a
limit $\theta=\lim(-A L_*/B)$. After dividing by $\xi$ the
two conditions limit to
$$
                      2k\theta+P_*=Q=0 .
$$
This convergence is analytic in the position variable locally
at each limit, since $L_*/\xi=(-A L_*/B)/(1+h\sigma/B)$
and $h/\xi$ has the analogous expression. As in §4, use
derivatives at a repeated argument. Four conditions with at
most three free parameters (including $\theta$) suffice.

Finally suppose $B/h$ bounded. Then $L_*/h$ is bounded too.
Set $\zeta=B/h,\ \eta=L_*/h$ before passage to limits. Use the
same letters for their limits and put $D_i=-(\zeta+\sigma_i)/A$.
The two equations divided by $h$ at each position give
$$
      D_i Q(\sigma_i)=2k(\sigma_i+k),\qquad
      D_i P_*(\sigma_i)=-2k\eta .                                   \tag{8}
$$
For two nonzero $D_i$ a repeated argument again forces four
conditions with three parameters. If one $D_i$ vanishes then
$\sigma_i=-k,\ \zeta=k,\ \eta=0$. A different remaining argument
costs two conditions with just one free parameter. At a repeated
argument the derivatives in (8) would prescribe $Q,P_*$ there,
again giving exclusion.

This leaves two distinct arguments and both $D_i$ nonzero.
The four equations (8) recover
$N_2,N_3,N_6,vN_4-uN_5$ rationally by the rank just proved.
With the four parameters $\zeta,\eta,\sigma_1,\sigma_2$ this is
a 38-dimensional rational family, chart H4. Continue it using
$$
 B=h\zeta,\quad b=(va-h\eta)/u,\quad
 \xi_i=h D_i,\qquad \nu_i=2a/u+h Z_i .
$$
The finite $Z_i$ exist on the approaching sequences by the first
equation involving $\nu$ in (7) and $\xi_i=O(h)$.
Keep the first equation of (7) at each position, substitute
$C,E$ and divide its last three equations by $h$.
At $h=0$ recover $t_i=2(\sigma_i-N_1)$ and
$$
         Z_i=2D_i(2kx+(\sigma_i+2k)C_0(\sigma_i)+2N_4)/(2uk).
$$
All equations are regular. For small nonzero $h$ of either sign
the two $\xi_i$ are nonzero and different, so these are genuine
positions.

## 6. The four inverse tests

Use the map consisting of the 39 active outputs and the left
sides of the additional equations, with the equations set to zero.
At each limiting family the displayed parametrizations recover
all the surviving data including the additional variables. They
are rational on irreducible parameter sets of dimension 38.
The table gives the sizes and the determinant modulo 1009 at
the first rational specialization of each type.

| Chart | Number of variables and equations | Determinant |
| --- | ---: | ---: |
| H1 | 51 | 62 |
| H2 | 51 | 832 |
| H3 | 49 | 595 |
| H4 | 47 | 443 |

Here the additional equations of H1 and H2 are the two lists (2).
H3 takes one list (2) and four equations from (4) after the stated
divisions. H4 uses eight from (7). For derivative signs, use
right side minus left side in (2), move the right side of the first
equation of (4) or (7) to the left, and use the expressions equal
to zero as written for the last three equations. Keep target rows in
increasing degree order, followed by the extra equations in their
displayed order, taking position one before position two.

Consequently the locus of singular augmented Jacobian on each
family has dimension at most 37. At a nonsingular point the inverse
function theorem, prescribing the additional outputs to be zero,
gives a whole open target neighborhood with solutions of the
regularized equations. To see that this neighborhood is in $K$,
one needs that the zero of the transverse parameter can be
avoided densely **on this zero-equation locus**. In each case
the zero-transverse part, in a neighborhood with the stated strict
guards, is precisely the 38-dimensional family just parametrized.

For H1 this follows directly by interpolation and the single product
relation. For H2 keep the different lift coordinates $s'_1,s'_2$
and $r'\ne0$. There could also be H1 data nearby on $h=0$.
Both have dimension 38. A common lift after sign is excluded by
neighborhood choice. For H3 at $\epsilon=0$ the four rescaled
equations with $D\ne0$ imply $L_*=0$ and give exactly the
listed $t,D,Z$. For H4 the nonzero and distinct conditions on
$D_i$ and $k$ give (8) and the listed $t_i,Z_i$. Thus the
zero-transverse locus in the 39-dimensional inverse neighborhood
has empty interior. The genuine two-position tests on the dense
complement now prove the assertion by closure. This also completes
the boundary exclusion in the theorem.

## 7. Reproduction

Run [zero_wall44.py](zero_wall44.py) and
[zero_wall44_check.py](zero_wall44_check.py) using the arithmetic
utilities of [wall_fields44.py](wall_fields44.py) and
[wall_check44.py](wall_check44.py). The [replay](zero-wall44-replay.txt)
uses NumPy, python-flint and assertions enabled. Only exact arithmetic
is used for these nonzero tests.

The first 41 coordinates are
$$
       (l,m,u,v,h,c,\alpha,\beta,r,x,y,a,b,A,B,M,N,f,g,w).
$$
The lists $M,N$ use the six classes in §1. The shifts $f,g$
use $V$ in order, $w$ uses $T,H$. In H1, H2 and H3 replace $A$
by $\ell$.

* H1 and H2 append $\sigma_1,\sigma_2,z_1,z_2$. In H1 solve
  the product relation for $y'_2$, then $\sigma_2,\alpha,\beta,x,y$
  and $M$. In H2 retain $r'_1,s'_1,s'_2,\sigma_1$, using §2 for
  the remaining entries of the lifts, $\sigma_2$ and $M$.
* H3 replaces $h$ by $\epsilon$, appending $\sigma,z,t,D,Z$
  in that order. Use $a/u=k$ to determine $b$ and the last
  three entries. Solve (2) for $M$.
* H4 replaces $b,B$ by $\eta,\zeta$ respectively and appends
  $\sigma_1,\sigma_2,t_1,t_2,Z_1,Z_2$. Solve (8), retaining $N_4$.
  Use the limiting formulas for $t_i,Z_i$.

In each chart take the same first 51 integer draws as in
[WALL-FIELDS-44 §9](WALL-FIELDS-44.md), with the stream continued
in blocks of 51 for the extra checks. Set the transverse entry at
index 4 to zero. For H3 take $z$ from zero-based indices 43 to 46
of the 51 draws. Override the solved coordinates as indicated.
The first script differentiates at 45 integer values of $X$ followed
by interpolation and uses the square coordinates. The second
recomputes every coefficient and derivative using series and the
original polynomial products, reducing by $V$ before comparison.
For instance in H3, with $\tilde z$ the lift of (3) on the basis
$(H,L,S,X)$, the physical test uses
$$
 \epsilon^2\big(4\xi(G+\xi F)-
  (2\xi T+H+aS+bX+\xi(rH+xS+yX)+\sigma D_{\rm pol})^2
       +\tilde z^2\big),
 \qquad D_{\rm pol}=L+uS+vX .
$$
Cancel $\epsilon^2$ from the last three projected slots by keeping
the series through order three. The first square coordinate is
checked before the initial $\epsilon^2$ scaling, dividing by
$w=\epsilon^2 Z$. The replays agree at three specializations of
every chart. Nonzero determinants with all indicated divisions
invertible lift to characteristic zero by the rational formulas.
