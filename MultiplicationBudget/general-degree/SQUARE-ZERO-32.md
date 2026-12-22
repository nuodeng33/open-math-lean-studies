# A degree-thirteen test at the square of a quartic composition

Fix any real $A,B,D$ and a real monic centered quartic $Q$. Put
$$
 P(l)=l^4+Al^2+Bl+D,\qquad l=Q(X),\qquad Y_0=P(l)^2.
$$
This note treats six products. It gives an exact generic test for the
$f=W=0$ case of [A-THIRD §1](../degree32/function-field-abc/DIRECT-MF-19/A-THIRD.md),
a signed count, and an identity explaining how the nonzero first layer
can approach this case. Section 7 treats a separate family with nonzero first layer and both
$A,B$ nonzero, giving density one at its centers.

## 1. The test and the physical directions

Use the algebra $U^4=0$ and labels $(b,c,w,x,y,z)$. For $t>0$ write
$$
 \begin{aligned}
 S &= l^4+\alpha l^2+\eta l+\rho+U^3(3l^2/2+bt l+ct^2),\\
 R &= U^3(wt^3 l^3+xt^4 l^2+yt^5l+zt^6),\\
 (\alpha,\eta,\rho)&=(At^2,Bt^3,Dt^4).
 \end{aligned}
$$
The target is $S^2+R$. The test also allows arbitrary coefficients of
$U^2$ times $l^2,l,1$ in S and $l^3,l^2,l$ in R, respectively.
These six entries can be smooth functions of t.

Set
$$
 \begin{aligned}
 F&=aw+q(ba+c+3a^2/2)+3q^2/8-x,\qquad T=F_a=w+q(b+3a),\\
 L&=P(a)+q(3a^2/2+A/4)+q^2/8,\\
 Z&=y-Aw-q[b(a^2-q/4)+2ca]-T(a^2+q/2),\\
 R_1&=Z^2-T^2L,\qquad
 \mathcal N(q)=q^{-2}\operatorname{Res}_a(F,R_1),\\
 R_f&=(y-Aw-x^2/w)^2-w^2 P(x/w).
 \end{aligned}                                                     \tag{1}
$$
For each fixed center, outside a proper algebraic set of the six labels,
the distinct positive roots of the polynomial $\mathcal N$ are in
bijection with the real solutions in the stated case. They are all simple.
This polynomial has degree thirteen, leading coefficient $19683/8192$
and constant term $-3bw^5 R_f$.

In particular there is a solution if either
$$
                         bw>0\qquad\text{or}\qquad R_f<0.              \tag{2}
$$
There are at least two if both hold. Section 6 gives a four-root example. Conversely for
$bw<0$ and fixed $b,c,w,x$, all sufficiently large
$\operatorname{sgn}(w)y$ give no solution in this case, independently of z.

For physical directions E at $Y_0$, write $\sum_{i=0}^7 e_i l^i$ for
the coefficient of $X^3$ in the basis $1,X,X^2,X^3$ over $\mathbb R[l]$.
Use
$$
 \sum\tilde e_i l^i=\sum e_i l^i-\tfrac14 e_7 P(l)P'(l).
$$
Indeed the input shift in monic centering $Y_0+\sigma E$ is
$-\sigma e_7/32+O(\sigma^2)$, and the cubic coefficient in $Q'$ is 4.
Thus $\tilde e_7=0,\ \tilde e_6=e_6$. For $e_6\ne0$ take
$\epsilon^3=\sigma e_6/3$ as in [NEGATIVE-A-32 §1](NEGATIVE-A-32.md).
The labels are read off by
$$
 (2b,\,2c+3A,\,w+2Ab+3B,\,x+2Ac+2Bb+3D,\,y+2Bc+2Db,\,z+2Dc)
       =3(\tilde e_5,\ldots,\tilde e_0)/e_6 .                         \tag{3}
$$
They are free since the change is triangular. For general E passing the
positive-root test there is a neighborhood of E and a uniform two-sided
punctured radial interval giving interior points of the real six-product
image. Section 5 details the use of closure in this assertion.

Here is one unconditional directional bound. Let $\theta\in(0,\pi)$ be
the angle, in the ordinary Euclidean coefficient metric, between the
two independent linear forms
$$
       E\longmapsto\tilde e_5,\qquad
       E\longmapsto\tilde e_3-A\tilde e_5-B e_6 .
$$
The lower density of the interior at $Y_0$ is strictly greater than
$1-\theta/\pi$. In fact the two forms have the same sign precisely
when $bw>0$, a proportion $1-\theta/\pi$ by rotation in their plane.
There is also a nonempty open set with $bw<0$ and $R_f<0$ since one
can take $x/w$ large and $y=Aw+x^2/w$. The algebraic exclusions have
measure zero. Integrate the radial assertion over the unit ball and
apply Fatou's lemma. This bound does not imply density one.

## 2. The seven equations

Use (4) of [NEGATIVE-A-32](NEGATIVE-A-32.md), with V in place of its
gate parameter A, and use the following rows in the indicated order
$$
 (\pi_9,\ WU_*-nB_*),\quad
 (\pi_{10},\ VU_*-nA_*),\quad
 ((R_0)_{11},\ \pi_7,\ 2WA_*-nP_*).                                 \tag{4}
$$
At $f=W=0$ the first pair vanishes. The second pair is affine in
$d,V$. Its matrix equals the first pair's derivative in $f,W$.
Their common determinant J is independent of $d,V$ and all six
second-layer entries. In particular
$$
      \partial_{R_3}J=-4j^3-(2\alpha+3)j-\eta=-t^3L_a .
$$
The [script](square_zero32.py) verifies the identities by expanding
the quotients by $e^k$ as the first four terms of the negative binomial
series and retaining the polynomial part in l.

Set $q=t^{-2},\,a=j/t,\,G=(g-\alpha)q,\,M=G-a^2-q/2$.
Then $n=-t^3T/2,\ P_*=t^4(M^2-L)$. The last three rows of (4) are
$$
          -t^4 F,\qquad -t^5(TM-Z),\qquad t^7T(M^2-L)/2 .             \tag{5}
$$
In particular on $T\ne0$, the first two equations give a quadratic
for a and then $M=Z/T$. The remaining equation is $R_1=0$.
The discriminant of the last quadratic in G is $4L$.
One has
$$
              L=\frac2\pi\int_{-1}^1
                    P(a+\sqrt q\,u)\sqrt{1-u^2}\,du
$$
by the second and fourth moments $1/4,1/8$. It is positive for $q>0$
whenever P is nonnegative on the real axis.

## 3. Degree, reality and genericity

Write $F=f_2 a^2+f_1a+f_0$. Here $f_2=3q/2$.
The polynomial $R_1$ has degree five in a for general labels.
Four steps of pseudo-division give
$$
 f_2^4R_1\equiv U_1(q)a+V_1(q)\pmod F,\qquad
 \mathcal N=\frac{f_2V_1^2-f_1U_1V_1+f_0U_1^2}{q^2 f_2^4}.
$$
The script checks exact divisibility, degree and the two endpoint
coefficients symbolically. To see these coefficients by limits, at
$q\downarrow0$ the two a values tend respectively to $x/w$ and
asymptotically to $-2w/(3q)$. At the bounded branch $R_1\to R_f$.
At the unbounded branch $R_1\sim-2bwq\,a^4$ by factoring it using
$\sqrt L=a^2+O(1)$. At infinity $a\sim\pm i\sqrt q/2$ and
$R_1\sim-9q^5/16$. Multiply the two values by $f_2^5/q^2$.

For clarity we prove simplicity for **each** fixed center. First take
general $b,c,w,x$ with $bw P(x/w)\ne0$. As a polynomial in y over
$\mathbb C(q)$ the norm has four distinct roots. In fact these are
$$
 Aw+q[b(a^2-q/4)+2ca]+T(a^2+q/2\pm\sqrt L)                           \tag{6}
$$
on the two a branches. At $q\downarrow0$ they have two distinct finite
limits and two distinct poles of orders one and two. The coefficient
of $y^4$ is $(3/2)^5q^3$ and $\mathcal N(0)$ is not identically zero
in y, so there is no factor depending on q alone. Hence the norm is
squarefree in $\mathbb C[q,y]$, and also as a polynomial in q for
general y by separability and its constant leading coefficient.

Moreover
$$
 T^2-6qF=w^2+(2bw+6x)q+(b^2-6c)q^2-9q^3/4=:\Delta(q).
$$
The finite nonzero q with $F=T=0$ or $F=L_a=0$ can be avoided by
general y. For the latter pair finiteness follows already at zero
by taking $P'(x/w)\ne0$ and using the unbounded branch. Each of
these q gives finitely many y by (6). In particular at $T=0$ the
second equation of (5) requires $Z=0$, so such points are excluded
even without imposing $P_*=0$.
At a positive root of the norm, a cannot be nonreal. Its conjugate
would give a second zero factor, contrary to simplicity. Thus
$M=Z/T$ is real and unique. The derivative of $R_1$ along $F=0$
is nonzero. Finally one avoids at most one z per solution by
$\partial_z J=-t^9 L_a\ne0$. All these finite algebraic exclusions
give proper algebraic sets of labels, for instance by taking their
semialgebraic projections and dimension. The two horizontal blocks
then give unique second-layer variables and an invertible seven-row
derivative.

## 4. Signed counts

Use variables $(f,W,d,V,a,G,q)$ and rows (4). At each solution the
horizontal factor in the determinant is $J^2$. The other rows give
the sign of
$$
          T\,\frac{dR_1(a(q),q)}{dq}.
$$
Indeed the first two pivots in $(a,G)$ for $F,TM-Z$ are T and T,
and after substitution $T(M^2-L)=R_1/T$. All remaining scale factors
have positive product.

Let $\Sigma$ denote the sum of these signs and $\Sigma_T$ the sum with
one extra factor $\operatorname{sgn}T$. With
$s_u=-\operatorname{sgn}(bw)$ and $s_f=\operatorname{sgn}R_f$ we obtain
$$
 \boxed{\displaystyle
    \Sigma=\operatorname{sgn}(w)\frac{s_u-s_f}{2},\qquad
    \Sigma_T=\frac{2-s_u-s_f}{2}.}                                   \tag{7}
$$
To prove it, follow the two real a branches on each interval
$\Delta>0$ in $q>0$. The signs of T are opposite and fixed on each.
At all finite nonzero ends $R_1=Z^2>0$. Thus intervals with both
ends positive contribute zero to both counts. At $q\downarrow0$
the bounded and escaping branches have signs $s_f,s_u$ of $R_1$,
and signs $\operatorname{sgn}w,-\operatorname{sgn}w$ of T.
Counting the sign changes of $R_1$ gives (7), proving (2).

For an independent arithmetic test at a simple positive root,
$\mathcal N'=-q^{-2}U_1 T\,dR_1/dq$. This follows by evaluating
the pseudo-remainder at the other a root, displaced by $-T/f_2$.
Hence the two counts are minus the positive-half-line Cauchy indices of
$U_1/\mathcal N$ and $U_1T/\mathcal N$, where $a=-V_1/U_1$ in
$\mathbb Q[q]/(\mathcal N)$ on rational examples. The convention gives
$+1$ at $1/(q-q_0)$ for $q_0>0$.

The absence claim for large $\operatorname{sgn}(w)y$ follows from (6).
All real q are bounded above by $\Delta\ge0$. Near zero, the two
unbounded values of y are asymptotic to $4bw^2/(9q)$ and
$-8w^3/(9q^2)$. Both have sign opposite w if $bw<0$. The remaining
values, including those on compact subintervals, stay bounded.
This proves a limitation of the $f=W=0$ case alone.

**Where the other cases help.** In the physical directional problem
the missing large-y tail just identified is covered by the union
of the three charts. More generally, put
$$
 M_0=\max(1,|A|^{1/2},|B|^{1/3},|D|^{1/4},|b|,|c|^{1/2},|w|^{1/3}),
 \qquad s=\max(|x|^{1/4},|y|^{1/5},|z|^{1/6}).
$$
There exists an absolute K such that for $s>K M_0$ the normalized
target at $t=1$ persists in the interior of the union of the closures.
Indeed write $l=s l',\ U=s^{2/3}U'$ and divide the target by $s^8$.
If $s/M_0\to\infty$, the seven parameters in $M_0$ tend to zero in
these coordinates. The remaining three are
$x/s^4,y/s^5,z/s^6$ of maximum norm one. Thus every such sequence has
a subsequence tending to the compact family
$$
 (l')^8+(U')^3(3(l')^6+u(l')^2+v l'+z'),\quad
 \max(|u|,|v|,|z'|)=1.
$$
Use the uniform nonzero-degree assertion of
[A-THIRD §§1–6](../degree32/function-field-abc/DIRECT-MF-19/A-THIRD.md)
on this family, with the nearby physical tables after the same change
of generators. For every fixed direction the additional scale s is
fixed as the physical radius tends to zero, so the multiplication
table still converges to $(U')^4=0$. A finite subcover gives the claim.
This argument concerns the physical case with zero second layer in
the nilpotent limit.

## 5. Lifting and the relation to the nonzero first layer

For a simple zero with $n\ne0$, the implicit function theorem gives a
solution of (4) at all sufficiently close normalized targets and
multiplication tables with t still an unknown as in NEGATIVE-A-32 §1.
To see why the closure suffices, keep those equations in the order (4).
When $n\ne0$ the first four high rows together with the proportionality
conditions of [H-RANK](../degree32/function-field-abc/DIRECT-MF-19/H-RANK.md)
hold. In particular set $\lambda_0=U_*/n$. Then
$A_*=\lambda_0 V,\ B_*=\lambda_0 W,\ P_*=2\lambda_0 VW/n$.
At each fixed physical table perturb $V,W,n$ to nearby nonzero
values and enforce these three equations with $\lambda_0$ fixed.
This is possible by the triangular target coordinates
$R_{15},R_{11},R_{10},R_9,R_7,R_8,R_6,R_5,R_3$ of H-RANK §1,
also directly from (4) of NEGATIVE-A-32. The two product guards can
be avoided by varying n, since their cleared numerators are quadratic
in n with nonzero quadratic terms. Thus all the nearby physical targets
are in the closure. These arguments use no boundedness of the approximating
gate coefficients.

To pass to the interior of the actual image for general directions,
its boundary is semialgebraic of dimension below the ambient dimension,
so it is contained in a nonzero polynomial zero set. Exclude the zero
set of the first nonzero homogeneous Taylor term of that polynomial
at $Y_0$. On all nearby directions at sufficiently small nonzero
radius the boundary is then avoided. This gives the claim following (3).

For the following identities set the six second-layer entries to zero.
Define
$$
 H=2(g-\alpha)-2j^2-1,\quad k=\alpha+6j^2+3/2,\quad
 r=(4j^3+(2\alpha+3)j+\eta)/H,\qquad \nu=(k-r^2)/H .
$$
Assume $H\ne0$. Then $\pi_9=\pi_{10}=0$ give
$W=rf,\ V=rd+\nu f^2$. At fixed $\alpha,\eta,\rho$ differentiate along
$P_*=\mathrm{constant}$. In the variables $(j,g)$ this means
$\partial_j+(2j+r)\partial_g$, hence $H'=2r,\ k'=12j,\ r'=2\nu$.
Put
$$
 \beta=-H^2-4Hjr-H(k+r^2)-k/2+1/4.
$$
Direct expansion gives
$$
 B_*=f\beta,\quad A_*=d\beta+f^2\beta'/2,\qquad
 WA_*-VB_*=\tfrac12 f^3(r\beta'-r'\beta).                            \tag{8}
$$
Thus for $fr\ne0$ the proportionality condition is a critical point
of $\beta/r$ on a **fixed** $P_*$ curve. This derivative keeps t fixed.

Put $R_*=rU_*-n\beta,\ S_*=\nu U_*-n\beta'/2$. The two horizontal
residuals after the pivots are
$$
               fR_*,\qquad dR_*+f^2 S_* .
$$
The five expressions $R_*,S_*$ and the last three rows of (4) depend
on $f,d$ only through $C=f^3,G_1=fd$. Use them, in this order, as
a system in $(C,G_1,a,G,q)$. At a solution with $f\ne0$, the original
determinant in §4 equals this five-row determinant times $3H^2 C^2$.
Indeed the two pivots for $W,V$ have product $H^2$, and moving both
their rows and columns to the front introduces two minus signs.
The determinant taking $(R_*,S_*)$ to the two horizontal rows is
$f^3$ and the Jacobian for $(f,d)\mapsto(C,G_1)$ is $3f^3$.
Thus this change of coordinates introduces no orientation reversal
between the two sides of $C=0$.

When $f\to0$ with the other gate variables bounded and H bounded away
from zero, necessarily $C,G_1\to0$. Contact from the $f\ne0$ case
requires $R_*=S_*=0$ in addition to the pure rows.
At $C=G_1=0$ one has $J=-H R_*$. For $nr\ne0$ the extra condition
$S_*=0$ there, given $R_*=0$, is exactly $(\beta/r)'=0$ by (8).
In particular a regular pure solution with $J\ne0$ cannot be such a
contact. If instead $C\to0$ with $G_1$ bounded away from zero,
$d$ diverges. For general labels the following argument excludes a root of
the five-row system at $C=0$ even with $G_1\ne0$.

**Counting the exceptional labels at $C=0,\ H\ne0$.** Keep the center
fixed. Before the five equations use $j,t,g,G_1,b,c,w,x,y,z$ with
$t>0$. The two high rows solve for $x,y$. The quantity n has nonzero
w slope and $U_*$ has nonzero z slope. At $C=0$ the last row is
$2r\beta G_1-nP_*=0$.

* If $r\ne0$, solve for z by $R_*=0$. When $n\ne0$, $S_*=0$
  requires $r\beta'-r'\beta=0$, a nonidentity in $j,t,g$.
  For $P_*\ne0$ solve for w in the last row. This leaves at most
  two dimensions in $j,t,g$ plus $G_1,b,c$. For $P_*=0$, the condition
  $P_*=0$ itself leaves at most two dimensions, and either $G_1=0$
  or $\beta=0$. In the latter case $P_*=\beta=0$ leaves at most one
  dimension. For $n=0$ solve for w by n. Again either $G_1=0$ or
  $\beta=0$, giving the same bound of five.
* If $r=0$, $4j^3+(2\alpha+3)j+\eta=0$. When $n=0$ solve for w.
  If $\nu\ne0$ solve for z by $S_*=0$. Otherwise $k=0$ makes j a
  multiple root of the cubic, possible for only finitely many t
  since at $t=0$ the cubic is squarefree. When $n\ne0$ both
  $\beta=P_*=0$ are necessary. In this last case the possible
  $(j,t,g)$ form a finite set, leaving at most $G_1,b,c,w,z$.

For the elimination details, at $t=j=0,\ g=-1$ the expression
$r\beta'-r'\beta$ is nonzero. The resultant in g of $P_*$ and
$H\beta$ does not vanish identically in $j,t$. At $t=0$ it is
nonzero on the entire zero set of $4j^3+3j$. Indeed for $j=0$,
$P_*=0$ gives $H^2=1/2$ and $\beta=-1-3H/2$. For $j^2=-3/4$ it
gives $H^2=-7/4$ and $\beta=7/2+3H$. The cited resultant and the
cubic thus have a nonzero resultant in j since the cubic has constant
leading coefficient. This proves all the dimension bounds above.
Their semialgebraic label images lie in a proper algebraic set.
This count does not exclude escape in unbounded variables.

## 6. Exact examples

Run `python -B square_zero32.py` with SymPy and python-flint.
The [replay](square-zero32-replay.txt) checks the 1,236-term norm,
the horizontal identities, and the following examples, with
$(c,x,z)=(1,3,5)$ in the first four rows and $(2,1,5)$ in the last.
Entries in the two center columns count positive roots. Both signed
counts are verified independently, as are $T,L_a,J$ at every root
by invertibility in the rational quotient ring.

| $(b,w,y)$ | $(A,B,D)=(3,-2,1)$ | $(2,1,-3)$ | $(\Sigma,\Sigma_T)$ |
|---|---:|---:|---|
| $(2,1,2)$ | 4 | 2 | $(0,2)$ |
| $(-2,1,2)$ | 3 | 1 | $(1,1)$ |
| $(-2,1,30)$ | 0 | 0 | $(0,0)$ |
| $(-2,-1,30)$ | 1 | 1 | $(1,1)$ |
| $(1,-1,100)$ | 2 | 2 | $(0,0)$ |

The proof is classical and the script uses exact arithmetic.
An empty pure case gives no obstruction to the full six-product family.

## 7. A density-one family at the excluded value $H=0$

For **every real $s\ne0$**, take
$$
             P(l)=l^4-56s^2l^2+42s^3l+819s^4/2 .
$$
At $P(Q)^2$ the interior of the six-product image has density one.
More precisely, the uniform two-sided radial assertion of §1 holds
for every direction outside a proper algebraic set. It uses actual
A programs. This argument keeps the original rows and never divides
by H.

Take $t_0=1/(5\sqrt2|s|)$ and $r=\operatorname{sgn}(s)/\sqrt2$.
Absorb $t_0$ into all six labels by their powers in §1, and write
$t=t_0 v$. Thus $(\alpha,\eta,\rho)=
(-28v^2/25,21rv^3/125,819v^4/5000)$. At
$$
       v=1,\qquad j=-r/5,\qquad g=-3/5,\qquad W=rf
$$
both H and $4j^3+(2\alpha+3)j+\eta$ vanish, and $k=r^2$.
Use zero second layer. The
[verification](square_special32.py) gives the identities
$$
            \pi_9=\pi_{10}=P_*=A_*=B_*=0
$$
for all $f,d,V$ and all labels. The three equations
$(R_0)_{11}=\pi_7=U_*=0$ are affine in $(f^3,fV,fd)$
with determinant $-602r/625$ and identity matrix in columns $x,y,z$.
Thus solve for the three products for every label tuple, then use
the real cube root when $f^3\ne0$. These identities imply all seven
rows (4).

To check regularity explicitly, take
$$
 (b,c,w,x,y,z)=(0,0,0,-159/200,317r/250,2113/2500).
$$
This gives $f=r,\ d=0,\ V=1,\ W=1/2,\ n=-47r/10$.
The determinant of (4) in the order $(f,W,d,V,j,g,v)$ is
$38324223r/31250000$. The two physical guards (6) of NEGATIVE-A-32
are $629/200,3167/200$. The seven equations here suffice since
$nVW\ne0$. In the free parameters $(b,c,w,f,V,d)$ the remaining
labels are polynomial and locally independent when $f\ne0$.
The vanishing of $f,V,n$, either guard after clearing denominators,
or the seven-row determinant cuts out a proper algebraic subset by
the example. Its label image has dimension at most five, and the
missing $f^3=0$ labels are already in a proper hyperplane.

For all remaining labels the implicit function theorem with v as
one of the seven unknowns and the guard recovery of NEGATIVE-A-32
§2 give genuine programs on the specified radial neighborhoods.
Undo (3) and the fixed scale $t_0$. Integration over directions
gives density one. See the [two signs replay](square-special32-replay.txt),
obtained with `python -B square_special32.py` beside the first script.
