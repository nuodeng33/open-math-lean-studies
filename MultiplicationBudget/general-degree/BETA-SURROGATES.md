# Scalar tests at 32 with a prescribed third drop, and a missing pair at 44

Use centered monic real polynomials. Brackets denote logarithmic
drops $2,3,5$ as in [SHARED-INTERVAL](SHARED-INTERVAL.md). A weak representation means
$$
 \begin{aligned}
 Y&=FG+w,\quad \deg F=24,\quad\deg G=20,\quad w\in V,\quad F,G\in V^2,\\
 L&=X^4+dX^2+eX,\quad T=HL,\quad E=\langle1,X,X^2,X^4\rangle,\quad
 U=E+\langle H\rangle,\quad V=U+\langle T\rangle .
 \end{aligned}
$$
Here $H$ is monic centered of degree eight with zero constant,
$h=\operatorname{res}(H/L)\ne0$, and $V^2$ is the linear span
of products. Use the full same-degree closures. At 32 we will
obtain the statements in A, B and C **separately**.

For $j_C(P,D)$ use the full five-product joint distance at
caps $(24,8)$ of [FIVE-JOINT](FIVE-JOINT.md), including both $12+12$ and
$16+8$ histories. For $j_B(G,D)$ use the corresponding distance
at caps $(20,12)$ of [PAIR-CHARTS](PAIR-CHARTS.md). Each approximating pair
uses a common readout space. For $\rho_{24}(F,G)$ both caps
are 24 with six products, as in [PAIR-OBSTRUCTION](PAIR-OBSTRUCTION.md). These caps
apply before taking limits, with no cap on intermediate degrees.

**Theorem.** Write
$$
          [Y]=(a,\beta,c),\qquad (\beta,c)\ne(0,0).
$$
For every such real degree-44 target and every sufficiently large
**positive** $d$ there is a weak representation with
$e=3\beta$ having the following properties.

1. Every monic degree-32 member of the entire linear space
   $$
                  F U+G V+\Pi_{24}                                \tag{1}
   $$
   belongs to the interior of the closure of the common regular
   scalar image at 32. This includes every
   $(F+tG+U_0)D+W$, $G M+W$, and their monic affine
   combinations, for all finite $t$, $D\in H+E$,
   $M\in T+U$, $U_0,W\in V$. The terms in the sum (1)
   need not be separate actual intermediate registers.
   The scalar result concerns their **whole output**.
   Over any prescribed bounded portion one may instead move
   $e$ by an arbitrarily small nonzero amount, retaining the
   exact same $Y$, and obtain genuine regular scalar programs
   in all three charts throughout that bounded portion.
2. Nevertheless **no** projective product position of this pencil
   exists, even in the limit with varying four-product spaces
   tending to $V$. Consequently every one of the C pairs
   $(F+tG,H)$ has strictly positive five-product joint distance,
   even if the $16+8$ history is allowed. So does the B pair
   $(G,T)$ in all histories. There is a uniform constant $b>0$
   such that
   $$
       j_C(F+tG,H)\ge b/(1+s^4|t|),\qquad j_B(G,T)\ge b,
                       \qquad s=(8d)^{-1/2}.                       \tag{2}
   $$
   The lower bounds permit all real signs, changes of prefix and
   unbounded program coefficients. At each fixed chosen $d$,
   also $\rho_{24}(F,G)>0$ for the joint six-product problem
   in PAIR-OBSTRUCTION. The scalar regularity perturbation in
   part 1 can retain these strict obstructions.
3. There is a separate obstruction **independent of which weak
   solution is chosen**. For a general $Y$ no true dominant
   seven-product program for targets tending to $Y$ can have
   $3H_5+2e\to0$. Thus the search for the receiving weak
   solution in [SIGNED-GLUING](SIGNED-GLUING.md) cannot be confined to this locus
   of solved scalar tests, even allowing every change of
   higher parameters, both real signs, all positions and
   limits. This applies even to general targets in the actual
   regular seven-product image. Section 5 makes the positive
   lower bound on the conditioned penalty precise.

The theorem concerns the use of these particular scalar probes.
It does not show a gap in the full seven-product image or imply
that some other use of all scalar six-product inverses must fail.

## 1. An enlarged chart at a singular monomial

Use the polynomial formula
$$
 \begin{split}
 F&=H^2(L^2+\alpha L+\gamma)+H A+B,\\
 G&=H^2(L+\xi)+H C+D,\qquad A,B,C,D\in\Pi_6,\qquad Y=FG+w .
 \end{split}                                                       \tag{3}
$$
By [PENCIL-44](PENCIL-44.md) §1 it is the complete weak chart for $h\ne0$.
For $h=0$ it is only a polynomial extension of the expressions.
The image at $h=0$ is not being declared weakly attainable.

Set $d=1/8$. Use 43 coefficients $z$, in zero-based order,
$$
 \begin{array}{c|l}
 0,\ldots,5&H_6,H_5,H_4,H_3,H_2,H_1\\
 6,7&\alpha,\gamma\\
 8,\ldots,21&A,B\text{ each in decreasing degree}\\
 22&\xi\\
 23,\ldots,36&C,D\text{ each in decreasing degree}\\
 37,\ldots,42&w\text{ on }T,H,X^4,X^2,X,1 .
 \end{array}
$$
The output $\Psi(z,e)$ consists of rows 0 through 42 of (3).
At $e=0$ it has a regular real zero $z_*$. This is a statement
at the monomial **only for the enlarged chart**. In fact the
logarithmic heads give $H_6=-3d/4,H_5=H_3=0$, hence $h=0$.
An interval proof including the guards used below is given in §6.
Nearby the parameters depend real analytically on the target and
the independently assigned $e$.

Thus for every real $Y$, independently prescribed bounded $e$, and
all sufficiently small $s>0$, solve for
$s^{44}Y(X/s)$ with quartic data $(1/8,s^3 e)$ and undo the
dilation. This gives $d=1/(8s^2)$, and the choices work uniformly
on bounded sets of data. We keep $e=3\beta$ for the unscaled
target. The identities
$$
 \begin{split}
 H_6&=(a-3d)/4,\quad H_5=-2\beta,\quad
 H_3=H_6H_5+(c+9d\beta)/4,\\
 4h&=c-5a\beta+56d\beta,\qquad
 4(2H_3+h-H_6 H_5)=3c-7a\beta+80d\beta                         \tag{4}
 \end{split}
$$
show that both guards hold for all sufficiently large $d$ under
the hypothesis of the theorem. From now on the unscaled data are
actual weak solutions.

## 2. The full scalar family

The two leading products $FH,GT$ have the same logarithmic
triple $3[H]+2[L]$. Other terms in (1) have cap 28 and zero
row 27. Conversely $F X^4,F X^2,F X$ independently supply
rows $28,26,25$ after the leading term is prescribed.
Consequently the monic slice in (1) is exactly the entire
family with that triple and zero row 31. Its entries at
rows 29 and 27 are
$$
                         0,\qquad 3(c+d\beta)/4.
$$
The second is nonzero for all sufficiently large $d$.
[THIRD-DROP-32](THIRD-DROP-32.md) proves the interior assertion, with every other
coefficient arbitrary.

For $e$ varying nearby the third descending row becomes
$(3\beta-e)/4$, and the fifth varies continuously.
For any fixed bound on the other coefficients take $e$ close
enough that the strict nonzero condition (1) of THIRD-DROP-32
holds for that whole bounded portion. The analytic inverse in
§1 retains every coefficient of $Y$. This step can be made
after prescribing an arbitrary finite bound, with no uniformity
of the size of the perturbation as the bound diverges.

### A simultaneous family of genuine A experiments

The mean-pair probes obtained from the *same* weak pencil are
even available over its actual prefix. For any $t\in\mathbb R$
put $M_t=[(F+tG)/H]_+$. For every monic $D_0\in T+U$ the
pair $(M_t,D_0)$ is attained exactly with five products of
the $12+4$ type of [MEAN-PAIR](MEAN-PAIR.md). Indeed (3) gives
$$
        M_t=TL+(\alpha+t)T+(\gamma+t\xi)H+A+tC .
$$
Every term of degree at most six can be supplied modulo $U$
by $L E$ since $h\ne0$. Hence a fifth product $(T+f)L$
with $f\in E$, followed by readout, supplies $M_t$.
One may add any element of $V$ to the mean. The sixth product
gives every
$$
                  (M_t+v_1)^2-k D_0^2+v_2,
          \qquad k>0,\quad v_1,v_2\in V ,
$$
by the two real factors. All these probes use the same four
initial products, allowing the fifth and sixth to be selected
after seeing the desired position. They form an additional
family of scalar experiments, separate from the fixed triple
in (1). In fact their triple is $2[H]+4[L]$, which agrees with
that of (1) only if $[H]=2[L]$. Thus even success of all these
actual A pair tests in addition to (1) need not provide one
C position for the weak pencil.

## 3. No limiting product position, including the line at infinity

This part works in the coordinates at $z_*,e=0$ before undoing
the dilation. We show there is no sequence of single products
modulo a moving standard prefix tending to any nonzero direction
in $\langle F,G\rangle\bmod V$. The statement is closed under
passing to a smaller neighborhood of these data. Equivalently,
if there were failures arbitrarily close, take unit representatives
in the two coefficient labels, pass to a limit, and diagonalize
the approaching actual products. The limiting direction is still
nonzero by the two distinct pivots.

### Coordinates

Use PAIR-CHARTS §1, with a possibly different octic representative.
Near the given ordinary pivot spaces choose a centered monic $H$
converging to the indicated octic and a twelve
$$
 T=HL-\Omega,\qquad
 \Omega=\omega_1 LS+\omega_2 LX+\omega_3 X^3,\qquad S=X^2,
$$
converging to the indicated twelve, so $\omega\to0$.
These choices follow by triangular reduction, keeping the low
entries of $H$ as prescribed. Write
$$
 u=H_6-2d,\quad v=H_5-2e,\quad L'=L+uS+vX,\quad
 \mathcal B=(H^2,HS,HX,LS,LX,X^3).
$$
The square of the four-vector $(a',B',C',J')$ on $H,L,S,X$
is, modulo the prefix,
$$
 q=(a'^2,2a'C',2a'J',\,2B'C'-uB'^2,\,
          2B'J'-vB'^2,\,2C'J'-h B'^2)
             +2a' B'(0,0,0,\omega_1,\omega_2,\omega_3).
$$
Write
$$
                  TL'\equiv-h HX^3-\omega_3 X^7+Z\pmod V .
$$
The vector $Z$ is in $\mathcal B$ coordinates with $Z_1=1$,
including for a different representative of $H$, by the same
degree calculation as PAIR-CHARTS (3). Its other entries must
be recomputed for that representative.

A candidate position of degree at most 24 is uniquely written
on the relevant span as
$$
 P\equiv\lambda T^2+j TH+T(c S+fX)+r HX^3+s_0X^7+N\pmod V ,
                                 \qquad N\in\langle\mathcal B\rangle .
$$
These coordinates are continuous by the distinct pivots.
For any actual product write $Q=(j,b,c+b u,f+b v)$ for the
cross term on the twelve. Necessarily
$$
             r=-b h,\qquad s_0=-b\omega_3.
$$
If $\lambda\ne0$ there are real $a',B',C',J'$ satisfying
$$
             q(a',B',C',J')=q(Q)-4\lambda(N-bZ).                  \tag{5}
$$
For factors $\alpha_1 T+W_1,\alpha_2 T+W_2$, use
$\lambda=\alpha_1\alpha_2$ and the sum and difference of
$\alpha_1W_2,\alpha_2W_1$. The sum is $Q$ after removal
of the constant, and the difference gives (5).

### Finite positions

At the monomial $G$ has $r=0$. Indeed $r=C_3-eC_6-dC_5$
in (3), and direct expansion gives
$$
 \operatorname{res}\frac{Y}{T^3}
           =(\alpha+\xi)h+\operatorname{res}(C/L).
$$
At $Y=X^{44},e=h=0$ the left side is zero. The only possible
odd contribution to drop nine in the reciprocal involves $H_1$
times the drop-two term of $H^{-4}L^{-3}$, which vanishes by
$4H_6+3d=0$. Thus the coefficient $r$ on every $F+tG$
equals that on $F$, of magnitude greater than one by §6.

Normalize any sequence approaching such a position by
$\lambda=1$. Necessarily $|b|\to\infty$. The first three
entries of (5) give
$a'^2=4b+O(1)$ and $C',J'=O(\sqrt b)$, so $b\to+\infty$.
The fourth gives
$$
       u(b^2+B'^2)=2 B'(C'+a'\omega_1)+O(b),
$$
impossible since $u$ has nonzero limit. This excludes the
whole finite part of the projective line.

### The position $G$

Now normalize the cross coefficient $j=1$ and allow
$\lambda\to0$. At the limit $h=v=\omega_1=\omega_2=\omega_3=0$.
Write $\mathbf w=(u,v)$ and
$$
  \mathbf z=(c,f)+\omega_{1:2},\quad
  \mathbf l=Z_{2:3}+2\omega_{1:2},\quad
  \mathbf m=N_{2:3}+2N_1\omega_{1:2}.
$$
Subscripts with a colon include both endpoints. For any two-vector
$U$ put $U_\perp=\det(\mathbf w,U)$, and write $p=\mathbf z_\perp$,
$q_0=\mathbf l_\perp$. At the center $|p|>1,\ |q_0|<1/2$,
and $|f|>4$.

First take nonzero $\lambda$. Set
$$
 \begin{split}
  K&=1+4\lambda(b-N_1),\\
  U&=\mathbf z+b\mathbf w+2\lambda(b\mathbf l-\mathbf m),\\
  V_*&=b\mathbf z+b^2\mathbf w/2-2\lambda(N_{4:5}-b Z_{4:5}).
 \end{split}
$$
Here $V_*$ is a two-vector.
By (5), $K=a'^2$ and with $W=(C',J')+a'\omega_{1:2}$
one has $U=a'W,\ V_*=B'W-B'^2\mathbf w/2$.
In particular the following identity requires no division by $a'$.
$$
       2U_\perp^2(V_*)_1-2U_\perp (V_*)_\perp U_1
                              +K (V_*)_\perp^2 u=0 .                \tag{6}
$$
The constant coefficient in $\lambda$ is identically zero.
If $|b|\to\infty$, divide by $\lambda b^3$.
The resulting equality is
$$
           4u\big(p^2+\lambda b\,q_0^2\big)
                    +O(1/|b|+|\lambda|)=0 .                       \tag{7}
$$
Indeed the degrees in $b$ for $\lambda,\lambda^2,\lambda^3$
are at most $3,4,3$. For the first two leading coefficients
one can replace $U_\perp,(V_*)_\perp,U_1,(V_*)_1,K$ by
$p+2\lambda b q_0,bp,bu,b^2u/2,1+4\lambda b$.
This proves (7) uniformly, even when $|\lambda b|$ is unbounded.
But $K\ge0$ gives $\lambda b\ge-1/4+o(1)$, contradicting
the two strict guards on $p,q_0$.

Thus $b$ stays bounded. Choose the overall sign to have
$a'\to1$. The first three equations and the nonzero limit
of $U_\perp$ give
$$
          a'=1+O(\lambda),\qquad
          B'=a'(V_*)_\perp/U_\perp=b+O(\lambda),\qquad
              (a',B',C',J')=Q+O(\lambda).
$$
Subtract $q(Q)$ from (5), divide by $\lambda$ and take limits.
At any limiting $b$ it follows that $N-b Z$ is in the image
of the bilinear map $\mu(Q,-)$ polarizing the square $q$.
This is the B product equation at $G$.

At the limiting data put
$$
 n=N-b Z,\quad A=n_1,\quad C_*=n_2-A(c+b u),\quad
 J_*=n_3-A(f+b v),\qquad
 y=(n_4-b C_*,n_5-b J_*,n_6-(c+b u)J_*-(f+b v)C_*).
$$
The B equation requires $f y_1-c y_2=y_3=0$ since
$\omega=0$ and $h=0$. The first polynomial has degree at
most three and the second at most two because $v=0$.
Their resultant is nonzero by §6. If instead $\lambda$ is
identically zero on a subsequence, apply the B closure test
of PAIR-CHARTS directly. Bounded $b$ gives the same necessary
two equations, and the unbounded case would require
$(c,f,0)$ parallel to $(u,0,0)$, impossible.
This finishes the exclusion of all positions.

## 4. The pair distances

First work in a sufficiently small neighborhood of §3, in
normalized coordinates. If a sequence of close B pairs at
$(G,T)$ exists, PAIR-CHARTS §1 recovers the centered prefix
continuously from the two outputs. Choose the octic representative
with its lower $E$ entries equal to those at the center, and
reduce the twelve relative to it. The limiting fifth product
would give the excluded direction $G$. This proves a uniform
positive bound in a neighborhood.

For C, suppose instead that the error for $(P,H)$,
$P=F+tG$, is $o(1/(1+|t|))$ along a sequence tending to the
center in the underlying data. The only histories to check are
$16+8$ and $12+12$ by FIVE-JOINT §1. The former would require
$[P]=3[H]$. Already row 22 contradicts $u\ne0$ in the limit.
For the latter, normalize and translate the approximants as
in PAIR-CHARTS. The normalizing changes are of the order of
the pair error. The norm of $P$ is $O(1+|t|)$, so even after
normalization and translation the absolute coefficient changes
tend to zero.

Here is a useful detail for unbounded positions. The octic
and the recovered entries $d,e$ change by $o(1/(1+|t|))$,
since they use only the octic and rows $22,21$ of the
twenty-four. Those two rows use only bounded higher coefficients
under translation. For the twelve write $T=HL-\Omega$ as in §3.
First solve $j$ on row 20 in $P-T^2-jTH$, then solve the
zero equations at rows $18,17,15$ for $\omega_1,\omega_2,\omega_3$.
These are triangular with diagonal two in the latter rows.
The multipliers at these rows in $TH$ do not involve $\Omega$,
and the coefficients multiplying $j=O(1+|t|)$ change by
$o(1/(1+|t|))$. Thus all three recovered entries tend to
zero. Indeed the original $F+tG$ satisfies the equations
with $\Omega=0$ by (3). This argument uses no inverse power of
$h$. We now have the convergence of spaces required in §3.
For bounded $t$ use the limiting finite position. For unbounded
$t$ divide the approximating polynomial by $t$ to obtain $G$.
Both are impossible. This proves the positive lower bound
after multiplying the error by $1+|t|$, uniformly on a
sufficiently small fixed neighborhood.

The map $P\mapsto s^k P(X/s)$ does not increase coefficient
norm on $\Pi_k$ when $0<s\le1$. At the two target degrees in
each pair it takes simultaneous readouts to simultaneous
readouts by an input change and two output scalings. In the
C pair it takes $t$ to $s^4t$. This proves (2) as stated.
At any fixed choices the same exclusion of zero distance works
for shifts by the old spaces, namely
$(F+tG+U_0,H+E_0)$ with $U_0\in V,E_0\in E$, and
$(G+U_0,T+U_1)$ with $U_1\in U$. The recovery uses the same
prefix, and the extra shifts disappear on reducing modulo it.
This last statement does not give a constant uniform in
unbounded shifts.

For the joint six-product pair, the four guards of
PAIR-OBSTRUCTION hold. Indeed (4) supplies two and the
nonzero Laurent entries and determinant of §6 supply the rest.
Near any fixed such pair, that note forces the six-product
spaces to have the standard first four degrees with prefixes
tending to $V$, and the fifth and sixth products directly
over those prefixes. At least one actual product direction
would then tend to a point of the projective line excluded in
§3. This proves $\rho_{24}(F,G)>0$, also with fixed shifts
by $V$. This claim is pointwise. The guard on $h$ is not
uniform near the normalized center.

## 5. Allowing all prefixes on the same scalar test

There is an obstruction independent of the particular large
$d$ construction. Use the entire ordinary dominant chart at
degree 44 and record, in addition to its 43 centered monic
outputs, the number
$$
                         z=3H_5+2e .
$$
The 43-dimensional ordered parameter space is irreducible
and this is a nonconstant polynomial on it. The algebraic
closure of its augmented image has dimension at most 43
and is not contained in $z=0$. Consequently its intersection
with $z=0$ has dimension at most 42. Projecting to the output
entries there gives a proper algebraic exclusion. In particular
at each general $Y$ there is a positive ball about $(Y,0)$
disjoint from this entire augmented image, including its
Euclidean limits. Neither ordering of the marks, escaping
parameters nor changes of all four previous products avoid
this statement. Ordinary input translations and nonzero
output scaling are removed before the test.

It follows that every general $Y$ permits a number $\delta>0$
such that all dominant realizations with $|3H_5+2e|<\delta$
miss the radius-$\delta$ ball of this $Y$. For the weak data in
§§1–2, the scalar tests fill the whole hyperplane of prescribed
head at $z=0$, and the perturbation for bounded portions can
stay in this same forbidden interval. There is no such claim
for true seven-product programs with larger $|z|$.

For a precise penalty version take the centered monic problem in
SIGNED-GLUING §4 and impose the extra condition $3H_5+2e=0$
on the trial weak data. Use weights sufficient for the stated
construction in that note, including a large-error alternative
using the monomial $X^{44}$ as the reference output. This
reference is realized at $z=0$ by $H=X^8,L=X^4$ and the two
products $T^2,T(T+H)$. One may always increase the weights on
each compact exhaustion level to cover this alternative.
The construction of the two approximate marks changes only
$H_3$ in the prefix and so preserves $z=0$ exactly. The two
distinct monic twenty-four readouts are independent in their
top two directions for errors below the prescribed compact-level
threshold. The resulting output is in the dominant chart with
the same $z$, or in its closure after an arbitrarily small
perturbation retaining that linear equation. Thus the infimum
of the **conditioned** residual plus gluing penalty is positive
at general $Y$. Without the extra constraint the infimum is
zero on every genuine dominant target. Such general targets
exist in every nonempty regular open image.

One can also see why conditioning on a single fixed quartic
choice is particularly restrictive. In the full weak chart (3)
with $e=-3H_5/2$, include $d$ as a parameter. The source has
dimension 44. The simultaneous target $(Y,d)$ has the same
dimension. At $h\ne0$ the presence of even one finite product
position costs at least one dimension. The ten independent
coordinates of a monic twenty-four modulo $V$ must, after a
shift by $tG$, lie in the image of the eight ordered factor
coordinates. Varying $t$ restores at most one dimension.
A product direction at infinity costs at least two, by the
seven parameters for a monic $12+8$ product among the nine
coordinates of a twenty modulo $V$. Thus for every general
$Y$ and all but finitely many real $d$, **every** weak
representation with this $d,e$ and $h\ne0$ lacks both types
of exact position. The dimension argument uses the algebraic
closures of the indicated incidences. It is additional to the
explicit closure exclusion on our real branch.

## 6. Arithmetic check

Run [beta_surrogates.py](beta_surrogates.py) with Python, python-flint and assertions
enabled. It uses one integer seed in units of $10^{-14}$.
After seven Newton proposals at $e=0$, take the dyadic center
$x$, the radius $2^{-90}$ box in the maximum norm, and the
dyadic midpoint $B$ of an inverse derivative enclosure. At
320-bit precision the checks over this box, allowing
$|e|\le2^{-125}$, give
$$
 \|B\|_\infty<2^{24},\qquad
 \|I-BD_z\Psi\|_\infty<1/4,\qquad
 \|B\Psi(x,e)\|_\infty<2^{-96}.
$$
The derivative columns are obtained by differentiating each product.
For instance at $M=L^2+\alpha L+\gamma$ and $R=L+\xi$ the
multiplier on a change of $H$ is
$$
   G(2H M+A)+F(2H R+C)+z_{37}L+z_{38}.
$$
For any target vector of norm at most $2^{-125}$ the corresponding
preconditioned step maps the box strictly into itself by
$2^{-96}+2^{-101}+2^{-92}<2^{-90}$.
Contraction proves existence and the derivative bound gives
regularity. The additional tests need only $e=0$ on the box.
Here are enclosures summarized by strict lower bounds.

| Quantity | Bound |
|---|---:|
| Absolute Laurent entries at $-2,-3$ in $F/G$ | $>0.4,\ >4$ |
| Absolute determinant (6) of PAIR-OBSTRUCTION | $>0.3$ |
| $\lvert r(F)\rvert,\ \lvert u\rvert,\ \lvert f\rvert$ in §3 | $>1,\ >0.34,\ >4$ |
| $\lvert p\rvert,\ \lvert q_0\rvert$ in (7) | $>1,\ <0.5$ |
| Absolute resultant of the last two equations | $>1$ |

The cubic and quadratic resultant uses the exact vanishing
$v=h=0$ at the monomial obtained from the head identities.
The computed coefficients of degrees zero through two of the
second polynomial enclose those exact coefficients. Its cubic
coefficient vanishes identically at $v=0$. The extra strict
inequalities persist on smaller neighborhoods by continuity.
No explicit radius is asserted for the exclusions by compactness.

For reproducibility, the seed was located by first fixing the
odd coefficient $H_1=1$ with $d$ free, using a numerical
least-squares solve, and rescaling the result to $d=1/8$.
The proof uses only the one checked integer seed.

## 7. Exact scalar competition, with either sign and no exception in the target

There is a second version that does not put the lower scalar
products on the third-drop hyperplane. It covers **every**
centered monic real $Y$ of degree 44, with no restriction on
$\beta,c$. It controls complete scalar products in growing
ranges, with both signs of the lower octic in each chart.
The first version in §2 still has the advantage of the entire
unbounded low fiber.

Choose either sign $\sigma$. For every sufficiently large $d>0$
there is an exact weak representation of this $Y$ with
$$
       \operatorname{sgn}\eta(H)=\sigma,\qquad
       \eta(H)=H_3-H_6H_5/2 .
$$
In the following coefficient bounds put $s=(8d)^{-1/2}$.
Take the two actual scalar tests
$$
 \begin{split}
 Z_C&=(F+tG+U_1)(H+D_1)+W_1,\qquad U_1,W_1\in V,\quad D_1\in E,\\
 Z_B&=(G+U_2)(T+D_2)+W_2,\qquad U_2,W_2\in V,\quad D_2\in U .
 \end{split}                                                       \tag{8}
$$
These are prescribed polynomials. Here the words “actual scalar”
mean that every coefficient of the displayed products is tested,
without assuming joint availability of the factors.
There are absolute constants $b_1,b_2>0$ such that the choices
work on the full range
$$
 \begin{array}{ll}
 |t|\le b_1s^{-4},&
 \|D_1\|\le b_1s^{-4},\quad \|D_2\|\le b_1s^{-4},\\
 \|U_1\|\le b_1s^{-12},&
 \|U_2\|\le b_1s^{-8},\quad
 \max(\|W_1\|,\|W_2\|)\le b_1s^{-20}.
 \end{array}                                                       \tag{9}
$$

* Each scalar in (8) has regular real six-product programs
  **of both signs** of $\eta$ for its own octic, in each of
  A, B and C. Thus one common sign may be prescribed for
  arbitrarily many such scalar evaluations, including the sign
  of the upper weak octic.
* The corresponding five-product pair errors
  $j_C(F+tG+U_1,H+D_1)$ and $j_B(G+U_2,T+D_2)$ are both
  at least $b_2$. After decreasing $b_2$ the choice
  also satisfies $\rho_{24}(F,G)\ge b_2s^4$. Thus the scalar sign information alone,
  even from all these full real tests, cannot uniformly control
  the required joint pair errors. This conclusion does not
  assume that the lower programs are confined to the chosen
  prefix or its neighborhood.

### Proof

Choose a fixed small $e_* >0$ and use the normalized quartic
with $d_*=1/8$ and linear coefficient $\sigma e_*$. The
unnormalized coefficient is $\sigma e_*/s^3$. At the monomial
the normalized octic data satisfy
$$
 H_6=-3d_*/4,\quad H_5=-3\sigma e_*/4,\quad
 H_3=21d_*\sigma e_*/16 .
$$
Consequently $h=77d_*\sigma e_*/16$,
$\eta=33d_*\sigma e_*/32$ and
$2H_3+h-H_6H_5=110d_*\sigma e_*/16$. Thus both signs have
nonzero guards, even **at** the normalized monomial. Take
$e_*$ small enough to retain all the conclusions by compactness
in §§3–4. These choices persist on a common neighborhood of
the monomial in actual normalized target coefficients. For
each $Y$ the normalized input $s^{44}Y(X/s)$ is in it for
every sufficiently small $s$. Thresholds are uniform on
bounded sets of targets.

The following two unshifted scalar centers are used in this
step only.
$$
                             FH,\qquad GT
$$
in normalized coordinates. Both have regular lower programs
with the six requested chart/sign choices, uniformly in the
box of §6. The interval check below even allows perturbation by
$2^{-72}$ in any active lower coordinate. Normalizing (8) by
$s^{32}Z(X/s)$ multiplies $t$ by $s^4$. For any shift $U$
of degree at most $m$, the norm of $s^n U(X/s)$ is at most
$s^{n-m}\|U\|$ for $s\le1$ and $n\ge m$. This gives exactly
the powers in (9) on the respective operands or readouts.
The two products therefore change by $O(b_1)$ in normalized
norm, with an absolute constant. This proves the scalar
claims for sufficiently small $b_1$. Input dilation preserves
the sign since $\eta$ has weight five.

The same estimates on the two factors and the Lipschitz property
of distance to a fixed set retain the strictly positive bounds
of §4, first at the normalized unshifted pair and then throughout
(9) after decreasing $b_1$. Undoing the dilation cannot decrease
them at the specified degree caps. The joint six-product
obstruction follows by PAIR-OBSTRUCTION as in §4, now with
the nonzero guards just computed. In normalized coordinates
choose either fixed signed $e_*$ and the corresponding inverse
at the monomial. The joint six-product distance is positive
there. It remains bounded below near the two centers by continuity.
To normalize a simultaneous approximant, the first readout
scales by $s^{24}$ and the second by $s^{20}$ after substitution
of $X/s$. The second error can increase by at most $s^{-4}$
because its degree cap is 24, even though the requested second
output has degree 20. Thus the original distance is at least
$b_2 s^4$ with a possibly smaller positive constant. With caps
$(24,20)$ the same proof gives a constant lower bound.
The construction even permits
small intervals about the two chosen nonzero normalized $e$.
Consequently it does not rely on an isolated height or on a
fixed value of the lower third drop.

### Verification

Run [beta_scalars.py](beta_scalars.py) with the neighboring beta_surrogates.py
and [beta-scalars.txt](beta-scalars.txt). Use the J14 and J15 formulas for the
27 active rows, omitting $E$. Each line gives the center index
0 or 1, the chart, the sign and 27 integers in units of
$10^{-14}$. Use six Newton proposals at the midpoint of each
interval target, then enclose the full derivative in a centered
box of radius $2^{-44}$. With the same notation for the
preconditioner as in §6 one has simultaneously
$$
 \|B\|_\infty<2^{24},\qquad
 \|I-BJ\|_\infty<1/4,\qquad
 \|B(\Phi(x)-Y_{\rm low})\|_\infty<2^{-48}.
$$
The scalar centers $Y_{\rm low}$ here use the **entire**
$2^{-90}$ upper parameter box with the full allowed linear
coefficient range of §6. The interval guard checks include
$|\eta|>0.02$ with the indicated sign, and both old multiplication
solves where required. Thus the bound
$2^{-48}+2^{24}2^{-72}+2^{-46}<2^{-44}$ proves the claimed
common active neighborhoods, with the four other entries free.
No sign from a complex branch or from a vanishing gate
coefficient is counted.

## 8. Allowing all prefixes at unbounded quartic parameter

The same argument as in §5 gives an option that does not fix the
third descending row, not even approximately. Augment the dominant
ordered map on $d\ne0$ by the single rational coordinate $1/d$.
Its graph image has irreducible algebraic closure of dimension
at most 43 meeting $\{1/d=0\}$ (zero in the added coordinate)
in dimension at most 42. Consequently for each general centered
monic $Y$ there are finite $D>0,\delta>0$ such that
**all** true dominant representations with $|d|\ge D$ miss the
radius-$\delta$ ball about $Y$. This statement concerns the
entire set of true programs, without fixing any lower octic,
readout, sign or position. The parameter $d$ of a centered
ordinary prefix is read from its leading drops.

Impose just $|d|\ge D$ on the weak trials of SIGNED-GLUING §4
in the centered monic problem. Again choose the weights by that
compact exhaustion, enlarged if needed to cover the large-error
alternative. A fixed admissible reference for this alternative is
$H=X^8,\ L=X^4+DX^2,\ T=HL,\ F=T^2,\ G=TH,\ w=0$.
Indeed $T^2,T(T+H)$ are the two actual products. The small-error
construction changes $H_3$ but preserves $d$, so the conditioned
infimum is at least $\delta$. One may include ordinary affine
renormalizations of the outputs throughout by reducing normalized
candidates before the test. Equivalently for arbitrary leading
coefficient and translate of the approximating output, normalize
on a small ball of the centered monic $Y$, where normalization
is smooth and Lipschitz, and decrease $\delta$ accordingly.

By contrast §7 gives exact zero-error scalar tests in all six
chart/sign choices throughout (9), for **every** sufficiently large
positive $d$, for both signs of the chosen upper octic and for
every centered monic $Y$. One may also include the entire family
of §2 mean-pair experiments, since that proof only requires (3)
and $h\ne0$. Thus even optimizing over all large-$|d|$ prefixes,
a scalar surrogate consisting of those tests is automatically
solved everywhere, whereas the corresponding two-mark lifting
penalty with the weak residual is bounded below at every general
target once $D$ is large enough for that target. This refutes
the sufficiency of this particular escape route for the comparison.
It leaves the unrestricted competition open.

The [local replay](beta-surrogates-replay.txt) includes both interval computations.
