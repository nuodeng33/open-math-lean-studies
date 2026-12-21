# Recovering a generic inverse from one octic coefficient

Use the real programs of [CUBIC-LINE](CUBIC-LINE.md) and complexify
their expanded coefficient maps. Consider degree 44 at seven products
or degree 56 in the particular eight-product chart (4) there. The
seven-product chart covers all generic real realizations by
[PREFIX-ORBIT §1](PREFIX-ORBIT.md#1-the-invariant-and-generic-finiteness).
The eight-product statement is for that chart only.

Let $Y$ be the centered monic target, $K$ the rational function field
of its coefficients, and $H$ the monic octic in the chart. Use either
$\mathbb Q$ or $\mathbb C$ as field of constants. Write
$$
                u=H_6,\qquad v=H_5,\qquad J=v^2/u^3 .
$$

**Theorem.** For a geometric generic inverse, the fields $K(u)$,
$K(u,v)$ and $K(J)$ coincide. This field gives the first four
product spaces and the two monic terminal factors of the
seven-product chart. At eight it also gives the normalized outer
multiplier, all the coefficients needed to remove that gate and
the resulting seven-product target. In both cases it determines
the entire parameter list of CUBIC-LINE up to the four factor
exchanges in §5 there. The extension from this field to the full
parameter field has degree four.

In particular, outside a proper algebraic subset of targets,
different unlabelled inverses have distinct values of $u$ and
distinct values of $J$. A real value of a primitive coordinate
still requires the [real pencil test](PENCIL-44.md). The
field statement does not supply an explicit minimal polynomial
or bound the cost of computing it. It does not say one may guess
a numerical value of $u$ at a target and differentiate that number.

## 1. Differentiation on an inverse branch

Let $r$ be the degree and $n=r-1$ the number of variable output
coefficients $y_0,\ldots,y_{r-2}$. The parameter list $z$ has length
$n$. Write $\Phi$ for the map to these $n$ coefficients. It is
generically invertible in the differential sense by CUBIC-LINE.
Every coordinate is algebraic over $K$. The derivations in the
$y_i$ extend uniquely to any finite extension under discussion:
for a root $b$ of a separable minimal polynomial $P$ use
$Db=-(DP)(b)/P'(b)$ with the derivation on the coefficients.
In particular a field such as $K(u)$ is closed under these
derivations. All first and second inverse derivatives below
belong to the same field as the functions differentiated.

For a target direction $p$ of degree at most $r-2$ let
$\nabla_p$ be directional differentiation, **freezing** the
coefficients of $p$ at the point in question. Let
$\nabla^2_{p,p}$ mean contraction with the Hessian, again
without differentiating $p$. With $R=(D\Phi)^{-1}$ these
quantities for $z$ are
$$
          z'=R p,\qquad z''=-R\,D^2\Phi[Rp,Rp].                    \tag{1}
$$
For the available space
$$
 V=\langle 1,X,X^2,X^4,H,T\rangle,\quad T=HL,\quad
 L=X^4+dX^2+eX,
$$
both derivatives of the prefix vanish along every line in a
direction in $V$. Indeed the target can be translated along
that line by the final readout alone. Local inversion gives that
specific line as the inverse germ. This reasoning works for both
charts and for every geometric generic inverse.

## 2. The two leading observations

Put $k=(r-8)/12$, $w=H_3$ and
$E_+=\langle X^4,X^2,X\rangle$. The logarithmic drops of orders
2, 3 and 5 of $Y$ are those of $H^{k+1}L^k$. This follows by
expanding the products in CUBIC-LINE: corrections first entering
at drop four have zero next coefficient. Thus
$$
 d=\frac{y_{r-2}-(k+1)u}{k},\qquad
 e=\frac{y_{r-3}-(k+1)v}{k},\qquad
 w=uv+\frac{y_{r-5}-y_{r-2}y_{r-3}+kde}{k+1}.                    \tag{2}
$$
These formulas also hold at the six-product C ending with $k=2$.

**Given $u$.** The direction
$H_*=X^8+uX^6+vX^5+wX^3$ belongs to $V$.
Substitute (2) in $\nabla_{H_*}u=0$. At fixed $u$, $w$ is
affine in $v$ with slope $u-d$. The coefficient of $v$ in this
linear equation is
$$
                 \nabla_{X^5+(u-d)X^3}u .
$$
It is generically nonzero by §6. This puts $v$ in $K(u)$.

**Given $J$.** Let $a$ be a trial value of $v/u$. Then
$u'=a^2/J,\ v'=a^3/J$. Use (2) with these two values to form
a candidate $w'$ of degree at most five in $a$. Put
$p(a)=X^8+u'X^6+v'X^5+w'X^3$. We require
$$
                 \nabla_{p(a)} J=0,\qquad
                 \nabla^2_{p(a),p(a)}J=0 .                        \tag{3}
$$
These are polynomial tests of degrees at most five and ten in $a$
over $K(J)$. They have the true value in common and their gcd
has degree one by §6. Hence $a=v/u$ belongs to $K(J)$,
which recovers $u,v$. This proves the field equalities.
The argument through this point also works for the six-product
C chart. We use a different argument at the next step and do
not apply that step to the six-product chart.

## 3. Recovering the fourth space by curvature

Given $h=(u,v)$, write $H=H_*+\Delta$ with $\Delta\in E_+$.
A candidate fourth direction $T'=(H_*+\Delta')L$ must satisfy
$$
                   \nabla_{T'}h=0,\qquad
                   \nabla^2_{T',T'}h=0 .                         \tag{4}
$$
The first equation is a pair of affine linear equations on the
three entries of $\Delta'$. Its matrix on $LX^4,LX^2,LX$ has rank
two. Thus the allowed directions form the line $T+sD_0$, where
$D_0$ is any nonzero direction of the homogeneous kernel.
The second equation on that line is
$$
          2s\nabla^2_{T,D_0}h+s^2\nabla^2_{D_0,D_0}h=0 .
$$
The two vector coefficients are independent by §6. Therefore $s=0$.
To reconstruct without knowing $T$, start at any particular point
of the affine line over $K(h)$ and use the common linear factor of
the two quadratics. In particular $H,L,T$ all belong to $K(h)$.
The use of a whole free readout line, and thus of the second derivative,
removes the one ambiguity left by the linear test.

## 4. Recovering the pencil at seven products

Let $\mathcal D\subseteq P_{r-2}$ be the simultaneous kernel of
the differentials of the first eight coordinates of $z$ in target
directions. This is the tangent space with the first four products
held fixed. We have just recovered those eight coordinates over
$K(h)$, so $\mathcal D$ is defined over that field. Its equations
are the first eight rows of $R$ in (1).

Write $W=V^2$ for the span of all pair products. On the generic
prefix it has the following 17-element basis by
[PENCIL-44 §1](PENCIL-44.md#1-a-basis-and-its-product-space):
$$
        X^j,\ H X^j\quad(0\le j\le6),\qquad H^2,\ HT,\ T^2 .
$$
With the seven-product form $Y=FG+b$, $b\in V$, the factors
$F,G\in W$ are monic of degrees 24 and 20. They can be varied
independently by elements of $V$. In particular
$$
                   \langle 1,F,G\rangle
                  \subseteq\{a\in W:aV\subseteq\mathcal D\}.
$$
The equations on the right have rank 14 on the 17 columns,
so this is equality. Select representatives of degrees 24 and 20
and impose monicity. The remaining ambiguity is
$F'=F+\lambda G+\mu,\ G'=G+\nu$. The requirement $Y-F'G'\in V$
kills $\lambda,\nu,\mu$ in that order by rows 40, 24 and 20.
This is rational recovery of $F,G$ and of the readout $b$.

## 5. Removing and recovering an eighth product

Use the eight-product chart exactly as in CUBIC-LINE. A triangular
coordinate change gives
$$
              Y=(FG+w)D+\alpha F+\beta G+b,                       \tag{5}
$$
where $F,G$ have the seven-product form, $w\in V_+$ is a free
zero-constant member of $V$, $D$ is an arbitrary monic degree-12
member of $V$, $\alpha,\beta$ are free and $b\in V$ is free.
To check the coordinate change, write the old $Z=F_0 G_0$,
$F_0=A+\gamma B+u_0,\ G_0=B+v_0$ with $u_0,v_0\in V_+$.
Decompose the first correction to $Z$ as
$P=gA+(f+\gamma g)B+p$ with $p\in V_+$. Then
$$
    F=F_0+f,\quad G=G_0+g,\quad
    w=p-fv_0-gu_0,\qquad Z+P=FG+w-fg .
$$
Add the coefficient of $Z$ in the old last readout to the outer
factor $T+J_0$ to get $D$. This changes the residual by a multiple
of $P$ and the term $-fgD$, both in $\langle A,B,V\rangle
=\langle F,G,V\rangle$. The original readout entries outside $Z$
supply those eight coordinates invertibly. Thus (5) has independent
parameters with the specified freedoms.

By varying $w$ and $b$,
$$
                   \langle 1,D\rangle
           =\{a\in V:aV\subseteq\mathcal D\}.                     \tag{6}
$$
The inclusion from left to right follows since $D\in V$ and
$D V_+\subseteq\mathcal D$. The matrix has rank four by §6,
giving equality. Hence $D$ is known up to a scalar shift.

For a monic candidate $D'$ in (6) form the linear test
$$
         \mathcal L(D')=\{a\in W:a\in\mathcal D,\
                                      D'aV\subseteq\mathcal D\}.
$$
At $D'=D$ it contains $1,F,G$. The two scalar corrections in
(5) give $F,G$ directly. Varying $F$ by $V$ gives $DG V$ up to
an element of $V$, and varying $G$ gives $DF V$ the same way.
Thus every minor of size 15 vanishes at the true shift. Section 6
gives two such minors whose gcd in the shift has degree one.
This recovers $D$ rationally. At this shift the test has rank 14,
so $\mathcal L(D)=\langle1,F,G\rangle$.

As at seven, write $F'=F+\lambda G+\mu,\ G'=G+\nu$. The residual
$Y-F'G'D$ must have degree at most 24. Comparing rows 52, 36, 32
determines the three scalars in the same order. The remaining
$5+2+6=13$ entries in (5) are determined by a linear system.
Indeed these entries enter affinely and any dependence would give
a nonzero kernel of the full differential, contradicting generic
regularity.

### Recovering actual products

In either chart we now have $V,F,G$. The test in
[PENCIL-44 §3](PENCIL-44.md#3-a-real-quadratic-test-on-the-pencil)
recovers the two product classes $F+\ell_iG$ modulo $V$,
including the unique input pairs modulo constants and exchange.
Its generic guards hold at seven by the explicit nonvanishing
example there. They carry over to eight by (5), which allows the
same first-six-product data and the same final seven-product factors.

Over the complex numbers each of the two distinct pencil positions
allows two orders on its pair of inputs. The normalized monic
degree-20 difference fixes the mean and squared spacing of the
positions. Exchanging the two positions leaves the parameters
unchanged after reversing the choice of square root of the spacing.
Explicitly, take ordered positions $\ell_\pm$ and set
$t=(\ell_+-\ell_-)/4$. The means and half-differences of the
two pairs then reconstruct $M,R,N,K_0$ as in
[PREFIX-ORBIT §1](PREFIX-ORBIT.md#1-the-invariant-and-generic-finiteness),
where $K_0$ is the register in the polar pair. The remaining
readout coefficients follow by linear reduction. The four
independent order choices are distinct on the generic locus and
are exactly $(N,K_0)$, $(-N,-K_0)$, $(tK_0,N/t)$ and
$(-tK_0,-N/t)$. Thus the parameter extension over the recovered
data has degree four. This reasoning counts the geometric points
and does not require $t$ to belong to the primitive field.

It follows also that the unlabelled fields at 44 and 56 are related
by a purely transcendental extension in twelve variables.
Use the projection (5) of CUBIC-LINE **before** the triangular
coordinate change. The extra parameters are the four entries of $J_0$
and the eight entries outside $T$ of the residual there. They
are independent over the seven-product parameter field and
unchanged by the four input order choices, because those choices
preserve both actual products and their two normalized combinations.
The tower law and the common degree four prove the assertion.

For a general real target and a real primitive root all the recovered
coefficients are real. The remaining test is exactly that the pencil
quadratic have two distinct real roots and that the two values of the
square coefficient $p$ of PENCIL-44 be positive. The other generic
nonvanishings hold on every branch off a proper exceptional subset.
A real root of the primitive equation alone need not certify such
a lift. The directions and the signs are unchanged under the
linked seven-to-eight parameter extension, but the two target maps
are different. The assertion about rational function fields does
not imply that all real targets lift.

## 6. Exact certificates for the rank and gcd tests

Run `python -B inverse_jet.py` with the standard library and
assertions enabled. [Script](inverse_jet.py) and
[replay](inverse-jet-replay.txt). All ranks here are witnessed
at integer parameters modulo 1009. Starting at 1, update
$s\gets 48271s\bmod 2147483647$ before each draw and take
$s\bmod1009$ in the parameter order of CUBIC-LINE.
The only purpose is to certify nonzero rational functions in
characteristic zero.

The script computes the expanded maps by coefficient convolutions.
Their total parameter degree is at most eleven, since (2) of
CUBIC-LINE has degrees at most five and four. Evaluation at
$0,\ldots,11$ along each line therefore gives the exact first
and second forward derivatives. It checks the square Jacobian by
inversion, then uses (1).

For (3) replace $a$ by $s v/u$ at the test point. The trial pair
is $(s^2u,s^3v)$. Use the function
$u^3 v(Y')^2-v^2 u(Y')^3$, fixing the unadorned $u,v$ at the
test point. This differs from $J(Y')-J(Y)$ by a unit near
the point, so after differentiation to orders one and two
the tests have the same common roots, including multiplicities.
Divide by the fixed unit $u^2v$. The two rows are then
$$
 2u v'-3v u',\qquad
 2u v''-3v u''+(2u/v)(v')^2-(6v/u)(u')^2 .
$$
In each of the three charts the two polynomials have degrees
5 and 10 with gcd $s-1$. The linear tests for $v$ given $u$
are 744, 524 and 122 respectively.

At 44 and 56 the homogeneous kernels in §3, in the order
$LX^4,LX^2,LX$, are generated respectively by $(778,179,1)$
and $(747,678,1)$. The two second-derivative vectors in the
directions $D_0$ and $T+D_0$ are $(783,406),(586,552)$ and
$(265,179),(241,306)$ respectively. Since the $T$ vector is
zero and two is a unit, these certify the two independence tests.
The script checks all subsequent ranks on the ordered basis of §4
and also the inclusion of $1,F,G$.

For the eighth product use $D'=D+c$ at the witness. The two
specified order-15 minors are polynomials of degree at most 15,
verified by interpolation through 15. The first has degree 15
and the gcd is $c$. This suffices even if the second has lower
degree. Divide both by their known common linear factor. In the
quotient by the first remaining polynomial (normalized to be
monic), multiplication by the second is invertible after
specialization and so is generically invertible. The same
argument justifies the earlier gcd transfer. Kernel normalizations
in these tests are made on nonzero minors, so no special rank
drop is used to infer generic dependence.

The [independent evaluation check](jet_crosscheck.py) compares
all coefficient evaluations and all 7,684 entries of the two
Jacobian implementations at the union of the test points here
and in [SEVEN-HEAD-JETS](SEVEN-HEAD-JETS.md).
[Replay](jet-crosscheck-replay.txt).

The proof is classical with finite integer certificates. It
does not enumerate the roots of the unknown primitive equation.
