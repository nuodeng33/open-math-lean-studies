# Exact lower blocks in real programs of larger budget

Use the real programs of [CUBIC-LINE](CUBIC-LINE.md). For each degree
$r$ let $U_r$ denote the centered monic slice. Write $[Z]_j$ for a
coefficient and $\pi_d Z=\sum_{j=0}^d[Z]_jX^j$. General means off a
proper real algebraic subset. All constructions are over the reals.
Irreducibility arguments below are over the complex numbers.

**Theorem.** Take a general target $Y\in U_d$ and any of its real
inverses, in any of the three histories at $d=32$, or in the dominant
history at $d=44$. Use $r=d+12$. For **every sufficiently large
$|\lambda|$ of either sign**, there is a nonempty open set of ten
coefficients $a_{d+1},\ldots,a_{r-2}$ for which
$$
       Z=X^r+\sum_{j=d+1}^{r-2} a_j X^j+\lambda Y                 \tag{1}
$$
has a regular real inverse with one more product. For $r=56$ only
the chart (4) of CUBIC-LINE is used. In particular the coefficient
at $d-1$ is exactly zero in both assertions. There are no errors in
the low slots, including the four available directly by readout.
One may keep all ten upper coefficients bounded as $|\lambda|$
tends to infinity in B and C, and in the step from 44 to 56.
For A the coefficients above degree 40 remain bounded and those
at degrees 33 through 40 are $O(|\lambda|^{1/2})$.

For a general $Y\in U_{32}$ with a real inverse one may also use
**two successive steps**. For every sufficiently large $|\lambda|$
and then every sufficiently large $|\mu|$ depending on $\lambda$,
there is an open set in the twenty independent coordinates $(a,b)$
giving regular real eight-product inverses of
$$
 X^{56}+\sum_{j=45}^{54}b_j X^j+
 \mu\left(X^{44}+\sum_{j=33}^{42}a_jX^j+\lambda Y\right).          \tag{2}
$$
Both signs may be specified at each step. The intermediate program
also has a regular inverse for its indicated output. The two zeros
at slots 31 and 43 require a separate genericity check in §5.

[OPPOSITE-LIFTS](OPPOSITE-LIFTS.md) proves that these same targets
also admit regular inverse branches with wholly different space
limits. The lifts here start from a *given* regular lower program. Its prefix
is the limit of the prefixes in the lifting construction. In general
the prefix moves. One new parameter of small magnitude, and ten
additional parameters, control the lift in each step. An open set here
need not have uniform width at infinity. Neither the high coefficients
in (1) nor the intermediate target in (2) can be prescribed arbitrarily
by this argument. In particular no converse transfer or real density
at any of the three degrees follows.

## 1. Ordered charts

Put $E=\langle1,X,X^2,X^4\rangle$, $E^+=E\cap X\mathbb R[X]$ and
$$
\begin{aligned}
 H&=X^8+h_6X^6+h_5X^5+h_4X^4+h_3X^3+h_2X^2+h_1X,\\
 \ell&=X^4+kX^2+lX,\qquad T=H\ell,\\
 V_8&=E+\langle H\rangle,\qquad V=V_8+\langle T\rangle.
\end{aligned}
$$
Superscript $+$ consistently means zero constant. These eight prefix
coordinates are the ones in §1 of CUBIC-LINE. Four real products
suffice. In recovering an actual general prefix, multiplication by
$\ell$ on the three free coefficients $h_4,h_2,h_1$ changes the
reduced entries of $T$ at $6,5,3$ by the matrix
$$
 \begin{pmatrix}
 k-h_6&1&0\\
 l-h_5&0&1\\
 -h_3&l&k
 \end{pmatrix},
$$
with determinant $-(h_3-h_6l-h_5k+2kl)$. Thus the coordinates
apply whenever that guard is nonzero. The vanishing case cannot
dominate, by the dimension count for the first four products or the
four-product normalization in [SYNTHESIS](SYNTHESIS.md) and
[PENCIL-44](PENCIL-44.md).

Use the following six-product charts, with $W\in V$. Capital letters
in different rows are local to the row.

| Chart | Output $Y$ | Free entries beyond the prefix and $W$ |
| --- | --- | --- |
| A | $(\phi L+U)(\phi L+V')+W$ | $L\in T+V_8^+$, $\phi\in X^4+\langle X^2,X\rangle$, $U\in V$, $V'\in V^+$ |
| B | $(MD+U)P_0+W$ | $M\in T+V_8^+$, $D\in H+E^+$, $U\in V^+$, $P_0\in T+V_8$ |
| C | $(P+U)D+W$ | $P$ is a product of two elements of $T+V_8^+$, $U\in V^+$, $D\in H+E$ |

Each row has 31 coordinates. Normalize the degree-12, 8 and 4
operands to be monic and remove their constant terms in the first
new product, absorbing the changes in $V$. A readout on that product
can be absorbed in a constant of an operand of the last product.
In A, shift the constants of the last operands oppositely, absorbing
the resulting change in $W$. In B and C move the constant of $U$
to the final readout. These operations give the displayed forms,
and conversely they use exactly the allowed registers. The
classification and dominance in SYNTHESIS ensure that for a general
lower target every inverse in a surviving history is represented
here after normalization. Singular points and any fixed proper
algebraic subsets of these square charts have nondominant image.

At seven use ordered monic products $P,Q$ of pairs of elements of
$T+V_8^+$. Set
$$
 \delta=[P-Q]_{20}\ne0,\qquad G=(P-Q)/\delta,\qquad
 Z=(P+\zeta G+U_7)(G+V_7)+W_7,                                  \tag{3}
$$
where $U_7,V_7,W_7\in V$. We may use $Q$ in place of the first $P$
by translating $\zeta$. There are 43 coordinates. On a choice of
ordering (3) is generally equivalent to the polar chart of CUBIC-LINE.
Indeed choose the order so $\delta=4t>0$, form the half-sum and
half-difference of the two factors in each product, then take their
means and their differences divided by $2t$ across the products.
This change is smooth with smooth inverse, with $\kappa=t^2$.
Changing the ordering does not affect any rank assertion.

## 2. Three exact infinitesimal constructions

These identities describe the source of the limits. They do not yet
impose the zero in slot 31. In (3) write $F=P+\zeta G+U_7$,
$G_f=G+V_7$.

* In C, add $sD$ to $G_f$, $-s\zeta D$ to $F$ and $sW$ to the
  readout. The derivative of the output at zero is
  $D(P+U_7-\zeta V_7)+W$. At another $s$ the term in parentheses
  changes by $-2s\zeta D$, still an allowed correction. The other
  product $Q$ works as well by writing $F$ in its chart.
* In A, add $s\phi$ to one factor of $P$, keeping its other factor
  $L$ fixed. This does not change $\delta$. Put $b=1/\delta$ and
  $a=1+\zeta/\delta$. Add $saU,sbV'$ independently to the two
  old corrections and $s^2abW$ to the readout. The coefficient of
  $s^2$ is precisely $abY$ in the A row.
* In B one may use raw factors and allow the leading coefficient of
  the upper output to change. Keep the first final factor equal to
  $Q+sP_0$, and in the second take $(P(s)-Q)/\delta_0+sU$ with
  $P(s)=M(L_0+s\delta_0 D)$, $\delta_0=[ML_0-Q]_{20}\ne0$.
  Here $L_0\in T+V_8^+$. Add $s^2W$ to the readout. The quadratic
  coefficient is $Y$ in the B row. The leading coefficient in degree
  44 is $1+s$, so monic normalization in this argument matters.

## 3. Retaining the entire low block, including slot 31

Fix a small $\epsilon>0$. We give rational changes of the seven-product
source into the 31 lower coordinates and twelve additional ones.
They are invertible on open sets at each fixed nonzero $\epsilon$.
For scaled output $\epsilon^j Z$, the specialization at zero will be
$d_0Y$ with $d_0$ freely varying and nonzero. The first correction
to slot 31 will have an independent pivot. Thus the analytic map
$$
        \left(\epsilon^j[Z]_i\ (0\le i\le30),\
               \epsilon^j[Z]_{32},\ \epsilon^{j-1}[Z]_{31}\right)   \tag{4}
$$
at zero has an invertible 33-column block. The last entry is
analytic because the leading lower output is centered identically.
In each row prescribe the values
$$
             \left(\sigma [Y]_i\ (0\le i\le30),\ \sigma,\ 0\right),
             \qquad \sigma\in\{-1,1\}.                            \tag{5}
$$
First set $d_0=\sigma$, then solve the last scalar equation.
The other 31 pivots are given by the lower regular inverse. With the
remaining ten parameters locally free, analytic continuation for all
small $\epsilon$ now gives the exact block $\sigma\epsilon^{-j}Y$.

### C, with $j=1$

Keep $P$ from C and choose an independent product $Q$. Use (3) as
$$
 Z=(P+\epsilon z G+U+c)
       (G+\nu T+\epsilon^{-1}d_0D)+\epsilon^{-1}d_0(W-cD).
$$
Here $Q$ uses eight parameters, in addition to $z,c,\nu,d_0$.
The constant correction $c$ and the coefficient of $H$ in the
second old correction separate the new variables from $U,D$.
The pivot of the last entry in (4) with respect to $\nu$ is
$$
                 [(P+U+c)T]_{31}=[T^3]_{31}.                       \tag{6}
$$
Indeed $(P-T^2)T$ has degree at most 32 and no slot 31. The pivot
is generically nonzero, since it contains $3h_3$.

### A, with $j=2$

Use $P_*=L(T+pH+hX^4)$, and choose
$$
 Q=(T+rH+e_1)(T+(\ell_H+p-\delta-r)H+e_2),\qquad
 \ell_H=[L-T]_8,\quad e_i\in E^+ .
$$
The twelve extra coordinates are $p,h,r,e_1,e_2,\delta,\zeta,c$,
counting three per $e_i$. Put
$$
 \begin{aligned}
 P&=P_*+\epsilon^{-1}\phi L,\qquad
 G_*=(P_*-Q)/\delta,\qquad G=G_*+\epsilon^{-1}b\phi L,\\
 b&=1/\delta,\qquad a=1+\zeta/\delta,\qquad d_0=ab,\\
 F_*&=P_*+\zeta G_*,\\
 Z&=\left(F_*+\epsilon^{-1}a(\phi L+U)\right)
     \left(G_*+c+\epsilon^{-1}b(\phi L+V')\right)
      +\epsilon^{-2}abW .
 \end{aligned}                                                     \tag{7}
$$
In the second factor of $P$, the $X^2,X$ coordinates encode $\phi$
and the $X^4$ coordinate encodes $h$. The two $H$ coordinates of
$Q$ recover $r,\delta$ once $L,p$ are fixed. The old corrections
recover $U,V',c,W$ uniquely. Vary $\zeta$ to prescribe $d_0$.

With the other variables fixed, $\partial_pG_*=
H(L-T-rH-e_1)/\delta$ has degree at most 16 and zero slot 15.
Consequently the last entry of (4) at zero, namely the slot 31 of
$$
          a(\phi L+U)(G_*+c)+b(\phi L+V')F_* ,
$$
is affine in $p$ with pivot
$$
                         b[(\phi L+V')LH]_{31}.                   \tag{8}
$$
All terms involving $\partial_pG_*$ have zero coefficient there.
This pivot is generically nonzero. For instance $H=X^8+X^3$,
$\ell=\phi=X^4$, $L=T$, $V'=0$ give $3b$.

### B, with $j=1$

Choose an independent $Q$ and put
$$
 \begin{aligned}
 P_*&=M(T+pH),\qquad \delta_*=[P_*-Q]_{20},\\
 P&=P_*+\epsilon^{-1}MD,\qquad
 G=(MD+\epsilon(P_*-Q))/(1+\epsilon\delta_*),\\
 Z&=(Q+\zeta G+\epsilon^{-1}d_0P_0)(G+U+c)
                      +\epsilon^{-1}d_0(W-cP_0).
 \end{aligned}                                                     \tag{9}
$$
The twelve additional coordinates are the eight of $Q$ and
$p,\zeta,d_0,c$. The three lower coordinates of $D$ occupy the
three $E^+$ slots in the second factor of $P$, and $d_0$ is recovered
from the $T$ slot of the first old correction. This is (3) with
first product $Q$ and $\delta=\epsilon^{-1}+\delta_*$.
The last entry of (4) at zero is affine in $\zeta$, with pivot
$$
                      [MD(MD+U+c)]_{31}=[(MD)^2]_{31}.             \tag{10}
$$
Indeed $MD$ is centered of degree 20 and $U$ has no slot 11.
This pivot is nonzero, for instance 4 at
$H=X^8+X^5,\ \ell=X^4,\ M=T,\ D=H$.

The specializations in the pivot checks merely witness polynomial
nonvanishing. They need not themselves lie in all guard opens.
All guards and the lower Jacobian are imposed together at general
points. In particular (6), (8) and (10) are nonzero at every inverse
over a general target in their respective lower charts.

## 4. Why the other ten slots vary over an open set

Write $\Delta_7$ for the Jacobian determinant of (3) in the 43
centered coordinates. We need general nonvanishing **on the
hypersurface $[Z]_{31}=0$**. General nonvanishing in the ambient
chart by itself would not suffice.

Write $\nu$ for the $T$ coefficient of $V_7$. Directly,
$$
             [Z]_{31}=[PG]_{31}+\zeta[G^2]_{31}+\nu[T^3]_{31}.
                                                                    \tag{11}
$$
The other products have degree below 31 or are products of two
centered operands of total degree 32. Work in the coefficient
ring with $\delta$ inverted. The polynomial $[T^3]_{31}$ is linear
in $h_3$ with coefficient 3. It does not divide $[G^2]_{31}$.
Indeed take $H=X^8+X^5,\ell=X^4,P=(T+H)T,Q=T^2$, giving
$[T^3]_{31}=0,[G^2]_{31}=4,\delta=1$.
Hence (11) is a primitive nonconstant linear polynomial in
$\zeta,\nu$ over a unique factorization domain, so its zero locus
is irreducible. It contains the certified regular point over
$X^{44}+X^3$ of CUBIC-LINE. Thus $\Delta_7$ is nonzero on a dense
open subset of that hypersurface.

Apply the implicit function theorem in §3 with the lower point itself
variable, denoting its 31 parameters by $x$ and the ten remaining
auxiliary parameters by $u$. For each sign the resulting seven-product
parameters give local coordinates $(x,u,\epsilon)$ on (11) for
small positive $\epsilon$. Indeed $[Z]_{32}$ recovers $\epsilon$,
the scaled low coefficients recover $x$ on the chosen inverse
branch, and the invertible changes in §3 recover $u$. Equivalently
the 33 pivots give the level sets for each fixed $\epsilon$, and
$[Z]_{32}=\sigma\epsilon^{-j}$ is transverse to those level sets.

Here is the genericity argument used also below. After substitution
and multiplication by a fixed power of $\epsilon$ to clear possible
poles, $\Delta_7$ is analytic at $\epsilon=0$. Its Taylor coefficients
are rational functions of $(x,u)$ on the indicated opens. The value
at zero of the implicitly solved variables is rational, and each next
coefficient is obtained by the same invertible linear system at zero.
The exceptional denominators in (3) involve $\delta$, which is a
unit or a simple pole times a unit in these constructions. At least
one Taylor coefficient is a nonzero rational function. Otherwise
the determinant vanishes on an open piece of the smooth real
hypersurface, contrary to irreducibility and the regular point.
Consequently, after excluding a proper algebraic subset of $x$,
the auxiliary parameters can be chosen real so that this coefficient
is nonzero. For such a choice the determinant is nonzero for
**every** sufficiently small positive $\epsilon$. The same reasoning
applies to any finite list of rational functions each nonzero
generically on the same hypersurface. Passing from the excluded lower
sources to lower targets costs only a proper algebraic subset by
the square-chart dimension count.

At an invertible point, fixing the 33 entries in (4) leaves the
other ten entries as local coordinates. This proves (1) for
$d=32$, with analytic choices of the parameters along each
sufficiently large tail. The threshold may depend on the given
inverse and on the chosen auxiliary parameters.
In C the only negative power in the expansion of $Z$ has a
coefficient of degree 32. The same holds for B since $G$ is
analytic in $\epsilon$ with specialization $MD$. In A the
$\epsilon^{-2}$ term has degree 32, and the $\epsilon^{-1}$ term
has degree at most 40. These estimates persist on the implicit
branches because all adjusting coordinates stay bounded.

## 5. The second step and simultaneous restrictions

Write $Z$ for a seven-product output in (3) and let $z_i=[Z]_i$.
With the **same seven-product parameters**, the eight-product
chart (4) of CUBIC-LINE has the form
$$
          B=Z(T+J+\eta)+D,\quad
          J\in V_8^+,\quad D\in V_8+\langle P,G\rangle .            \tag{12}
$$
Indeed (5) there gives this after taking out the coefficient of
the seventh product from the last readout. Its coefficient can
be put on $Z$ since that product and $Z$ differ by a member of
the previous space. In detail, write $Z=Z_0+C+d$ where $Z_0$
is the seventh raw product and $C$ is an old linear combination
with zero constant. Then
$$
        B=(Z_0+C)(T+J)+d(T+J)+\eta(Z_0+C+d)+D .
$$
The last two old readouts can mix with $d$ through the $T$ slot
of $C$. First extract $\eta$ on $Z_0$, then subtract $\eta C$.
The $T$ slot is now $d$. The remaining terms recover $D$ uniquely.
With the old basis $P,G$ translated to the two polar directions,
this is an invertible change of coordinates.

Set $\eta=d_0/\theta$ with $\theta>0$ small. The analog of (4)
at $d=44$ uses $\theta[B]_{0..42},\theta[B]_{44},[B]_{43}$.
The leading block is $d_0 Z$, and the last row is
$[Z(T+J)]_{43}$, with independent pivot $z_{42}$ on the $X$ slot
of $J$. This gives the analog of (5) with $d_0=\pm1$ at zero.
To apply §4 note that $[B]_{43}$ is linear in $J$, with coefficients
$z_{42},z_{41}$ at $X,X^2$. They are $4h_6+3k,4h_5+3l$
and are coprime. As in (11) the hypersurface is irreducible,
and the certified regular eight-product inverse of $X^{56}+X^3$
lies on it. This proves (1) for $d=44$.
The term $\eta Z$ has degree 44, giving the asserted boundedness
of the higher slots.

It remains to verify that the step works over the special seven-product
slice $z_{31}=0$, which is required for (2). In the eight-product
source impose the two equations
$$
              [B]_{43}=[B]_{31}=0 .                               \tag{13}
$$
The locus in (13) is irreducible. To see this, project to the
43-dimensional base of seven-product parameters. The equations
are affine linear in the twelve extra coordinates of (12).
Where $z_{31}\ne0$ and $(z_{42},z_{41})\ne(0,0)$ they have rank
two. Solve the first for one coefficient of $J$ and then the
second for $\eta$. This gives an irreducible open set of dimension
53, by the two overlapping affine-bundle charts.

Where $z_{31}=0$ the base has dimension 42 by (11). It has
an open dense part where
$$
                    z_{42}z_{29}-z_{41}z_{30}\ne0 .
$$
Indeed the seven-product regular point in §4 supplies an open image
on $z_{31}=0$ in target coordinates. This minor gives rank two
on the $X,X^2$ slots of $J$, leaving dimension at most 52 in total.
Outside that open, if $(z_{42},z_{41})\ne(0,0)$ there is still rank
at least one over a base of dimension at most 41. Finally
$z_{42}=z_{41}=0$ cuts out codimension two in the base. For
$z_{31}\ne0$ the second equation has rank at least one. Imposing
$z_{31}=0$ further cuts the base dimension to at most 40, by (11)
since $[T^3]_{31}$ still has coefficient 3 on $h_3$. In all these
cases the total dimension is at most 52. Every component cut out
by two equations in this smooth 55-dimensional chart has dimension
at least 53. This proves the claim.

Again $X^{56}+X^3$ gives a regular point on (13). The implicit
coordinates of the second step, with the lower seven-product point
now *restricted* by $z_{31}=0$, cover a smooth open part of (13).
Indeed the middle lift in §3 is regular, the second-step pivots are
unchanged, and prescribing a zero in the intermediate target is
exactly the constraint $[B]_{31}=0$ after scaling. This restriction
is on the **target** of the intermediate step. The adjusting
seven-product coordinates inside (12) need not satisfy it.

The Taylor argument in §4 on (13) thus excludes only a proper
algebraic subset of the seven-product source (11) for the second
step. The first step can avoid that subset for every sufficiently
large $|\lambda|$, by the final assertion of the same argument.
For each fixed such $\lambda$ take $|\mu|$ sufficiently large.
The final inverse is regular, and the twenty slots in (2) may
vary openly because the middle and final inverses are both regular.
This proves (2).

The arithmetic inputs used here are only dominance of the surviving
lower charts and the two existing cubic regular points. The large
parameters in these proofs scale the *low block of the output*,
not the input variable. In particular the conclusion supplies no
bound on all inverse programs of an upper target and does not justify
selecting a bounded prefix in a converse argument.
