# The finite fold hypersurfaces admit no negative-weight tangent field

Use the active centered monic targets in [READOUT-RIGIDITY](READOUT-RIGIDITY.md).
Take **one** of the following square polynomial charts $\Phi$ over
$\mathbb C$ and the irreducible hypersurface $D$ of its finite
critical values. The definition is the Zariski closure of these values.

* At 32 take A, B or C in the [original ordered coordinates](../degree32/function-field-abc/J44AK/verify-joint-scalar.py).
  The determinant is irreducible and a general critical point is
  a fold by [J44AB](../degree32/function-field-abc/J44AB/README.md).
* At 44 use the polynomial polar chart with the normalized
  twelve in [SEVEN-GENERIC-FIBER §3](SEVEN-GENERIC-FIBER.md#3-the-contracted-factor-and-the-polynomial-prefix-change).
  This removes the contracted prefix component. Its critical
  determinant is irreducible and the generic singularity is a fold.
* At 56 use [the normalized history 39](CRITICAL-39.md).
  We do not assume that the other histories have these properties.

Let $Y_i$ have weight $n-i$, in degree $n$, for $i=3,5,\ldots,n-2$.
The monomial $X^n$ is the origin. A vector field has weight $j$
when its component at $i$ is homogeneous of weight $n-i+j$.
The equation of $D$ can be chosen weighted homogeneous, by
irreducibility and the dilation action.

**Theorem.** Every weighted homogeneous polynomial vector field
tangent to $D$ is zero in negative weight and a constant multiple of
$$
                  \mathcal E=\sum_i(n-i)Y_i\partial_{Y_i}
$$
in weight zero. In particular every analytic vector field tangent
to the germ of $D$ at the monomial vanishes there. Moreover, its
terms of nonpositive weight consist just of a multiple of $\mathcal E$.

The proof uses the finite fold, but the conclusions in
[NONLINEAR-PROJECTION](NONLINEAR-PROJECTION.md) concern the entire
generic inverse field. There is no readout preservation assumption
on a proposed change of the target.

## 1. Polynomiality of the lifted field

Let $P$ be a field as in the theorem, of weight at most zero.
Off the Jacobian determinant define its unique lift
$$
               \dot z=(D\Phi(z))^{-1}P(\Phi(z)).                    \tag{1}
$$
All its entries are polynomial. Indeed the only possible pole
divisor is the irreducible critical divisor. At its general point,
take complex analytic fold coordinates $(x,t)\mapsto(x,t^2)$.
The smooth critical image has normal coordinate $t^2$.
Tangency makes the normal component of the target field divisible
by this coordinate, so division by $2t$ is regular. This excludes
the only possible divisorial pole, as required in a polynomial
ring. Each lifted entry is homogeneous of its source weight plus
the weight of $P$ by equivariance.

Write $u,v,w$ for entries $6,5,3$ of the octic.
Their derivatives in (1) are thus polynomials of weights at
most $2,3,5$ respectively. The restriction on low weights,
including the unique weight-zero variable, is important.

## 2. Small lists on the source

Freeze the high output $h=(Y_7,Y_9,\ldots,Y_{n-2})$.
The following are ordered lists of possible functions of the
remaining low output $y=(Y_8,Y_6,Y_5,Y_3)$ on a single local
inverse. The entries $\dot u,\dot v,\dot w$ lie respectively in
the spans of $B_2,B_3,B_5$. All linear coefficients in this
assertion may depend arbitrarily on the **fixed** high data.

**A.** Let $d,e$ be the tenth and ninth coefficients of the
twelve, $\omega$ the added octic coefficient before multiplying
by the last quartic, and $q$ the leading half difference. Use
$$
 \begin{aligned}
 B_2&=(1,u,d),& B_3&=(1,u,d,v,e),\\
 B_5&=(B_3,w,u^2,du,d^2,uv,ue,dv,\omega,q).
 \end{aligned}
$$
In fact write $x,y_*,z_*$ for entries $14,13,11$ of
$[\sqrt Y]_+$. The last quartic has entries $x-d,y_*-e$,
since the mean $M$ of the last two factors agrees with this
square root through those rows. The eleventh entry gives
$$
     z_*=w+ue+vd-2uv+(x-d)e+(y_*-e)d ,
$$
which eliminates $de$. The twelfth entry of the mean equals
$\omega+\alpha+d(x-d)$ and eliminates $\alpha$, the independent
twelve added after that multiplication. This accounts for all
variables of weight at most five and their possible products
of weight at most five.

**The other four charts.** Use
$$
 B_2=(1,u),\qquad B_3=(1,u,v),\qquad
 B_5=(1,u,v,w,u^2,\text{additional entries}).
$$
The additional entries are
$$
 \begin{array}{c|l}
 B,C & H_4,\ q\\
 7 & z_8,\ z_{12},\ z_{15}z_{19}\\
 39 & z_8,\ z_{12},\ z_{43},\ z_{15}z_{19}.
 \end{array}                                                        \tag{2}
$$
Here $H_4$ in B and C is the fourth coefficient of the full
monic octic operand and $q$ is the coefficient of that operand
in the half difference of the two twelves. In all four cases
the quartic entries are affine in $u$ and $v$ respectively, and
$uv$ is a linear combination of $1,u,v,w$ by
[the head relation](READOUT-RIGIDITY.md#2-the-only-common-quadratic-of-the-directions).
In B and C the tenth and ninth entries of the twelve $M$ are
$(Y_{30}-u)/2,(Y_{29}-v)/2$. Its eighth entry is recovered by
$Y_{28}=2M_8+H_4+2uM_{10}+M_{10}^2$. This proves the lists there.

In 7 and 39 the index conventions are precisely those of
[CRITICAL-39 (1)](CRITICAL-39.md#1-a-polynomial-chart).
For seven stop at $Y=FG+z_{37}T+z_{38}H$ modulo free readouts.
In addition to the two head pairs and $w$, the only variables
of positive weight at most five have weight four. They are
$z_8,z_{12},z_{15},z_{20},z_{24}$ and, at 39, $z_{43}$.
The sole weight-zero variable is $r=z_{19}$. Write $b=z_{15}$.
The formulas for $A,B$ are invariant under
$$
              (N,K)\longmapsto (t K,N/t),\qquad t^2=\kappa .
$$
This is a local change over the same output when $\kappa\ne0$
and it fixes the three octic coordinates. By uniqueness of the
lift (1) their derivatives agree at the two points. First eliminate the
possible weight-four variable $z_{20}$, the quartic coefficient
in $K$. The exchange replaces it by $z_{16}/t$, where $z_{16}$
has weight eight and cannot occur on the original side. At fixed
nonzero $t$, varying $z_{16}$ freely therefore forces complete
independence of $z_{20}$ on the exchanged side, hence also on
the original side. Now any invariant polynomial of weight at
most five has dependence
$C(r)+b\,D(r)$, with $C$ having coefficients in the other
low-weight entries and $D$ constant in those entries. There
is no weight one. The polynomial is independent of $t$, and
the exchange replaces $(r,b)$ by $(b/t,tr)$. Varying $t$ forces
$C$ to be constant in $r$ and $D$ a multiple of $r$.
This leaves only $br$. Finally $z_{24}$ is eliminated by the
fourth drop of the output. Its coefficient there is one,
from $z_{24}B G$ at 44 and the additional monic factor at 56.
The other contributions have weight four, are invariant
under the same exchange (including the elimination of $z_{20}$)
and therefore belong to the indicated span.
This proves (2) even though all powers of a variable of weight
zero would otherwise have been possible.

## 3. An enlarged local equation

At fixed $h$, write $P=(\eta+c y_0\mathbf e_7,V(y))$ with
$y_0=Y_8$, $\eta$ constant and $V$ affine in $y$.
This is possible because the weight of every high component
is at most $n-7$, and only the slot at seven can involve a
low variable. Twice the smallest low weight exceeds even the
largest output weight. For $R=(u,v,w)^t$ on the branch, (1) implies
$$
        D_h R\,(\eta+c y_0\mathbf e_7)+D_y R\,V
                     + (b_2,b_3,b_5)^t=0,\qquad
               b_j\in\operatorname{span}(B_j).                     \tag{3}
$$
The last three terms are the negatives of the corresponding
lifted derivatives. The equation is an identity in four low
variables. No constraint relating $b_j$ to the derivative of
$V$ is imposed. Thus [the previous infinitesimal result](READOUT-RIGIDITY.md)
does not by itself give the required rank.

Here is a finite rank proof that (3) has just the scaling
solution. The input order is as in the [normalized program
script](tangent_ordered.py), using the original positive-weight
charts at six. Start $a_0=1$, take
$a_{i+1}=48271a_i\bmod2147483647$, and use $a_1,a_2,\ldots$
in input order modulo 1009. Follow the single-branch series
$y+(s,s^3,s^7,s^{12})$ through order 35. The script checks
the inverse series by forward substitution in all active
coefficients and computes the inverse differential in the
series ring. Neither the program nor the target polynomial
is reduced modulo a power of $X$ in this test.

Order the columns of (3) by the four components of $V$ on
$(1,y_0,y_1,y_2,y_3)$, then $c$, then the three ordered
lists above, and last $\eta$ in increasing output index.
Delete its final column. Order rows by increasing series power
and then $u,v,w$, starting with row zero. From index $b$ onwards
omit the $w$ rows. Take the first $M$ retained rows.

| Chart | Unknowns | $b$ | $M$ | Determinant mod 1009 |
|---|---:|---:|---:|---:|
| A | 66 | 108 | 65 | 961 |
| B | 56 | 23 | 55 | 663 |
| C | 56 | 23 | 55 | 465 |
| Seven | 69 | 26 | 68 | 730 |
| Eight 39 | 82 | 29 | 81 | 547 |

As each constant input Jacobian is a unit modulo the prime,
these nonzero rational minors prove the bound in characteristic
zero on a general local inverse. The infinitesimal dilation
satisfies (3), with final list values $(-2u,-3v,-5w)$.
Consequently it spans the entire kernel. At a fixed high base
the coefficients of the constraint lists, as well as $V,\eta,c$,
are constant unknowns throughout this one path. This is why
the calculation applies to one germ and needs no averaging over
different inverse sheets.

An [additional check](tangent_cross.py) uses instead the charts
of CUBIC-LINE and POLAR-LIFT and a slightly wider list in
$B_5$. In A take $d,e$ in the list to be $z_0,z_1$ of that
chart (the two coefficients of $L$), and replace $\omega,q$
by $z_4,z_8,z_{14}$. In B, C, seven and eight 39 the additional
lists in (2) are respectively
$$
 (z_4,z_8,z_{12}),\quad(z_4,z_8,z_{15}),\quad
 (z_4,z_8,z_{12},z_{15}z_{19}),\quad
 (z_4,z_8,z_{12},z_{45},z_{15}z_{19}).
$$
Here the fourth drop eliminates respectively the other degree-4
parameter $z_{20},z_{12},z_{24},z_{29}$, where degree refers
to the parameter weight. All that is used from this check is the
separate rank assertion for these lists. It uses both the packed
forward expansions and an independent reverse calculation with
evaluation at distinct values of $X$. The rank is again one
below the number of columns in every case. See the
[replay](tangent-fields-replay.txt). The normalized determinant
table alone suffices for (3).

## 4. Conclusion and germs

The solution of (3) gives, on a dense open set, a multiple of
$\mathcal E$ for the original target field, with scalar possibly
depending on $h$ so far. A negative-weight field has no diagonal
linear coefficient in a low component, forcing this scalar to
be zero. For a field of weight zero the coefficient of $Y_8$
in $P_8$ is a polynomial of weight zero in strictly positive
target weights. It is constant, fixing the scalar independently
of $h$. The polynomial identities hold everywhere by density.

Finally expand any analytic tangent field into its weighted
components at zero. If $D$ has reduced homogeneous equation $B$,
tangency gives $P B=C B$ for an analytic germ $C$ (or work with
the ideal of the complex hypersurface germ). Compare equal
weights. Each component separately is a polynomial field tangent
to $B=0$. For negative components this argument just gives
$P_jB=0$. The theorem at the origin follows, since a nonzero
constant velocity in any coordinate has negative weight.
Throughout, analytic tangency means tangency to the hypersurface
germ with its reduced equation, not tangency to an arbitrary
lower-dimensional real stratum.
