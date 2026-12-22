# Bounded pencils with unbounded old shifts at degree 44

Work on the centered monic slice and write $K$ for the closed
seven-product region of [WALL-FIELDS-44](WALL-FIELDS-44.md).
Consider a smooth separating boundary patch transverse to the
cubic. Use all rows of the actual target, with the four free rows
arbitrary. Write $n$ for a conormal, extended by zero on
$1,X,X^2,X^4$ and normalized by $n(X^3)=1$.

**Theorem.** At a general point of this patch there is no ordinary
approach with all four properties below.

* The octic $H$ and quartic $L$ remain bounded.
* The residue $h$ stays away from zero.
* The monic factors $F,G$ remain bounded **modulo**
  $V=\langle 1,X,X^2,L,H,T\rangle$, $T=HL$.
* The factors themselves do not remain bounded.

Thus under the first three conditions the six types of
[WALL-FIELDS-44](WALL-FIELDS-44.md) exhaust the possible limits,
including on approaches with no prior bounds on old readouts.
No real density conclusion follows for unbounded pencils.

Generality here needs only the noncubic entries to avoid a
proper algebraic set. They are local coordinates on such a
patch. We use the high-row limiting calculations of
[CUBE-ENDS-44](CUBE-ENDS-44.md),
[CUBE-FIRST-44](CUBE-FIRST-44.md) and
[CUBE-HEIGHT-44](CUBE-HEIGHT-44.md). Section 3 specifies precisely
where their genericity is used. The additional ingredient is a
restriction from varying a *single actual* input difference while
keeping both product positions real.

## 1. Old shifts and the constant-dominated case

Use the notation of CUBE-ENDS-44 with $k=(U,D)$ the two structure
constants, so
$$
             L^2+U LX^2+D LX+h X^3\in V .
$$
For a vector $A$ use $n(AV)=0$ to mean that $n(AQ)=0$ for all
$Q\in V$, with the limiting prefix understood. At any actual
program the final readout can be moved in $V$, and each of
$F,G$ can be moved independently in $V$ because the last gate
multiplies these two factors. Therefore
$$
         n(V)=0,\qquad n(A V)=0
$$
whenever $A$ is a finite limit of scalar multiples of one factor
minus a constant. In fact adjust the other factor by an arbitrary
multiple of the corresponding scaled old vector, and subtract the
constant contribution by the readout. Passing to the limit gives
an entire line in $K$, hence a tangent direction at the patch.
In particular $n(LV)=0$ is impossible, as the displayed relation
would give $h n(X^3)=0$.

By the first part of [CONSTANT-ENDS-44 §1](CONSTANT-ENDS-44.md)
there are bounded $\bar G,\bar F,R,P,W$ with
$$
        G=\bar G+sR+b,\qquad F=\bar F-sP-bW+s^2 ,
        \qquad W=L+c,\quad P\in V,\quad R\in H+\langle X^4,X^2,X\rangle.
$$
This separation only uses monic division and the boundedness
assumptions. More explicitly, remove $s=G_8-S_8$ using the
constant-free cross coefficient $R$ of $G$ and remove the
constant separately, with $S$ the formal square root there.
The boundedness proof uses the high triangular entries and
the invertible three-dimensional old-coordinate change of
[CUBE-ENDS-44 §2](CUBE-ENDS-44.md). The formulas are identities
for each target, so are valid also for converging targets.
If $|b|/(1+|s|)\to\infty$ the constant-free part of $F/b$
tends to $-L$, a contradiction. We may now take
$|s|\to\infty$ and $|b|=O(|s|)$.

## 2. A conormal on the square classes

Use the bounded normalization of CUBE-ENDS-44 §2. In its notation
we have
$$
  G=\bar G+sS,\qquad F=\bar F-sP+s^2,\qquad
  S\in H+\langle1,L,X^2,X\rangle .
$$
In particular $G/s\to S$ and $F/s^2\to1$, writing $S$ also
for its limit. Hence $n(SV)=0$.

Write the classes of products on $(H,L,X^2,X)$ modulo $V$ using
$(H^2,HX^2,HX,LX^2,LX,X^3)$. Let $B_n$ denote the matrix of
$n(AB)$ on the first list. We have
$$
 B_n=\begin{pmatrix}
 m&0&c&d\\
 0&-Ue-Df-h&e&f\\
 c&e&0&1\\
 d&f&1&0
 \end{pmatrix}.
$$
It kills $S=(1,r,\nu_1,\nu_2)$ in these coordinates, since
constants do not affect the pairing. The limiting data have
$\nu=rk-p$, where $p=(i,j)$ is the pair of coefficients of
$K$ at degrees 6 and 5 in CUBE-ENDS-44. To avoid confusing
that polynomial with the closed region, only its coefficients
will be used below. The second row gives
$$
                         e i+f j=-r h .                            \tag{1}
$$

**Two bounded positions.** Suppose both positions remain bounded
and one of their input differences $Z$ has finite limit
$Z_\infty$. Then
$$
                           B_n Z_\infty=0.                          \tag{2}
$$
Here the difference has the normalization of
[MARKED-CURVE](MARKED-CURVE.md), with the two factors using
$\pm Z/2$. Indeed let $\lambda$ be this position, $\mu$ the
other and $\delta=\lambda-\mu$. Change $Z$ by
$\delta s^{-2} t Q$ with arbitrary real $t$ and $Q$ on the
four-entry list. The first product changes by
$-\delta s^{-2}t ZQ/2-\delta^2s^{-4}t^2Q^2/4$.
Keep the old shifts at the two positions fixed and interpolate.
Thus $G$ changes by
$$
                 J=-s^{-2}t ZQ/2-\delta s^{-4}t^2 Q^2/4
$$
and $F$ by $-\mu J$. The resulting change of output is
$(F-\mu G)J-\mu J^2$, tending to $-t Z_\infty Q/2$.
It uses two actual products at every stage even if $\delta\to0$.
Again all these lines lie in the closed region. This proves (2).

A useful consequence is that if $Z_\infty$ and $S$ span $L$
then $n(LV)=0$, impossible. Another is that a limiting difference
$(0,B,C,E)$ at which the three low square entries have an invertible
derivative in $B,C,E$ is impossible. At such a point varying these
three entries has zero differential in the first three square
coordinates and fills all three remaining ones. Equation (2)
would force $n$ to vanish on $X^3$.

## 3. Limits of marks and the rows used for generality

For reference we record the exact inputs from the weak calculations.
Use the moving representative $P$ of $T$ and the boundary letters
of CUBE-ENDS-44. Write $\epsilon=1/s$. The limiting first square
is $\lambda^2$, and the degree-20 class tends to $PS$.
In this basis write the degree-24 class
$P^2+P Q_F+M_F$ with $M_F$ on the six square directions.
The following facts hold at a general choice of the noncubic rows.

1. On branch I ($z=0$), $\nu\ne0$. A finite nonzero limiting
   position entails an alignment as in
   [CUBE-FIRST-44 §2](CUBE-FIRST-44.md). Up to sign the limiting
   difference is $\lambda S+\rho L$ with $\rho\ne0$.
   In fact (4)–(5) there give $\lambda\rho=-2\alpha$ with
   $\alpha\ne0$. The first entry of the difference is nonzero,
   and the other three are bounded by the square equations.
   This is the unique unordered lift there, since its two low
   entries are $\lambda\nu\ne0$ as a vector.
2. At a limiting position zero on branch I the limiting difference
   has first entry zero and an invertible low square derivative.
   This is [CUBE-FIRST-44 §4](CUBE-FIRST-44.md). In particular
   the nonzero simple root of its quadratic (7) recovers the
   squared second entry. After a sign choice the last two
   entries are recovered by division. No mark with limit zero
   occurs at the node, by §5 of that note.
3. On branch II with $z\ne0$ we have $p\ne0$ and
   $r h=Di+Uj$. Also $\nu\ne0$, since $\nu=0$ would force
   $p=rk$ and $h=2UD$ when $r\ne0$, two independent
   restrictions on the free $p,k,h$ after using $rh=Di+Uj$.
   A mark cannot tend to zero. Indeed the limiting second
   and third square entries at zero are $-4zp$ and the first
   vanishes. A bounded lift would force $p=0$. An X or S
   escape requires one component of $p$ zero and an independent
   zero among the free low entries of $B$ in
   [CUBE-HEIGHT-44 §§1,4](CUBE-HEIGHT-44.md).
   A Q escape requires $UD=2h$ and $\det(k,p)=0$.
4. An infinite limiting position cannot coexist with a finite
   one. Here is the normal test used in making this deduction.
   On the moving chart write the degree-20 class as
   $PS+\epsilon B_1$ modulo $V$, with $B_1$ bounded and
   converging as in CUBE-ENDS-44 (5). In the reciprocal parameter
   $\omega=1/\lambda$ a mark approaching infinity satisfies
   $$
          \epsilon B_1+\omega M_F
                     \equiv SJ+\omega J(Q_F-J)\pmod V .
   $$
   The limiting lift is unique and $J\to0$ by
   $\nu\ne0$ and [CUBE-FIRST-44 §3](CUBE-FIRST-44.md).
   Multiplication by $S$ on the four-entry list is injective
   modulo $V$ by the same guard, so $J=O(|\epsilon|+|\omega|)$.
   In the two-dimensional quotient by the image of this
   multiplication the limiting $M_F,B_1$ must be dependent.
   On branch I this is exactly the determinant (6) there,
   disjoint from the nonzero alignment and the nodes. A zero
   position is excluded at its zeros by the two free labels of
   §4 there. On branch II it is the determinant (10) of
   [CUBE-HEIGHT-44 §4](CUBE-HEIGHT-44.md), which has no
   simultaneous finite mark. In particular the independent
   slope along the $L$ entry of $e_K$ there is $2zg d_* b_1$,
   with nonzero factors at any ordinary finite marking. The
   exclusions at those individual zeros are in that same section.
5. Both positions cannot tend to infinity. The limiting $M_F$
   has nonzero class in the two-dimensional quotient. On branch I
   this follows from independence of the first two columns of
   CUBE-FIRST-44 (6). On branch II the vanishing would cost two
   conditions by the freedom of $B_{\rm low}$ in CUBE-HEIGHT-44 (10).
   In the preceding reciprocal equation solve four components for
   $J$ analytically near zero by injectivity. The derivative of the
   remaining two equations in $\omega$ at the limit is the class
   of $M_F$. A component with nonzero derivative is strictly
   monotone in a common interval about zero for all nearby data.
   Thus at most one such position exists on each approaching pencil.

These uses of generality can be made with **no restriction on the
cubic**, even though the earlier calculations were presented for a
fixed general full target. The boundary curves and the coordinates
of their incidence in [CUBE-ENDS-44 §§3–4](CUBE-ENDS-44.md) use
only rows at least 20. The determinant tests for infinity use the
boundary $B_1$, which is the negative lower class of
$S\bar F-P\bar G$ and uses the same rows. At dimension one
over the target, exclusions by two independent conditions or
bad fibers of the smooth boundary incidence therefore use only
these labels. At nodes, the smoothing coefficient has a free
slope in row 15. At zero on branch I, the first square minimum
uses row 19. The two entries of the leading vector $W_0$
of CUBE-FIRST-44 (8) use the additional free rows 18 and 17
with the adjustment in row 15. To see that no still lower label
is used, in $\bar F-P^2$ the $v$ term has degree at most eight.
The first variations in the two tested slots come from the
$z/\epsilon,B/\epsilon$ terms determined by CUBE-ENDS-44 (5),(9),
and rows 18 and 17 of the residual. Formula (9) requires only the
residue of $D_0/(SH)$, hence rows at least 15. The coefficient
through order one in $\epsilon$ therefore uses no cubic.

Finally these are **necessary limit** calculations with target
labels allowed to vary. The polynomial and rational identities
preceding passage to limits hold at each approaching target.
At smooth boundary points the implicit coordinates can retain
the target as an additional parameter. At nodes the formula
$\epsilon=z\chi$ times a unit still holds with those parameters.
Taylor estimates thus hold uniformly after shrinking the coordinate
neighborhood. No claim about a fixed-target count of finite inverses
is used here.

## 4. Contradictions at the bounded positions

Both positions are bounded by §3. At branch I either limiting
position from §3 gives a contradiction by (2). This deals with
coalescence at zero as well as the two opposite positions at a
nonzero alignment.

On branch II with $z\ne0$ use any limiting position $\lambda$.
It is finite and nonzero. By [CUBE-HEIGHT-44 §1](CUBE-HEIGHT-44.md)
the first three square entries are
$$
              \lambda^2,\qquad 2\lambda^2\nu-4zp .
$$
Consequently the difference stays bounded and can be signed to
have first entry $\lambda$. Subtract $\lambda S$ from it. The
matrix $B_n$ must kill the resulting vector
$$
                          (0,B,-2zi/\lambda,-2zj/\lambda).
$$
The last two rows show $B\ne0$ and $(f,e)=t(i,j)$ for
$t=2z/(\lambda B)$. The second row now gives
$Ue+Df+h+2ef=0$. But (1) and $rh=Di+Uj$ give
$$
 Ue+Df+h+2ef=t\,rh+h+t(e i+f j)=h\ne0 .
$$
This proves the theorem. At no point was it assumed that two
opposite correction signs on unrelated real branches suffice.

The [symbolic check](old_shifts44.py) with SymPy re-expands the
square in the original variable, verifies the two-position motion
and checks the final kernel contradiction.
See the [replay](old-shifts44-replay.txt).
