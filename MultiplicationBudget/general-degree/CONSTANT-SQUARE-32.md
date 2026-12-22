# Density one at every $(Q^4+D)^2+E$ in the six-product problem

Fix a centered monic real quartic $Q=X^4+aX^2+b_0X+c_0$.
Take any $D\in\mathbb R$ and $e_0\in E=\langle1,X,X^2,X^4\rangle$.
Let $\mathcal R$ be the set of **regular exact** degree-32 outputs
from $1,X$ with at most six real nonscalar products. Regular means
that a smooth choice of program exists on an open neighborhood of
the output.

**Theorem.** For $Y_0=(Q^4+D)^2+e_0$, almost every direction $P$
in centered monic coefficient space has a neighborhood of directions
and an $\epsilon>0$ such that
$$
      Y_0+sP'\in\mathcal R\qquad(0<|s|<\epsilon)
$$
for every $P'$ in that neighborhood. The programs can use family A. For $D<0$ at least two different
last factor pairs work on both sides, even up to their exchange.
The complement of $\mathcal R$ in the radius-$r$ ball about $Y_0$
has relative volume $O_{Y_0}(r^\alpha)$ for some $\alpha>0$.
The density statement holds also in the full space of degree-32 targets
and under invertible affine changes of the input and nonzero scaling.

This includes $Q^8+\lambda Q^4+E$ with **any** real $\lambda$.
The choice $\lambda=0$ was already in [the negative branch proof](NEGATIVE-A-32.md).
The other signs require retaining a new degree-nine equation. A signed
count on the two half axes detects intersections even when the two
resultant signs agree. For the more general square
$(Q^4+A Q^2+B Q+D)^2+E$ the proof below needs $A=B=0$.
See [the square reduction](SQUARE-CENTERS-32.md) for the full set
of centers left over. No statement about other budgets is used.

## 1. The six directional labels

Use §§1–2 of [the real A construction](NEGATIVE-A-32.md). Remove
the free $e_0$ after normalization. In the unique expansion of $P$
in $1,X,X^2,X^3$ over $\mathbb R[Q]$, take the coefficients $p_i$
of $X^3 Q^i$, $0\le i\le6$. Require $p_6\ne0$. With
$U=(sp_6/3)^{1/3}X$ using a signed real root and $l=Q$, the limiting
algebra is $U^4=0$. The limiting target is
$$
 (l^4+D)^2+U^3\,\frac3{p_6}\sum_{i=0}^6 p_i l^i.
$$
The actual multiplication table tends to this one. The other
directional slots vanish in the limit, even along varying directions
tending to $P$. As in the cited construction the two leading entries at
slots 30 and 29 can be removed by $o(1)$ multiples of $U^2,U$ in $l$,
with triangular pivots 8. All basis changes are made before applying
the local inverse.

Take $S$ monic of slot 16, $R$ of slots less than 16 and write the
limiting target as $S^2+R$:
$$
 \begin{aligned}
 S&=l^4+D+U^3(3l^2/2+bl+c),\\
 R&=U^3(wl^3+xl^2+yl+z).
 \end{aligned}
$$
In particular the normalized six coefficients below the leading
one of the cubic layer are
$$
          2b,\quad 2c,\quad w,\quad x+3D,\quad y+2bD,\quad z+2cD.
$$
This change is invertible for every fixed D. For an uncentered
direction through the monic center with $e_0=0$, the first-order
shift is $-p_7/32$, where $p_7$ is the cubic-layer coefficient
at $Q^7$. Thus prior centering changes $p_3$ to $p_3-Dp_7$
and removes $p_7$. The other six retained entries are unchanged.
Indeed the derivative of the center is $8(Q^7+DQ^3)Q'$.
For nonzero added readout one can first differentiate the same
normalization including that readout, then apply the centered test. All genericity conditions
below refer to these six free real labels $b,c,w,x,y,z$.

In the basis $tl,t^{2/3}U$ multiply the target by $t^8$.
The new constant of the square root is $\rho=Dt^4$. The labels become
$$
         bt,\quad ct^2,\quad wt^3,\quad xt^4,\quad yt^5,\quad zt^6 .
$$
For now allow either nonzero sign of $t$ in the limiting equations.
As in §7 of the cited construction, substitution $l\mapsto-l$ converts
a negative root to a positive scale by negating $j,f,d,t$. It leaves
$\rho$ unchanged. The finite-scale lift uses only positive scales.

## 2. A single changing row on the same real curve

Use the variables and four rows of (9) in
[the negative branch proof](NEGATIVE-A-32.md), with $G=fd$, $C=f^3$.
Changing the pure constant of $S$ by $\rho$ leaves the quotients by
$e=l-fU-dU^2$ and $e^2$ and the relevant high remainder entries
unchanged. In particular $P$ and $Q_*=[P^2/S]_+$ in that paper
are unchanged, since the latter numerator has slot 24.
The changes to $D_2$ are confined to slots at most eight. Thus $N$
is unchanged, $M$ increases by $\rho$ and the old $R_0$ changes by
$$
                    -\rho(Q_*+2g-1/4).
$$
Moreover $Q_*\equiv Z=[S/e^2]_+\pmod E$. To see this, expand
$P=[S/e]_++j[S/e^2]_++D_1$ before clearing free entries.
In $P^2/S$ the first term contributes $S/e^2$, the cross term
$2jS/e^3$ has polynomial part in $E$ because $S_{15}=0$,
and all remaining terms have slot at most two or are constant.
Clearing the free entries in the quotients changes those polynomial
parts only in $E$. Consequently $P_*$ decreases by $\rho$ and
$A_*,B_*,C_*,U_*$ do not change. The only modification of the final
four equations is the addition of $\rho n$ to row two.

In particular for every $j>0$ we can still take the same unique
simple root $-1<g=g(j)<0$ of (7) there. Put
$$
 H=2g-2j^2-1,\quad r_*=\frac{j(4j^2+3)}H,\quad
 \nu=\frac{6j^2+3/2-r_*^2}H .
$$
The first equations give $W=r_*f$, $A=r_*d+\nu f^2$.
All four rows and the additional row $n$ are affine in $C,G$.
Use rows one and three to eliminate $C,G$. Call the remaining
old rows two and four $A_0(j,t)$ and $B(j,t)$, and the eliminated
$n$ row $N(j,t)$. Our problem is
$$
       A(j,t)=A_0(j,t)+Dt^4 N(j,t)=0,\qquad B(j,t)=0.             \tag{1}
$$
Here $A$ and $B$ in (1) name polynomials after elimination. They
are distinct from the gate coordinates in the original system.
The coefficient of $t^6$ in $B$ is $r_* z$, nonzero for $z\ne0$.

**No pole at the pivot.** Clear the denominators of each old row as
in [the verifier](negative_a32.py). The two-column pivot for rows one
and three is $H^3 K_0$. The [new verifier](square_constant32.py)
checks that $\operatorname{Res}_g(F,K_0)$ has no real root at
$j\ge1/3$ by checking all 67 coefficients after a shift by $1/3$, where $F$ is (7) there.
For $0<j\le1/3$, $F(j^2,-1/2)>0$, hence $-1/2<g<0$.
Substitute $j^2=u/(9+9u)$ and $g=-v/(2+2v)$ into $K_0$.
After multiplication by $(1+u)^6(1+v)^6$ all 49 coefficients
are positive. The endpoint $j=1/3$ is covered by the first test.
Thus (1) is continuous on the entire branch for finite $t$.

## 3. The signed count

We now take $D\ne0$. For a real root $t$ of $B(j,\cdot)$ write
$\deg_t B$ for its local real degree, the half-difference of its
right and left signs. Suppose (1) has no common real root with $t\ne0$.
Outside the zeros of $B(j,0)$ consider the integer
$$
      I(j)=\sum_{B(j,t)=0,\ t\in\mathbb R}
                    \deg_t B\,\operatorname{sgn}(tA(j,t)).
$$
On compact subintervals of $j>0$ all roots stay bounded since the
leading coefficient never vanishes. A cluster of real roots on which
$tA$ has constant sign contributes that sign times the half-difference
of the endpoint signs of $B$. Nonreal pairs can enter or leave without
changing this expression. Thus the only possible jumps are at $t=0$.

There is a **single** $j_*$ with $B(j_*,0)=0$. It is between $0.1333$
and $0.1334$, and $A(j_*,0)>0$. The verification projects the numerator
of $B(j,0)$ with (7) onto $j$. There are five distinct positive
candidates. For each isolating interval of width below $10^{-17}$,
rational interval bisection in $-g\in[0,1]$ isolates the unique
negative root over the entire interval. At four candidates $B(j,0)$
is bounded away from zero. At the remaining candidate $A(j,0)>0$.
The endpoint expansions below give opposite signs of $B(j,0)$, hence
existence and the crossing from positive to negative.

Near that crossing $A>0$ on a small interval around $t=0$.
On its left half and right half the weights in $I$ are $-1,+1$.
Consequently their sum is a constant minus $\operatorname{sgn}B(j,0)$
at each nearby $j\ne j_*$. This proves the required jump **$+2$**
without assuming simplicity in either variable.

## 4. The incompatible endpoint values

For reproducibility the following entries are the first nonzero
terms of the row coefficients **before** multiplying by the column
labels. They follow from the rational minors after eliminating $C,G$,
using the expansions $g=-2j^2+O(j^4)$ and $g=-1+5/(4j^2)+O(j^{-4})$
of the same quartic. The script checks each numerator and denominator
by exact truncated series, retaining a nonzero coefficient before
the cutoff. A dash is an identically zero coefficient.

| End and row | $1$ | $bt$ | $ct^2$ | $wt^3$ | $xt^4$ | $yt^5$ | $zt^6$ |
|---|---|---|---|---|---|---|---|
| $0,A_0$ | $-3j/8$ | $-3/16$ | $j/2$ | $1/16$ | $3j/2$ | $-1$ | – |
| $0,B$ | $3j/16$ | $-15j^2/2$ | $-j/4$ | $j^2/2$ | $-j/2$ | $-20j^2$ | $-3j$ |
| $0,N$ | $3j$ | $3/2$ | $-4j$ | $-1/2$ | $-12j$ | $8$ | – |
| $\infty,A_0$ | $45j^3/2$ | $-9j^4$ | $-18j^3$ | $21j^2/4$ | $9j/2$ | $9j^2$ | – |
| $\infty,B$ | $-12j^3$ | $4j^4$ | $10j^3$ | $-2j^2$ | $-2j$ | $-4j^2$ | $-2j$ |
| $\infty,N$ | $3j$ | $-2j^2$ | $-4j$ | $1/2$ | $1/j$ | $2$ | – |

**Near zero.** Put
$$
 a(s)=3b/16-ws/16+ys^2,\qquad
 h(s)=3/16-cs/4-xs^2/2-3zs^3.
$$
Then $B/j\to h(t^2)$ and $A\to t(8Dt^4-1)a(t^2)$ coefficientwise.
For general labels $z\ne0$, $h$ is squarefree, and it is coprime
to $(8Ds^2-1)a(s)$. The six roots of $B$ therefore have finite
simple limits. Nonzero real roots are paired in the limit with
opposite derivatives and the same sign of $tA$. Thus $I(0+)=0$.

**At infinity.** Require $byz\ne0$, $cy-bz\ne0$ and $9y+2Db\ne0$.
All three root scales below have simple nonzero limiting roots.
They account for the six roots of $B$ by the implicit function theorem.

* At $t=u/j$, $B/j^3\to -12+4bu$ and $u\to3/b$. Here
  $A/j^3\to-9/2$, while the derivative of $B$ has sign $b$.
  This contributes $-1$.
* At $t=u\sqrt j$, $B/j^{9/2}\to4bu-4yu^5$. The four nonzero
  roots have $u^4=b/y$. To avoid leading cancellations in $A_0,N$,
  subtract from each its $yt^5$ coefficient divided by the corresponding
  coefficient of $B$, times $B$. On $B=0$ this leaves the values
  unchanged. The new leading coefficient rows are

  | Row | $1$ | $bt$ | $ct^2$ | $wt^3$ | $xt^4$ | $yt^5$ | $zt^6$ |
  |---|---|---|---|---|---|---|---|
  | $A_0$ | $-9j^3/2$ | $-51j^2/4$ | $9j^3/2$ | $3j^2/4$ | $-9/j$ | – | $-9j/2$ |
  | $N$ | $-3j$ | $-7/2$ | $j$ | $-1/2$ | $-8/j^3$ | – | $-1/j$ |

  Consequently $A/j^4\to(9/2+Du^4)u^2(c-zu^4)\ne0$.
  If a real pair occurs its two derivatives have the same sign
  and the same holds for $A$, whereas $t$ has opposite signs.
  The contribution is zero.
* At $t=uj$, $B/j^7\to-4yu^5-2zu^6$. The last root has
  $u\to-2y/z$, so $B_t/j^6\to4yu^4$ and
  $A/j^9\to 2Dyu^9$. Its contribution is $\operatorname{sgn}D$.

Thus $I(+\infty)-I(0+)=-1+\operatorname{sgn}D$, which can never
equal $+2$. This proves the existence of a common root with $t\ne0$
under the stated generality conditions. It simultaneously explains
why an unsigned parity count may miss the case $D<0$.

## 5. Generic solutions, signed multiplicity and real recovery

We detail the extra issue in the lifting argument of
[the negative branch, §6](NEGATIVE-A-32.md). Write
$$
       P_0=g^2-(2j^2+1)g-j^2/2+1/8,\qquad P_*=P_0-Dt^4.
$$
Before eliminating $C,G$, row two is
$$
               2\mu(r_*^2G+r_*\nu C)-nP_*=0,
$$
where $P_0,\mu>0$ by (8) there. Here $n$ has coefficient $-1/2$
on $wt^3$. Rows one, three and four solve for $x,y,z$ with pivots
$t^4,t^5,r_*t^6$. Thus for $P_*\ne0$ we use arbitrary
$(j,t,C,G,b,c)$ and solve also for $w$ with pivot $P_*t^3/2$.
If $P_*=0$, then $t$ has only finitely many choices for each
$j$ and the displayed equation forces $r_*^2G+r_*\nu C=0$.
Even allowing $w$ free this locus has dimension at most five,
so it is absent for general labels.

On the first locus the conditions $C=0$ and
$r_*^2G+r_*\nu C=0$ also each project into dimension at most five.
Outside them recover the real $f=\sqrt[3]C$, $d=G/f$, $W=r_*f$
and the original gate coordinate $A=r_*d+\nu f^2$. Then
$n\ne0$ and $\lambda=\mu/P_*\ne0$. Both guard formulas (6) of the
cited proof still apply. At fixed $j,t$, after solving for $w$,
each is affine in $C,G$ with constant $3/2$, since $\lambda$
is independent of $C,G$ and $n$ is linear homogeneous in them.
Their zero sets project into dimension at most five as well.
All these maps are smooth semialgebraic on the indicated domains.
Their exceptional images and the critical values of the six-variable
label projection lie in a proper real algebraic set by dimension
and Sard's theorem.

For a general label the remaining solutions are therefore simple.
Indeed the first two rows in the old system pivot on $H\ne0$.
The next uses the simple quartic root and $f\ne0$. The change
$(f,d)\mapsto(C,G)$ has determinant $3f^3$, and the four label
pivots above give a smooth incidence space. Its projection has no
tangent kernel at these labels. Elimination of $C,G$ with the
nonzero pivot of §2 preserves simplicity. The solution set is finite
by semialgebraicity and dimension zero.

The signed count gives more. At a simple common point with $t\ne0$,
the jump contributed to $I$ is
$$
         2\operatorname{sgn}\big(t(B_t A_j-B_j A_t)\big).
$$
This follows by following the root of $B$ if $B_t\ne0$.
In general use the local degree of $(B,A)$ on the $(t,j)$ plane.
Perturb the right hand sides inside a small rectangle to make the
vertical sections transverse at the crossing, keeping the boundary
free of common zeros. Equivalently, the two horizontal-edge sums
for $\deg_t B\,\operatorname{sgn} A$ are the signed counts of
crossings of the two vertical half axes in the image. Their
difference is twice the local degree, provided the vertical edges
avoid $B=0$. Such edges can be taken because $B(j,\cdot)$ has
nonzero leading coefficient. The extra sign of $t$ is constant there.

Subtract the jump $+2$ at zero from the full change of $I$.
The sum of these signs over the common points is $-1$ if $D>0$
and $-2$ if $D<0$. Thus in the latter case at least **two** different
pairs $(j,t)$ work. Undoing the scaling and choosing the sign
of the half-difference so its leading coefficient is positive,
the two highest pure coefficients in that half-difference are
$$
                    |t|^{-1},\qquad \operatorname{sgn}(t)j/t^2 .
$$
They distinguish the limiting solutions even after exchanging the
last factors. Indeed the leading terms before unscaling are
$l^3+j l^2$, and a negative scale uses the reflection of §1.
The distinction persists during the ordinary-variable lift.

By the implicit function theorem the simple solutions lift to
ordinary real programs with nonzero guards on a whole neighborhood
of the normalized target and the multiplication table.
At each sufficiently small nonzero perturbation one can freeze
the preliminary basis scale and solve the same seven equations
including the unknown positive $t$ for every nearby target.
The readout calculation and the two true product pivots in
[§2 of the construction](NEGATIVE-A-32.md) then give a smooth
right inverse, with the two half-differences still distinct for $D<0$.
None of the arguments substitutes a different number of products.

## 6. Volume and verification

The six labels are free for $p_6\ne0$. The omitted directions lie
in a proper polynomial zero set after clearing denominators.
The directional assertion gives density one by integrating over the
unit ball. To obtain a power rate, take the closure of the possible
missing unit directions at each radius in the unit sphere. Their
maximal distance to the algebraic exceptional set tends to zero by
compactness and the neighborhood assertion. This distance is a
one-variable semialgebraic function (zero on empty sections), hence
$O(r^\beta)$ for some $\beta>0$. The volume of a width-$u$ neighborhood
on the sphere of a proper algebraic direction set is $O(u)$ by the
usual algebraic tube bound. Integrating in radius gives the claim.
It suffices here to apply this argument to the regular A programs
with the displayed open guards and full rank, a semialgebraic set.
The analytic change between leading coefficient, translation and
centered monic coefficients and the full space is nonsingular
and preserves the local volume estimate up to constants.

Run `python -B square_constant32.py` in this directory with
SymPy and python-flint and assertions enabled.
The [replay](square-constant32-replay.txt) checks the two pivot
regions, the crossing and the endpoint calculations.
The [independent calculation](SQUARE-SIGNED-32-AUDIT.md) starts
with a bivariate form of the equations, uses linear subresultants
for the finite signs, and also verifies the signed count at $D=0$.
This is an ordinary mathematical proof with exact computer-assisted
algebra. Ambient density one at these centers does not settle
density on the whole coefficient space.
