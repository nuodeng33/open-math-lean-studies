# Two quartic factors in the seven-product eighth-power limit

This investigates $Q^{11}+D Q^8$ with fixed $D\ne0$ at **seven**
products. The starting point is the escape in
[EIGHTH-ESCAPE-44](EIGHTH-ESCAPE-44.md). Rescaling the two output
factors oppositely allows the second factor of the preceding chart
to grow like the reciprocal scale. The new limit has real solutions
for **every** table and every nonzero cubic readout. There is a
further obstruction at the next order.

**Result.** In the chart below, no sequence of real solutions of
(1) can have the bounded coordinates of §1 and both normalized
split discriminants bounded away from zero. The two product
positions may approach each other or infinity. This remains true
when the fourth-product denominator is ignored. Thus this rescaling
does remove the earlier nonexistence of limiting real points, but it
does not by itself give a regular lifting argument. The proof gives
a specific alternative for the next regime. Either a listed coordinate
escapes or a real split approaches a double factor. This is a
restriction on representations in one chart. It gives no open set
of unattainable degree-44 polynomials.

## 1. Coordinates

Work in $U^4=\mu Z+A U^2+B U+C$ with real bounded table entries.
Slot $4i+j$ denotes $Z^iU^j$ for $0\le j<4$. Set
$\mathcal E=\langle Z,U^2,U,1\rangle$.
For $\epsilon\to0$ of either sign take a target
$$
 Y_*=\epsilon^3 Z^{11}+Z^8+zU^3+\text{errors}\pmod{\mathcal E},
 \qquad z\longrightarrow z_0\ne0 .                              \tag{1}
$$
Slots 44 and 43 are exact. In every other active slot $4i+j$
with $i\ge1$ allow an error $O(|\epsilon|^i)$.
These include the physical ordinary directions. For $Q\ne X^4$
in the cubic-remainder normalization of
[NINTH-44](NINTH-44.md), take $Z=Q/\lambda$, $U=\sigma X$,
divide by $D\lambda^8$, and set $\epsilon=\lambda/\sqrt[3]D$.
An ordinary perturbation of size comparable to $|\lambda|^8$
with cubic remainder of that order gives (1). For $Q=X^4$,
use $Z=U^4$, $U=X/s_0$, $\lambda=s_0^4$, and ordinary
perturbations of size comparable to $s_0^{29}$. Then errors in
the lower physical slots are $O(s_0^{4i+j-3})$, which may be
larger than stated in (1). The proof below includes the weaker
bound $O(|\epsilon|^{i-3/4})$ for all active slots with $i\ge1$.
The errors here refer to the fixed quartic coordinates. No
assertion on density follows from a particular choice of scale.

Use the same prefix $H,T$ as in §1 of NINTH-44, setting
$D_i=[44-i]Y_*/\epsilon^3$ for $i=2,3,5$. At zero upper errors
write the prefix as
$$
 \begin{aligned}
 H&=Z^2+\epsilon(hU^2+vU)Z+\tfrac73\epsilon^2 hvU^3,\\
 T&=Z^3-\tfrac13\epsilon(hU^2+vU)Z^2
       -\tfrac13\epsilon^2 hv ZU^3+(bU^2+jU)Z+\epsilon kU^3 .
 \end{aligned}                                                    \tag{2}
$$
The displayed powers of $\epsilon$ in the unknowns are justified
below.

For the last two products preceding the output choose two distinct
positions $\theta_1,\theta_2$ on an affine line. Write
$$
 \sigma(\theta)=(1-\theta)s+\theta t,\qquad
 \pi(\theta)=a\theta,\qquad
 \Delta(\theta)=\sigma(\theta)^2-4\pi(\theta).
$$
Let $C_\theta,E_\theta$ be affine in $\theta$ with values in
$\langle Z,U^2,U\rangle$. At each position form
$$
 (H+P+\epsilon\alpha T)(H+Q'+\epsilon\beta T),\quad
 \alpha+\beta=\sigma,\quad \alpha\beta=\pi,\quad
 P+Q'=C_\theta,\quad \alpha Q'+\beta P=E_\theta .
$$
With positive $\Delta$ the two scalars and two affine forms exist
over the reals. The product $P Q'$ is
$$
        N(\theta)=
        \frac{\sigma C_\theta E_\theta-E_\theta^2-\pi C_\theta^2}
             {\Delta(\theta)}.                                    \tag{3}
$$
Write $N_i$ for the evaluations at $i=0,1$ of the **affine
interpolant** from the two positions. These can differ from
$N(i)$. Each product has only the one indicated multiplication.
Their two affine combinations, with independent old readouts,
give the factors
$$
 \begin{aligned}
 R_i&=C_i H+N_i+\alpha_i T+\beta_i H+L_i,\qquad L_i\in\mathcal E,\\
 F_i&=H^2+R_i+\epsilon T(\sigma(i)H+E_i)+\epsilon^2 ai T^2,\qquad i=0,1,\\
 Y&=\kappa F_0F_1+r_0T+s_1H\pmod{\mathcal E},\qquad \kappa as=1 .
 \end{aligned}                                                     \tag{4}
$$
Here $\alpha_i,\beta_i$ are readout coefficients, independent of
the two scalars at a product position. This is a direct seven-product
chart. In particular, $F_0$ has slot 20 equal to $\epsilon s$.
Making its slot 20 equal to one, as in the preceding normalization,
typically makes slot 16 diverge.

The bounded coordinates in the statement are the original five
prefix entries $(\epsilon h,b,j,\epsilon k,\epsilon v)$, the scalars
$s,t,a,\kappa$, the forms $C_i,E_i$, the readout coefficients in
(4), and the two final scalars. Require
$$
       \Delta(\theta_i)/(1+\theta_i^2)\ \ge c>0\qquad (i=1,2).      \tag{5}
$$
We justify smoothness near merged and infinite positions after
determining the limiting values of $s,t,a$.

## 2. Balancing the upper rows

For bounding the interpolant it suffices that the parameters
belong to a compact set and that (5) holds. In the affine formula
for the intercept
$(\theta_2 N(\theta_1)-\theta_1 N(\theta_2))/(\theta_2-\theta_1)$
and for the slope, clear both denominators. The numerator in each
case is divisible by $\theta_2-\theta_1$. After division its
degree in **each** position is at most two, since the numerator
of (3) has degree at most three and the denominator degree at
most two. Homogenize separately to degree two. The normalized
denominators are bounded below by (5), proving the asserted
smoothness and bounds, even at coincident projective positions.

Put
$$
 \Lambda=(s+t)/\epsilon,\qquad R=(a+st)/\epsilon .
$$
Writing $A_i=H^2+R_i$, expand the product as
$$
 \begin{aligned}
 F_0 F_1&=A_0 A_1+\epsilon T I+\epsilon^2 T J+\epsilon^3 T^2 K,\\
 I&=(sH+E_0)R_1+(tH+E_1)R_0+(E_0+E_1)H^2,\\
 J&=\Lambda H^3+T(aR_0+H(sE_1+tE_0)+E_0E_1),\\
 K&=R H^2+aT(sH+E_0).
 \end{aligned}                                                     \tag{6}
$$
The four summands have slot degrees at most $32,32,36,44$.
Slot 40 first bounds $R$. Slot 36 then bounds $\Lambda$.
Slot 32 gives $\kappa\to1$. Thus $s+t\to0$, $a+st\to0$
and $as\to1$, forcing $s\to1,t\to-1,a\to1$.

The leading pure term of $A_0A_1$ is $H^4$ with corrections
of degree at most 28 and no slot 27 from a single leading drop.
Slots 30 and 29 bound $h,v$ in (2). The divided slot 35 of
$T^2K$ has leading dependence $3k\epsilon$ at the limit of these
parameters, bounding $k$ as well. More explicitly, before writing
the coefficient of $U^3$ in $T$ as $\epsilon k$, its multiplier
is $3as$ and the other terms in that slot are $O(\epsilon)$.

Use the following names for the mixed coordinates of the forms,
in order $U^2,U$,
$$
 C_0=(x,y),\quad C_1=(X,Y'),\quad E_0=(p,q),\quad E_1=(P,Q'').
$$
Keep their four scalar $Z$ coefficients separate. At zero errors
the upper equations after division by the powers of $\epsilon$
in the middle column have the following leading parts, with the
limiting $s,t,a$ inserted.

| slots | powers | equations |
|---|---|---|
| 38, 37 | 3, 3 | $3b+p=3j+q=0$ |
| 35 | 4 | $3k+bv+jh-hq-vp=0$ |
| 34, 33 | 2, 2 | $(x,y)+(P,Q'')-(p,q)=0$ |
| 30, 29 | 1, 1 | $4(h,v)+(p,q)+(P,Q'')+(X,Y')-(x,y)=0$ |
| 26, 25 | 0, 0 | $(x,y)+(X,Y')=0$ |

All displayed divisions are exact in (6) with (2). These nine
rows and the three scalar rows at 40, 36 and 32 solve smoothly
for twelve variables at $\epsilon=0$. To see the scalar block,
use $t=-s+\epsilon\Lambda$, $a=s^2+\epsilon(R-s\Lambda)$ and
$\kappa=1/(as)$. Row 32 has leading value $1/s^3$.
At $s=1$ the remaining two scalar leading equations are
$$
 R+[Z]E_0=0,\qquad
 \Lambda+[Z]C_0+\alpha_0+[Z]E_1-[Z]E_0=0 .
$$
The other nine equations are triangular after reordering.
All bounds below apply locally and uniformly near any limiting
values of the remaining bounded coordinates.

## 3. The four cubic rows

After those twelve eliminations, divide slots 31, 27, 23 and 19
by $\epsilon^3,\epsilon^2,\epsilon,1$ respectively. Call their
left sides $\mathcal F$. Let $D_0,D_1$ here denote the cubic
constant-block entries of $N_0,N_1$ at the limiting scalar
parameters. Set $S=py+qx$. By direct multiplication the four
leading expressions form the map
$$
 \mathcal Q=\left(
 -4pq/3,\quad D_0+4pq-4S+9xy/2,\quad
 -D_0+D_1-4pq/3+S-2xy,\quad D_0+D_1-2xy\right).                 \tag{7}
$$
Every entry is bilinear between $(x,p)$ and $(y,q)$.
Formula (3) at a limiting position $\theta$, with
$d=1-2\theta$, reads
$$
 (1-8\theta+4\theta^2)((1-\theta)D_0+\theta D_1)
  =(d^2+2\theta)S-(4\theta d^2+2\theta^2)xy-2pq .                \tag{8}
$$
At infinity use the homogeneous cubic identity.

**No two nonzero axes.** If $\mathcal Q=0$, then
$pq=0$, $S=9xy/7$, $D_0=9xy/14$, $D_1=19xy/14$.
If $xy\ne0$, equation (8) forces
$$
                  88\theta^3-104\theta^2+10\theta-3=0 .
$$
This cubic has negative discriminant and its only real root
lies between $1$ and $3/2$. Throughout that interval the
limiting split discriminant $1-8\theta+4\theta^2$ is negative.
The cubic also has no root at infinity. Thus $xy=0$.
Together with $S=pq=0$ this says $(x,p)=0$ or $(y,q)=0$.
In particular on compact sets as in (5),
$$
         \|\mathcal Q\|\ge c_1\|(x,p)\|\,\|(y,q)\|                 \tag{9}
$$
for some $c_1>0$, by bilinearity and compactness on the two
unit circles.

This is a genuine restriction even though actual limiting points
exist. For example take positions $0,-1$, and take
$C_0=yU,\ C_1=-yU,\ E_0=qU,\ E_1=(q-y)U$ with $y\ne0$.
All terms from (3) are multiples of $U^2$. Old readouts give
the two limiting factors
$$
 Z^4\ \pm L Z^2+L^2/2,\qquad L=f+yU .
$$
Their product is $Z^8+L^4/4$, with cubic $z=fy^3$ modulo
$\mathcal E$. This works for every table, since the term in
$U^4$ reduces into the free readout. The scalar choices from §2
make the divided leading equations hold. Choosing $f$ gives
either sign of $z$.

## 4. Why a converging sequence must be tangent to one axis

The first-order argument needs a quantitative form of (9).
It is important here to allow arbitrary convergent sequences,
including ones with both pairs tending to zero.

After the smooth elimination of §2 at zero errors, Taylor expansion
gives
$$
 \mathcal F=\mathcal Q+\epsilon\mathcal L
       +O\big(\epsilon^2(\|(x,p)\|+\|(y,q)\|)+|\epsilon|^3\big),
 \qquad
 \|\mathcal L\|\le C_1\|(x,p)\|\,\|(y,q)\| .                       \tag{10}
$$
Here the positions and all other free coordinates are parameters
of the expansion, and may vary with $\epsilon$. The following
slot facts justify the vanishing coefficients used in (10).

* On $(x,p)=0$ set $h=b=X=P=k=0$ in (2) and §2.
  The two right factors in (3) only use $Z,U$. Thus the
  non-$T$ part $N_i+\beta_i H+L_i$ has zero slots 6 and 3.
  In the four transverse rows $38,34,30,26$, in row 35,
  and in the four cubic rows, both the constant and first
  coefficient after division vanish. This holds before
  inserting the scalar equations, so parameter derivatives
  along the axis do not change the assertion. The triangular
  inverse therefore makes the transverse entries and $k$
  vanish through first order along the axis.
* On $(y,q)=0$ use $v=j=Y'=Q''=k=0$, slots 5 and 3 of the
  non-$T$ part, and rows $37,33,29,25$ in place of the preceding
  four. A square of a $U^2$ term can reduce into the free
  readout, but creates no term at slots 5 or 3. The same
  vanishing holds. The first derivative in (10) thus vanishes
  on both axes, so the mixed derivative bound on a compact
  neighborhood gives the stated product estimate.
* At the origin of the two pairs all the transverse entries
  above are $O(\epsilon^2)$. To estimate $k$, set it temporarily
  to zero. The two mixed pairs in $C_i,E_i$ and slots 6,5 of
  the non-$T$ parts are $O(\epsilon^2)$, their slot 3 is
  $O(\epsilon^4)$ by (3) and (2). Inserting these orders in
  (6), the divided row 35 is $O(\epsilon^4)$. Its nonzero
  derivative in $k$ gives $k=O(\epsilon^4)$. With these orders
  all four divided cubic rows are $O(\epsilon^4)$, more than
  needed in (10).

For precision, all three slot facts are checked as polynomial
identities by [double_four44.py](double_four44.py). For the last
fact it replaces the indicated entries by independent indeterminates
times the specified powers and tests for all lower coefficients
in each of the four summands of (6). The estimates do not assume
any first-order regularity of a putative family of solutions.

The upper errors in (1), even with exponent $i-3/4$, perturb
the prefix in bounded coordinates by $O(|\epsilon|^{21/4})$.
Indeed this is the worst size of the three normalized upper
slots, attained at 39. Thus in the twelve equations of §2 the
perturbation is at most $O(|\epsilon|^{9/4})$ except possibly
in row 35, where it is $O(|\epsilon|^{5/4})$. The directly
prescribed row errors are smaller. At $\epsilon=0$, only
row 35 of the twelve depends on $k$. The inverse derivative
therefore changes $k$ by $O(|\epsilon|^{5/4})$ and the remaining
eleven variables by $O(|\epsilon|^{9/4})$, since their dependence
on row 35 is $O(|\epsilon|)$ in this neighborhood. More explicitly,
the eleven-row derivative in the other variables is uniformly
invertible, and its column in $k$ vanishes at zero scale.
The divided cubic rows also have zero $k$ column at zero scale.
Their total error in (10) is consequently $O(|\epsilon|^{9/4})$,
including the prescribed right sides.

Put $M=\max(\|(x,p)\|,\|(y,q)\|)$ and $m$ equal to the smaller
norm. By (9) and (10), absorbing the term $O(|\epsilon|mM)$,
$$
                   mM\le C_2(\epsilon^2 M+|\epsilon|^{9/4}).
$$
If $M\le|\epsilon|^{9/8}$ use $m\le M$. Otherwise divide by
$M$. Thus $m=O(|\epsilon|^{9/8})=o(|\epsilon|)$ in either case.
After a subsequence we may replace the smaller pair by zero
when computing any first-order coefficient in the undivided
low rows. All other bounded coordinates can still vary. The
smooth dependence proved above makes the resulting error
$o(|\epsilon|)$.

## 5. The transverse low row

There are now two cases. The following notation lists the active
and transverse terms, the active coefficients and the relevant
slots.

| active $W$ | transverse $V$ | $c_0,e_0$ | $b_*$ | transverse row $n$ |
|---|---|---|---:|---:|
| $U$ | $U^2$ | $y,q$ | $1$ | 22 |
| $U^2$ | $U$ | $x,p$ | $B$ | 21 |

Here $b_*=[V]W^2$ after reduction. The entries below use the
limits of the remaining coordinates after the subsequence in §4.
Write $\phi,\psi$ for the two constant blocks of $A_0,A_1$
at zero scale, and $\phi_V,\psi_V$ for their transverse
coefficients. By the axis restrictions on (3), both constant
blocks lie in $\langle1,U,U^2\rangle$, while the mixed
coefficients in the $Z$ and $Z^2$ blocks involve only $W$.
The $Z^2$ coefficients of $W$ are $c_0,-c_0$. The $Z^3$
blocks are pure.

The transverse projection in the $Z^4$ block and the cubic
in the $Z^2$ block give
$$
              \phi_V+\psi_V=b_*c_0^2,\qquad
                  c_0(\psi_V-\phi_V)=0 .                         \tag{11}
$$
In row $n$ the constant term vanishes identically on the
axis. Its coefficient at first order after (2) and §2 is
$$
              \psi_V-\phi_V-\frac{b_*}{3}
                        (2e_0^2-3e_0c_0+3c_0^2).                \tag{12}
$$
In row 15 the constant term also vanishes on the whole axis.
When $c_0=0$, its first-order coefficient is
$e_0(\phi_V-\psi_V)/3$. The two prescribed rows are
$o(|\epsilon|)$, so the first coefficients must vanish.
The [exact verification](double_four44.py) checks these
coefficients with arbitrary pure lower entries. Terms $r_0T$
and $s_1H$ contribute nothing to (11) or (12).

If $c_0\ne0$ and $b_*\ne0$, equations (11) and (12) contradict
positive definiteness of $2e_0^2-3e_0c_0+3c_0^2$.
If $c_0\ne0$ and $b_*=0$, (11) forces both transverse entries
to be zero. For $c_0=0$ and $e_0\ne0$, use row 15 and the
first equation of (11) to obtain the same conclusion. If
both are zero, (12) and (11) again give zero transverse entries.

In all remaining cases $\phi\psi$ has no cubic term even after
reduction. The limiting prefix has $k\epsilon=0$ and
$[3]H=0$, and reducing a term with a positive $Z$ degree
cannot supply a constant block. Thus the output has zero cubic
in that block. This contradicts $z_0\ne0$ and proves the result.

## Reproduction

Run `python -B double_four44.py` with SymPy and assertions enabled.
The [replay](double-four44-replay.txt) checks both sets of slot
identities and the exact real-root obstruction. No floating-point
scan or fit is used.
