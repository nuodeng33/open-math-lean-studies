# A compact exchange component at a fixed real output of degree 44

Work in the centered monic slice, with all 43 coefficients of
degrees $0,\ldots,42$ prescribed. Use the weak pencils and
unordered real product markings of [MARKED-CURVE](MARKED-CURVE.md). A positive
marking means an actual pair of real inputs. A negative marking
means a pair of nonreal conjugate inputs with a real product.

**Theorem.** There is a nonempty Euclidean open set of targets
$Y$ with the following properties. For each **fixed** $Y$
in this set there is a compact circle component of the positive
marking curve.

* The two inputs of the marked product exchange on traversing
  the circle. The underlying weak data are embedded along it.
* No pencil on this circle has a second positive position,
  including the degree-20 position at infinity.
* Exactly one point of the circle has a negative marking at
  a different position. Exactly one point has a negative
  marking at the same position. Both intersections are
  transverse. Counts ignore the order of an input pair.

In particular one can choose the target outside any prescribed
proper algebraic exceptional set.
It rules out deducing a second split direction from an exchange
component alone, even with the entire target fixed. It does not
exclude other components giving genuine seven-product solutions
for the same $Y$, and yields no open hole for seven products.

[NORMAL-EXCLUSION](NORMAL-EXCLUSION.md) gives a stronger exclusion in a
fixed neighborhood of the limiting weak point, allowing all real
markings. The other real tail in [ONE-DIRECTION](ONE-DIRECTION.md)
is still present for the same targets.

The proof is independent of the [varying-target example](EXCHANGE-LOOP.md).
It uses one interval verification of an exact three-dimensional
quotient of a tangent space, followed by an analytic deformation
of a full circle. None of the global exclusions on the circle
uses sampling.

## 1. The chart and square equation

Let
$$
 \begin{split}
 L&=X^4+dX^2+eX,\quad
 H=X^8+\sum_{i=6,5,4,3,2,1}h_i X^i,\quad T=HL,\\
 V&=(T,H,X^4,X^2,X,1),\qquad {\cal V}=\langle V\rangle,\\
 {\cal B}&=(H^2,HX^2,HX,LX^2,LX,X^3),\\
 U&=h_6-2d,\quad V_1=h_5-2e,\quad
 W=h_3-h_6e-h_5d+2de .
 \end{split}
$$
Write brackets for linear combinations in an indicated list.
When $W\ne0$, the classes of $T^2,\ T(H,L,X^2,X)$
and $\mathcal B$ are a basis of ${\cal V}^2/{\cal V}$
by [PENCIL-44](PENCIL-44.md) §§1 and 3. This prefix can always be
built over the reals by [SEVEN-FLAG §2](SEVEN-FLAG.md). For $Z=[(a,b,c,f)]_{(H,L,X^2,X)}$,
its square modulo the old space has six coordinates
$$
 q_z(a,b,c,f)=(a^2,2ac,2af,2bc-Ub^2,2bf-V_1 b^2,2cf-W b^2).       \tag{1}
$$
Indeed $L^2\equiv-ULX^2-V_1LX-WX^3\bmod{\cal V}$
and $HL$ is old. Here $z$ will denote the parameters other
than the marked input difference.

Use the 40 coordinates $z$, in this order:
$$
 (d,e,h_6,h_5,h_4,h_3,h_2,h_1,\quad
    m[4],r[3],K[6],\beta,u[6],v[6],w[6]).
$$
Write
$$
 \begin{split}
 P&=T+[m]_{(H,X^4,X^2,X)},\qquad
 R=H+[r]_{(X^4,X^2,X)},\\
 G&=PR-[K]_{\cal B}/4+[v]_V,\\
 F&=P^2-[q_z(n)]_{\cal B}/4+\beta G+[u]_V,\\
 {\cal Y}(z,n)&=FG+[w]_V .
 \end{split}                                                       \tag{2}
$$
The output is viewed as a vector of 43 coefficients. The
additional four-vector $n$ gives the difference of the actual
inputs $P\pm[n]_{(H,L,X^2,X)}/2$, as old terms are free.
This is a full chart at finite positions: the position is
$-\beta$, the four $T$-cross entries of that product give
$P$, and those of $G$ give $R$. The six lower coordinates
of $G$ then give $K$, leaving three independent old readouts.
Using $X^4$ in place of $L$ in the lists of (2) is an
invertible triangular coordinate choice.

Let $\hat R$ be the coordinates of $R$ on
$(H,L,X^2,X)$. The square test at a relative position $t$
of $F-\beta G+tG$ is
$$
               q_z(Z)=q_z(n)+tK+t^2q_z(\hat R).                  \tag{3}
$$
This follows by subtracting the product class from
$(P+tR/2)^2$ and multiplying by four. The negative test
replaces the left side by $-q_z(Z)$.
At infinity a product for $G$ must be of degrees 12 and 8.
The $T$-cross terms force its second factor modulo constants
to be $R$, so a product is possible precisely when
$K\in\operatorname{im}Dq_z|_{\hat R}$. This last equivalence
uses the polarization of (1) and the availability of all
shifts of the first factor in $\langle H,L,X^2,X\rangle$.

## 2. A prescribed tangent quotient at a repeated input

Fix
$$
 H=X^8+X^6+X^3,\quad L=X^4,\quad R=H+X^2,\qquad
                         K=(-3,-8,0,1,-2,1) .
$$
Consequently $(U,V_1,W)=(1,0,1)$. Write $q$ for (1)
at these constants. Define
$$
 {\cal L}(p,r_1,r_2,x,y,z_3)=
            (z_3-x-2r_2,\quad r_1-2p+x+r_2-y/2,\quad p/3-y/2).
$$
Its kernel has basis
$$
       K,\qquad J_1=(0,-1,0,1,0,1),\qquad J_2=(0,-1,1,0,0,2).
$$

**Tangent lemma.** There is a real $z_*$ at these fixed choices
such that
$$
 \begin{split}
 J&=D_z{\cal Y}(z_*,0)\text{ has rank }40,\\
 B\xi&=G_*[\xi]_{\cal B},\qquad
        B\xi\in\operatorname{im}J\quad\Longleftrightarrow\quad
        {\cal L}\xi=0 .                                           \tag{4}
 \end{split}
$$
In this formula $G_*=G(z_*)$ and $B\xi$ is read in the
43 output rows.

First, $BK$ belongs to the image identically at $n=0$.
Indeed $G^2$ and $G{\cal V}$ come from $\beta,u$.
Changing $P$ infinitesimally by $R$, and compensating
$R^2$ in $G$ by variations of $K,v$, gives $2GPR$.
Such compensation is possible by (1). Use
$[K]_{\cal B}=4(PR+[v]_V-G)$.
For the other columns put
$$
   T_0=[J,\ B e_2,\ B e_5,\ B e_6],\qquad
   D_0=[B J_1,\ B J_2] ,
$$
using one-based standard vectors of the six-space.
It suffices to make $T_0$ invertible and the last three rows
of $T_0^{-1}D_0$ zero. Indeed the induced map to the
three-dimensional cokernel then has rank three and the stated
kernel.

Run [fixed_exchange.py](fixed_exchange.py) using python-flint with assertions
enabled. The following details specify the exact existence
argument. In the zero-based parameter list $z$, vary only
positions $(11,8,26,22,9,28)$ about the seed in the script.
All other entries are the exact displayed integers or decimal
rationals, enclosed by the script. In particular the prescribed
$H,L,R,K$ stay fixed at the center of the normal form.
The 40 derivative columns still use **all** $z$ variables.

Let $f$ be the above six inverse entries in row-major order.
Every derivative of an output in a single variable is obtained
by
$$
             f'(0)=(8(f(1)-f(-1))-(f(2)-f(-2)))/12
$$
applied to the corresponding polynomial, not to a matrix inverse.
This is exact through degree four. In (2) at zero input difference
$P,R$ have degree at most one separately in a prefix coordinate,
$G,F$ at most two, the output at most four. The bound four is
also valid in the remaining individual coordinates, and for the
entries of $J$ and $B$ separately in any of the six varied
variables. The outer derivative of the matrix expression is
$$
        \partial(T_0^{-1}D_0)=
          T_0^{-1}(\partial D_0-(\partial T_0)T_0^{-1}D_0).
$$
All arithmetic uses Arb enclosures. Four point Newton steps
rounded to the dyadic grid of denominator $2^{260}$ merely
supply a center $z_c$. With the midpoint matrix $A$ of an
inverse derivative there, the checks on the closed six-cube
of radius $2^{-160}$ give
$$
 \|A f(z_c)\|_\infty<2^{-210},\qquad
 \|I-A Df\|_\infty<2^{-30},\qquad
 \|T_0^{-1}\|_\infty<2^{14}.
$$
In particular the matrix inverse exists throughout the cube.
The map subtracting $Af$ sends this cube strictly into itself
and contracts. The second bound implies that $A$ is invertible.
Its fixed point proves (4).

[fixed_exchange_dual.py](fixed_exchange_dual.py) checks the 43-by-45
augmented matrix and its six partial derivatives at the rational
seed using independent dual-number arithmetic. It compares all
13,545 exact rational values against the two rational endpoints of
each enclosure. This cross-check concerns the seed. The box proof
above gives existence. [Local replay](fixed-exchange-replay.txt).

## 3. An entire component on one output

Let $n_0=(0,1,0,-1)$. We prescribe
$$
      Y_*={\cal Y}(z_*,0),\qquad
      Y=Y_*+\epsilon^2\{-B q(n_0)/4+\delta\},\quad \epsilon>0,     \tag{5}
$$
where $\delta$ is an arbitrary small real vector of length 43.
Take $z=z_*+\epsilon^2 h,\ n=\epsilon N$, and divide
${\cal Y}(z,n)-Y$ by $\epsilon^2$. The divided equation is
polynomial, with limiting left side
$$
                  Jh-B(q(N)-q(n_0))/4-\delta .                    \tag{6}
$$
At $\delta=0$, solvability in the 40 entries of $h$ is
equivalent by (4) to
$$
                     {\cal L}q(N)=(0,0,1).
$$
One entire solution circle is
$$
 a=\sqrt3\cos\theta,\quad b=\sin\theta,\qquad N=(a,b,a,-b).
$$
To see regularity use the three extra unknowns
$$
              N=(l a,l b,l a+d',-l b+e').
$$
At $(l,d',e')=(1,0,0)$ the derivative of the first two
entries of ${\cal L}q(N)$ in $d',e'$ has determinant
$4(a^2-ab+b^2)>0$. These two entries vanish along variation
of $l$ alone, and the last entry along that variation is
$l^2$. Thus (6) is invertible in $(h,l,d',e')$,
using (4). The extra angular coordinate is a genuine local
coordinate because the first two entries of $N$ give the
ordinary polar parametrization after a fixed linear rescaling.

The parameter-dependent implicit function theorem and compactness
give a single analytic family around the entire circle for
all small $\epsilon,\delta$. To justify the gluing, the
limiting $h$ is unique at every angle by injectivity of $J$.
On a uniform small tubular neighborhood of these limiting points
the derivatives in the 43 unknowns differ, after preconditioning
by the limiting inverses, from the identity by less than $1/2$.
Hence the local solutions are unique there and agree on overlaps.
The change $\theta\mapsto\theta+\pi$ keeps $h,l$ fixed
and negates $d',e'$ by this uniqueness. It negates the
ordered difference $n$. With $l>0$, distinct angles modulo
$\pi$ cannot have identical unordered differences. This gives
an embedded circle on the unordered marking curve. It is open
there by the same local inversion and closed by compactness,
hence a connected component. For each sufficiently small fixed
positive $\epsilon$, varying $\delta$ gives the required
open set of actual targets. No coefficient is omitted in (5).

## 4. The limiting second-position problem

At $t=\epsilon^2 s$ write $Z=\epsilon Z_1$.
The limiting equation for (3) is
$$
 q(A,B',C,D)=S(s):=q(a,b,a,-b)+sK
   =(p,2(p-s),-2ab,2ab-b^2+s,-2b^2-2s,-2ab-b^2+s),
 \qquad p=a^2-3s.                                                 \tag{7}
$$
Here $B'$ is an input coefficient. A negative square can be
tested by taking all four entries on the left to be purely
imaginary, equivalently by changing the sign of $q$ on real
inputs.

At $s=0,\ a\ne0$ the positive square is unique up to sign:
take $A=a$, then $C=a,\ D=-b$; use the fifth row for
$B'$ if $b\ne0$, or the last two and fourth if $b=0$.
At $a=0$ we have $b^2=1$. The lower rows give
$B'D=-1,\ C(B'-D)=0$, hence $C=0,\ (B')^2=1$.
This also gives the unique positive marking up to sign.

### Positive positions other than zero

For $s\ne0$ one needs $p>0$, since $p=0$ would make
the second entry $-2s\ne0$ impossible. If $b=0$ then
$D=0$ contradicts the fifth entry. If $a=0$ then
$D=0$ forces $s=-1$, with $C\ne0$ and $B'=0$
by the difference of the fourth and sixth rows, contradicting
the fourth.

When $ab\ne0$ put $P_0=1-s/p,\ k=ab/p$.
The first three entries and the difference of the fourth and
sixth give
$$
  A^2=p,\quad C=AP_0,\qquad D=-ab/A,\qquad
  C(B'-D)=2ab,\qquad B'=(ab/A)(2/P_0-1).                          \tag{8}
$$
In particular $P_0\ne0$. Substituting into the sixth entry
minus half the fifth and canceling $s$ gives
$$
                    2=2k-2k^2(2-P_0)/P_0^2 .                     \tag{9}
$$
For $s>0$, $B'D=-b^2-s<0$ gives $2/P_0-1>0$, so
$0<P_0<1$. For $s<0$, $p>3|s|$ gives $1<P_0<4/3$.
Thus $(2-P_0)/P_0^2\ge3/8$, making the right side at most
$4/3$. There is no second positive solution.

Moreover the four lift columns and the $s$ column are
independent at every marked root. For $ab\ne0$ the eliminations
(8) are smooth, and before canceling $s$ in (9) the remaining
test has nonzero derivative $2-2k+2k^2$ up to sign.
For $b=0$ the fifth row has zero lift derivative but position
derivative $-2$, while the lift has rank four by its first
three rows and the fourth. For $a=0$ the first row detects
the position by its derivative $-3$. The lower three entries
have rank three in $B',C,D$ at the mark, and the third row
detects $A$.

### Negative positions

At $s=0$, only $a=0$ can give a negative square. Here
the positive lift of $-S(0)$ has $B'D=1$,
$C(B'-D)=0,\ 2B'C-(B')^2=1$, giving just
$(0,1,1,1)$ up to sign. The last three entries have
independent derivatives in $B',C,D$. The remaining column
in the first three rows is proportional to $(0,1,1)$.
At $\theta=\pi/2,s=0$ the derivatives of the first three
entries of $S$ in $\theta,s$ are
$(0,0,2\sqrt3),(-3,-8,0)$, which together with that column
give rank three. Thus this negative intersection is transverse.

At $s\ne0$ a negative square requires $p<0,\ s>0,\ ab\ne0$.
Use (8) with $A=i\sqrt{-p}$, which gives purely imaginary
entries. Put $u=-p,\ r=s/u,\ D_0=b^2/u,\ k=-ab/u$.
Now $P_0=1+r$, and the fifth row becomes
$$
                 D_0+r=k^2(r-1)/(1+r).
$$
It requires $r>1$. Substituting (9) gives
$D_0=1-k(1+r)>0$. Also $k^2/D_0=a^2/u=3r-1$.
Thus the remaining equations are
$$
 \begin{split}
 P_1&=(r-1)k^2+(1+r)^2(k-1)=0,\\
 P_2&=(3r-1)(1-k(1+r))-k^2=0.                                    \tag{10}
 \end{split}
$$
Conversely, at $r>1,D_0>0$ recover the unique angle modulo
$\pi$ from $a/b=-k/D_0,\ a^2/3+b^2=1$, then
$u=b^2/D_0,\ s=ru$. These are smooth eliminations in both
directions. In particular, one may introduce $D_0,r,k$ as
coordinates subject to $(3r-1)D_0-k^2=0$. The fifth row
after (9) solves linearly for $D_0$, giving (10).

For $r>1$ the two roots of $P_1$ in $k$ are distinct
and have opposite signs. The positive one exceeds $1/(1+r)$
by substitution, so it is inadmissible. On the negative root,
$(3r-1)-k^2/D_0$ is negative near $1^+$, where
$k\to-\infty$, and positive for large $r$, where
$k\sim-r$ and $D_0\sim r^2$. Thus there is a solution.
For uniqueness use
$$
 \operatorname{Res}_k(P_1,P_2)=-r^2 f(r-1),\qquad
 f(x)=9x^5+54x^4+104x^3+44x^2-32x-48 .
$$
The single sign change gives at most one positive root of $f$
counting multiplicities. Thus the solution is unique and simple:
the resultant is a nonzero leading factor times the product
of $P_2$ on the two simple roots of $P_1$ near this $r$.
By the invertible eliminations the six real equations with the
negative sign are transverse in the four lift variables,
$\theta$, and $s$. The exact normal matrix, determinant,
substitution (8)–(9) and resultant are checked independently
in [fixed_exchange_symbolic.py](fixed_exchange_symbolic.py) with SymPy.

## 5. No extra positions appear in the deformation

We give a compactness argument since working at a fixed $s$
alone would not address the original pencil. In a sequence
$\epsilon\to0,\ \delta\to0$ from §3, take a convergent
subsequence of angles and projective positions. At all scales
below divide (3) by a positive scalar and divide the input
vector by its square root. The following observation applies
to the resulting bounded right hand sides with either sign.

If $|B'|\to\infty$, the fourth and fifth entries in (1)
force $C/B'\to1/2,\ D/B'\to0$ as the structure constants
tend to $(1,0,1)$. This contradicts the sixth entry divided
by $(B')^2$. Thus $B'$ is bounded, and the first entry
bounds $A$. If $C$ is unbounded, the equations force
$A,B',D=O(1/C)$ and entries one, three and five have zero
limit. If $D$ is unbounded, entries one, two and four have
zero limit instead. Hence it suffices to check these two
triples at each scale.

* When $t/\epsilon^2$ is bounded, divide by $\epsilon^2$.
  The limiting right side is (7). At $p=0,\ s\ne0$
  the second entry is $-2s\ne0$, and since $s>0$
  the fifth is strictly negative. At $p=s=0$ the fourth
  and fifth entries are $-1,-2$. Thus no lift escapes.
  For the positive sign the only limits are the marked
  roots. The rank-five test in §4 yields local uniqueness
  of the already prescribed solution by the implicit function
  theorem applied to five rows, treating the angle as a parameter.
  For the negative sign both intersections persist by the full
  rank-six test. The coincident one stays exactly at $t=0$:
  at $\theta=\pi/2$ the first entry of $N$ remains zero,
  and the last three entries admit the nearby negative lift
  with first entry zero by their rank-three test. The other
  negative intersection has a distinct position.
* If $|t|/\epsilon^2\to\infty$ while $t\to0$, divide by
  $|t|$. The right side tends to $\pm K$. The first entry
  is nonzero, the third zero and the fifth nonzero, impossible
  for either sign and excluding both escaping triples.
* If $t$ tends to a finite nonzero value, the limiting
  right side is $tK+t^2q(\hat R)$, with
  $\hat R=(1,0,1,0)$. The same three entries exclude a lift
  unless $t=3$. There the second and fifth entries are both
  nonzero and the first is zero, again impossible without
  either escaping triple.
* If $|t|\to\infty$, divide by $t^2$.
  At reciprocal position zero the equation has just the
  positive solutions $\pm\hat R$, by the same test as for
  the mark with $b=0$. These are prescribed formal solutions
  in the reciprocal chart throughout the perturbation.
  The four lift columns have rank four and the fifth row
  detects the position derivative $K_5=-2$, with one-based
  indices. Local uniqueness excludes any nonzero reciprocal
  position nearby. This same independence excludes an actual
  product at infinity by the final test of §1.

This proves the asserted stability for all sufficiently small
$\epsilon>0$ and $\delta$. The two negative intersections
are counted modulo $\theta\mapsto\theta+\pi$ and modulo
the sign of their own input difference. A double positive
marking over identical weak data is impossible by the
different-position and coincident-position exclusions.
The projection of our circle to the weak data is also immersive.
Indeed a vertical infinitesimal marking would solve the
rank-five linearized equation of (3) in the lift variables and
the position. The same rank persists from §4 for
$\epsilon\ne0$ after rescaling. Thus the compact circle
is embedded there. This proves the theorem.
