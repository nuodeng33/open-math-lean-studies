# A factor-exchange circle with only a negative second square

This example concerns real degree-44 **pencils with varying output**.
It disproves a possible shortcut from factor exchange to a second
split direction. The loop obstructs a deduction from the [sign change of the
second-position polynomial](SECOND-POSITION.md) alone.
It gives no unattainable target. [Exact verification](exchange-loop-replay.txt). The fixed-target
restriction is addressed in §5. The stronger
[fixed-target construction](FIXED-EXCHANGE.md) now gives a whole
exchange component over a single target, stable under perturbations
of all coefficients.

## 1. The circle

Use the notation of [PENCIL-44](PENCIL-44.md), in the frame
$$
  L=X^4,\qquad H=X^8+X^6+X^3,\qquad T=HL,\qquad
  \mathcal U=\langle1,X,X^2,L,H,T\rangle .
$$
The three structure constants $(U,V_1,W)$ are $(1,0,1)$.
For $Z=A H+B L+C X^2+D X$ its square modulo $\mathcal U$,
in the order $H^2,HX^2,HX,LX^2,LX,X^3$, has coordinates
$$
             q(A,B,C,D)=(A^2,2AC,2AD,2BC-B^2,2BD,2CD-B^2).
$$
Let $a=\cos\theta,\ b=\sin\theta$, and work modulo $\pi$
after forgetting the order of the two inputs. Take
$$
 n=(a,b,a,-b),\qquad R=(1,0,1,0),\qquad K=(-3,-8,0,1,-2,1).
$$
Thus $n(\theta+\pi)=-n(\theta)$. In polynomial expressions
$n,R$ refer to the corresponding four-term vectors, and
$\langle K\rangle$ uses the six-term basis above. Put
$$
 A_*=(T+n/2)(T-n/2),\qquad G_*=TR-\langle K\rangle/4 .
$$
This is an actual loop of weak pencils of the specified prefix.
It is embedded even after retaining only the pencil modulo the old
space: the degree-20 direction is fixed and the coefficients of
$H^2,HX$ in $A_*-T^2$ recover $a^2,ab$, which describe
the circle injectively and immersively. Indeed two different
$A_*$ cannot differ by a nonzero multiple of the degree-20
direction.

At the position $A_*+tG_*$, the test for a split degree-24
product is the following equation for a real four-vector:
$$
 q(A,B,C,D)=S(t)=q(n)+tK+t^2q(R)
   =(p,2(p-t),-2ab,2ab-b^2+t,-2b^2-2t,-2ab-b^2+t),
 \qquad p=a^2-3t+t^2.                                              \tag{1}
$$
Indeed the two inputs would be $T+(tR\pm Z)/2$.
A **negative square** means instead $S(t)=-q(Z')$ with
$Z'$ real. This gives a conjugate pair by $Z=iZ'$.
We prove three assertions.

* The marked product at $t=0$ exchanges its inputs during a
  circuit of the loop. It is the only split direction, for every
  $\theta$, including the position at infinity.
* Across the whole circle there is exactly one different position
  with a negative square, counted without ordering. It is a simple
  intersection. There is also one negative square at a coincident
  position, also transverse.
* Absence of a second real split direction persists under all
  sufficiently small uniform perturbations in the marked pencil
  parameters, retaining the marking. No genericity hypotheses on
  the example are required.

## 2. No other real product

When $t=0$ and $a\ne0$ take $A=a$ up to the overall sign.
Then $C=a,\ D=-b$, and either the fifth or the fourth entry
and the last entry determine $B=b$. For $a=0$ the last
three entries are $(-1,-2,-1)$. They give $BD=-1$ and
$C(B-D)=0$, hence $C=0,\ B^2=1$. Thus the unordered
real marking is unique also there.

Now let $t\ne0$. A real split requires $p>0$, since $p=0$
would force the nonzero second entry $-2t$ to vanish.
If $b=0$, then $D=0$ contradicts the fifth entry. If $a=0$,
then $D=0$ gives $t=-1$. In that case $C\ne0$ and
$C(B-D)=2ab=0$ force $B=0$, contradicting the fourth entry.

For $ab\ne0$ define $P=1-t/p$. The second and third
entries and the difference of the fourth and sixth give
$$
       C=AP,\qquad D=-ab/A,\qquad
       C(B-D)=2ab,\qquad B=(ab/A)(2/P-1).
$$
In particular $P\ne0$.
The last entry minus half the fifth gives
$$
           2=2k-2k^2(2-P)/P^2,\qquad k=ab/p .                    \tag{2}
$$
Indeed subtract $-2ab$ on both sides before dividing by $t$.
For $t>0$, $BD=-b^2-t<0$ implies $2/P-1>0$, hence
$0<P<1$. For $t<0$, $p>3|t|$ gives $1<P<4/3$.
On both intervals $(2-P)/P^2\ge3/8$, so the right side of
(2) is at most $4/3$.

The degree-20 direction at infinity would require a product
$(T+Z)R$ modulo $\mathcal U$. The $T$-cross basis forces
the indicated second factor. Thus the polarization of $q$ at
$R$ would have to give $-K/4$ from $Z$. Its fifth entry
is identically zero, whereas $K_5=-2$ with one-based indexing.
This excludes infinity.

## 3. The negative positions

At $t=0$ only $a=0$ is possible. Then
$-S(0)$ has last three entries $(1,2,1)$, requiring
$BD=1,\ C(B-D)=0,\ 2BC-B^2=1$. This uniquely gives
$Z'=(0,1,1,1)$ up to sign. The derivative of the last three
square entries in $B,C,D$ has rank three there, for example by
using $BD,\ C(B-D),\ 2BC-B^2$. The remaining column in the
first three entries is proportional to $(0,1,1)$.
At $\theta=\pi/2,t=0$ the two derivatives of $S$ in those
entries are $(0,0,2)$ and $(-3,-8,0)$. The intersection
is therefore transverse.

For a different position one needs $p<0$, so $t>0$.
Also $ab\ne0$ by the fifth entry. Use the same solution
formulas as in §2 with $A=i\sqrt{-p}$.
All four entries are purely imaginary and the equations are
equivalent to real equations after this choice of sign.
Put $u=-p>0,\ r=t/u,\ k=-ab/u$. Then $P=1+r$.
The fifth entry becomes
$$
          (b^2+t)/u=k^2(r-1)/(1+r),
$$
so $r>1$. By (2) we must have
$$
 \begin{split}
 P_0(r,k)&=(r-1)k^2+(1+r)^2(k-1)=0,\qquad
 D_0=b^2/u=1-k(1+r)>0,\\
 u&=D_0/(D_0^2+k^2),\\
 Q_0(r,k)&=(3r-1)D_0(D_0^2+k^2)-r^2D_0^2-k^2(D_0^2+k^2)=0.       \tag{3}
 \end{split}
$$
Here $Q_0$ is the equation $a^2/u=3r-1-r^2u$.
Conversely use $b^2=D_0u,\ a/b=-k/D_0,\ t=ru$ to recover
the unique point modulo $\pi$. The formulas reconstruct the
negative square and use no vanishing denominator in this region.

For each $r>1$, $P_0$ has one negative and one positive
simple root. The positive one exceeds $1/(1+r)$ by substitution,
so only the negative one is admissible. Along this root the
expression
$$
                     3r-1-r^2u-k^2/D_0
$$
tends to $-\infty$ as $r\downarrow1$ and is positive
for large $r$. In fact $k\to-\infty$ at the first end,
while $k\sim-r,\ D_0\sim r^2,\ u\sim1/r^2$ at the other.
This proves existence.

For uniqueness let $k_1,k_2$ be the two roots. The exact
identity
$$
         (r-1)^4 Q_0(r,k_1)Q_0(r,k_2)=-r^2 f(r)
$$
has $f$ of degree thirteen with descending coefficients
$$
  (12,84,251,325,-68,-847,-1377,-1749,-2117,-1632,-750,-830,-231,-31).
$$
See the standard-library calculation [exchange_loop.py](exchange_loop.py), which
uses reduction by $P_0$ and the root sum and product. There
is at most one positive root counted with multiplicity by the
single sign change. Hence the admissible root is unique and
simple. This also proves transversality: the first three entries
of (1) and $C(B-D)=2ab$ have nonzero successive pivots in
$A,C,D,B$. Equations (2) and the fifth entry reduce to (3)
by invertible elimination. More explicitly one may introduce
$u,r,k,D_0$ by definition, recover $a/b,b^2,t$ as above,
and use $a^2+b^2=1$ to solve for $u$. The fifth entry after
using $P_0$ solves for $D_0$. The remaining $P_0,Q_0$
have independent derivatives at the solution.

## 4. Robustness

Suppose otherwise that there are arbitrarily nearby marked
pencils with second split directions. Take limiting circle and
projective position parameters. In the reciprocal chart at
infinity use $q(R)+t^{-1}K+t^{-2}q(n)$ and scale the
difference vector by $1/t$; for finite positions use (1).
For a bounded right hand side of the square test the entries
$B$ are bounded. Indeed otherwise the fourth and fifth entries
give $C/B\to1/2,\ D/B\to0$, in contradiction with the sixth
entry divided by $B^2$. This argument also works under
perturbation of the three structure constants. The first entry
bounds $A$. An unbounded $C$ forces $A,B,D=O(1/C)$
and hence the first, third and fifth entries to tend to zero.
An unbounded $D$ similarly forces the first, second and fourth
to tend to zero. These triples never vanish together at the
corresponding limiting parameters. Indeed at $p=0,\ t\ne0$
the second entry is $-2t$, $t>0$ and the fifth entry is
strictly negative. At $p=t=0$ the fourth and fifth entries
are $-1,-2$. At infinity the normalized first entry is one.
Thus lifts stay bounded.

The only remaining possibilities are mergers with the marked
root or the formal square at infinity. At $t=0,\ ab\ne0$
the first three entries and $C(B-D)=2ab$ solve smoothly for
the lift, and the remaining test leading to (2) has a simple
zero at zero: before dividing by $t$ its derivative is
$2-2k+2k^2>0$ there. When $b=0$, the fifth entry has
zero derivative in the lift variables but derivative $-2$
in the position, and $Dq_n$ has rank four. When $a=0$
use the first entry with derivative $-3$ in the position.
Here the last three square rows have rank three in $B,C,D$
at the marked point, and the third detects $A$.
At reciprocal position zero the equation has just the two
solutions $\pm R$, with rank four in the lift variables;
the fifth row detects the position derivative $-2$.
In all cases five equations have invertible differential in
the four lift coordinates and the position. The implicit
function theorem makes the already prescribed solution locally
unique up to sign. It also precludes an actual infinite product
direction nearby by the same rank test. This proves robustness
by compactness, including at both identified ends of the circle.

## 5. Why these fixed pencils cannot keep a common output

For arbitrary varying old readouts and a scalar $\rho$, put
$$
 F=A_*+\rho G_*+u_0,\quad G=G_*+v_0,\quad Y=FG+w_0,
               \qquad u_0,v_0,w_0\in\mathcal U .
$$
These are all final monic choices using the two pencil classes.
At a fixed output the degree-40 row makes $\rho$ constant.
Only the varying part of $-n^2/4$ in the first factor and
the coefficient $v_T$ of $T$ in the second can affect rows
36 and 34. The former contributes there just as
$-a^2 H^2/4$, since the other pieces have degree at most twelve.
The latter contributes as $v_T T^3$.
Consequently row 36 would make $v_T-a^2/4$ constant,
and row 34 would then make $a^2$ constant: the coefficient
of $H^2G_*-T^3$ at 34 is one. This contradicts traversal
of the circle. The example rules out a general inference from
exchange of the marked factors alone. It leaves open the
possibility that the common-output equations force a second
split direction on a particular real inverse curve.


## 6. A circle with a common upper block

There is a stronger version in which all output coefficients of
degrees **18 through 44** are constant around the circle. The same
loop of marked half-differences works and there is still never a
second split direction. The lower outputs are not all held fixed.

Keep $L,H,T,n,R$ as before and put
$$
 4m=-\sqrt{9+4a^2},\quad x=2+2ab,\quad y=-4+2ab,\quad
 w=(m+x/4)/3,\quad M=mR+wL ,
$$

$$
                 K=(4m,2(4m-1),0,x,y,x).
$$
Use the following two monic factors with ten scalar variables
$g,p,q,r,g_0,f,f_4,f_2,f_1,f_0$.
$$
 \begin{split}
 G&=(T+M)R-\langle K\rangle/4-3wT+gH+pL+qX^2+rX+g_0,\\
 F&=(T+M)^2-n^2/4-2mG+(ab/2-g-6wm)T\\
  &\hspace{28mm}{}+fH+f_4 L+f_2 X^2+f_1 X+f_0 .
 \end{split}                                                       \tag{4}
$$
After starting at the marked position $F+2mG$, the square
test is still $q(n)+tK+t^2 q(R)$, since the terms involving
the common mean $M$ cancel by polarization. Here $q(\cdot)$
denotes the square map and the scalar $q$ in (4) is just
a coefficient.

The proof of §2 stays valid, with $p$ there now replaced by
$a^2+4mt+t^2$. For $t>0$ use $y<0$, and for $t<0$
use $4m\le-3$. The left side of (2) is now
$x-y/2=4+ab>4/3$. If $a=0,\ D=0,\ t\ne0$, the fifth
entry forces $t=2/y<0$, so the fourth entry $-1+xt$
is again nonzero. All the robustness checks of §4 still hold,
including the strict inequality testing the derivative at zero.

There is at least one distinct negative position on the circle
of (4). Indeed interpolate $4m,x,y$ linearly from the values
$-3,1,-2$ of §§1–4, keeping $K_2=2(4m-1)$ with one-based
indices. The same proof works throughout. For the negative
intersections the axis-escape tests of §4 use only vanishing of
the indicated triples, so they work equally for $-S$.
No negative position can approach infinity since $p>0$
there uniformly. The coincident negative solution at
$(\theta,t)=(\pi/2,0)$ persists and remains transverse
since $4m=-3$ there. Its local uniqueness isolates it from
every other negative solution. Thus the family of different
negative positions with their unordered lifts is compact after
removing the persistent coincident solution. Here the lift is
nonzero because $p=0,\ t\ne0$ gives the nonzero second
entry. Modulo simultaneous sign it lies in the smooth manifold
$(\mathbb R^4\setminus0)/\{\pm1\}$. The mod-two degree of
the six equations on the circle, position and four lift coordinates
is therefore invariant, using relatively compact isolating
neighborhoods and excision along the homotopy. It is one at the
start by §3, so remains nonzero. No transversality of all the
intermediate configurations is needed.

To check the common outputs let $Y=FG$.
Using $a^2=4m^2-9/4$, the rows from 42 down to 29 are
$$
 (4,0,6,4,5,12,73/16,12,47/4,7,143/8,33/4,183/16,65/4)
$$
and row 27 is $61/4$.
The other ten rows through degree 18 may be prescribed arbitrarily
and independently. First solve the eight rows
$(28,26,25,24,23,22,21,19)$ with $g_0=f_0=0$
using the columns
$(g,p,q,r,f,f_4,f_2,f_1)$.
The system is affine with determinant $9/16$.
Now hold these eight rows fixed by replacing $f_4$ by
$f_4-g_0$. The remaining two rows at $20,18$ are affine
in $g_0,f_0$ with determinant $1$ in this order.
These expansions and determinants are checked symbolically in
[exchange_upper.py](exchange_upper.py). Thus the choices are analytic around
the circle. Finally a readout from $\mathcal U$ can fix
degrees $12,8,4,2,1,0$ independently by elimination at
their pivots. This common-block result does not hold all
coefficients fixed, as would be needed for a counterexample
to an implication restricted to a single target fiber.
