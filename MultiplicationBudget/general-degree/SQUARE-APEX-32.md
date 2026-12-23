# Resolution of the zero endpoint and a strict fold in chart A

This note uses the six-product labels of
[SQUARE-WINDOWS-32](SQUARE-WINDOWS-32.md). Suppose a limit of
simultaneous B and C misses has
$$
    A=B=D=b=0,\qquad c>0,\quad w,y,z>0,\quad wy\ge 2x^2 .
$$
Consider the extra endpoint condition
$$
 s=w/(16y),\qquad 3/16-cs/4-xs^2/2-3zs^3=0 .                     \tag{1}
$$
It is compatible with the two misses. We examine the A equations
directly at $j=0$. Throughout $j$ is now the parameter of
[NEGATIVE-A-32](NEGATIVE-A-32.md).

Absorb the fixed positive scale $\sqrt{s}$ by writing
$$
 C=cs,\qquad M=ws^{3/2},\qquad X=xs^2,\qquad Y=ys^{5/2},
 \qquad Z=zs^3 .
$$
In particular $M=16Y$ and $48Z=3-4C-8X$. Here $X$ denotes a
scalar and the polynomial generators are $l,U$. Section 4 of
SQUARE-WINDOWS-32, applied first at $c=1/4$, gives
$$
      7/20<C<7/8,\qquad |X|<49/360,\qquad M^2<1/10 .            \tag{2}
$$
The endpoint in the new scale is $t=1$.
Write
$$
             p=3-4C-12X,\qquad q=9-8C-8X>0 .
$$

**Results.** There is a smooth graph of solutions in the closure
of A through this endpoint, with $j$ as coordinate and the last
label written as $Z(j)$.

* If $pq\ne6M^2$, every sufficiently near tuple of center and
  direction labels lies in this local graph after solving for $j$.
  For each nearby center and fixed other five direction labels,
  at most two nearby values of the last label need be excluded
  for regular exact A lifting. Every such regular direction has
  a neighborhood with a uniform two-sided punctured radial interval.
* If $pq=6M^2$, then $Z'(0)=0$, $Z''(0)<0$. With the other labels
  fixed at their endpoint values, each sufficiently close strictly
  smaller last label gives two regular A parameters, one on either
  side of zero. There is no solution on this local graph for a
  strictly larger last label sufficiently close to the endpoint.
  This one-sided assertion is local to the graph.
* At such a fold the simultaneous B and C miss hypothesis forces
  $X>12Z/7$ and $C<3/4$. The exact example in §4 shows that a
  fold can persist in the B and C gap.

## 1. A graph made from the original rows

Use (4) of NEGATIVE-A-32 with $V$ for its gate coordinate A.
Use $U^4=0$ and the square and remainder of SQUARE-ZERO-32 at
variable scale t with the new labels. At the stated endpoint the
two expressions are
$$
 S=l^4+U^3(3l^2/2+Ct^2),\qquad
 R=U^3(Mt^3l^3+Xt^4l^2+Yt^5l+Zt^6).
$$
For the continuation one can vary all the original center and
direction labels. Consider exactly the following rows, in this order:
$$
 \pi_9,\quad\pi_{10},\quad WA_*-VB_*,\quad (R_0)_{11},\quad
 2WA_*-nP_*,\quad\pi_7,\quad VU_*-nA_* .                          \tag{3}
$$
The last row uses the nonzero gate variable $V$ as pivot.

At $j=g=W=0,\ V=-3f^2/2$ the first three rows vanish.
The remaining four are
$$
 \begin{aligned}
  &-Ct^2-3df+Xt^4-3/8,\qquad (-8f^3+Mt^3)/16,\\
  &(-f^3+2Yt^5)/2,\qquad -3f^2(Ct^2+2df+4Zt^6)/8 .
 \end{aligned}
$$
Consequently a solution at $t=1$ is given by
$$
 f^3=M/8,\qquad fd=(X-C-3/8)/3 .
$$
Here $f>0$. The values of $(n,P_*,A_*,B_*,U_*)$ are
$(0,1/8,0,0,0)$, and $T=4(X-C)\ne0$ by (2). The
[exact check](square_apex32.py) verifies that the determinant of
the first six rows in $(g,f,W,d,V,t)$ is $27f^9/4$.
The last label has slope $Vt^6$ in the last row and is absent
from the preceding six. The full determinant in those six
variables followed by Z is $-81f^{11}/8$. This proves the graph
assertion by the ordinary implicit function theorem.

## 2. Lifting and the first derivative

Near the point $VP_*\ne0$. Define
$$
                         \lambda=A_*/(VP_*).
$$
Equations (3) give
$$
  (A_*,B_*,U_*)=\lambda P_*(V,W,n),\qquad n=2VW\lambda .
$$
At $W\lambda\ne0$ these are the reconstruction equations in
NEGATIVE-A-32 §2. Both product guards in (6) of that note tend
to $T\ne0$, so remain nonzero throughout a sufficiently small
neighborhood. A simple solution in the seven unknowns including
$t$ gives a regular genuine program after the physical lift of §1
there. The proof uses the local real coordinates near $t=1$ and
allows either sign of $j$.

The implicit derivatives along the graph at $j=0$ are
$$
               W'=-3f,\qquad \lambda'=8,\qquad
               Z'=\frac{pq-6M^2}{192f^3}.                        \tag{4}
$$
Thus in a small product neighborhood the first two functions
remain strictly monotone in j. If $Z'\ne0$ at the base then
$Z(j)$ also remains strictly monotone. This gives the claimed
two possible exceptional values and the seven-row pivot at all
other near directions. All nearby physical data also have
solutions of (3) by the implicit function theorem with Z now
a specified label. Uppers are restored by the normalization in
NEGATIVE-A-32. At a zero of either factor $W,\lambda$ the nearby
implicit solution still gives membership in the same-degree
closure by [the rank calculation](../degree32/function-field-abc/DIRECT-MF-19/H-RANK.md),
since $V\ne0$. Equivalently, perturb the last label along this
graph to avoid both zeros, also for nearby physical tables.
These perturbations can be made in the actual cubic remainder
coefficient, a free direction coordinate.

## 3. Curvature at the remaining critical values

When $pq=6M^2$, a second implicit differentiation gives
$$
 \frac{Z''(0)}2 =
 -\frac{704C^2+3712CX-2400C+3776X^2-3984X+1971}{48q}.
                                                                    \tag{5}
$$
The numerator as a quadratic in X has discriminant
$12288(256C^2+543C-1131)<0$ by (2). Hence the stationary point
is a strict nondegenerate maximum. For each sufficiently close
lower Z the two resulting values of j are nonzero with $Z'\ne0$.
Both $W$ and $\lambda$ are nonzero there by (4), so the two
choices lift regularly. They are counted here as two parameters
of (3), without counting equivalence classes of programs.

For details of the computation, let $F$ denote the seven rows,
$D$ their derivative in $(g,f,W,d,V,t,Z)$ and $v=-D^{-1}F_j$ at
the endpoint. The coefficient of $j^2$ is the last component of
$-D^{-1}D^2F[(1,v),(1,v)]/2$, with the Hessian taken in all
eight variables. The replay simplifies it using $384f^6=pq$.

## 4. The two opposite window tests

At a fold, set $u=-X$ and $D_0=4C$. Then
$$
 D_0=3+8u-48Z,\qquad
 M^2=(4u+48Z)(3-8u+96Z)/6 .
$$
Test (7) of SQUARE-WINDOWS-32 at $d=\pm2\sqrt C$, with the
rescaled labels. The two values of the ratio $2|q_{\rm B}/d|$
there are one. Write $R=M/d^3$, $T_0=-u/D_0^2$,
$V_0=R/(16D_0)$ and set
$$
 \begin{aligned}
 N&=1+8R+48T_0+96V_0+16R^2,\\
 B_0&=7+14R+84T_0+24V_0+16R^2,\\
 K_0&=7+42R+252T_0+360V_0+72R^2+288RV_0+64R^3 .
 \end{aligned}
$$
Both signs of R must satisfy
$$
             H(R)=(K_0-432Z/D_0^3)^2-NB_0^2\le0 .                \tag{6}
$$

Assume for contradiction $X\le12Z/7$, and set $v=u+12Z/7\ge0$.
By (2), $3-8u+96Z>19/10$ and $4u+48Z\ge288Z/7$.
Since $M^2<1/10$, these give $0<Z<1/100$. Also
$v<49/360+12/700<1/6$. Take the mean of $H(R)$ and $H(-R)$,
replace $R^2$ by $M^2/D_0^3$ and multiply by $D_0^8/12$.
This gives a polynomial of bidegree $(6,6)$ in $v,Z$.
On $[0,1/6]\times[0,1/100]$ its tensor Bernstein controls are
strictly positive except for the two zero controls at $(0,0)$
and $(0,1)$, with zero-based indices. This is a rational
coefficient check. The control at $(0,2)$ alone already
contributes strictly positively throughout the required range.
This contradicts (6), proving $X>12Z/7$. Now $p>0$ forces
$C<3/4$. In particular the normalized common root in §4 of
SQUARE-WINDOWS-32 satisfies $s<3$ at these folds when $c=1/4$.

For an example already scaled to $s=1$, take
$$
  (C,M,X,Y,Z)=
  (843/1156,\ 15/289,\ 15/2312,\ 15/4624,\ 3/4624).
$$
One has $MY>2X^2$, (1) holds, $pq=6M^2$, and the two
simplified limits both miss by the exact polynomial test.
This demonstrates a genuine simultaneous fold and miss for
these specified equations. It says nothing about other A
parameters or a global obstruction.

Run `python -B square_apex32.py` with
[negative_a32.py](negative_a32.py) and
[quartic_windows32.py](quartic_windows32.py) available.
The [replay](square-apex32-replay.txt) uses Python 3.12,
SymPy 1.14 and python-flint 0.9.
