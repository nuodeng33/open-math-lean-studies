# Three high odd coefficients confine any gap at degree 32

In the real six-product problem take $Y$ monic, $Y_{31}=0$. Write
$$
 \begin{gathered}
 \gamma=Y_{29},\qquad
 \Delta=Y_{27}-\tfrac78Y_{30}\gamma,\qquad
 \Lambda=Y_{25}-\tfrac{13}{16}Y_{30}\Delta
                    -\tfrac{91}{256}Y_{30}^2\gamma,\\
 J=\{3,5,6,\ldots,30\}\setminus\{25,27,29\},\qquad
 R=\max_{j\in J}|Y_j|^{1/(32-j)} .
 \end{gathered}
$$
The radius uses 24 coordinates. The free entries $0,1,2,4$ are unrestricted.

**Theorem.** For $\gamma\ne0$, an exact six-product B program exists
unless the following three strict inequalities hold simultaneously:
$$
 \boxed{\begin{aligned}
    50|\gamma|&<R^3,\\
    |\Delta|&<\frac{19}{150}|\gamma|^{2/3}R^3,\\
    |\Lambda|&<\frac{3249}{2500}|\gamma|^{1/3}R^6 .
 \end{aligned}}                                                     \tag{1}
$$
In particular when $50|\gamma|\ge R^3$ and $\gamma\ne0$,
**both** $Y_{27}$ and $Y_{25}$ may be arbitrary at once. This includes
the entire family $X^{32}+X^{29}+aX^{27}+bX^{25}$ with arbitrary
coefficients in $[-1,1]$ added in every row of $J$.
At $\gamma=0$ every target belongs to the closure by first taking
limits with $Y_{27}\ne0$. Such a point with $(Y_{27},Y_{25})\ne(0,0)$
is interior to the closure by (1) and continuity.

In the centered monic unit coefficient cube the exact evaluation
fraction is **greater than 99.996829 percent**. There may still be an
open gap in (1). No other multiplication budget is used.
The [rowwise refinement](SIX-VOLUME.md) gives more than 99.997403 percent from the same boxes.

## 1. The three rows and the remaining coefficients

Use the equations, real construction and cone test $M\le 9|\Omega|$
of [B-CONE-32](B-CONE-32.md). Write the two old unknowns $s,q$
of that system as $s_{\rm old},q_{\rm old}$ here to avoid collision
with the scale and the shifted coefficient. As there,
$$
 c=Y_{30}/16,\quad Y=P(X^2+c)+\gamma X Q(X^2+c),\quad
 \Omega=Q_{13}=\Delta/\gamma,\qquad q=Q_{12}=\Lambda/\gamma .
$$
Eliminating $Y_{25}/\gamma=q+13c\Omega+91c^2$ from
[B-CUBE-32 §1](B-CUBE-32.md) gives for $1\le i\le11$
$$
 \begin{aligned}
 Q_i={}&\sum_{m=i}^{11}\binom mi (Y_{2m+1}/\gamma)(-c)^{m-i}
              +\binom{12}i q(-c)^{12-i}\\
       &-(12-i)\binom{13}i\Omega(-c)^{13-i}
                +\binom{14}i\binom{13-i}2(-c)^{14-i}.
 \end{aligned}                                                       \tag{2}
$$
The even formula is unchanged. Put
$$
 N=50,\qquad D=68/5,\qquad C=57,\qquad b=C/9=19/3 .
$$
In slots $j=2i$ take $L_j=P_i,\ m_j=16-i$ for $3\le i\le14$.
In slots $j=2i+1$ take $L_j=Q_i,\ m_j=14-i$ for $1\le i\le12$.
For $r\ge0$ set
$$
\begin{aligned}
 B_{2i}(r)&=D^{16-i}\left(\sum_{m=i}^{14}\binom mi16^{i-m}
                      +(15-i)\binom{16}i16^{i-16}\right),\\
 B_{25}(r)&=r,\\
 B_{2i+1}(r)&=ND^{14-i}\sum_{m=i}^{11}\binom mi16^{i-m}
                 +\binom{12}i(D/16)^{12-i}r\\
 &\quad +(12-i)\binom{13}i(D/16)^{13-i}b+
          \binom{14}i\binom{13-i}2(D/16)^{14-i}\quad(1\le i\le11).
\end{aligned}                                                       \tag{3}
$$
Append bounds $1,D/16$ of weights $3,4$ for $\gamma^2,c\gamma^2$.
Write $H_j=B_j(C^2)$. Rational comparisons give
$$
 H_j\le C^{m_j}\quad\text{for all entries},\qquad
 H_{28}\le(21/250)C^2,\qquad D^3>N^2.                              \tag{4}
$$

First suppose $R^3\le N|\gamma|$ and normalize $|\gamma|=1$ by
dilation. Then $R^2\le D$. Take
$$
             z=\max\left(1,\sqrt{|q|}/C,|\Omega|/b\right).
$$
From (2)–(3) one gets
$$
                     |L_j|\le H_j z^{m_j}                           \tag{5}
$$
including the appended entries. For example the sum in (2) uses
$R^{2(14-i)+3}/|\gamma|\le ND^{14-i}$. At $z=1$ one can use
the sharper $B_j(|q|)$ in (5).

In the other case $R^3>N|\gamma|$, normalize $R=1$, write
$y=|\gamma|<1/N$ and set
$$
 z_*=\frac1{N y^{1/3}},\qquad
 z=\max\left(z_*,\sqrt{|q|}/C,|\Omega|/b\right).
$$
Bound (5) still holds. In fact $Dz\ge1$,
$N(Dz)^3\ge1/y$, and $z^3\ge y^2$. The sum in (2) has weight
$m_j\ge3$, so $N(Dz)^{m_j}\ge1/y$. All other terms follow from
$|c|\le Dz/16$, $|q|\le C^2z^2$ and $|\Omega|\le bz$.

If $z=|\Omega|/b$ in either case, (4) and (5) give $M\le Cz=9|\Omega|$.
Section 2 covers $z=\sqrt{|q|}/C$. Section 3 covers $z=1$ in the
first case. Hence any miss must have $R^3>N|\gamma|$ and
$\sqrt{|q|}<Cz_*,\ |\Omega|<bz_*$ in its $R=1$ normalization.
This proves (1) after reversing the dilation. The three left sides
have weights $3,5,7$.

## 2. An unknown scale from the second shifted odd row

Assume $z=\sqrt{|q|}/C$ in (5) and put $d_*=\sqrt{|q|}>0$.
For $Z=T(X^2+c)$, $U=\gamma T^2 X$, use the sign of $T$ that
makes $\Omega T\ge0$ and take either sign at zero. Set
$$
 s=d_*|T|,\quad \sigma=\operatorname{sgn}q,\quad
 a=|\Omega|/d_*,\quad p=P_{14}/d_*^2.
$$
Then $0\le a\le1/9$, $|p|\le21/250$. Use $s$ as the twelfth
unknown in B-CONE-32 §3. Insert the following three entries directly
in those equations, in the order $27,28,25$:
$$
                  \xi=as,\qquad ps^2,\qquad \sigma s^2 .
$$
The first eleven unknowns do not change. The external parameters are
$a,p$, the remaining 22 slots, $\tau$ and $\kappa$. Ten rectangles
cover $a,p$ for the two signs together. Each rectangle has its own
positive upper bound $S$ with $0<s<S$ certified on the entire box.
For each of the other 24 external parameters use the symmetric interval
of radius $H_j(S/C)^{m_j}$. By (5) these contain all the required
$L_j T^{m_j}$, $\tau=\gamma^2 T^3$ and $\kappa=-c\gamma^2 T^4$.
Thus the fixed point of §4 supplies a true program at
$T=\pm s/d_*$ for the chosen sign.

## 3. The bounded middle range

In the case $|\gamma|=1$, $z=1$, use $q\in[-3249,3249]$ and
$|\Omega|\le19/3$. Take the twelve unknowns of B-CUBE-32 §2, with
$\tau$ last. Six closed intervals $[l,r]$ cover the stated range
of $q$. On each there are certified $0<T_0<T_1$ with
$-T_1^3<\tau<-T_0^3$. Use the negative real cube root $T$.
The external parameter $\xi$ has radius $bT_1$. For slot 25
use a center $q_0$ and radius
$$
         \max_{x\in\{l,r\},\,t\in\{T_0,T_1\}}|xt^2-q_0| .
$$
This contains $qT^2$. For all other slots and $\kappa$ use the
radii $B_j(\max(|l|,|r|))T_1^{m_j}$ and center zero. The estimates
above enclose the required exterior parameters for all allowed scales.

## 4. Verification with signed coefficients on the remainders

Run [b_three.py](b_three.py) with Python, python-flint and assertions
enabled. It uses [b_tangent.py](b_tangent.py), [b_cone.py](b_cone.py)
and [integer box data](caps-50.json). See the [replay](b-three-replay.txt).

The input list consists of the six intervals and ten rectangles, with
a record for each. The interval endpoints represent $q$ directly.
The integer rectangle coordinates are in units of $1/(9\cdot256)$
for $a$ and $21/(250\cdot256)$ for $p$, with a separate sign.
The verifier checks every closed elementary rectangle is covered by
checking all $2\cdot256\cdot512$ indices. It checks consecutive
endpoints for the six intervals. Records give a center $x_0$ in units
of $10^{-18}$, a matrix $V$ in units of $10^{-14}$ (identity for the
empty list), radii $r_i$ in units of $10^{-19}$, scale bounds in
units of $10^{-9}$ and $q_0$ in units of $10^{-15}$.

Write the external box as $\theta_*+[-\epsilon,\epsilon]$, with slots
in decreasing order between the parameters specified in §§2–3.
For the chosen twelve equations $f=0$, evaluate $J=f_x$ and
$D_0=f_\theta$ at the centers by coefficient differentiation. Take
dyadic matrices $B=\operatorname{mid}((JV)^{-1})$ and
$L=-\operatorname{mid}(VB D_0)$. With
$$
 x=x_0+L(\theta-\theta_*)+Vw,\qquad |w_i|\le r_i,
$$
the 200-bit calculation checks invertibility of $B,V$, the stated
ranges of the twelfth unknown and
$$
                       |(w-B f(x,\theta))_i|<r_i .                  \tag{6}
$$
The maximum ratio of left side to radius is below $0.999$.
An [independent check](b_three_check.py) uses separate even and odd
coefficient arrays, re-expands the high shifts and accumulates signed
sensitivities in reverse at 206 bits. See its [replay](b-three-check-replay.txt).
Let $\theta_{\rm req}(x)$ be the required parameters, including the
appropriate signs in the formulas of §§2–3. The continuous map
$$
      (w,\theta)\longmapsto(w-B f(x,\theta),\theta_{\rm req}(x))
$$
preserves the product of closed boxes. A Brouwer fixed point
therefore has $f=0$ and all required coefficients simultaneously.
The recovery in B-CONE-32 §3 uses exactly six real products.

Here is the error rule in (6). Normalize the 38 scalar inputs of
the box to $v\in[-1,1]^{38}$. An intermediate quantity is represented by
$$
     c+A v+v^\top H v+\sum_j k_j u_j,\qquad |u_j|\le1 ,
$$
with $H$ symmetric. Each multiplication introduces a fresh symbol.
Addition and constant multiplication update the $k_j$ linearly,
preserving reuse of the same remainder. For a product of $x,y$ the
constant through quadratic terms are the ordinary Taylor terms, and
old coefficients become $c_x k_{y,j}+c_y k_{x,j}$. If $a_x$ is
the sum of absolute linear entries and $b_x$ is the sum of absolute
entries in $H_x$ and the old remainder vector, the new coefficient
is an upper bound for
$$
                      a_x b_y + a_y b_x + b_x b_y .
$$
Indeed after the old remainders multiplied by constants are retained,
the discarded terms are linear times quadratic-or-higher in the two
orders and the product of the two quadratic-or-higher parts. This
argument allows all symbols to be dependent. Only after forming the
signed combination in (6) are its absolute coefficients summed.
This retains cancellations lost by adding absolute remainders at
every intermediate addition.

## 5. Volume of the remaining set

In the unit coefficient cube freeze the 24 entries determining $R$.
The change $(Y_{29},Y_{27},Y_{25})\mapsto(\gamma,\Delta,\Lambda)$
is triangular with determinant one. The plane $\gamma=0$ has measure
zero. Write $a_*=19/150$, $b_*=3249/2500$. Extending the integral
past the original cube if necessary, the possible uncovered fraction
of these three coordinates is at most
$$
 \frac18\int_{-R^3/50}^{R^3/50}
     (2a_*|\gamma|^{2/3} R^3)(2b_*|\gamma|^{1/3} R^6)\,d\gamma
       = \frac{a_* b_*}{2\cdot50^2}R^{15}.
$$
The 24 weights sum to 391, so the cumulative distribution on
$[0,1]$ is $r^{391}$, giving mean $391/406$ for $R^{15}$.
The resulting fraction is below $3171/10^8$ by exact comparison.
The same proportion holds in the boxes $|Y_i|\le L^{32-i}$ for
any $L>0$, by dilation. This controls volume while leaving the
existence of open subsets of the gap undecided.
