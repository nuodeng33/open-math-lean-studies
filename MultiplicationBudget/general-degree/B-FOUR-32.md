# Four high odd coefficients at degree 32

Use real programs with six nonscalar products. Take $Y$ monic,
$Y_{31}=0$, and define
$$
\begin{gathered}
 c=Y_{30}/16,\qquad \gamma=Y_{29},\qquad y=|\gamma|,\\
 \Delta=Y_{27}-14c\gamma,\qquad
 \Lambda=Y_{25}-13c\Delta-91c^2\gamma,\\
 \Xi=Y_{23}-12c\Lambda-78c^2\Delta-364c^3\gamma,\\
 I=\big(\{3\}\cup\{5,\ldots,30\}\big)\setminus\{23,25,27,29\},
 \qquad R=\max_{j\in I}|Y_j|^{1/(32-j)},\qquad
 K=48/12^{11/12}.
\end{gathered}
$$
The radius uses 23 entries. The four readouts $0,1,2,4$ are arbitrary.

**Theorem.** If $y>0$, a true B program evaluates $Y$ exactly unless
**all four** strict inequalities hold simultaneously:
$$
 \boxed{\begin{aligned}
 12 y &< R^3,\\
 |\Delta| &< (K/8)y^{3/4}R^{11/4},\\
 |\Lambda| &< K^2 y^{1/2}R^{11/2},\\
 |\Xi| &< K^3 y^{1/4}R^{33/4}.
 \end{aligned}}                                                   \tag{1}
$$
In particular, for $12y\ge R^3$ and $y>0$, the three entries
$Y_{27},Y_{25},Y_{23}$ can be specified arbitrarily **at the same time**.
This includes $X^{32}+\gamma X^{29}+aX^{27}+bX^{25}+dX^{23}$
for all real $a,b,d$ and all $\gamma\ne0$.
The [three-entry test](B-THREE-32.md) remains useful on a different
region, especially when $|Y_{23}|$ is modest.

The entire hyperplane $\gamma=0$ belongs to the Euclidean closure
among outputs of degree 32. Indeed approximate first with $Y_{27}\ne0$
and then with $\gamma\ne0$ sufficiently small. By (1), points on that
hyperplane with $(Y_{27},Y_{25},Y_{23})\ne(0,0,0)$ are interior to
the closure. The three exponents in (1) describe how a possible gap
could approach the remaining part of the hyperplane. Nothing here
asserts that such a gap exists.

## 1. A weighted radius

Use the translated representation of [B-CONE-32](B-CONE-32.md):
$$
 Y=P(X^2+c)+\gamma X Q(X^2+c),\quad
 P_{16}=Q_{14}=1,\quad P_{15}=0,\quad
 (\Omega,q,r)=(Q_{13},Q_{12},Q_{11})=(\Delta,\Lambda,\Xi)/\gamma .
$$
For $1\le i\le10$ inversion of the translation gives
$$
 \begin{aligned}
 Q_i={}&\sum_{j=i}^{10}\binom ji(Y_{2j+1}/\gamma)(-c)^{j-i}
              +\binom{11}i r(-c)^{11-i}\\
       &-(11-i)\binom{12}i q(-c)^{12-i}
          +\binom{13}i\binom{12-i}2\Omega(-c)^{13-i}
          -\binom{14}i\binom{13-i}3(-c)^{14-i}.
 \end{aligned}                                                    \tag{2}
$$
Indeed the contribution of $Q_h$ through the four highest raw
coefficients is
$\binom hi Q_h(-c)^{h-i}\sum_{j=11}^h(-1)^{h-j}\binom{h-i}{h-j}$.
The partial binomial sum is $(-1)^{h-11}\binom{h-i-1}{h-11}$.

Take
$$
 \begin{gathered}
 N=12,\quad D=21/4,\quad C=48,\quad b=C/8=6,\quad d=D/16,\\
 \mathcal Z=\max\left\{
   \max_{1\le m\le13}|Y_{32-2m}|^{1/m},\
   \max_{4\le m\le13}\left(|Y_{29-2m}|/(Ny)\right)^{1/m}
 \right\},\\
 L=\max\{\sqrt{|q|},|r|^{1/3}\},\qquad
 z=\max\{\mathcal Z/D,\ y^{2/3},\ L/C,\ |\Omega|/b\}.
 \end{gathered}
$$
Each term in the last maximum has weight two under dilation.
In the notation of [B-THREE-32](B-THREE-32.md), the 24 coefficients
$L_j$ are $P_i$ in slots $2i,\ 3\le i\le14$, with weights $m_j=16-i$,
and $Q_i$ in slots $2i+1,\ 1\le i\le12$, with weights $m_j=14-i$.
Append $\gamma^2,-c\gamma^2$ with weights 3 and 4. Define
$$
 \begin{aligned}
 H_{2i}&=D^{16-i}\left(\sum_{j=i}^{14}\binom ji16^{i-j}
                       +(15-i)\binom{16}i16^{i-16}\right),\\
 H_{25}&=C^2,\qquad H_{23}=C^3,\\
 H_{2i+1}&=ND^{14-i}\sum_{j=i}^{10}\binom ji16^{i-j}
              +\binom{11}i C^3d^{11-i}\\
 &\quad +(11-i)\binom{12}i C^2d^{12-i}
           +\binom{13}i\binom{12-i}2 b d^{13-i}
           +\binom{14}i\binom{13-i}3 d^{14-i}\quad(1\le i\le10).
 \end{aligned}                                                    \tag{3}
$$
Append $1,d$ for the last two entries. Since
$|c|\le dz$, the retained even raw entries have bounds $(Dz)^m$
and the retained odd entries divided by $\gamma$ have bounds
$N(Dz)^m$, equations (2) and the even expansion of
[B-CUBE-32](B-CUBE-32.md) give
$$
                    |L_j|\le H_j z^{m_j}\le(C z)^{m_j}.             \tag{4}
$$
Here $|r|\le C^3z^3,\ |q|\le C^2z^2,\ |\Omega|\le bz$
and $y^2\le z^3$. The second inequality in (4) is a finite
rational comparison verified by [b_four.py](b_four.py).

## 2. Reduction to the boundary of a square

If $z=|\Omega|/b$ then $M\le8|\Omega|$ in B-CONE-32 by (4),
so the cone test applies. If $z=y^{2/3}$, dilate to $y=z=1$.
Then
$$
 |Y_{23}|\le C^3+12d C^2+78d^2 b+364d^3
                   =7846444863/65536<50^3.
$$
All remaining entries of $I$ obey the radius bound $50^{1/3}$
by $D^3<50^2$ and $N<50$. Thus [B-THREE-32](B-THREE-32.md)
applies with unrestricted $Y_{27},Y_{25}$.

It remains to treat $z=L/C$, so $L>0$. Put $\sigma=1$ for
$\Omega\ge0$ and $-1$ otherwise. Write
$$
 m=|\Omega|/L,\qquad (\alpha,\beta)=(q/L^2,\sigma r/L^3).
$$
We have $0\le m\le1/8$ and
$(\alpha,\beta)=(1,u),(-1,u),(u,1)$ or $(u,-1)$ with $|u|\le1$.
For a signed nonzero unknown $t$ set $T=\sigma t/L$. In
$Z=T(X^2+c),\ U=\gamma T^2 X$ we require
$$
  \xi=\Omega T=mt,\qquad Q_{12}T^2=\alpha t^2,\qquad
  Q_{11}T^3=\beta t^3 .                                           \tag{5}
$$
Use the first eleven unknowns of [B-CONE-32 §3](B-CONE-32.md)
and $t$ as the twelfth. Substitute (5) into the same twelve
polynomial equations. The external entries are $u,m$ followed
by the other 22 slots and $\tau,\kappa$. All 24 latter entries
are prescribed by $L_j T^{m_j}$ and (4) bounds their magnitudes by
$H_j(|t|/C)^{m_j}$.

## 3. Real interval verification

[b_four.py](b_four.py) checks the [integer records](b-four-seeds.json)
with python-flint and assertions enabled. A record contains an edge
index from zero to three in the order above, the center and radius
of $u$, the center and radius of $m$, and the numerical proposal.
The first two intervals have units of $2^{-24}$. On each elementary
closed horizontal interval cut at the $u$ endpoints, the vertical
intervals meet consecutively from 0 to $1/8$. This verifies coverage,
including seams and corners.

Each proposal gives a bound $h$ in units of $10^{-12}$ on $|t|$.
For the 24 external entries after $u,m$ take symmetric intervals
of radii $H_j(h/C)^{m_j}$. As in [B-THREE-32 §4](B-THREE-32.md),
the center of the unknowns, error radii and change-of-basis matrix
have units $10^{-18},10^{-19},10^{-14}$ respectively, with the
identity encoded by an empty list. The [signed Taylor check](b_tangent.py)
at 200 bits verifies the invertibilities, $0<|t|<h$ and
$$
       |(w-B_0 f(x,\theta))_i|<r_i,\qquad
       x=x_0+Vw+L_0(\theta-\theta_0),\quad |w_i|\le r_i .
$$
The matrices $B_0,L_0$ are formed at the center as in that proof.
Hold $u,m$ fixed and send the remaining external parameters to
$L_j(\sigma t/L)^{m_j}$ while updating $w$ to $w-B_0 f$.
These operations are continuous and preserve the full closed box
by (4) and the verified bounds. A Brouwer fixed point gives
$f=0$ and all entries at once. Since $t$ stays nonzero the
recovery of six products in B-CONE-32 applies. No compatibility
between inverse choices on adjacent rectangles is needed.

Run the following commands in this directory with assertions enabled.

~~~sh
python -B b_four.py
python -B b_four_check.py b-four-seeds.json
python -B b_four_physical.py b-four-seeds.json
~~~

The [first replay](b-four-replay.txt) and the
[second replay](b-four-check-replay.txt) cover 24, 8, 406 and 320
rectangles on the four edges respectively. The maximum ratio
of the bound to the error radius is less than 0.992898.
The [second implementation](b_four_check.py) expands the translated
monomials, checks disjoint interiors and full area, and accumulates
the signed product errors in reverse at 206 bits, using the
[even and odd equations](b_three_check.py). It also gives
$|t|>0.113716$ in all boxes. The [physical check](b_four_physical.py)
substitutes a rational specialization for each record and checks
all twelve residuals by multiplication and division in the original
variable. Only the interval checks certify inequalities on whole boxes.

## 4. Consequence for a possible gap

All ties with any of the three tested terms are covered. Thus a
miss requires
$$
 \mathcal Z/D>\max\{y^{2/3},L/C,|\Omega|/b\}.                       \tag{6}
$$
This rowwise assertion is stronger than (1). For $R=0$ it is
impossible. Otherwise normalize $R=1$. If $Ny\ge1$ then
$\mathcal Z\le1$ and $D^3>N^2$ contradicts (6).
For $Ny<1$ the smallest remaining odd weight is four, giving
$$
      \mathcal Z/D\le (Ny)^{-1/4}/D
             \le N^{-11/12}y^{-1/4}.
$$
Multiply the bounds for $|\Omega|,|q|,|r|$ in (6) by $y$.
Restoring $R$ gives (1), since the weights of
$\gamma,\Delta,\Lambda,\Xi$ are $3,5,7,9$. This derivation
explains the three fractional powers without an assumption on
any other multiplication budget.

There is a sharper form on lower-dimensional families. Suppose the
even coefficients stay bounded and $Y_{29-2m}=O(y^{a_m})$ for
$4\le m\le13$, with $a_m\ge0$, as $y\to0$. Put
$$
          \lambda=\max\big(\{0\}\cup\{(1-a_m)/m:4\le m\le13\}\big).
$$
Then $\mathcal Z=O(y^{-\lambda})$. A sequence of misses must satisfy
$$
 |Y_{27}|=O(y^{1-\lambda}),\quad
 |Y_{25}|=O(y^{1-2\lambda}),\quad
 |Y_{23}|=O(y^{1-3\lambda})
$$
by (6) and the triangular change of coordinates with bounded $c$.
For example, if all the lower odd entries in $I$ are $O(y)$, all
three estimates are linear. If the first possible nonzero lower
odd entry is $Y_{19}$ with all such entries bounded, the exponents
improve to $4/5,3/5,2/5$ respectively.
