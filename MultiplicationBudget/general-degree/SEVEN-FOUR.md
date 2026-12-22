# Four upper odd coefficients in the real seven-product problem

Use the real, monic, centered slice of degree 44 with $Y_{43}=0$.
Take
$$
\begin{gathered}
 c=Y_{42}/22,\quad \gamma=Y_{41},\quad y=|\gamma|,\\
 \Delta=Y_{39}-20c\gamma,\quad
 \Lambda=Y_{37}-19c\Delta-190c^2\gamma,\\
 \Xi=Y_{35}-18c\Lambda-171c^2\Delta-1140c^3\gamma,\\
 I=(\{3\}\cup\{5,\ldots,42\})\setminus\{35,37,39,41\},\qquad
 R=\max_{i\in I}|Y_i|^{1/(44-i)},\\
 N=1/8,\qquad D=1/4,\qquad C=191/100,\qquad C_0=1123/100,\quad
 b=C/C_0,\quad K=C/N^{11/12}.
\end{gathered}
$$
There are 35 active entries in $I$. The four readouts $0,1,2,4$
can be specified freely.

**Theorem.** When $y>0$, a true real seven-product program evaluates
$Y$ exactly unless **all** the following hold:
$$
 \boxed{\begin{aligned}
 Ny&<R^3,\\
 |\Delta|&<(K/C_0)y^{3/4}R^{11/4},\\
 |\Lambda|&<K^2 y^{1/2}R^{11/2},\\
 |\Xi|&<K^3 y^{1/4}R^{33/4}.
 \end{aligned}}                                                    \tag{1}
$$
For example, $y\ge8R^3$ with $y>0$ allows the three rows 35, 37
and 39 to be arbitrary simultaneously. In particular all polynomials
$$
        X^{44}+\gamma X^{41}+aX^{39}+a'X^{37}+a''X^{35}
$$
with real coefficients and $\gamma\ne0$ are attained exactly.
At $\gamma=0$ every target is in the closure by
[ADJOINT-CONE-44](ADJOINT-CONE-44.md). If one of $Y_{39},Y_{37},Y_{35}$
is nonzero there, (1) and continuity give an open neighborhood in
the closure. The bounds of [SEVEN-THREE](SEVEN-THREE.md) have
different constants and remain useful on other targets.

## 1. Shift and bounds

Write $Y=P(X^2+c)+\gamma X Q(X^2+c)$ with
$P_{22}=Q_{20}=1,\ P_{21}=0$ and take
$(\Omega,q,r)=(Q_{19},Q_{18},Q_{17})=(\Delta,\Lambda,\Xi)/\gamma$.
Define
$$
 \begin{gathered}
 \mathcal Z=\max\left\{\max_{1\le m\le19}|Y_{44-2m}|^{1/m},\
 \max_{4\le m\le19}\left(|Y_{41-2m}|/(Ny)\right)^{1/m}\right\},\\
 L=\max\{\sqrt{|q|},\sqrt[3]{|r|}\},\qquad
 z=\max\{\mathcal Z/D,\ y^{2/3},\ L/C,\ |\Omega|/b\},\qquad
 d=D/22 .
 \end{gathered}
$$
Use the 36 slots and the two appended entries of
[SEVEN-CONE-44](SEVEN-CONE-44.md) with its first convention $a=1$.
Let $L_{2i}=P_i$ with weight $m_{2i}=22-i$ for $3\le i\le20$,
and $L_{2i+1}=Q_i$ with weight $m_{2i+1}=20-i$ for $1\le i\le18$.
Append $\gamma^2,-c\gamma^2$ of weights $3,4$.

We have $|L_j|\le H_j z^{m_j}$ where
$$
\begin{aligned}
 H_{2i}&=D^{22-i}\left(\sum_{k=i}^{20}\binom ki22^{i-k}
                    +(21-i)\binom{22}i22^{i-22}\right),\\
 H_{37}&=C^2,\qquad H_{35}=C^3,\\
 H_{2i+1}&=N D^{20-i}\sum_{k=i}^{16}\binom ki22^{i-k}
          +\binom{17}i C^3 d^{17-i}+(17-i)\binom{18}i C^2 d^{18-i}\\
   &\quad+\binom{19}i\binom{18-i}2 b d^{19-i}
          +\binom{20}i\binom{19-i}3 d^{20-i}\qquad (1\le i\le16),
\end{aligned}
$$
with appended bounds $1,d$. Indeed $|c|\le dz$, and each retained
raw entry is bounded by $(Dz)^m$ in the even rows and $Ny(Dz)^m$
in the odd rows. The inverse translation for the four high odd terms
is given in the [independent audit](SEVEN-FOUR-AUDIT.md).
All remaining terms use $|r|\le C^3z^3$, $|q|\le C^2 z^2$,
$|\Omega|\le bz$ and $y^2\le z^3$.
The [rational check](seven_four.py) gives $H_j\le C^{m_j}$ everywhere.

## 2. Three covered cases

If $z=|\Omega|/b$ then $M_*\le Cz=C_0|\Omega|$, and the
translated cone of [ADJOINT-CONE-44](ADJOINT-CONE-44.md) applies.

If $z=y^{2/3}$ normalize $y=1$ by dilation. Then $z=1$ and the
raw bounds for the two previously omitted rows are
$$
 |Y_{37}|\le C^2+19db+190d^2<2^{7/3},\qquad
 |Y_{35}|\le C^3+18d C^2+171d^2 b+1140d^3<8 .
$$
Every row in $I$ has magnitude at most one. Thus the radius
excluding 39 and 41 has cube at most two. The central test in
ADJOINT-CONE-44 handles all these targets, with no restriction
on row 39.

If $z=L/C$, choose $\sigma$ as follows. When $|q|=L^2$ take
the sign of $\Omega$, with $+1$ at zero. Otherwise take the
sign of $r$. This is valid since $L=Cz>0$. Put
$$
       m=\sigma\Omega/L,\qquad (\alpha,\beta)=(q/L^2,\sigma r/L^3).
$$
Then $(\alpha,\beta)$ is one of $(1,u),(-1,u),(u,1)$, with
$|u|\le1$. The first two cases use $0\le m\le1/C_0$, the third
$|m|\le1/C_0$. Use $T=\sigma t/L$ with signed unknown $t\ne0$.
In the first convention of SEVEN-CONE-44 substitute
$$
                    \xi=mt,\qquad y_{37}=\alpha t^2,\qquad
                    y_{35}=\beta t^3.
$$
These are precisely $\Omega T,qT^2,rT^3$. Replace unknown $x_5$
by $t$ in the 37 entries and keep all other unknowns.
The 38 external parameters are now $m,u$, the 34 remaining slots
in descending order, and $\tau,\rho$. The last 36 required values
are $L_jT^{m_j}$, of absolute value at most
$H_j(|t|/C)^{m_j}$. Section 3 proves solvability on the full
three rectangles, including their boundaries.

Hence any miss for $y>0$ requires
$$
              \mathcal Z/D>\max\{y^{2/3},L/C,|\Omega|/b\}.           \tag{2}
$$
For $R=0$ this is impossible. Otherwise normalize $R=1$.
For $Ny\ge1$, $\mathcal Z\le1\le D y^{2/3}$ since $D^3=N^2$.
For $Ny<1$, the first retained odd weight is four and
$\mathcal Z/D\le (Ny)^{-1/4}/D=N^{-11/12}y^{-1/4}$.
Multiplying the bounds on $|\Omega|,|q|,|r|$ in (2) by $y$ and
restoring the weights $3,5,7,9$ gives (1).

## 3. Closed boxes and verification

Each [record](seven-four-seeds.jsonl) contains a rectangle number
from zero to two, four integer endpoints and a proposal.
The first interval has units $1/(1024 C_0)$ and the second
$1/1024$. The [verifier](seven_four.py) checks consecutive intervals
on every elementary strip. It uses the signed error calculation of
[adjoint_check.py](adjoint_check.py) with 200-bit balls.
The unknown center, the 37 by 36 basis, the 36 error radii and
the bound $h$ for $|t|$ use units
$10^{-17},10^{-13},10^{-17},10^{-12}$ respectively.
The 36 external entries after $m,u$ take symmetric intervals of
radii $H_j(h/C)^{m_j}$.

Using the affine predictor and the map in
[SEVEN-THREE §4](SEVEN-THREE.md), the verifier checks the entire
product of the external and error boxes. It certifies $0<|t|<h$,
positive splitting parameter, nonzero fourth-product guard,
an invertible preconditioner $B_0$ and strict inclusion for
$w-B_0 f$ in the error box. Keep $m,u$ fixed and update the other
external entries to $L_j(\sigma t/L)^{m_j}$. Together with the
update of $w$ this is a continuous self-map of a compact convex box.
At a Brouwer fixed point all coefficients agree and the seven
products are real. The sign of $t$ need only be fixed on each box.

Run these commands with python-flint and assertions enabled.

~~~sh
python -B seven_four.py
python -B seven_four_check.py seven-four-seeds.jsonl
python -B seven_four_physical.py seven-four-seeds.jsonl
~~~

See the [first replay](seven-four-replay.txt), the
[independent checks](SEVEN-FOUR-AUDIT.md) and their
[replay](seven-four-check-replay.txt).
The 86 boxes establish a sufficient region. They do not exclude
all open gaps in the degree-44 problem.
