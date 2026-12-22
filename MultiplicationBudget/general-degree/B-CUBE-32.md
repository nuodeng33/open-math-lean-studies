# Two upper coefficients confine every possible miss at degree 32

[B-THREE-32](B-THREE-32.md) adds a third free odd coefficient and
[SIX-VOLUME](SIX-VOLUME.md) gives a stronger volume estimate.
The second test here remains useful independently.

Let $Y$ be any real monic polynomial of degree 32 with $Y_{31}=0$.
Write $I=\{3,5,6,\ldots,30\}$, and define
$$
 \gamma=Y_{29},\qquad
 \Delta=Y_{27}-\tfrac78Y_{30}\gamma,\qquad
 R=\max_{j\in I\setminus\{27,29\}} |Y_j|^{1/(32-j)} .
$$
The four entries at $0,1,2,4$ are arbitrary. The radius $R$ omits
**both** of the entries being tested.

**Theorem.** If $\gamma\ne0$, either one of the inequalities
$$
   24|\gamma|\ \ge R^3,\qquad
   |\Delta|\ \ge \tfrac5{44}\sqrt{|\gamma| R^7}                     \tag{1}
$$
suffices for an **exact** six-product B program. At $\gamma=0$ every
target belongs to the closure by taking limits, first keeping
$Y_{27}\ne0$. In particular any open gap for the union of the three histories
or for the entire budget must be inside the simultaneous strict
reverse inequalities with $\gamma\ne0$.

With the 31 free coefficients in $[-1,1]$, more than **99.9368 percent**
of the coefficient volume is covered by exact real six-product programs.
This is a guaranteed lower bound. The estimate also applies to
$|Y_j|\le L^{32-j}$ for any $L>0$ by dilation. There is no assumption
that a measure estimate implies Euclidean density.

For example the whole family $X^{32}+X^{29}+aX^{27}$, $a\in\mathbb R$,
satisfies (1), even on adding an arbitrary polynomial supported on
the other rows in $I$ with coefficients in $[-1,1]$ and arbitrary
free readouts. Both signs of $Y_{29}$ work.

## 1. Coefficient estimates

Use the two-generator coordinates of [B-CONE-32](B-CONE-32.md),
$$
 c=Y_{30}/16,\qquad
 Y=P(X^2+c)+\gamma X Q(X^2+c),\qquad
 \Omega=Q_{13}=\Delta/\gamma .
$$
There $P_{16}=Q_{14}=1$ and $P_{15}=0$. The earlier test gives
an exact program when $M\le9|\Omega|$, where $M$ takes the maximum
of $|P_i|^{1/(16-i)}$ for $3\le i\le14$, $|Q_i|^{1/(14-i)}$
for $1\le i\le12$, $|\gamma|^{2/3}$ and $|c\gamma^2|^{1/4}$.
The binomial expansions eliminating $Y_{30}$ and $Y_{27}$ are
$$
\begin{aligned}
 P_i&=\sum_{j=i}^{14}\binom ji Y_{2j}(-c)^{j-i}
            -(15-i)\binom{16}i(-c)^{16-i},\\
 Q_i&=\sum_{j=i}^{12}\binom ji (Y_{2j+1}/\gamma)(-c)^{j-i}
   +\binom{13}i\Omega(-c)^{13-i}
            -(13-i)\binom{14}i(-c)^{14-i}.
\end{aligned}                                                       \tag{2}
$$
For maxima $R^2\le D,\ R^3/|\gamma|\le A,\ |\Omega|\le b$ write
$B_j(D,A,b)$ for the following upper bounds on the shifted coefficients
at slots $j=2i$ and $2i+1$:
$$
\begin{aligned}
 B_{2i}&=D^{16-i}
   \left(\sum_{m=i}^{14}\binom mi16^{i-m}
     +(15-i)\binom{16}i16^{i-16}\right),\\
 B_{2i+1}&=D^{14-i}
   \left(A\sum_{m=i}^{12}\binom mi16^{i-m}
     +(13-i)\binom{14}i16^{i-14}\right)
      +b\binom{13}i(D/16)^{13-i}.
\end{aligned}                                                       \tag{3}
$$
They follow term by term since $|c|\le D/16$.
Let $m_{2i}=16-i,\ m_{2i+1}=14-i$. All 24 weights $m_j$ are
at least two. For fixed $D,A$ the ratio $B_j(D,A,b)/b^{m_j}$
decreases for $b>0$. This is why estimates at just one value of
$|\Omega|$ will also control its unbounded side.

## 2. A second choice of the unknown scale

Normalize $|\gamma|=1$ by dilation, using $s^{32}Y(X/s)$ with
$s=|\gamma|^{-1/3}$. The first test of (1) becomes $R^3\le24$.
Use $(D,A,b)=(25/3,24,5)$, which bounds $R^2$ since $D^3>24^2$.
The rational tests in [b_cube.py](b_cube.py) give
$$
             B_j(D,A,5)<45^{m_j},\quad 1<45^3,\quad D/16<45^4 .
$$
Thus $|\Omega|\ge5$ is covered by B-CONE-32. For $|\Omega|\le5$
we use a new real box. In
$$
 Z=T(X^2+c),\qquad U=\gamma T^2X,\qquad U^2=\tau Z+\kappa,
$$
the required parameters are $\tau=T^3,\ \kappa=-cT^4$ and
$\xi=\Omega T$. In the twelve equations of B-CONE-32 §3
**interchange $\tau$ and $\xi$**. Keep the first eleven unknowns,
use $\tau$ as the twelfth, and put $\xi$ first in the 26 external
parameters $\theta$, followed by the 24 shifted slots in decreasing
order and $\kappa$. Write $f$ for this reordered system. Take
$T_*=372/100000$ and use the following product of parameter intervals:
$$
 |\xi|\le5T_*,\quad
 |\theta_j|\le B_j(D,A,5)T_*^{m_j},\quad
 |\kappa|\le(D/16)T_*^4 ,
$$
where $j$ in the middle group denotes the corresponding slot.

For the center $x_0$, predictor $L_0$, invertible matrix $D_0$ and
radii $r$ in the certificate, set $x=x_0+L_0\theta+w$, $|w_i|\le r_i$.
On this product of closed boxes the verified inequalities are
$$
           -T_*^3<\tau<-(3/1000)^3,\qquad
           |(w-D_0 f(x,\theta))_i|<r_i .                           \tag{4}
$$
Set $T=\sqrt[3]{\tau}$ with the **negative real** cube root.
The desired $\theta_*(T)$ consists of $\Omega T$, the corresponding
$P_iT^{16-i}$ and $Q_iT^{14-i}$, and $-cT^4$.
By (3) and (4) it always lies in the indicated parameter box.
The continuous map
$$
       (w,\theta)\longmapsto(w-D_0 f(x,\theta),\theta_*(T))
$$
has a fixed point by Brouwer's theorem. At that point $f=0$
and the even and odd generators are polynomials in the original
real variable. The six products in B-CONE-32 §3 therefore give
the entire normalized target. Undo the dilation. This argument
uses no claim of regularity or uniqueness for the fixed point.

The [replay](b-cone-replay.txt) includes the checks for both boxes.
The second uses 256-bit real balls, five Newton steps to propose
the center from the twelve integers over $10^{18}$ in the script,
and radii given by the second list of integers over $10^{15}$.
The predictor, quadratic enclosures and the tail estimate use the
same [verification routine](b_cone_check.py) as B-CONE-32 §5 with
the two parameters interchanged. At the center $\tau$ is about
$-4.359922287\cdot10^{-8}$. Throughout the box
$-5.107\cdot10^{-8}<\tau<-3.613\cdot10^{-8}$.
Each fixed-point residual ratio is below $0.985$.

## 3. Width of a possible gap

When $R=0$ the first inequality suffices for $\gamma\ne0$.
Otherwise renormalize instead to $R=1$. It remains to consider
$0<|\gamma|<1/24$. Put $t=\sqrt{|\gamma|}$ and $K=5/44$.
At $|\Omega|=K/t$, multiply the bounds (3) for
$(D,A,b)=(1,t^{-2},K/t)$ by $t^{m_j}$. They now have only
nonnegative powers and nonnegative coefficients. At $t=21/100$,
strictly above $1/\sqrt{24}$, the rational checks in b_cube.py give
$$
     t^{m_j} B_j(1,t^{-2},K/t)<(9K)^{m_j},\qquad
     t^7<(9K)^3,\qquad t^8/16<(9K)^4 .
$$
The last two comparisons handle the last two entries of $M$.
Monotonicity in $t$ and then in $|\Omega|$ gives the first
cone test throughout $|\Omega|\ge K/t$. This is exactly the
second test in (1) after undoing dilation. Every missing point
with $\gamma\ne0$ must therefore obey both strict reverse inequalities.

## 4. Volume

Freeze all coordinates except $Y_{27}$ and $Y_{29}$ in the unit
coefficient box. At a fixed $\gamma$ the possible uncovered width
in $Y_{27}$ is at most $2K R^{7/2}\sqrt{|\gamma|}$, and the range
of $|\gamma|$ is at most $R^3/24$. Ignoring the zero-measure
line $\gamma=0$, the uncovered fraction of this square is bounded by
$$
    \frac14\int_{-R^3/24}^{R^3/24}
      2K R^{7/2}\sqrt{|\gamma|}\,d\gamma
    =\frac{2K}{3\cdot 24^{3/2}}R^8<0.000645
$$
where the last strict inequality uses $R\le1$. The remaining 25
active entries range independently in $[-1,1]$. Their weights sum
to 398, so the fraction with $R\le r$ is $r^{398}$ for $0\le r\le1$.
Thus the average of $R^8$ is $398/406$. Multiplying gives an
uncovered fraction below $0.000632$, as checked by squaring the
rational bounds in the script. The four free coefficients do not
enter this argument.

The same-degree density question still asks whether any open set
in the remaining region is missed by **all** three histories.
