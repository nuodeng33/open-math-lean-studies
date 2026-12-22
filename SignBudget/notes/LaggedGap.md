# Gap amplification with second-order logarithmic overhead

Use the MF-01 real polynomial program model. Every variable below is a
polynomial in the same input. Averages, sums, and changes of scale are free.
A separate multiplication is charged whenever two computed quantities
are multiplied. The following bound uses the unrestricted accumulation of
previous registers. The Lean formalization starts at LagState and ends at LaggedGap.
The entry theorem `SignBudget.gap_lagged_clog` fixes both logarithm
parameters. The separate proof in Amplifier and Gap uses a Chebyshev
construction with overhead quadratic in the first logarithm of the bit
length.

**Theorem.** Let $L\ge1$ be an integer, $\delta\ge2^{-L}$, $\delta<1$.
Set
$$
 b=\lceil\log_2(L+1)\rceil,\qquad
 r=4b+16,\quad H=r+2,\qquad
 p=\lceil\log_2(16H^2)\rceil,\quad S=2^p.
$$
There is an odd real polynomial using at most
$$
                 L+4p^2+57p+54                                  \tag{1}
$$
products that maps $[\delta,1]$ to $[2^{-9},1]$.
Thus the cost of fixed positive accuracy less than one is
$L+O((\log\log L)^2)$ for $\delta=2^{-L}$, with a sharp leading coefficient.
One can append the 70 products in the formalized cubic bound in Gap to
reach error $2^{-128}$. There is no assertion of sharp dependence on
arbitrarily small error for fixed $\delta$.

## 1. One new register per time step

Put $\gamma=5/4$, $c=(6\gamma^r-4)^{-1}$, $a=2-3c$. Since $\gamma^4>2$,
$$
       \frac1{6\cdot 2^r}\le c\le\frac1{32(L+1)},\qquad
       c+\frac{3c}4\sum_{i=1}^r\gamma^{i-1}=\frac12 .
$$
Start with $D_0=x^2$, $M_0=0$, using $D_j=0$ at all negative indices.
For $j=0,\ldots,L-1$ form
$$
 \begin{aligned}
 T_j&=\sum_{i=1}^r\gamma^{i-1}D_{j-i},\\
 M_{j+1}&=\tfrac12 M_j+cD_j+\tfrac{3c}4 T_j,\\
 D_{j+1}&=1-\big(1-aD_j+(a-1)M_j\big)^2.                         \tag{2}
 \end{aligned}
$$
These quantities cost $L+1$ products in total. For analyzing a fixed
$x\in[\delta,1]$ we may continue the recurrence indefinitely. Write
$R_j=1-D_j$ and $W_j=1-M_j$.

We first verify the invariant
$$
                   0\le cT_j\le M_j\le D_j\le1.
$$
It holds initially. Given the assertion through $j$, all earlier entries
lie in $[0,1]$, whence $M_{j+1}\in[0,1]$ by the weight identity. Also
$T_{j+1}\le D_j+\gamma T_j$ yields $cT_{j+1}\le M_{j+1}$. We have
$$
 \begin{aligned}
 M_{j+1}&\le\gamma M_j+cD_j,\qquad
 W_{j+1}\ge W_j/2,\\
 R_{j+1}&=(aR_j-(a-1)W_j)^2\le W_j^2 .
 \end{aligned}
$$
The last inequality uses $0\le R_j\le W_j$ and $1\le a\le2$.
It gives $R_{j+1}\le W_{j+1}$ if $W_j\le1/2$.
Otherwise the affine lower bound
$W_{j+1}\ge1-\gamma(1-W_j)-c(1-R_j)$ suffices.
In fact the square is convex in $R_j$. At $R_j=W_j$ this square is
$W_j^2\le1-(\gamma+c)(1-W_j)$ since $1+W_j\ge3/2$.
At $R_j=0$ it is $(1-3c)^2W_j^2\le W_j^2-c$ since
$(6-9c)W_j^2\ge1$. This completes the induction.

## 2. Location of the first large entry

Let $t$ be the first index at which $D_t\ge1/16$.
We show $t\le L$ and
$$
                1/4\le 2^t x\le1 .                               \tag{3}
$$
Let $V_j=aD_j-(a-1)M_j$. Then $D_j\le V_j\le2D_j$ and
$D_{j+1}=V_j(2-V_j)\le4D_j$. While $D_j<1/16$,
$D_{j+1}\ge(15/8)D_j$.
Consequently $M_j\le2cD_j$ through the first large entry, by induction
from $M_0=0$ and $M_{j+1}\le\gamma M_j+cD_j$.
Hence $V_j\ge(2-5c)D_j$ before the first large entry and
$$
      D_{j+1}\ge4D_j(1-5c/2-D_j).
$$
Up to time $L$ the $5c/2$ contributions sum to less than $5/64$.
The earlier $D_j$ sum to at most $(1/16)/(1-8/15)=15/112$.
Multiplying the lower factors, or just subtracting the sum of their
deficits from one, gives $D_i\ge4^i x^2/2$ through time
$\min(t,L)$, with the same estimate through $L$ if there was no trigger.
The latter would contradict $x\ge2^{-L}$. The upper bound
$D_t\le4^t x^2$ gives the first inequality of (3). If $t>0$ the other
follows from $4^{t-1}x^2/2\le D_{t-1}<1/16$. At $t=0$ use $x\le1$.

## 3. Decay after the first large entry

We claim that for $k\ge0$
$$
               R_j\le 4^{-k}\qquad(j\ge t+kS).                   \tag{4}
$$
First $M_{t+1}\ge c/16$, and $M_{j+1}\ge M_j/2$.
Thus for the $H$ entries $t+1,\ldots,t+H$ we have
$W_j\le1-d$, where $d=2^{-2r-8}$. Here
$(c/16)2^{-(r+1)}\ge2^{-2r}/192$.
If $H$ consecutive entries of $W$ are at most $B\le1$,
the following $H$ entries are at most $(B+B^2)/2$.
Indeed, the new $W_{j+1}$ uses $W_j$ with coefficient $1/2$
and a weighted sum of $R_{j-i}$ with $0\le i\le r$ and total
coefficient $1/2$. Each is at most $W_{j-i-1}^2$ and all the required
indices are among the last $H$. The improved bound is at most $B$,
so this argument applies successively throughout the following block.

The deficit $1-B$ therefore grows by a factor at least $5/4$ until
it reaches $1/2$. After $8r+32$ such blocks the bound is at most
$1/2$ because $(5/4)^4>2$. Thereafter the bound decreases by a factor
at most $3/4$ in each block. Since
$$
              kS\ge1+(8r+32+8k)H\qquad(k\ge1),
$$
the estimate $R_j\le W_{j-1}^2$ gives (4). The $k=0$ case follows
from the invariant.

## 4. Free readings at successively finer scales

For powers of two $s$ from $S$ down through one set $\lambda_s=2^{1/s}$
and let $d_s=\lambda_s^t$. Then $\lambda_s^s=2$ and
$\lambda_{s/2}=\lambda_s^2$ whenever $s>1$. Use the readings
$$
 \begin{aligned}
 A &= 1+\sum_{j=0}^L\lambda_S^j R_j,\\
 B_s &= \sum_{j=0}^L \lambda_s^{-j}D_j .
 \end{aligned}
$$
Only $d_s$ depends on the unknown trigger and is used exclusively in
the proof. The readings are free polynomial combinations. For all $s$
and positive integers $n$ we have $\sum_{i=0}^{n-1}\lambda_s^{-i}\le2s$.
Indeed multiplying by $1-\lambda_s^{-1}$ bounds the sum by twice
the corresponding sum with $n=s$, where $\lambda_s^{-s}=1/2$.

We claim
$$
        d_S/4\le A\le16S d_S,\qquad
        1/(16d_s)\le B_s\le4s/d_s .                              \tag{5}
$$
For the first lower bound use $1$ if $t=0$, and otherwise
$R_{t-1}>15/16$ and $\lambda_S\le2$. The terms of $A$ before $t$
sum to at most $2S d_S$. For $j=t+i$ with $kS\le i<(k+1)S$ we have
$\lambda_S^{2i}\le4^{k+1}$ and $R_j\le4^{-k}$ by (4).
Thus each term is bounded above by $4d_S\lambda_S^{-i}$. The sum
from $t$ onwards is at most $8S d_S$, proving the upper estimate.
For the lower bound on $B_s$ use just $D_t$. At $j<t$, (3) gives
$D_j\le4^{j-t}$. The weight is at most $2^{t-j}/d_s$, so these
terms sum to at most $1/d_s$. The remaining terms total at most
$2s/d_s$ by the geometric bound.

## 5. Reciprocal correction and exact product count

Given polynomials $Z,B$ with $2^{-h}\le BZ\le2^h$ on the positive
interval, put $U_0=2^{-h}Z$ and apply $U\mapsto U(2-BU)$ exactly
$2h$ times. The total is $4h$ products. The residual $1-BU$ is
squared, so the final residual is in $[0,1/2]$ because
$(1-2^{-2h})^{2^{2h}}\le1/2$ by Bernoulli's inequality.
The sign of every input in this computation is controlled by (5).

At $s=S$ use $Z=A$. Then $1/64\le ZB_s\le64s^2$.
At subsequent scales we already have a polynomial $U_s$ with
$1/2\le B_sU_s\le1$, so
$$
                      d_s/(8s)\le U_s\le16d_s .
$$
Take $Z=U_s^2$ to initialize the next scale $s/2$. Since
$d_s^2=d_{s/2}$,
$$
             1/(2048s^2)\le ZB_{s/2}\le512s .
$$
In the transition from $s=2^{k+1}$ to $2^k$ the lower
bound is at least $2^{-(2k+13)}$. Thus uniformly use $h=2k+13$
at the destination $2^k$, including the first scale $2^p$.
The sum of all reciprocal costs is
$4\sum_{k=0}^p(2k+13)=4p^2+56p+52$.
The $p$ squares linking successive scales, (2), and the final product
$xU_1$ cost $p+L+2$ additionally. By (3),
$1/32\le xU_1\le16$. Dividing by 16 gives the stated output.
All ingredients before the last product are even, giving the required
negative interval as well.
