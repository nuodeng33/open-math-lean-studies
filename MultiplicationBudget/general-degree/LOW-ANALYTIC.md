# An analytic low-end loss below 1.59

Keep [ENDPOINT-LOSS](ENDPOINT-LOSS.md) §§1–2 through the bounds on f and l. This replaces
the secant estimate from that point on, without using a mesh test.
In particular it improves the constant $5/3$ there to at most $1.5884$,
including when applied to the retained densities in
[EXPLICIT-TRANSFER §3](EXPLICIT-TRANSFER.md).
As in that argument all density errors $O(1/K)$ on the fixed
interval $[1/2,2]$ contribute only $o(1)$.

## 1. Choosing the secant

Use case 0 if $\mu([1,2])\le2/5$, case 1 otherwise. Set $q=1/4$
in case 0 and $q=1/2$ in case 1. Write $I_b=|[u,2u)\cap[b,b+1]|$.
The bounds $L\le l(u)\le H$ up to $O(1/K)$ are
$$
\begin{array}{c|cc}
 &L&H\\ \hline
0&0&I_0+\min(I_1,2/5)\\
1&(I_1-3/5)_+&I_0+I_1 .
\end{array}
$$
Indeed each interval has mass at most its length plus $O(1/K)$
by distinctness of the integer pivots. In case 1 at most $1-I_1$
plus this error of the upper-half mass lies outside the given interval.

Let $C=\min(2u-1,1)$ and
$A(l)=w(2-2l-w)$ with $w=\min(C,1-l)$, $0\le l\le1$.
This is the maximum of $2f-f^2-2fl$ over $0\le f\le C$.
For $u\ge1$ the same bound applies even for $f>1$.
By convexity in l take the secant
$$
  2f-f^2-2fl\le g(u)-uP(u)l+O(1/K),\qquad
  P=\frac{A(L)-A(H)}{u(H-L)},\qquad
  g=A(L)+uPL .
$$
Use the limiting values at endpoints. All slopes are bounded.
Set g and P to zero outside $[1/2,2]$.
Write $g_0=1-4(1-u)^2$ on $[1/2,1]$, and $g_0=1$ on
$[1,2]$. In case 0 one has $g=g_0$ throughout. In case 1,
with $L$ as in the table, use
$$
 g=\begin{cases}
 g_0&1/2\le u\le4/5,\\
 g_0+(uP-4u+2)L&4/5\le u\le9/10,\\
 1-LH&9/10\le u\le2 .
 \end{cases}
$$
The two kernels are given in order by the following endpoints and
successive pieces.
$$
\begin{array}{c|l}
0 & 1/2,\ 2/3,\ 7/10,\ 1,\ 8/5,\ 2\\
 & 4-2/u,\quad 10/u-5-4/u^2,\quad
      5+\frac{16}{7(5u-7)}-\frac{79}{35u},\quad \frac8{5u},\quad 1\\
1 & 1/2,\ 2/3,\ 4/5,\ 9/10,\ 1,\ 7/5,\ 2\\
 & 4-2/u,\quad 10/u-5-4/u^2,\quad
     13+\frac{49}{2(5u-8)}-\frac9{2u},\quad
     \frac{18}{5u}-3,\quad 2-\frac7{5u},\quad 1 .
\end{array}
$$

Put $b=\ln2$ and
$$
 Z(z)=z-q-\frac1b\int_{z/2}^z P(u)\,du,\qquad
 B=\frac1b\int_{1/2}^2\frac{g(u)}u\,du-1+\frac{(2+q)^2}{6}.
$$
Since $2x-3x^2/2\le (2+q)^2/6-qx$, the low-end loss is bounded by
$$
                       B+\int_0^2 Z(z)_+\,dz+o(1).                 \tag{1}
$$
As in the earlier estimate, interchange the l term with $\mu$, and
bound the integral against $\mu$ by the full Riemann sum of the
continuous positive part. The term $-1$ in B accounts for starting
the upper bound one at $u=2$.

## 2. Two signed integrals

All terminating decimals below are rational numbers. Define
$T=B+\int_q^x Z+\int_w^2 Z$ with the following choices.
Direct elementary integrals give
$$
\begin{array}{c|cc|c|rrrr}
 &x&w&T& Z(x)&Z(x')&Z(w')&Z(w)\\ \hline
0&.9&1.9&<1.580&(0,.066)&<0&<0&(0,.018)\\
1&.7&1.5&<1.570&(0,.018)&<-.018&<0&(.010,.011)
\end{array}
$$
Here $(x',w')=(1,1.8)$ in case 0 and $(.75,1.4)$ in case 1.
The evaluations are detailed in §3.

We check that the signed integrals miss little of the positive part.
On smooth pieces
$$
                    Z'=1-(P(z)-P(z/2)/2)/b .
$$
Before $1/2$ one has $Z=z-q$. On $[1/2,2/3]$ the derivative
is decreasing. On $[2/3,.9]$ both kernels are at least one.
Indeed $10/u-5-4/u^2$ increases up to $4/5$, and each of
the third rational pieces is concave with both endpoint values
at least one. Thus $Z\ge0$ on $[q,x]$ in both cases.

In case 0 the lower bound one continues to $u=1$. On $[1,1.6]$
the derivative of Z is increasing, since $P(z)=1.6/z$ decreases
and $P(z/2)$ increases there (the third rational piece is increasing
through .8 by differentiation). On $[1.6,2]$ the derivative is
positive since $P(z)=1,\ P(z/2)\ge1$. Hence Z is negative
on $[1,1.8]$, by convexity on the first part and increase on the
last. It is positive on $[1.9,2]$. The missed positive integral
is at most $.1\cdot.066+.1\cdot.018=.0084$.

In case 1, on $[.75,.9]$ one has $Z'\le1-1/b<-.4$.
On $[.9,1]$ the derivative is at most $1-.6/b<1/7$.
Thus Z remains negative from .75 to 1. On $[1,4/3]$,
$P(z)-P(z/2)/2=.6/z$, and on $[4/3,1.8]$ it is at most .5.
Thus Z increases from 1 to 1.8. On $[1.8,2]$ one has
$Z'\ge1-.7/b>-.015$, so Z stays positive from 1.5 to 2.
The missed positive integral is at most
$.05\cdot.018+.1\cdot.011=.002$.

In particular the maximum of the two bounds before the $o(1)$
is at most $1.5884<1.59$.

## 3. Arithmetic details without subdivision

To evaluate T, one primitive from 0 to z of Z is
$$
 \frac{z^2}2-qz-\frac1b
       \left(\int_0^{z/2}uP(u)\,du+
             \int_{z/2}^z(z-u)P(u)\,du\right).
$$
Substitution of the displayed rational pieces gives the following
two exact values of $bT$:
$$
\begin{aligned}
 &\frac{6313}{2800}+\frac{24547}{1400}\ln2
  -\frac{347}{35}\ln3+\frac{91}{10}\ln5
  -\frac{763}{50}\ln7+\frac{1501}{350}\ln19,\\
 &\frac{249}{400}+\frac{20191}{150}\ln2
  -\frac{597}{10}\ln3-\frac12\ln5-\frac{1359}{100}\ln7.
\end{aligned}
$$
For reproducibility the entries of each row below are the coefficients
of $1,\ln2,\ln3,\ln5,\ln7,\ln19$ in $bZ(z)$ in that order.
$$
\begin{array}{c|r|rrrrrr}
 &z&&&&&&\\ \hline
0& .9 &-17/14&493/20&-262/35&334/35&-59/5&0\\
 &1&-12/7&3653/140&-12&429/35&-59/5&0\\
 &1.8&-7/10&-267/140&-158/35&151/35&0&0\\
 &1.9&-11/20&-1/140&32/35&27/7&0&-79/35\\ \hline
1& .7&-3/14&121/5&-12&10&-10&0\\
 &.75&5/12&137/4&-22&0&0&0\\
 &1.4&-41/70&-63/2&81/5&-5&13/2&0\\
 &1.5&-79/60&-207/5&131/5&5&-7/2&0
\end{array}
$$
One may use the following lower bounds for the five logarithms
and add $10^{-8}$ for their upper bounds:
$$
 10^{-8}(69314718,\ 109861228,\ 160943791,\ 194591014,\ 294443897).
$$
For instance reduce each argument by a power of two into $[1,2]$.
For an argument in this interval write it as $(1+y)/(1-y)$.
Use the first ten terms of $2\sum_{j\ge0} y^{2j+1}/(2j+1)$
with error at most $2y^{21}/(21(1-y^2))$. This proves all the
stated strict inequalities by rational arithmetic.
