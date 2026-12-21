# A low-degree correction for the cost of independent coefficients

Use [the independent-output point](ROBUST-GROWTH.md) with $n\to\infty$
irredundant gates, output degree $r$, and $r+1$ algebraically independent
output coefficients in characteristic zero. Set $t=\log_2 n$,
$v=\log_2 t,\ K=n/t,\ E=n^2+4n+1-r$. Assume $r\ge2K$, which
holds in the near-extremal regime. Write $z_i$ for the added pivot
degree and $a_i\ge b_i>0$ for the input degrees. Define
$$
 x_i=\max(0,\log_2(z_i/a_i)),\quad y_i=\log_2 z_i,\quad
 \rho_i=\tfrac12\left({\bf1}_{(y_i-2+x_i,y_i]}+
                          {\bf1}_{(y_i-x_i,y_i]}\right).
$$
Thus even $z_i\le a_i$ contributes a unit of mass, with density
one half on an interval of length two. Put
$$
 F=\sum_{z_i>2K}\rho_i,\qquad
 \Xi=\int_{\log_2 r}^{\infty}\left(2F/K-(F/K)^2\right).
$$

**Claim.** For every such field point, without a cap on intermediate degrees,
$$
                      E/K^2\ge t-v-5/3-\Xi-o(1).                  \tag{1}
$$
The little-oh is uniform. The signed term $\Xi$ is at most twice the
number of pivots above $r$, divided by $K$. In particular (1) gives
an upper bound $5/3$ on the limsup of the bounded denominator remainder
for the degree-capped problem. The estimate here alone leaves a signed high tail. In the
[unrestricted argument](EXPLICIT-TRANSFER.md) we apply just its
low-degree part to one actual prefix, then use
[the reverse-space argument](REVERSE-TAIL.md) to handle the high tail.

## 1. Transmit the low subspace only once

Let $s$ be the number of new pivots at most $2K$, listed in increasing
order as $v_1,\ldots,v_s$. The subspace of the final register space
of degree at most $2K$ has basis $1,X$ and reduced monic vectors
at those $s$ pivots. Recording just that subspace costs at most
$\sum_{j=1}^s(v_j-j-1)$ scalars. Allow that basis at the start.
Skip the gates whose new pivots were at most $2K$, performing the
others in their original order.

This is a count of parameters for the original output. After every
step the new list spans the old prefix plus the recorded subspace.
Indeed a skipped gate is a linear combination of old registers
and a vector of degree at most $2K$ in the final space. Adding the
low subspace does not change any high pivot of the prefix, as the
leading term above $2K$ is unaffected. Each remaining gate therefore
adds its original pivot, with its actual factors still available.

For the $j$-th high gate use the ordinary raw count $2(s+j+1)$,
less the forced coordinate charges of [ENERGY §1](ENERGY.md)
computed in the enlarged prefix. Define
$$
          L=\sum_{i=1}^s{\bf1}_{(\log_2 v_i-1,\log_2 v_i]} .
$$
The charges over all high gates sum to at least
$$
                        \int F^2+2\int FL-(n-s).
$$
Indeed the [overlap argument](ENERGY.md) applies also when the
older vector has the half-height density of a downward pivot. In its
pair estimate the length of that vector's top interval is zero.
For a current gate with $z_i\le a_i$ the charge is at least the
number of preceding positive pivots, and each individual overlap
is at most $1/2$. A low pivot with the displayed unit-box density
is just an old label of top length one. The initial pivot 1 is not
needed in the overlap estimate.

The readout still costs at most $n+2$. In the raw count
$n^2+4n+2$ we thus save at least
$$
 s^2+3s-\sum_{j=1}^s(v_j-j-1)+\int F^2+2\int FL-(n-s).
$$
Put $x=s/K,\ \mu=K^{-1}\sum_j\delta_{v_j/K}$. Dividing by $K^2$
and using independence gives
$$
 E/K^2\ \ge\ \tfrac32 x^2-\int z\,d\mu(z)
                       +K^{-2}\int(F^2+2FL)-o(1).                 \tag{2}
$$

## 2. A low-end occupancy estimate

Use $u>0$ and write
$f(u)=F(\log_2(Ku))/K,\ l(u)=L(\log_2(Ku))/K=\mu([u,2u))$.
In these coordinates integration is with respect to
$d\log_2u=du/(u\ln 2)$. We have $f=0$ below $1/2$,
$l=0$ above 2, and
$$
 \begin{split}
  0\le l(u)&\le\min(u,2-u)+O(1/K)\quad(1/2\le u\le2),\\
  0\le f(u)&\le 2u-1+O(1/K)\quad(1/2\le u\le1).
 \end{split}
$$
The first bound uses distinct integer pivots. In the second range every
contributing high pivot is in $(2K,4Ku]$, and its density is at most
one half there. This holds because $a_i\ge z_i/2>K$.

For $u\in[1/2,2]$ the maximum of $2f-f^2-2fl$ under the bounds on f,
ignoring $O(1/K)$, is a convex function of $l$, as a supremum of
affine functions. Bound it by the secant from 0 to $\min(u,2-u)$.
Equivalently
$$
             2f-f^2-2fl\le g(u)-u\,p(u)l+O(1/K)
$$
with
$$
 \begin{split}
 g(u)&=\begin{cases}1-4(1-u)^2& 1/2\le u\le1,\\1&1\le u\le2,\end{cases}\\
 p(u)&=\begin{cases}
 0&0\le u<1/2,\\
 4-2/u&1/2\le u\le 2/3,\\
 10/u-5-4/u^2&2/3\le u\le1,\\
 1&1\le u\le2.
 \end{cases}
 \end{split}
$$
To check the secant, the maximizing f is $(1-l)_+$, capped by
$2u-1$ when $u\le1$. The endpoint errors are uniform since the
maximizers stay bounded and the secant slopes are bounded, including
as $u\to2$.

Now $\int_{1/2}^2g\,d\log_2u=1+5/(2\ln2)-3$.
For the range $2\le u\le r/K$ use $2f-f^2\le1$.
The remaining contribution is exactly $\Xi$. Since
$\int F=n-s$ and $\log_2(r/K)\le t+v+o(1)$, (2) yields
$$
 E/K^2\ge t-v-\Xi-\left(\frac5{2\ln2}-3\right)
         -2x+\tfrac32 x^2-\int(z-J(z))\,d\mu(z)-o(1),
 \qquad J(z)=\frac1{\ln2}\int_{z/2}^z p(u)\,du .
$$
The tangent inequality $2x-3x^2/2\le24/25-2x/5$ and distinctness
of the low integer pivots give (1) once
$$
  \frac5{2\ln2}-3+\frac{24}{25}
        +\int_0^2(z-2/5-J(z))_+\,dz<\frac53 .                    \tag{3}
$$
Indeed the positive part is continuous, and the corresponding integral
against $\mu$ is bounded by the full Riemann sum with mesh $1/K$.

## 3. A short integer check

[endpoint_loss.py](endpoint_loss.py) verifies (3) in standard Python. [Replay](endpoint-loss-replay.txt).
Use $693/1000<\ln2<7/10$ from the series for
$2\operatorname{arctanh}(1/3)$. With $N=256$, on each interval
$[i/N,(i+1)/N]$ the smaller of the endpoint values of p is a lower
bound, since p increases then decreases to 1 and stays constant.
Round that bound down in units $10^{-6}$. For z in the same interval,
the interval $[z/2,z]$ contains the complete mesh intervals from
index $\lceil(i+1)/2\rceil$ up to and excluding i, if any.
Multiply their lower integral by $10/7$ to bound $J(z)$ from
below. Use $(i+1)/N$ in the positive term. This bounds the
integral in (3) by $201325464100/2293760000000<9/100$.
Even the latter bound suffices for (3).
