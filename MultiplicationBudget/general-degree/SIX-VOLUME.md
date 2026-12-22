# Rowwise strengthening of the 50/57 cover

Keep the hypotheses and all sixteen boxes of [B-THREE-32](B-THREE-32.md), with
$N=50$, $D=68/5$, $C=57$, $b=C/9$ and $y=|\gamma|>0$.
Define the weight-two radius
$$
 \mathcal Z=\max\left\{
   \max_{1\le m\le13}|Y_{32-2m}|^{1/m},\
   \max_{3\le m\le13}\left(\frac{|Y_{29-2m}|}{Ny}\right)^{1/m}
 \right\}.
$$
This uses exactly the same 24 coefficients as $R$. The calligraphic
letter distinguishes this radius from the even generator in B-CONE-32.

**Claim.** Any miss must satisfy all three strict inequalities
$$
 \mathcal Z>D y^{2/3},\qquad
 |\Delta|<b y\mathcal Z/D,\qquad
 |\Lambda|<C^2 y (\mathcal Z/D)^2 .
$$
This strengthens the three-row criterion and gives a unit-cube
coverage fraction strictly above **99.997403 percent**.

## Reusing the certificates

Put $r=\max(\mathcal Z/D,y^{2/3})$ and
$z=\max(r,\sqrt{|q|}/C,|\Omega|/b)$ with $q=Q_{12}$.
The definition gives
$$
 |c|\le Dz/16,\qquad |Y_{32-2m}|\le (Dz)^m,\qquad
 |Y_{29-2m}|/y\le N(Dz)^m
$$
on the indicated ranges. Also $y^2\le z^3$. In each even or odd
shifted coefficient the power of $z$ in a raw entry plus the power
from the shift equals the weight of the resulting term. The terms
in $q,\Omega$ use $|q|\le C^2 z^2$ and $|\Omega|\le bz$.
Thus all the original bounds $|L_j|\le H_jz^{m_j}$ of
B-THREE-32 (5) hold, including both appended entries.

If $z$ equals either of its last two choices, the original outer
tests give an exact program. Otherwise $z=r$. When
$\mathcal Z\le D y^{2/3}$, dilation to $y=1$ then gives $z=1$ in
the normalized coordinates, since every term in the maximum has
weight two. At that scale the sharper central bounds $B_j(|q|)$
hold by the same termwise calculation. Consequently one of the six
central boxes applies. A miss therefore requires $z=\mathcal Z/D$
strictly greater than all three other terms, proving the claim.
No new interval boxes are needed.

To compare with the radius test, normalize $R=1$ if $R>0$ and put
$t=Ny$. For $t\ge1$ we have $\mathcal Z\le1<D y^{2/3}$ since
$D^3>N^2$. For $t<1$ every term in the odd maximum is bounded
by $t^{-1/3}$ and the even terms are at most one. Thus
$\mathcal Z/D\le1/(Ny^{1/3})$. This gives the three inequalities
of B-THREE-32 after undoing dilation. The case $R=0$ already has
$\mathcal Z=0$.

## Unit-cube volume

Since $R\le1$ in the cube, a possible miss has $0<t=Ny<1$.
Also $\mathcal Z>D y^{2/3}>t^{2/3}$. At fixed $\gamma$ and fixed
other 24 active entries, the triangular map from $Y_{27},Y_{25}$
to $\Delta,\Lambda$ preserves area. The fraction of the square which
can remain uncovered is therefore bounded by
$$
 bC^2 y^2 (\mathcal Z/D)^3\,{\bf1}_{\mathcal Z>t^{2/3}} .
$$
The signs of $\gamma$ have equal weight and $y$ is uniform on $[0,1]$.
Hence the remaining fraction is at most
$$
 \frac{C^3}{9D^3 N^3}
 \int_0^1 t^2\,
 \mathbb E[\mathcal Z^3{\bf1}_{\mathcal Z>t^{2/3}}\mid t]\,dt.
 \tag{1}
$$

At fixed $t$ the 24 entries in the two maxima remain independent
uniform real coordinates in $[-1,1]$. The distribution function is
$$
 F_t(x)=\min(1,x^{91})\prod_{m=3}^{13}\min(1,t x^m)
                 \qquad (x\ge0),
$$
using $\sum_{m=1}^{13}m=91$. For $0\le x\le1$ this is
$t^{11}x^{179}$.

First replace the truncated moment in (1) by
$\mathbb E[\max(1,\mathcal Z)^3\mid t]$. The resulting integral is
$$
 I=\frac13+3\int_1^\infty x^2
      \int_0^{x^{-3}}t^2 (1-F_t(x))\,dt\,dx .
$$
Here $F_t(x)=1$ above $t=x^{-3}$. Integrating the $1$ gives
$1/6$ in addition to the initial $1/3$. For $3\le j\le13$,
on $x^{-(j+1)}\le t\le x^{-j}$ the distribution is
$t^{j-2}x^{\sum_{m=3}^j m}$, using zero as the lower endpoint
when $j=13$. Consequently
$$
 I=\frac12-3\sum_{j=3}^{13}\frac1{j+1}
 \left(\frac{2}{j(j+1)}
       -{\bf1}_{j<13}\frac{2}{(j+1)(j+2)}\right)
  =\frac{876869381}{2164322160}.
$$

The replacement overcounts by the weighted mean of
$(1-\mathcal Z^3){\bf1}_{\mathcal Z\le1}
 +\mathcal Z^3{\bf1}_{\mathcal Z\le t^{2/3}}$.
Integrating $dF_t=179 t^{11}x^{178}dx$ on these two intervals
and then integrating against $t^2dt$ gives corrections
$3/(182\cdot14)$ and $179\cdot3/(182\cdot406)$ respectively.
Thus (1) equals
$$
 \frac{C^3}{9D^3N^3}
 \left(I-\frac{3}{182\cdot14}-\frac{179\cdot3}{182\cdot406}\right)
 =\frac{170783434253371}{6578477405660160000}
 <\frac{25961}{10^9}.
$$
The four free entries do not affect this count. The script
[six_volume.py](six_volume.py) checks the rational arithmetic.
See the [replay](b-three-check-replay.txt). The result transfers
to weighted dilations of the unit cube by homogeneity.
