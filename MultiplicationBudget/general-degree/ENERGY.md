# A sharp loss estimate at bounded degree, including cancellations

We use the independent-output point of [ROBUST-GROWTH](ROBUST-GROWTH.md).
There are $n$ nonredundant products. Write $z_i$ for the new pivot at gate $i$
and $a_i\ge b_i>0$ for its input degrees. Thus $z_i\le a_i+b_i$.
The raw parameter deficits $c_i$ satisfy $\sum_i c_i\le E=n^2+4n+1-r$.
All logarithms are to base two.

**Theorem.** Let $I$ be **any subset** of the gates and let $M$ bound $z_i$
for $i\in I$. For every integer $1\le d<M$,
$$
        \sum_{i\in I}(c_i+1)\ \ge\
             \frac{(|I|-d)_+^2}{\log(M/d)+2}.                         \tag{1}
$$
There is no restriction on cancellations or on the degrees outside $I$.
For $I$ all gates and $M=O(n^2)$, with $t=\log n$, this gives
$$
           E\ge\frac{n^2}{t+\log t}
                          -O\left(\frac{n^2}{t^2}\right).             \tag{2}
$$
The same leading constant holds if $M=n^{2+o(1)}$. These estimates do not
assert any such bound on the intermediate degrees in unrestricted MF-25.

## 1. What a gate pays for

Fix gate $i$ and write $a=a_i,b=b_i,z=z_i$. There are $i$ positive old
pivots, namely $1$ and the $z_j$ for $j<i$. In a pivot basis over the earlier
parameter field, an old pivot $v$ costs $[v>a]+[v>b]$ forced zero input
coordinates. Additionally, for $0<v<b$ with $a+v>z$ and $a+v$ absent
from the old pivots, the $v$-coordinate of the smaller input is forced.
Indeed, reduce the product against the old monic pivot basis in descending
degrees above $z$. At a missing degree $a+v$ the residual coefficient
must be zero. The unknown coordinate enters there with the nonzero leading
coefficient of the larger input, and lower coordinates cannot yet occur.
At each old pivot the reduction multiplier is already determined.
The larger input and all remaining free coordinates therefore suffice
to recover both inputs. In particular the sum of these charges is at most $c_i$.

The only old pivots $v\le b$ with $a+v>z$ escaping this additional charge
satisfy
$$
                 w=a+v>z,\qquad w\text{ an old pivot}.               \tag{3}
$$
This includes $v=b$ if $a+b>z$, since the top product degree must then
be an old pivot. Pair each such $v$ with $w$. These pairs are disjoint:
their first entries are at most $b$, their second entries exceed $a$,
and the map $v\mapsto a+v$ is injective. The charge on $w$ is two.

In particular $c_i$ is at least the number of old positive pivots exceeding
$z-a$. Every such pivot has one charge available, using the two charges
together on each pair (3). This also follows from the growth lemma of
[ROBUST-GROWTH](ROBUST-GROWTH.md).

## 2. Densities on the logarithmic degree axis

Retain the gates in $I$ with $z_i-a_i\ge d$ and call their set $G$.
For each $i\in G$ put
$$
 y_i=\log z_i,\qquad x_i=\log(z_i/a_i),\qquad B_i=\frac{z_i^2}{4a_i}.
$$
We have $0<x_i\le1$ because $a_i<z_i\le 2a_i$, and
$B_i\ge z_i-a_i$ by $(2a_i-z_i)^2\ge0$. Define
$$
 \rho_i(s)=\frac12\left(
       {\bf1}_{(\log B_i,y_i]}(s)+{\bf1}_{(\log a_i,y_i]}(s)\right).
$$
The two intervals have lengths $2-x_i$ and $x_i$. Thus $\rho_i$ has
integral one, takes values in $[0,1]$, and is supported in
$[\log d,\log M]$. Associate $\rho_i$ to the pivot $z_i$.
Write $\sigma_v$ for the function associated to an old pivot $v$,
setting it equal to zero for pivot $1$ and for every unretained gate.

**Overlap bound.** For every $i\in G$,
$$
             2\sum_{j\in G,\ j<i}\int \rho_i\rho_j\ \le\ c_i.        \tag{4}
$$

To prove this, revert to $a,b,z$ at the current gate. For an unpaired
old pivot $v>a$, the two charges suffice since $\int\rho_i\sigma_v\le1$.
For $v\le a$, the overlap is at most $1/2$ because $\sigma_v$ is
supported below or at $\log a$. If there is no charge on an unpaired
$v\le a$, then $v\le b$ and $v\le z-a\le B_i$, so the overlap vanishes.

For a pair (3) we show
$$
                   \int \rho_i(\sigma_v+\sigma_w)\le1.               \tag{5}
$$
Only the case of a retained $w$ needs attention. Put $\delta=\log(w/z)>0$,
and let $x$ be the length of the top interval on which $\sigma_w=1$.
If $x\le\delta$, then $\sigma_w\le1/2$ almost everywhere below $\log z$.
Each overlap in (5) is at most $1/2$.

If $x>\delta$, exactly $\delta$ of the integral of $\sigma_w$ lies
above $\log z$. On the longer interval of $\rho_i$ the integral of
$\sigma_w$ is at most $1-\delta$, and on the shorter one at most $x_i$.
Hence
$$
 \int\rho_i\sigma_w\le\frac{1-\delta+x_i}{2}.
$$
Since $v\le b\le a$, only the longer interval can meet $\sigma_v$ in
positive measure. Bounding $\sigma_v$ by one gives
$$
 \int\rho_i\sigma_v\le\frac12\bigl(\log(4av/z^2)\bigr)_+
                      \le\frac{1-x_i+\delta}{2}.
$$
The last inequality uses $2v\le a+v=w$, so $4av/z^2\le 2aw/z^2$,
and $1-x_i+\delta\ge0$. Adding proves (5), which uses precisely the
available two charges on the pair. Summing over old pivots proves (4).

## 3. Summing the losses

Cauchy's inequality for the sum of the densities, followed by (4) and
$\int\rho_i^2\le1$, gives
$$
 \frac{|G|^2}{\log(M/d)}\le\int\left(\sum_{i\in G}\rho_i\right)^2
                           \le\sum_{i\in G}(1+c_i).
$$
Each of the $u=|I|-|G|$ discarded gates in $I$ has $z_i-a_i<d$.
By §1, its cost is at least $(i-d)_+$, since at most $d-1$ distinct
positive integer pivots can be below $d$. Summing over these distinct
indices gives at least $(u-d)_+^2/2$. Thus
$$
 \sum_{i\in I}(1+c_i)\ge\frac{|G|^2}{\log(M/d)}+\frac{(u-d)_+^2}{2}
                \ge\frac{(|I|-d)_+^2}{\log(M/d)+2}.
$$
This proves (1). Taking $I$ all gates and $d=\lceil n/\log n\rceil$
proves (2). The case of a smaller $M$ is covered by enlarging the bound.

## 4. Consequence for a degree-restricted model

Fix $C>0$. Suppose the coefficient vectors at degree $r$ from programs
with at most $m$ products and every register of degree at most $C m^2$
satisfy no nonzero rational polynomial relation. The independent-output
argument applies after also imposing that the higher register coefficients
vanish. Dropping redundant gates preserves the bound. Then $n\le m$,
$M=Cm^2$ is admissible, and $r\le n^2+4n+1$. If $n<m/2$ the bound below is
immediate. Otherwise take $d=\lceil m/\log m\rceil$ and all gates in (1).
The resulting upper bound on $r$ increases with $n\le m$ and gives
$$
      r\le m^2-\frac{m^2}{\log m+\log\log m}
                  +O_C\left(\frac{m^2}{(\log m)^2}\right).
$$
Above this threshold a rational coefficient relation therefore precludes
Euclidean density in the restricted model. The estimate permits products
whose leading terms cancel against old registers and arbitrary orders of the
new pivot degrees.

A necessary condition in the unrestricted problem follows by selecting
only the gates below a threshold in (1). For a sequence of independent
outputs of degrees $r$ with
$$
       (m^2-r)\log_2 m/m^2\ \longrightarrow\ \lambda<\infty
$$
we have $n/m\to1$. For each fixed $\eta\ge0$, use $M=m^{2+\eta}$,
$d=\lceil m/\log m\rceil$ and $E\le m^2+4m+1-r$. Then
$$
  \limsup \frac{\#\{i:z_i\le m^{2+\eta}\}}m
                 \ \le\ \sqrt{(1+\eta)\lambda}.
$$
In particular beating the coefficient one by any fixed amount would
require a positive fraction of new pivots above $m^{2+\eta}$ for some
fixed $\eta>0$. A small number of exceptional very high products cannot
give that improvement on an independent-output component.

## 5. Matching the estimate without exceeding the output degree

Write $d_{\le}(m)$ for the maximum exactly as in MF-25 except that every
multiplication, including auxiliary ones, must have degree at most the
target degree. Then, with $t=\log m$,
$$
  m^2-d_{\le}(m)=\frac{m^2}{t+\log t}
                              +O\left(\frac{m^2}{t^2}\right).         \tag{6}
$$
Indeed $r\le m^2+4m+1$ for any dense target by the independent-output
argument, so §4 gives one direction. For the other direction we check
the [tapered construction](GENERAL-TAPERED.md) at its own top degree
$R=B+aD$. In the remainder of this section the notation is local to that
construction. In particular $r$ now denotes its chain-length parameter.

The width formula in §6 of the construction gives $B\le U^2+3aU$.
Since $D=o(U)$ and $U+2a\le m$, this gives $R<m^2$ for large $m$.
For $j=0,1$ the two widths $M_jL_j$ are each $\Omega(m^2)$, by (12)
there and $M_0=a/(2G)$, $M_1=a/(4G)$. Hence uniformly in $j$,
$$
                M_j(L_j+r+1)<B
$$
for large $m$, since $B-M_j L_j=\Omega(m^2)$ and $M_j(r+1)=o(m^2)$.

* The bounds $aD_s,T_v$ in §4 there bound the actual chain and tree
  products before any subtractions. They increase along each chain and
  tree. For the group ending at depth $h_j$ the resulting $T_b$ is
  smaller than the next group width if $j<k$, and at most $aD$ if $j=k$.
  This also bounds every intermediate in the root Horner computation
  after allowing for its shifts, since
  $P_j+(M_j-1)L_j+T_b\le R$. The top Horner term uses degrees at most
  $aD$ before the shift by $B$.
* The precomputed powers in $z=x^M$, including those for the coefficient
  polynomials $C_{juv}$, have degrees $O(MG^2S(r+1)^2)=o(m^2)$.
  Here $M$ is the construction's integer parameter, with $a=GSM$.
  Make every required binary power without overshooting its exponent.
  For the base subtraction, the geometric sums need powers at most
  $M_j$ of bases of degree at most $L_j+r+1$. The product with
  $C_{juv}(z)$ and the shift by $P_j$ have degree at most
  $P_j+M_jL_j+O(MG^2S(r+1)^2+M_j(r+1))$. The error here is
  $O(Ga(r+1)^2)=o(aD)$, since $D\ge30\cdot 2^{r-k}$.
* The correction polynomials use powers at most $M_j$ of $xy_j$.
  The block Horner steps can use the actual highest block, so their
  degrees are at most $(M_j-1)(L_j+1)$, apart from precomputed powers
  which are already bounded. After each prefix shift the degree is below
  $B$ by the positions of the gaps in (10) there.

Thus all gates can meet the degree bound $R$, including those used
away from the inverse-function base point. Scaling the input and output
does not increase any degree. Exact evaluation at degree $R$ suffices for
(6). The same estimate holds for any intermediate-degree cap between
the target degree and a fixed constant times $m^2$.

## 6. Independent finite checks

Run `python -B energy.py` with assertions enabled. The script uses only the
standard library. It records each integral of a product of two densities
by two raised to **four times** that integral. This is a rational number,
obtained by multiplying four endpoint ratios with empty intersections
assigned ratio one.

For old positive pivot sets containing $1$ and contained in $[1,10]$,
the script tests all input choices, taking the product degree when new
and every missing positive lower degree when the top degree is old.
For the old densities it independently permits every integer shape
parameter $h$ with $h<v\le2h$, where $v$ is the old pivot.
This tests 11,584 local cases, including 4,416 drops, 3,136 cases with
$z\le a$ and 1,520 paired collisions at gates with $z>a$.
It also checks (1) for 1,920 reproducible subsets of simulated pivot
histories. The allowed histories relax the circuit constraints. Neither
the theorem nor its application depends on these checks.
