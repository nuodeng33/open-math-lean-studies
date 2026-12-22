# An independent verification of the real degree-44 quartic wall

This note checks the [quartic directions](QUARTIC-DIRECTIONS-44.md),
[marked positions](QUARTIC-MARKS-44.md),
[full hypersurface](QUARTIC-WALL-44.md) and
[density estimates](QUARTIC-STRATA-44.md).
The underlying model starts with $1,X$ and allows arbitrary real
linear combinations and at most seven nonscalar multiplications.
All closures below use the Euclidean topology **among polynomials of
degree exactly 44**. A regular program has a locally surjective
coefficient differential.

The wall $Y_{39}-10Y_{42}Y_{41}/11=0$ in the centered monic slice
lies in the closure. The estimates on its successive strata hold
with the other coefficients free. The five-position calculation
is a separate statement about a partial test for products. The proof of
the wall uses the full chart directly and is independent of the
genericity assumptions of that partial test. These results leave
the existence of an open gap in the full coefficient space undecided.

## 1. The basis, the chart and the physical lift

For a centered monic $Y$ set
$$
 a=Y_{42}/11,\qquad b=Y_{41}/11,\qquad c=(Y_{40}-55a^2)/11,
 \qquad t=X^4+aX^2+bX+c .
$$
The polynomial $Y-t^{11}$ has degree at most 39. The 40 monic
polynomials $X^i t^j$ for $0\le i<4,\ 0\le j\le9$ have distinct
degrees $0,\ldots,39$. Their coefficients in the remainder are
$P_j,A_j,B_j,C_{9-j}$ in order of increasing $i$. The three
parameters of $t$ followed by these 40 numbers give polynomial
coordinates with polynomial inverse. The absolute Jacobian
determinant from these coordinates to the original coefficients
is $11^3$ by triangularity. In particular
$$
 C_0=Y_{39}-110ab=\Delta,\qquad
 E=\langle1,X,X^2,X^4\rangle
$$
and $P_0,P_1,A_0,B_0$ span the free output adjustments.

Take $y=|C_0|>0$, $\tau=\sqrt[3]{C_0/4}$, and any $N>0$.
The basis and relation are
$$
 l=t/N,\qquad U=\tau X/N^{2/3},\qquad
 U^4=\mu l+\alpha U^2+\beta U+\chi,
$$
where
$$
 (\mu,\alpha,\beta,\chi)
 =(\tau^4/N^{5/3},-a\tau^2/N^{4/3},-b\tau^3/N^2,-c\tau^4/N^{8/3}).
$$
The slots $4j+i$ represent $l^jU^i$ and have nonzero leading coefficients.
In the limiting ring with $U^4=0$ the slots remain a basis by division
by a monic polynomial in $U$. Slot products depend polynomially on the
four table entries. The gate count is taken in the actual real variable.

Use the chart of [QUARTIC-DIRECTIONS-44 §1](QUARTIC-DIRECTIONS-44.md)
with $l$ for its quartic variable. Write $k,h,j,n,i,v,g,\ell$ for
the entries of $H,T$. Products one and two form $X^2,X^4$. For the
third set $d=(n-1)/2$, $e=g-kd$. The product
$$
 (l+eU+dU^2)(l+(k-e)U+(n-d)U^2)
$$
gives $H$ modulo $E$, since $U^4\in E$. To check the fourth product
set $p=h-k,\ q=i-n,\ J=l+pU+qU^2$. Direct reduction gives
$$
 T-HJ\equiv B H+d_1Ul+d_2U^2l+d_3U^3 \pmod E,
$$
$$
 B=-nq\mu,\quad d_1=j-nq\beta-gq\mu-kB,\quad
 d_2=v-kp-nq\alpha-nB,\quad d_3=\ell-gq\alpha-gB.
$$
For $b_*=g-np-kq+2pq\ne0$, take
$$
 d_0=(qd_1+pd_2-d_3)/b_*,\quad
 e_1=d_1-(p-k)d_0,\quad e_2=d_2-(q-n)d_0 .
$$
Then $(H+d_0l+e_1U+e_2U^2)J+(B-d_0)H$ gives $T$ modulo $E$.
This argument works without a monicity assumption on $l$ and for
either sign of $U/X$.

Each positive discriminant $D_u=u^2-4P$ yields one actual product
$(L+\sqrt{D_u}N_u)(L-\sqrt{D_u}N_u)/4$ with the two linear
combinations from the chart. Here $N_u$ denotes its second factor
coordinate. For distinct positions put $\delta=u_1-u_2$.
The difference of the two product blocks divided by $\delta$
has leading term $l^5$ and the other factor has leading term $l^6$.
Indeed $T^2$ cancels in the difference, leaving the leading term of
$HT$. All corrections in the difference have degree at most 18.
Hence the seventh product has leading term $l^{11}$ and slot 43 zero.
The four free slots can be restored at the end.

The negative scaling used on the limiting ring also respects this
chart. Write $\rho=|\lambda|^{2/3}$ and substitute
$(l,U)\mapsto(\lambda l,\rho U)$. Divide $H,T,V_u,G,F$ by
$\lambda^2,\lambda^3,\lambda^6,\lambda^5,\lambda^6$ respectively.
The new positions are $u/\lambda$, the discriminants are divided by
$\lambda^2$, and the fourth pivot is unchanged since
$\rho^3=\lambda^2$. This invertible source and target change preserves
regularity. It is used only before the physical lifting step.

## 2. Independent verification of all 114 records

[The integer verifier](nil7_check.py) reads the same proposals
[on the 18 axes](quartic-axis44.json), [at the two signs of $B_8$](quartic-b8-44.json),
[on the first three edges](quartic-pair44.json) and
[on three mixed edges](quartic-mixed44.json).
It imports no other project script. Each family includes all prescribed
endpoints. The interval test checks the endpoints, disjoint interiors
and total length on each edge. The signed choices together with the
invertible scaling cover every nonzero pair in either family.

Use $P=4V_{u_1},Q=4V_{u_2}$ within this section, and use $a_0$
for the chart scalar called $a$ in the directions paper. Write $W_0$
for the nonfree target below the leading two slots. The verifier
groups entries by the $U$ layer and uses the polynomial residual
$$
 G_*=P-Q,\qquad F_*=(a_0+u_1)Q-(a_0+u_2)P,\qquad
 f=F_* G_*+16\delta^2(rT+s_0H-W_0)
$$
on the 39 tested slots. This is the coefficient error multiplied
by $16\delta^2$. Differentiation proceeds back through the two
blocks. The multipliers of $dP,dQ$ are respectively
$F_*-(a_0+u_2)G_*$ and $(a_0+u_1)G_*-F_*$. The explicit derivatives
of $F_*$ and $16\delta^2$ must also be included. In particular the
extra terms for $du_1,du_2$ are $QG_*+32\delta(rT+s_0H-W_0)$
and $-PG_*-32\delta(rT+s_0H-W_0)$. This produces the full derivative
in the 39 source variables at fixed target.

For an edge parameter $\theta\in[-1,1]$ the source predictor $x(\theta)$
has degree 19. Its coefficients and those of a matrix polynomial
$B(\theta)$ of degree eight lie in the grid $W^{-1}\mathbb Z$ with
$W=2^{156}$. For an isolated point both degrees are zero.
A 220-bit ball inverse suggests constant terms for the calculation.
Three center corrections and the triangular series construction are
used only to propose data. The inequalities below are integer
comparisons. They do not require the proposed inverse or its series
coefficients to be accurate.

Write $\|V\|$ for the largest row sum of absolute coefficients of a
polynomial matrix or column, summed over all powers within each row.
Compute **all** coefficients of $f(x)$ and $J=f_x(x)$ exactly over
the denominators $W^9,W^8$. Retain $J$ through order $m=18$ on
an interval or $m=0$ at a point and round each retained coefficient
to the grid $1/W$, giving $J_c$. Then
$$
 \|J-J_c\|\le E_J=\|J_{>m}\|+39(m+1)/W .
$$
The verifier takes the full product $BJ_c$ and bounds
$$
 \|I-BJ\|\le\|I-BJ_c\|+\|B\|E_J .
$$

Set $\epsilon=2^{-42}$. To bound the effect of a perturbation $w$
with $\|w\|_\infty\le\epsilon$, replace each predictor coordinate
by the sum of absolute coefficients of that coordinate plus
$\epsilon s$ with $s$ a formal variable. Replace target entries by
the sums of their absolute coefficients. Replace all signs in the
evaluation tree by plus. If the resulting rows are $\sum_m a_{im}s^m$,
put $H=\max_i\sum_{m\ge2} m a_{im}$. By the product rule $H/\epsilon$
bounds $\|f_x(x+w)-f_x(x)\|_\infty$ on the entire box. An analogous
calculation for the guards keeps their signed predictor polynomials
and bounds the effect of all positive error degrees.
The strict checks are
$$
 \delta\ne0,\quad b_*\ne0,\quad k\ne0,\quad D_{u_1},D_{u_2}>0,
 \qquad
 \|I-BJ_c\|+\|B\|E_J+\|B\|(\|f(x)\|+H)/\epsilon<1 .
$$
Thus at every fixed real parameter the correction
$w\mapsto w-Bf(x+w)$ maps the closed error box strictly inside
itself and contracts. Its fixed point solves the equations and the
derivative at that point is invertible by the same strict bound.

The four maximum upper bounds in the order of the data sets are
$92571,1417,1240503,81342284$ divided by $10^9$.
[The identity checks](nil7_identities.py) independently evaluate
the actual seven products. They replace the two $P$ entries of each
proposal by rational values making the two discriminants exact
positive squares. The resulting 114 tests check the seven physical
products, the signed scaling and the limiting identities at twelve
values of $l$, enough for degree eleven. They also check 6084 entries
of the reverse derivative by exact linear coefficient extraction.
The modified rational examples are separate from the proof on
the original data.

## 3. Global constants, closure and rates

Use the scales $Z,L_1,L_2,M$ of [QUARTIC-WALL-44 §2](QUARTIC-WALL-44.md).
Each is homogeneous of weight four under dilation of the input.
The normalized nonfree coefficients at $P_i,A_i,B_i,C_j$ are
$$
 P_i N^{i-11},\quad A_i/(\tau N^{(31-3i)/3}),\quad
 B_i/(\tau^2 N^{(29-3i)/3}),\quad 4C_j/(C_0N^j).
$$
Together with the four table entries of §1 these are precisely
the powers controlled by the stated scales. For example the
absolute contribution of $B_9$ is $(M/N)^{2/3}$. The four free
entries can be omitted before taking limits.

The two compact normalized limit families have regular solutions
by §2. Each solution yields an open neighborhood in the **joint**
space of multiplication-table entries and nonfree target coefficients.
The union contains each compact family, hence also its sufficiently
small uniform neighborhood. For $N=\max(L_1,L_2)>0$ the two relevant
coordinates are on the first compact family, with either sign allowed
in the first coordinate before the limiting scaling. When
$\max(Z,M)/N$ is small enough every other perturbation and table
entry is small enough for this joint neighborhood. The same argument
for $N=\max(L_1,M)>0$ uses $\max(Z,L_2)/N$ and the mixed family.
There is no assumption that $N$ grows or that physical gate coefficients
stay bounded. At any finite step $l$ and $U$ still give the basis
in §1.

At the lifted solution fix its actual basis and table. Its differential
on the 39 tested rows is invertible. Adding the four independent
readout coordinates gives full rank on the 43 centered monic
coordinates. Allowing leading scaling and translation gives the two
additional directions in the full degree-44 space. The strict guards
hold on an open neighborhood. These facts give a universal $K$ such
that every failure of regular realization with $C_0\ne0$ satisfies
$$
 \max(L_1,L_2)\le K\max(Z,M),\qquad
 \max(L_1,M)\le K\max(Z,L_2).
$$
When either tested maximum vanishes its inequality is automatic.
This proof does not require regular solutions on distinct cells
to coincide.

On a bounded centered monic set with $0<y\le1$ the largest growth
orders in $Z$ from $A_i,B_i,C_j$ are respectively $1/4,2/5,1/3$
as powers of $y^{-1}$. Thus
$$
 |C_1|+|B_9|^{3/2}\lesssim y^{3/5}+\sqrt{y|C_2|}.
$$
At a wall point with $C_1\ne0$ or $B_9\ne0$, the right side tends
to zero and the left side stays bounded below. A whole neighborhood
off the wall therefore has genuine regular programs. Its same-degree
closure contains the neighborhood, including the wall portion. The
remaining wall points are limits of these points by varying $C_1$
while fixing $C_0=0$. All polynomials in this step are monic of
degree 44. This proves the full hypersurface assertion without any
claim of exact evaluation at the boundary itself.

For the next strata consider a ball of radius $r$ centered on
$C_0=C_1=B_9=0$. Every coordinate vanishing at the center is $O(r)$.

* If $C_2\ne0$ at the center then $L_2\asymp y^{-1/2}$ and
  $Z=o(L_2)$. The first estimate forces $M\gtrsim L_2$ and
  the second gives $M,L_1\lesssim L_2$. Thus $y\asymp|B_9|^3$
  and $|C_1|=O(\sqrt y)$. The restrictions $y=O(r^3)$ and
  $|C_1|=O(r^{3/2})$ yield the volume fraction $O(r^{5/2})$.
* If $C_2=0$ and $B_8\ne0$ at the center, its isolated scale
  is comparable to $y^{-2/5}$. By the same compactness argument,
  a miss requires at least one competing scale to be comparable
  or larger. The competitors with larger $y^{-1}$ exponent are
  $r/y$, $\sqrt{r/y}$ and $r^{3/2}/y$ as upper bounds. A competitor
  bounded by $r^b y^{-a}$ with $a>2/5$ forces
  $y\lesssim r^{b/(a-2/5)}$. The least exponent is $5/3$,
  giving fraction $O(r^{2/3})$.
* If also $B_8=0$ and $C_3\ne0$, use the two signed $C_3$ axes.
  Replace $2/5$ by $1/3$ and include the extra competitor
  $r^{3/5} y^{-2/5}$. The least exponent is $3/2$, giving
  fraction $O(r^{1/2})$.

All other competitors have strictly smaller growth in the two
isolated-scale cases. The estimates use a smooth coordinate system
with nonvanishing Jacobian. For a transverse differentiable arc
the signed $C_0$ has nonzero derivative, so $y$ is comparable
to the absolute step. Each of the three constraints on $y$ above
is then impossible on a sufficiently short punctured interval.
For a bounded centered monic set, the slab $0<y\le\delta$ of
failures has volume $O(\delta^{11/6})$ by integrating the interval
sizes $O(y^{1/2}),O(y^{1/3})$ for $C_1,B_9$. These volume estimates
also transfer locally through the smooth leading-coefficient and
centering coordinates, uniformly on compact sets of exact degree.
The six specified equalities in [QUARTIC-STRATA-44](QUARTIC-STRATA-44.md)
are independent by §1. They describe the remaining possible exceptions.

## 4. Direction slices and the separate finite count

For fixed $Q$ normalize to the monic centered quartic $t$.
At $t^{11}+sD$ the first variations from leading normalization
and translation lie in the span of $t^{11}$ and $t^{10}t'$.
The changing quartic in §1 contributes only $t^{10}$ times a
quadratic at first order. Hence $C_j$ and $B_9$ have the first
derivatives asserted on the direction slices of
[QUARTIC-WALL-44 §4](QUARTIC-WALL-44.md).

In an $O(r)$ neighborhood of $t^{11}$ all lower coordinates are
$O(r)$ and $y=O(r)$. Write
$E_r=|B_8|^{3/5}y^{3/5}+r^{1/3}y^{2/3}$.
Separating $B_8$ in the scale list gives $yZ=O(E_r)$.
In particular $E_r=O(\sqrt{ry})$. If a sequence of misses has
$y=o(r)$ and $|C_2|\asymp r$, then $E_r=o(\sqrt{ry})$.
Both scale inequalities are needed to get
$|B_9|^3\asymp ry$, $y=O(r^2)$ and $|C_1|=O(r^{3/2})$.
For $d_0=0,\ d_1\ne0$, a sequence with directions approaching
that direction and steps tending to zero has $y=o(|s|)$ and
$|C_1|\asymp|s|$. This contradicts the second inequality
$|C_1|=O(\sqrt{|s|y})$ for failures. In the slice
$d_0=d_1=d_2=0,\ b_9\ne0$, both $y$ and $|C_2|$ are $O(s^2)$
uniformly near the direction within that slice. The second inequality
would give $|B_9|^{3/2}=O(|s|^{5/3})$ against
$|B_9|^{3/2}\asymp|s|^{3/2}$. On the wall the nonzero first derivative
of $C_1$ or $B_9$ gives the interior conclusion of §3.

In either slice, even with the additional restriction at the constant
cubic slot, $D=(X+X^2)t^{10}+X^2t^9$ has
$C_0=-10s^2/11$ identically along the line. Thus the numerator of
the rational function $C_0(s,D)$ is a nonzero polynomial on each
slice. For almost every fixed direction it is nonzero on some
punctured interval. Bounded convergence on a rescaled unit ball gives
the stated slice densities. The regular image is open and measurable.

Finally [nil7_hermite.py](nil7_hermite.py) works only on the fixed
pure quintic in [QUARTIC-MARKS-44 §4](QUARTIC-MARKS-44.md).
It keeps both factors in an undivided eleven-variable linear system
and matches their product directly. Its determinant is $-917/131072$.
The twelve-row determinant agrees with the given value. For each of
the six choices of $A,C$, the script solves the original two lower
layers successively at nine rational positions with nonzero
discriminant. It takes $k=1,n=0$, which keeps the lower errors
$f,q$ unchanged in normalized coordinates. At each position it
recovers the quadratic and linear errors in the shifted variable
$y-(a-A)$. The elimination polynomial is recovered by interpolation.
The degree bounds in the marked-position calculation make these
samples more than sufficient.

For a square-free quintic $p$, take multiplication by the position
variable on $\mathbb Q[u]/(p)$. Form the two real symmetric trace
matrices
$$
                H_b=\big(\operatorname{Tr}(b u^{i+j})\big)_{0\le i,j<5},
          \qquad b=1,\ u^2-4(Au+C).
$$
The script checks coprimality with the linear pivot and with the
discriminant. It computes signatures by exact rational congruence.
Each real root contributes the sign of $b$ and each conjugate pair
contributes opposite signs, by splitting the real algebra into its
real and complex factors. Hence the positive count is the half-sum
of the two signatures. The signatures are $(1,-1),(3,-1),(3,1),
(3,3),(5,3),(5,5)$. These give all six counts from zero through five
**before** testing the final coefficient of each individual position.

## Reproduction

Use Python 3.10 or later with python-flint and assertions enabled.
All input files are read from the script directory by default.
The worker count may be changed. See the [replay](nil7-audit-replay.txt).

~~~text
python -B nil7_check.py --jobs 4
python -B nil7_identities.py
python -B nil7_hermite.py
~~~
