# Where can local volume density drop on the two quartic hypersurfaces?

Take either $(m,n,k,s)=(6,32,8,3)$ or $(7,44,11,4)$. The proofs
below address two independent real same-degree problems. They use no
discrete convexity, and no result on the other budget.

Center the monic target $Y$ so that $Y_{n-1}=0$. Choose the unique
$t=X^4+aX^2+bX+c$ for which $\deg(Y-t^k)\le n-5$. The first three
coordinates are
$$
 a=Y_{n-2}/k,\qquad b=Y_{n-3}/k,\qquad
 c=(Y_{n-4}-\tbinom{k}{2}a^2)/k .
$$
Write $E=\langle 1,X,X^2,X^4\rangle$. In the resulting polynomial
coordinates we have
$$
\begin{aligned}
 Y&=t^k+\sum_{i=2}^{k-2}P_i t^i+
  \sum_{i=1}^{k-2}(A_iX+B_iX^2)t^i+
  X^3\sum_{j=0}^{k-2}C_jt^{k-2-j}+e,\qquad e\in E,\\
 \Delta&=C_0=Y_{n-5}-\frac{k-1}{k}Y_{n-2}Y_{n-3}.
\end{aligned}
$$
The desired degree is fixed throughout. A regular program gives a
local smooth right inverse in coefficient space. Use the notation
$\mathcal P_k$ for the set where **all** $A_i,B_i,C_j$ vanish.
Equivalently this consists of $H(t)+e$ where $H$ is a monic degree-$k$
polynomial without a degree-$(k-1)$ term. Constants and terms linear
in $t$ are absorbed into $e$.

## Results

**Local density.** Every point of $\Delta=0$ outside $\mathcal P_k$
has volume density one of regular exact programs. The proportion
without such a program in a ball of radius $r$ has the following
upper bounds, with constants depending on the fixed point.

| products | equation | $b\ne0$ at center | $b=0$ at center |
| --- | --- | --- | --- |
| six | $Y_{27}=7Y_{30}Y_{29}/8$ | $O(r^{2/15})$ | $O(r^{1/11})$ |
| seven | $Y_{39}=10Y_{42}Y_{41}/11$ | $O(r^{1/12})$ | $O(r^{1/17})$ |

For an improvement at $b=0$ see the update below.

The only centers on these hypersurfaces left undecided by this
statement have respectively 19 and 28 independent equalities in the
centered monic space. At those centers there is an exact program.
The first two products yield $t$ and the readout space. Form $t^2,t^3$,
and apply Horner in $t^3$ to blocks of length three. This takes two
more products at six and three more at seven. At $t^k+e$ the stronger
[ambient density-one test](QUARTIC-POWERS-67.md) already applies.

Even for an arbitrary point of $\mathcal P_k$, the regular fraction
tends to one in the intersection of the ball with
$|\Delta|\le\delta$ whenever $\delta=o(r)$ and $\delta>0$.
In the **affine tangent hyperplane** to $\Delta=0$ the missed
fractions are $O(r^{5/3})$ and $O(r^{1/2})$ respectively.
In ordinary balls at these centers we have positive lower density.
See [the collar and tangent proofs, §§4–7](QUARTIC-WEIGHT-GROUPS.md).
The affine tangent hyperplane and the hypersurface have different
second-order terms, so this statement gives no claim of regular
evaluation on every point of the hypersurface.

**Six products in B alone.** Every point of $\Delta=0$ belongs to
the closure of the real B programs, with final gate pairs
$8\times12$ and $12\times20$. In fact, if at least one of
$B_6,C_1,C_2$ is nonzero there, all nearby targets with $\Delta\ne0$
have regular B programs. Consequently the entire neighborhood is
in the B closure. At **every** point of this hypersurface outside
$\mathcal P_8$, each differentiable arc transverse to the hypersurface
has regular B programs on both sufficiently short punctured sides.
This last fact includes $b=0$ at the center or along the arc.

There is already an [A closure theorem](../degree32/function-field-abc/DIRECT-MF-19/H-ZERO.md)
on this hypersurface and a [joint interior estimate](../degree32/function-field-abc/DIRECT-MF-19/CUBIC-LIFT.md).
The B result supplies a separate ending. It gives actual regular
programs across the hypersurface even at non-composition centers
where an interior criterion based on the first fourteen equalities
alone need not decide the question.

**Seven products.** In addition to the earlier
[interior and strata results](QUARTIC-STRATA-44.md),
if at least one of $A_9,B_9,C_1$ is nonzero on the hypersurface
there is a whole neighborhood in the closure. For $b\ne0$ at the
center every transverse differentiable arc at a non-composition
point has regular programs on both sufficiently short punctured
sides. The general volume statement covers $b=0$ too. The change
of order used in one part of the proof requires care when $b$ is
small, as explained below.

For example $X^{32}+X^{10}$ and $X^{44}+X^{14}$ have $\Delta=0$
and are outside the two composition sets. The local-density proof
works with arbitrary lower entries as long as the displayed
nonzero layer survives. In contrast $X^{32}+X^8$ is a pure
composition in these coordinates. A density test using only a
nonzero horizontal or cubic layer does not apply there.

The volume and neighborhood claims transfer to uncentered
polynomials of exact degree by locally using the leading coefficient
and centering shift as two extra smooth coordinates. The corresponding
changes of input and readout are free. No ambient density-one
conclusion here implies there are no narrow open gaps.

### Update for centers with $b=0$

The [two odd coefficients at 32](ODD-EVEN-32.md) and
[their degree-44 counterpart](ODD-EVEN-44.md) strengthen the last
column to $O(r^{2/15})$ at six and $O(r^{1/12})$ at seven.
The same exclusions $\mathcal P_k$ apply. For **both** budgets,
every differentiable arc transverse to $\Delta=0$ at any remaining
center has regular programs on both sufficiently short punctured sides.

Indeed, at $b=\Delta=0$ the chosen $t$ is even. If an odd term above
degree one occurs, its highest degree is $n-3-2d$, where
$2\le d\le n/2-3$. The two cited theorems then apply, even if the
only nonzero first derivative of the pair $(Y_{n-3},\Delta)$ is
the first one. For $d>2$ the corresponding exponents $3/(d-2)$
are at least $3/11$ and $3/17$, respectively. For $d=2$ it suffices
to remove a set of codimension two. If all such odd terms vanish,
the independence of the odd slots forces all $A_i,C_j$ to vanish.
Off $\mathcal P_k$ a $B_i$ is nonzero. The ordinary-order argument
below already gives the claimed estimates and arc statement in
this case, with $1/(h_*-1)$ for $h_*>1$ and an entire punctured
neighborhood for $h_*=1$. Constants depend on the fixed center.

## The limit equations used in the proof

Use $Z$ and $U$ with $U^4=0$ at the limit, and write $V=U^2$,
$W=U^3$. Slots $4i,4i+1,4i+2,4i+3$ are $Z^i$ times $1,U,V,W$,
respectively. In [the two genuine program charts](QUARTIC-POWERS-67.md)
take $D_2=D_3=0,\ D_5=s$. Thus
$$
 H_8=Z^2+hZV+vZU+wW,\qquad
 T=Z^3+(h+d)Z^2V+(v+e')Z^2U+(w+he'+vd)ZW
                      +b_1ZV+j_1 ZU+k_0 W ,
$$
where $d=-sh/(s-1)$, $e'=-sv/(s-1)$,
$w=1+hv+(s-1)de'/s$. Here $H_8$ denotes the octic generator.
The fourth-product determinant is nonzero precisely when
$1+10hv\ne0$ at six or $1+77hv/9\ne0$ at seven. Seven also
requires $\kappa>0$. There are 24 and 36 remaining equations
respectively with the same list of variables as in the cited charts.
The unused entry $x_5$ is zero. Their targets are of the form
$$
 Z^k+s W Z^{k-2}+\sum_{i,u}z_{iu} Z^i U^u \pmod{\langle1,Z,U,V\rangle}.
 \tag{1}
$$
Each record group in [the certificate](NIL-GRADES-CHECK.md) specifies
the allowed indices of $z$. Every point with $\max |z_{iu}|=1$
on those indices has a simple real solution with the strict guards.
Zeros on some of the indices are allowed.

Here and below the limiting ring only supplies equations with
a simple solution. To lift, use either the usual order
$Z=t/N,\ U=fX,\ V=f^2 X^2,\ W=UV$ or the exchanged order
$Z=t/N,\ U=fX^2,\ V=-bf^2 X,\ W=UV$ at finite nonzero scales.
For the exchange require $b\ne0$. The four elements in each block
then have distinct physical degrees after a possible permutation.
In both cases $U^2,V^2$ are in the space of $1,Z,U,V$, and $UV=W$.
All products of these generators are computed in the ordinary
polynomial variable before restoring any output readouts.

In the first order the prefix recovery is exactly the formula of
[QUARTIC-POWERS-67](QUARTIC-POWERS-67.md), with $U^4$ determined by
$t$. In the second order use **independent** $U,V,W$ in place of
the formal $U,U^2,U^3$. The third gate works since $U^2,V^2$
lie in the readout space. Put $L=Z+dV+e'U$. The difference
$T-H_8L$ lies in the span of $1,Z,U,V,H_8,ZV,ZU,W$. Modulo the
first five of these, the correction columns $ZL,VL,UL$ have matrix
$$
 \begin{pmatrix}
 d-h&1&0\\ e'-v&0&1\\-w&e'&d
 \end{pmatrix}.
$$
Its determinant is $-(w-he'-vd+2de')$. One can therefore correct
the factor $H_8$ by a linear combination of $Z,V,U$ before multiplying
by $L$ and then read out $T$. The last gates are unchanged. See
[the exchange identities](SWAP-REVIEW-44.md) for the expanded formula.
Allow $D_2,D_3,D_5$ as three additional parameters in the recovery.
At the limit the three top rows are an identity block. The remaining
full-rank rows and the four free readouts give a regular local inverse.
Nearby multiplication tables preserve it. The finite basis is
invertible, so the physical coefficient derivative also has full rank.
One need not bound its inverse uniformly as the table degenerates.

## Uniform local rates from the first nonzero coefficient

Put $y=|\Delta|$. Assign the following numbers to the nonzero
nonpure entries at a fixed center on the hypersurface.
$$
 h_i=\frac{3(k-i)-4}{2}\quad\text{on either }A_i\text{ or }B_i,
 \qquad j\quad\text{on }C_j,\quad j\ge1 .
$$
Let $h_*$ be their minimum. This choice uses the freedom to exchange
the first two layers. The values range from 1 to $17/2$ at six and
from 1 to 13 at seven.

Suppose first that a $B_i$ or $C_j$ attains the minimum. Use the
usual order with $f=\tau N^{-2/3}$, $\tau^3=\Delta/s$. In this
order the weights of $B_i,C_j$ are as above, while the weight of
$A_i$ is $2h_i+2$. Thus no first-layer entry can tie for the
minimum. If two entries tie they have the following forms.
For each row in the table both signs and the full range of relative
sizes are covered.

| products | pairs needed | supporting calculation |
| --- | --- | --- |
| six | $(B_6,C_1),(B_4,C_4)$ | slots $(26,23)$ and the zero-first-coordinate part of $(25,18,11)$ |
| seven | $(B_9,C_1),(B_7,C_4),(B_5,C_7)$ | [mixed edges](QUARTIC-WALL-44.md), slots $(30,23)$ and $(22,11)$ |

Individual axes use these groups or the other signed groups in the
certificate. In particular the second-layer entry at position $i$
has slot $4i+2$ and $C_j$ has slot $4(k-2-j)+3$.

Here is the scaling argument, also given more generally in
[the weight calculation](QUARTIC-WEIGHT-GROUPS.md). An entry $L$
at slot $4i+u$, $1\le u\le3$, has weight $d=3(k-i)/u-2$.
For $d>0$ its magnitude after scaling is
$$
       \left(\frac{s|L|^{3/u}}{yN^d}\right)^{u/3}.
$$
Take $N$ to be the largest $(s|L|^{3/u}/y)^{1/d}$ among the
entries with $d=h_*$. As $y\to0$, $N\asymp y^{-1/h_*}$.
Entries of higher weight vanish after scaling. Entries of lower
weight are $O(r)$ before scaling in a ball of radius $r$. They too
vanish if $h_*>1$ and $y/r^{h_* /(h_*-1)}\to\infty$.
Indeed $3h_* /[u(h_*-d)]\ge h_* /(h_*-1)$. At $h_*=1$ there are
no lower weights. The lower pure entries vanish, the multiplication
table tends to $U^4=0$, and the surviving vector has maximum modulus
one. Take a convergent subsequence. The regular limit solution
persists. Thus if $h_*=1$ every nearby point off the hypersurface
is regular. For $h_*>1$ the possible missed fraction is
$O(r^{1/(h_*-1)})$, by integrating along $\Delta$.

If the minimum is attained only by $A_{k-p}$, put $D=3p-4=2h_*$,
$\beta=|b|$ and use the exchanged order with
$$
 \tau^3=-\Delta/(sb),\qquad
 N=\left(\frac{s^2|A_{k-p}|^3}{\beta y^2}\right)^{1/D},\qquad
 f=\tau N^{-2/3}.
$$
The retained entry is now a **single** signed $V Z^{k-p}$, hence
covered by the corresponding second-layer axis. In particular this
argument does not require covering all triples of competing terms
at seven. The lower-weight entries listed before (5) of
[the weight calculation](QUARTIC-WEIGHT-GROUPS.md) vanish at the
center by the choice of $h_*$. For $p>2$ that calculation gives the
missed fractions
$$
 O(r^{2/(3p-6)})\quad (b\ne0\text{ at the center}),\qquad
 O(r^{1/(2p-3)})\quad (b=0\text{ at the center}).
$$
At $b\ne0$ all failures sufficiently near the point have
$y=O(r^{h_* /(h_*-1)})$, so every transverse arc is regular off
the hypersurface. At $p=2$ and nonzero $b$ the whole neighborhood
off the hypersurface is regular. If $p=2$ and $b=0$ at the center,
the exchange estimate confines failures to $\beta=O(y^2)$, a
fraction $O(r)$. Moreover $Y_{n-7}=A_{k-2}\ne0$ there. In both
[the six-product](B-FOUR-32.md) and [the seven-product](SEVEN-FOUR.md)
settings this yields a neighborhood in the closure, using the
respective test at nonzero $b$ and then continuity.

Taking the weakest of the stated powers over $p\le k-1$ and
$h_*\le (3k-7)/2$ gives the table. These are upper bounds on the
possible missed fraction, with no assertion of sharpness.

## Additional six-product conclusions independent of the exchange

All the ordinary-order weight groups at 32 have regular B inverses
on their complete normalized sets. In particular this includes
$(A_6,B_4,C_4)$ and $(A_5,B_2)$. The ordinary-order argument above
works directly with its own weights, up to 19. It proves the
transverse-arc assertion even at $b=0$, with an alternative
$O(r^{1/18})$ volume estimate independent of the exchange.

There is also the mixed group $(B_6,C_1,C_2)$, of weights $1,1,2$.
Normalize by
$$
 N=\max\!\left(\frac{3|B_6|^{3/2}}y,\frac{3|C_1|}y,
                         \sqrt{\frac{3|C_2|}y}\right).
$$
At a center with at least one of the three nonzero, $N$ grows
at least as fast as $y^{-1/2}$. Every other scale has weight at least
$5/2$, hence is $O(y^{-2/5})$ on compact sets as $y\to0$.
The same convergence argument now uses slots $(26,23,19)$.
It gives regular B inverses on a whole punctured neighborhood
where $\Delta\ne0$. Taking closure includes the center. Varying
$C_1$ on the hypersurface gives the remaining closure assertion.

Quantitatively, on compact sets at $0<y\le1$ a failure of regular
B evaluation requires
$$
 |C_1|+|B_6|^{3/2}=O(y^{3/5}),\qquad |C_2|=O(y^{1/5}).
$$
Otherwise the displayed maximum divided by $y^{-2/5}$ would
be unbounded on a sequence. Integrating in these three independent
coordinates and $\Delta$ gives absolute missed volume
$O(\delta^{11/5})$ for $0<y\le\delta$. This estimate concerns B
alone. It does not supersede stronger estimates for misses common
to multiple endings.

## What remains

Outside the hypersurface these arguments require a separation of
scales or a separate exact program. Inside it, the results about
density one are local volume estimates in the ambient space.
Neither assertion decides whether any open set is missed in degree
32 or 44. The separate [certificate guide](NIL-GRADES-CHECK.md)
records the arithmetic tests and their scope.
