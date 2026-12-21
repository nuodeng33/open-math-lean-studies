# A quantitative transfer from algebraic dominance to exact real evaluation

Use the [real same-degree MF-25 model](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md).
We allow arbitrary intermediate degrees and exact cancellations. Write
$T=\log_2 m$, $V=\log_2 T$. Let $d_{\rm alg}(m)$ be the largest degree
at which the real **exact-degree** output set has no nonzero rational
coefficient relation. Let $d_{\mathbb R}(m)$ use same-degree Euclidean
density, and $d_{\rm all}(m)$ require exact evaluation of every
polynomial up to the indicated degree. See [definitions](WEIGHTED-LIFTS.md).
All statements here are asymptotic. No fixed-budget equality is assumed.

**Theorem.** The algebraic maximum satisfies
$$
 \limsup_{m\to\infty}
  \left(\frac{m^2}{m^2-d_{\rm alg}(m)}-T-V\right)\le 3.5884.       \tag{1}
$$
Consequently
$$
 0\le d_{\rm alg}(m)-d_{\mathbb R}(m)
    \le d_{\rm alg}(m)-d_{\rm all}(m)
    < 3\frac{m^2}{T^2}\qquad(m\ \text{sufficiently large}).        \tag{2}
$$
In fact the limsup of the gap divided by $m^2/T^2$ is strictly below
$2.9784$. For all sufficiently large m,
$$
             m+\left\lfloor 3m/(2T^2)\right\rfloor                       \tag{3}
$$
products suffice for a single family evaluating every real target
through $d_{\rm alg}(m)$ with a global analytic choice of weights.
The construction may replace the wiring. In particular this is not a
claim that an arbitrary dominant chart has dense real image. The
previous [two-term result](SECOND-TERM.md) only gives unspecified
constants at the scale of (2) and (3).

The extra loss of 2 in (1) beyond the [low-end estimate](LOW-ANALYTIC.md) of $1.5884$ is
controlled by differentiating **pairs of reverse sensitivities** and
choosing their pivot rows over the rational function field in X.
No bound on degrees of rational-function denominators enters.
On the real side, a [construction with all chains at full length](SEGMENT-TRANSFER.md)
uses eight fixed integer matrix witnesses. The upper obstruction has
an elementary integral calculation and does not use these witnesses.

## 1. Working at one algebraically independent output

As in [the field reduction](ROBUST-GROWTH.md), take an output of
degree $r=d_{\rm alg}(m)$ over a characteristic-zero field with
$r+1$ algebraically independent coefficients. The same proof works
for an algebraic maximum defined over complex exact-degree programs:
the dimension obstruction is already over characteristic zero.
Delete redundant products. For the remaining n products put
$$
 t=\log_2 n,\quad v=\log_2 t,\quad K=n/t,\quad
 N_j=j^2+3j,\quad E=n^2+4n+1-r.
$$
Here $N_j$ counts just the input weights through gate j, before the
final readout. We have $n/m\to1$ by the exact real construction and
$r\le n^2+4n+1$. Also
$$
                           E/K^2=t-v+O(1).                         \tag{4}
$$
The lower bound is [SECOND-TERM §1–4](SECOND-TERM.md), which works at
the field point. For the upper bound use [GENERAL-FLAT](GENERAL-FLAT.md)
at m and monotonicity for large x of
$x^2-x^2/(\log_2 x+\log_2\log_2 x)$. Thus, in a lower bound on r
with error $O(m^2/T^2)$, the main term at m can be replaced by the
one at n with that error still $O(K^2)$. Expanding proves (4).
We will only use the old two-term theorem, independently established
without (1), to work in this regime.

Set $S=\lceil 5K\rceil$. Denote by $V_j$ the original span through
gate j. We can arrange that the first S gates have input weights
of joint transcendence degree exactly $\operatorname{trdeg} V_S$,
the transcendence degree of a reduced basis of the space. To see this,
record just that basis. The equations requiring S actual products
to span it together with $1,X$ have a solution over an extension.
They are polynomial equations and nonvanishings over the field of
the basis, by matrix minors. They have a solution over its algebraic
closure, by the weak Nullstellensatz after adjoining inverses for the
nonvanishings. Use it and reexpress the first S registers in all
subsequent linear combinations by the invertible basis change.
This preserves the output and all prefix dimensions. Conversely the
new weights through S determine the space. This step only changes
the point used in the obstruction, with no construction over the
reals required. Define the original raw costs $c_i$ at **this** point
as in SECOND-TERM and put $E_j=\sum_{i\le j}c_i$. Thus
$$
                     E_S=N_S-\operatorname{trdeg} V_S .
$$

Use [REVERSE-TAIL](REVERSE-TAIL.md) with its single specialization,
including [PREP](PREP.md). Keep the first S gates at the actual point.
Below, the pivots $z_i$ and ordinary charges $\ell_i$ refer to the
chosen specialization, while every $c_i$ refers to the original
point just specified. In particular there are $o(K)$ pivots above
r among the first S positions, by §4 of REVERSE-TAIL and persistence
of earlier pivots.

## 2. Retaining the low-degree parameter saving across the cut

Let $v_1<\cdots<v_s$ be the new pivots at most $2K$ through S.
Define the low density
$$
                L=\sum_{j=1}^s{\bf1}_{(\log_2 v_j-1,\log_2 v_j]} .
$$
Retain just the ordinary gates with $2K<z_i\le r$ anywhere in
the specialization. Denote their index set by I and their summed
density by F. For $a_i<z_i\le 2a_i$ use the density in
[ENERGY](ENERGY.md). For $z_i\le a_i$ use height $1/2$ on
$(\log_2 z_i-2,\log_2 z_i]$, and for $z_i>2a_i$ use height 1 on
$(\log_2 z_i-1,\log_2 z_i]$. These cases include a limiting recorded
space adding a pivot larger than the actual product. Each density
has mass one. Write $F_0$ for the part of F through S.

Applying [ENDPOINT-LOSS §1](ENDPOINT-LOSS.md) to just the first
S products gives
$$
 E_S\ge s^2+3s-\sum_{j=1}^s(v_j-j-1)
              +\int(F_0^2+2F_0 L)-O(S).                            \tag{5}
$$
In detail, record $V_S\cap P_{\lfloor2K\rfloor}$ and then replay
the remaining products through S in order, skipping the low pivots.
This describes $V_S$ with at most the number of parameters used
in that estimate. Any products above r through S are still replayed,
but their charges are discarded. The saving on the first S positions
is counted exactly once, via $E_S$, without any readout at the cut.

For a retained gate after S, the earlier pivots include all $v_j$.
The ordinary cost $\ell_i\le c_i$ covers twice its overlap with
all earlier retained densities and with L. For $z_i\le a_i$, the
cost is at least i and each overlap is at most one half. For
$z_i>2a_i$, only pivots above $a_i$ can overlap, each paying two.
In the other cases use [ENERGY §2](ENERGY.md), where older densities
of top length zero or one are allowed. Thus adding the $c_i$ only
for retained gates after S extends the integral in (5) to
$\int (F^2+2FL)$, with total diagonal error $O(n)$.

It remains to charge the omitted gates after S. Each nonsampling
gate there with $z_i\le2K$ costs at least $i-\lfloor2K\rfloor\ge2K$.
Indeed either $z_i\le a_i$ or the number of preceding positive pivots
above $z_i-a_i$ is a lower bound for the cost, by
[LOCAL-FLAG](LOCAL-FLAG.md). By REVERSE-TAIL (1) the sum of deficits
below $2K$ over **all** omitted gates after S is at most
$(2+o(1))K^2$. There are $n-s-|I|-o(K)$ omitted positions after S,
as the only remaining omissions within S are $o(K)$ pivots above r.
In all, since $E\ge E_n$,
$$
 E\ge s^2+3s-\sum_{j=1}^s(v_j-j-1)+\int(F^2+2FL)
            +2K(n-s-|I|)-(2+o(1))K^2.                              \tag{6}
$$
This calculation does not add a rank loss to a charge already used
at a gate. Rank bounds have only been used to establish a restriction
on which numerical costs can occur.

## 3. Integration and transfer

We have $\int F=|I|$, and F has no support above $\log_2 r$.
Write $x=s/K$ and $\mu=K^{-1}\sum_j\delta_{v_j/K}$.
Rearrange (6) as
$$
 \frac E{K^2}
 \ge 2t-2x+\frac32x^2-\int z\,d\mu(z)
      -\int(2F/K-F^2/K^2-2FL/K^2)-2-o(1).
$$
This is exactly the low-end estimate of
[ENDPOINT-LOSS §2](ENDPOINT-LOSS.md), with the high integral absent
and the explicit charge 2 instead. Its bounds on densities continue
to hold. In particular for $1/2\le u\le1$ only the half-height
portion of a density with $2K<z_i\le4Ku$ can contribute at
$\log_2(Ku)$, up to null endpoints. This includes the zero top
length convention and excludes the unit interval for $z_i>2a_i$
in this range. The direct integral bound there first gives $5/3$ for the low
contribution. The [two-case integral estimate](LOW-ANALYTIC.md)
uses the very same hypotheses and reduces that contribution to
at most $1.5884$. Thus
$$
                          E/K^2\ge t-v-3.5884-o(1).
$$
Since $4n+1=o(K^2)$ this is the desired upper estimate on r at n.
In the expression
$$
  r\le n^2-\frac{n^2}{t+v+3.5884}+o(K^2)
$$
the main term is increasing for large n. Replace n by m and use
$n/m\to1$. This gives (1). By [SEGMENT-TRANSFER](SEGMENT-TRANSFER.md),
for an absolute $\chi>0.61$ the constructed regular monomial degree
$R(m)$ satisfies
$$
   d_{\rm all}(m)\ge R(m)\ge m^2-\frac{m^2}{T+V+\chi}+o(m^2/T^2).
$$
Subtracting gives a limsup at most $3.5884-\chi<2.9784$ in units
of $m^2/T^2$, proving (2). Increasing the construction budget by
$\lfloor 3m/(2T^2)\rfloor$ adds $(3+o(1))m^2/T^2$ to the displayed
lower estimate by the mean value theorem. The strict margin absorbs
rounding. Thus the constructed degree exceeds $d_{\rm alg}(m)$,
with the separate power for subtraction included. Use the global
analytic rescaling of [the final rescaling step](SEGMENT-TRANSFER.md#subtraction-cost-and-asymptotics) to obtain (3).

There is a fixed-target version. For integer degree d define $a(d)$
as the minimum product count admitting a real open image at exact degree d.
Define $e(d)$ as the minimum count evaluating every polynomial through
degree d with one analytic family. Then
$$
       \limsup_{d\to\infty}
       \frac{(e(d)-a(d))(\log_2 d)^2}{\sqrt d}<6.
$$
Indeed $a(d)\sim\sqrt d$ by the raw parameter bound and the real
construction through all lower degrees. At $m=a(d)$ we have
$d\le d_{\rm alg}(m)$. In (3) one may replace $3/2$ by $1.49$ since
$2\cdot1.49>2.9784$. Now $(\log_2 d)/T\to2$. This argument does
not use monotonicity in d of dominance or same-degree density.

The exact equality of the two boundaries at a given budget, a constant
bound on their difference, and the existence of a limiting third term
do not follow from these estimates.
